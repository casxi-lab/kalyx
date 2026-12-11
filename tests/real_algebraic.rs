//! Integration, fixture-replay, canonical-identity, zero-test evidence,
//! rational-function evaluation, resource-bound, cancellation-rollback, and
//! bounded-stack tests for `kalyx::real_roots::RealAlgebraic`.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]
#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration tests panic with diagnostic context on failed invariants"
)]

use std::cmp::Ordering;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::algebra::{RationalFunction, factor_univariate};
use kalyx::coefficient::Rationals;
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::real_roots::{
    RealAlgebraic, evaluate_algebraic_term, evaluate_polynomial, evaluate_rational_function,
};
use kalyx::term::{Term, TermKind};
use kalyx::{
    Context, ErrorKind, Evidence, FaultKind, LimitField, LimitId, Limits, Request, Settled, Truth,
    execute, parse,
};

const REAL_ALGEBRAIC_FIXTURE: &str = include_str!("fixtures/real_algebraic.tsv");
const REAL_ALGEBRAIC_HEADER: &str =
    "# seed=212145920; radicand\ta\tb\top\tc\td\tconstant\tradical_coefficient";

fn roomy_limits() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_output_bytes(u64::MAX)
        .with_max_input_bytes(1 << 20)
        .with_max_depth(1 << 12)
        .with_max_nodes(1 << 32)
        .with_max_storage_bytes(1 << 40)
        .with_max_integer_bits(1 << 18)
        .with_max_exponent(1 << 20)
}

fn roomy_context() -> Context {
    Context::new(roomy_limits(), CancelFlag::new())
}

fn parse_rational(text: &str, ctx: &mut Context) -> Rational {
    let term = parse(text, ctx).unwrap();
    if let Some(val) = term.as_number() {
        return val.clone();
    }
    let ring = PolynomialRing::new(Rationals, "x", ctx).unwrap();
    let poly = ring.expand(&term, ctx).unwrap();
    assert!(
        poly.degree().is_none_or(|d| d == 0),
        "expected rational constant, got {text}"
    );
    poly.coefficients()
        .first()
        .cloned()
        .unwrap_or_else(|| Rational::from(0_i64))
}

fn parse_poly(
    ring: &PolynomialRing<Rationals>,
    source: &str,
    ctx: &mut Context,
) -> Polynomial<Rationals> {
    let term = parse(source, ctx).unwrap();
    ring.expand(&term, ctx).unwrap()
}

fn quadratic_alg(
    radicand: &Rational,
    a: &Rational,
    b: &Rational,
    ctx: &mut Context,
) -> RealAlgebraic {
    let ring = PolynomialRing::new(Rationals, "x", ctx).unwrap();
    let x = ring.generator(ctx).unwrap();
    let x2 = ring.power(&x, 2, ctx).unwrap();
    let r = ring.constant(radicand, ctx).unwrap();
    let poly = ring.subtract(&x2, &r, ctx).unwrap();
    let sqrt_r = RealAlgebraic::from_root(&poly, 1, ctx).unwrap();
    let a_alg = RealAlgebraic::from_rational(a, ctx).unwrap();
    let b_alg = RealAlgebraic::from_rational(b, ctx).unwrap();
    let scaled = b_alg.multiply(&sqrt_r, ctx).unwrap();
    a_alg.add(&scaled, ctx).unwrap()
}

fn same_poly(a: &Polynomial<Rationals>, b: &Polynomial<Rationals>) -> bool {
    a.degrees() == b.degrees() && a.coefficients() == b.coefficients()
}

/// Countdown cancellation probe that triggers on the `target`-th poll
/// (1-indexed), matching the deterministic cancellation pattern of kalyx tests.
#[derive(Clone)]
struct CountdownProbe {
    polls: Arc<AtomicU64>,
    trigger_at: u64,
}

impl CountdownProbe {
    fn new(trigger_at: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            trigger_at,
        }
    }

    fn poll_count(&self) -> u64 {
        self.polls.load(AtomicOrdering::Relaxed)
    }
}

#[derive(Clone, Default)]
struct FixedClock;

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(Self)
    }
}

impl CancelProbe for CountdownProbe {
    fn is_cancelled(&mut self) -> bool {
        let next = self.polls.fetch_add(1, AtomicOrdering::Relaxed) + 1;
        self.trigger_at > 0 && next >= self.trigger_at
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

#[test]
fn real_algebraic_fixture_128_rows_match_expected() {
    assert_eq!(
        REAL_ALGEBRAIC_FIXTURE.len(),
        3_380,
        "unexpected fixture byte length"
    );
    let mut lines = REAL_ALGEBRAIC_FIXTURE.lines();
    let header = lines.next().expect("fixture must have header line");
    assert_eq!(header, REAL_ALGEBRAIC_HEADER);

    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let x = ring.generator(&mut ctx).unwrap();
    let x2 = ring.power(&x, 2, &mut ctx).unwrap();

    let mut row_count = 0_usize;
    let mut op_counts = [0_usize; 4];

    for (line_idx, line) in lines.enumerate() {
        assert!(!line.is_empty(), "empty line at row {}", line_idx + 1);
        assert!(
            !line.starts_with('#'),
            "unexpected comment line at row {}",
            line_idx + 1
        );
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 8, "expected 8 columns at row {}", line_idx + 1);

        let radicand = parse_rational(cols[0], &mut ctx);
        let a = parse_rational(cols[1], &mut ctx);
        let b = parse_rational(cols[2], &mut ctx);
        let op = cols[3];
        let c = parse_rational(cols[4], &mut ctx);
        let d = parse_rational(cols[5], &mut ctx);
        let exp_const = parse_rational(cols[6], &mut ctx);
        let exp_rad = parse_rational(cols[7], &mut ctx);

        let lhs = quadratic_alg(&radicand, &a, &b, &mut ctx);
        let rhs = quadratic_alg(&radicand, &c, &d, &mut ctx);
        let actual = match op {
            "+" => {
                op_counts[0] += 1;
                lhs.add(&rhs, &mut ctx).unwrap()
            }
            "-" => {
                op_counts[1] += 1;
                lhs.subtract(&rhs, &mut ctx).unwrap()
            }
            "*" => {
                op_counts[2] += 1;
                lhs.multiply(&rhs, &mut ctx).unwrap()
            }
            "/" => {
                op_counts[3] += 1;
                lhs.divide(&rhs, &mut ctx).unwrap()
            }
            other => panic!("unexpected operator {other} at row {}", line_idx + 1),
        };

        let expected = quadratic_alg(&radicand, &exp_const, &exp_rad, &mut ctx);
        assert!(
            actual.equals(&expected, &mut ctx).unwrap(),
            "row {} ({op}) value mismatch: actual={} expected={}",
            line_idx + 1,
            actual.format_display(&mut ctx).unwrap(),
            expected.format_display(&mut ctx).unwrap()
        );
        assert_eq!(
            actual.compare(&expected, &mut ctx).unwrap(),
            Ordering::Equal,
            "row {} ({op}) comparison mismatch",
            line_idx + 1
        );

        // Independently verify minimal polynomial and root index.
        let minpoly = actual.minimal_polynomial(&ring, &mut ctx).unwrap();
        if exp_rad.is_zero() {
            assert_eq!(actual.as_rational(), Some(&exp_const));
            assert_eq!(actual.degree(), 1);
            assert_eq!(actual.root_index(), 0);
            let c_poly = ring.constant(&exp_const, &mut ctx).unwrap();
            let expected_mp = ring.subtract(&x, &c_poly, &mut ctx).unwrap();
            assert!(same_poly(&minpoly, &expected_mp));
        } else {
            assert_eq!(actual.as_rational(), None);
            assert_eq!(actual.degree(), 2);
            let expected_index = usize::from(exp_rad.is_positive());
            assert_eq!(actual.root_index(), expected_index);
            // (x - exp_const)^2 - exp_rad^2 * radicand = x^2 - 2*c*x + (c^2 - d^2*r)
            let two = Rational::from(2_i64);
            let neg_two_c = exp_const
                .multiply(&two, &mut ctx)
                .unwrap()
                .negate(&mut ctx)
                .unwrap();
            let c_sq = exp_const.multiply(&exp_const, &mut ctx).unwrap();
            let d_sq = exp_rad.multiply(&exp_rad, &mut ctx).unwrap();
            let d_sq_r = d_sq.multiply(&radicand, &mut ctx).unwrap();
            let c0 = c_sq.subtract(&d_sq_r, &mut ctx).unwrap();
            let lin_c = ring.constant(&neg_two_c, &mut ctx).unwrap();
            let lin = ring.multiply(&lin_c, &x, &mut ctx).unwrap();
            let const_p = ring.constant(&c0, &mut ctx).unwrap();
            let tmp = ring.add(&x2, &lin, &mut ctx).unwrap();
            let expected_mp = ring.add(&tmp, &const_p, &mut ctx).unwrap();
            assert!(
                same_poly(&minpoly, &expected_mp),
                "row {} minpoly mismatch",
                line_idx + 1
            );
        }

        row_count += 1;
    }

    assert_eq!(row_count, 128, "expected exactly 128 data rows");
    assert_eq!(op_counts, [32, 32, 32, 32]);
}

#[test]
fn real_algebraic_arithmetic_comparison_and_minpoly_match_oracles() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // sqrt(2) + sqrt(3): minpoly 1 - 10*x^2 + x^4, index 3.
    let sqrt2 =
        RealAlgebraic::from_root(&parse_poly(&ring, "x^2 - 2", &mut ctx), 1, &mut ctx).unwrap();
    let sqrt3 =
        RealAlgebraic::from_root(&parse_poly(&ring, "x^2 - 3", &mut ctx), 1, &mut ctx).unwrap();
    let sum = sqrt2.add(&sqrt3, &mut ctx).unwrap();
    assert_eq!(sum.degree(), 4);
    assert_eq!(sum.root_index(), 3);
    assert_eq!(
        sum.format_display(&mut ctx).unwrap(),
        "root(1 - 10*x^2 + x^4, 3)"
    );
    let mp = sum.minimal_polynomial(&ring, &mut ctx).unwrap();
    let expected_mp = parse_poly(&ring, "1 - 10*x^2 + x^4", &mut ctx);
    assert!(same_poly(&mp, &expected_mp));
    match factor_univariate(&ring, &mp, &mut ctx).unwrap() {
        Settled::Value(fac) => {
            assert_eq!(fac.factors().len(), 1);
            assert!(same_poly(fac.factors()[0].factor(), &mp));
        }
        _ => panic!("factor_univariate should settle"),
    }

    // Vieta's formulas for non-binomial irreducible cubic x^3 - 3*x + 1.
    let cubic = parse_poly(&ring, "x^3 - 3*x + 1", &mut ctx);
    let r0 = RealAlgebraic::from_root(&cubic, 0, &mut ctx).unwrap();
    let r1 = RealAlgebraic::from_root(&cubic, 1, &mut ctx).unwrap();
    let r2 = RealAlgebraic::from_root(&cubic, 2, &mut ctx).unwrap();
    assert_eq!(r0.compare(&r1, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(r1.compare(&r2, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(r0.compare(&r2, &mut ctx).unwrap(), Ordering::Less);

    let r01 = r0.add(&r1, &mut ctx).unwrap();
    let vieta_sum = r01.add(&r2, &mut ctx).unwrap();
    assert_eq!(vieta_sum.as_rational(), Some(&Rational::from(0_i64)));

    let p01 = r0.multiply(&r1, &mut ctx).unwrap();
    let vieta_prod = p01.multiply(&r2, &mut ctx).unwrap();
    assert_eq!(vieta_prod.as_rational(), Some(&Rational::from(-1_i64)));

    let p12 = r1.multiply(&r2, &mut ctx).unwrap();
    let p20 = r2.multiply(&r0, &mut ctx).unwrap();
    let vieta_e2 = p01
        .add(&p12, &mut ctx)
        .unwrap()
        .add(&p20, &mut ctx)
        .unwrap();
    assert_eq!(vieta_e2.as_rational(), Some(&Rational::from(-3_i64)));

    // Division by zero and negative power of zero reject before charging.
    let zero = RealAlgebraic::from_rational(&Rational::from(0_i64), &mut ctx).unwrap();
    let work_before = ctx.work_used();
    assert_eq!(
        sqrt2.divide(&zero, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(
        zero.reciprocal(&mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(
        zero.power(-1, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(
        ctx.work_used(),
        work_before,
        "zero-divisor errors must not charge work"
    );

    // Powers: 0^0 = 1, positive and negative integer powers.
    let zero_to_zero = zero.power(0, &mut ctx).unwrap();
    assert_eq!(zero_to_zero.as_rational(), Some(&Rational::from(1_i64)));
    assert_eq!(
        sqrt2.power(2, &mut ctx).unwrap().as_rational(),
        Some(&Rational::from(2_i64))
    );
    let half = Rational::new(Integer::from(1_i64), Integer::from(2_i64), &mut ctx).unwrap();
    assert_eq!(
        sqrt2.power(-2, &mut ctx).unwrap().as_rational(),
        Some(&half)
    );

    let one = RealAlgebraic::from_rational(&Rational::from(1_i64), &mut ctx).unwrap();
    let one_plus_sqrt2 = one.add(&sqrt2, &mut ctx).unwrap();
    let inv_one_plus_sqrt2 = one_plus_sqrt2.reciprocal(&mut ctx).unwrap();
    let sqrt2_minus_one = sqrt2.subtract(&one, &mut ctx).unwrap();
    assert!(
        inv_one_plus_sqrt2
            .equals(&sqrt2_minus_one, &mut ctx)
            .unwrap()
    );

    // Real nth_root: odd sign-preserving, nonnegative even, negative even fault, degree 0 fault.
    let neg_eight = RealAlgebraic::from_rational(&Rational::from(-8_i64), &mut ctx).unwrap();
    let cbrt_neg8 = neg_eight.nth_root(3, &mut ctx).unwrap();
    assert_eq!(cbrt_neg8.as_rational(), Some(&Rational::from(-2_i64)));

    let fourth_root_2 = sqrt2.nth_root(2, &mut ctx).unwrap();
    assert_eq!(
        fourth_root_2.format_display(&mut ctx).unwrap(),
        "root(-2 + x^4, 1)"
    );
    assert!(
        fourth_root_2
            .power(4, &mut ctx)
            .unwrap()
            .equals(
                &RealAlgebraic::from_rational(&Rational::from(2_i64), &mut ctx).unwrap(),
                &mut ctx
            )
            .unwrap()
    );

    let neg_one = RealAlgebraic::from_rational(&Rational::from(-1_i64), &mut ctx).unwrap();
    assert_eq!(
        neg_one.nth_root(2, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        sqrt2.nth_root(0, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    // from_root domain and exponent checks.
    let zero_poly = ring.zero(&mut ctx).unwrap();
    let const_poly = ring.constant(&Rational::from(5_i64), &mut ctx).unwrap();
    assert_eq!(
        RealAlgebraic::from_root(&zero_poly, 0, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        RealAlgebraic::from_root(&const_poly, 0, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        RealAlgebraic::from_root(&parse_poly(&ring, "x^2 - 2", &mut ctx), 2, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    let mut tight_exp_ctx = Context::new(roomy_limits().with_max_exponent(4), CancelFlag::new());
    let exp_err = sqrt2.nth_root(5, &mut tight_exp_ctx).unwrap_err();
    assert_eq!(exp_err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        exp_err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );

    // Close distinct-minpoly comparison: sqrt(2) + sqrt(3) < sqrt(10).
    let sqrt10 =
        RealAlgebraic::from_root(&parse_poly(&ring, "x^2 - 10", &mut ctx), 1, &mut ctx).unwrap();
    assert_eq!(sum.compare(&sqrt10, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(sqrt10.compare(&sum, &mut ctx).unwrap(), Ordering::Greater);

    // Ground algebraic term evaluation (positive & negative).
    let t_expr = parse("sqrt(2) + rootn(-8, 3)", &mut ctx).unwrap();
    let eval_res = evaluate_algebraic_term(&t_expr, &mut ctx).unwrap();
    let expected_eval = sqrt2
        .add(
            &RealAlgebraic::from_rational(&Rational::from(-2_i64), &mut ctx).unwrap(),
            &mut ctx,
        )
        .unwrap();
    assert!(eval_res.equals(&expected_eval, &mut ctx).unwrap());

    let t_sym = parse("x + 1", &mut ctx).unwrap();
    assert_eq!(
        evaluate_algebraic_term(&t_sym, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    let t_pi = parse("pi + 1", &mut ctx).unwrap();
    assert_eq!(
        evaluate_algebraic_term(&t_pi, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    let t_sin = parse("sin(1)", &mut ctx).unwrap();
    assert_eq!(
        evaluate_algebraic_term(&t_sin, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    // Exact algebraic division by zero and out-of-domain radical through evaluate_algebraic_term.
    let t_neg_sqrt = parse("sqrt(-1)", &mut ctx).unwrap();
    assert_eq!(
        evaluate_algebraic_term(&t_neg_sqrt, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    let t_hidden_div0 = parse("1 / (sqrt(8) - 2*sqrt(2))", &mut ctx).unwrap();
    assert_eq!(
        evaluate_algebraic_term(&t_hidden_div0, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
}

#[test]
fn real_algebraic_zero_test_returns_proved_or_refuted_evidence() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let zero = RealAlgebraic::from_rational(&Rational::from(0_i64), &mut ctx).unwrap();
    let three_fifths = RealAlgebraic::from_rational(
        &Rational::new(Integer::from(3_i64), Integer::from(5_i64), &mut ctx).unwrap(),
        &mut ctx,
    )
    .unwrap();
    let sqrt2 =
        RealAlgebraic::from_root(&parse_poly(&ring, "x^2 - 2", &mut ctx), 1, &mut ctx).unwrap();
    let sqrt3 =
        RealAlgebraic::from_root(&parse_poly(&ring, "x^2 - 3", &mut ctx), 1, &mut ctx).unwrap();
    let cubic_root =
        RealAlgebraic::from_root(&parse_poly(&ring, "x^3 - 3*x + 1", &mut ctx), 1, &mut ctx)
            .unwrap();

    // Algebraic cancellations producing exact zero.
    let cancel_sum = sqrt2
        .add(&sqrt3, &mut ctx)
        .unwrap()
        .subtract(&sqrt2, &mut ctx)
        .unwrap()
        .subtract(&sqrt3, &mut ctx)
        .unwrap();
    let poly_zero =
        evaluate_polynomial(&parse_poly(&ring, "x^2 - 2", &mut ctx), &sqrt2, &mut ctx).unwrap();
    let poly_nonzero =
        evaluate_polynomial(&parse_poly(&ring, "x^2 - 3", &mut ctx), &sqrt2, &mut ctx).unwrap();

    let work_before = ctx.work_used();
    let cases = [
        (&zero, Evidence::Proved, Truth::True),
        (&three_fifths, Evidence::Refuted, Truth::False),
        (&sqrt2, Evidence::Refuted, Truth::False),
        (&cubic_root, Evidence::Refuted, Truth::False),
        (&cancel_sum, Evidence::Proved, Truth::True),
        (&poly_zero, Evidence::Proved, Truth::True),
        (&poly_nonzero, Evidence::Refuted, Truth::False),
    ];
    for (val, expected_ev, expected_truth) in cases {
        let ev = val.is_zero();
        assert_eq!(ev, expected_ev);
        assert_eq!(ev.truth(), expected_truth);
        assert_ne!(ev, Evidence::NumericEvidence);
        assert_ne!(ev, Evidence::Unknown);
    }
    assert_eq!(
        ctx.work_used(),
        work_before,
        "RealAlgebraic::is_zero must charge zero work"
    );
}

#[test]
fn same_real_algebraic_number_has_one_canonical_identity() {
    let mut ctx = roomy_context();
    let ring_x = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let ring_t = PolynomialRing::new(Rationals, "t", &mut ctx).unwrap();

    // Case 1: reducible product vs irreducible polynomial vs nth_root for sqrt(2).
    let from_irred =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^2 - 2", &mut ctx), 1, &mut ctx).unwrap();
    // Roots of (x^2 - 2)*(x^2 - 3)*(x - 5) are -sqrt(3), -sqrt(2), sqrt(2), sqrt(3), 5 -> index 2 is sqrt(2).
    let from_reducible = RealAlgebraic::from_root(
        &parse_poly(&ring_x, "(x^2 - 2)*(x^2 - 3)*(x - 5)", &mut ctx),
        2,
        &mut ctx,
    )
    .unwrap();
    let from_radical = RealAlgebraic::from_rational(&Rational::from(2_i64), &mut ctx)
        .unwrap()
        .nth_root(2, &mut ctx)
        .unwrap();

    for candidate in [&from_reducible, &from_radical] {
        assert!(from_irred.equals(candidate, &mut ctx).unwrap());
        assert_eq!(from_irred.degree(), candidate.degree());
        assert_eq!(from_irred.root_index(), candidate.root_index());
        let mp_a = from_irred.minimal_polynomial(&ring_x, &mut ctx).unwrap();
        let mp_b = candidate.minimal_polynomial(&ring_x, &mut ctx).unwrap();
        assert!(same_poly(&mp_a, &mp_b));
        assert_eq!(
            from_irred.format_display(&mut ctx).unwrap(),
            candidate.format_display(&mut ctx).unwrap()
        );
    }

    // Case 2: arithmetic cancellation (sqrt(2) + sqrt(3)) - sqrt(3) == sqrt(2).
    let sqrt3 =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^2 - 3", &mut ctx), 1, &mut ctx).unwrap();
    let roundtrip_arith = from_irred
        .add(&sqrt3, &mut ctx)
        .unwrap()
        .subtract(&sqrt3, &mut ctx)
        .unwrap();
    assert!(from_irred.equals(&roundtrip_arith, &mut ctx).unwrap());
    assert_eq!(
        roundtrip_arith.format_display(&mut ctx).unwrap(),
        "root(-2 + x^2, 1)"
    );

    // Case 3: radical denesting sqrt((1 + sqrt(2))^2) == 1 + sqrt(2) == root(x^2 - 2*x - 1, 1).
    let one = RealAlgebraic::from_rational(&Rational::from(1_i64), &mut ctx).unwrap();
    let one_plus_sqrt2 = one.add(&from_irred, &mut ctx).unwrap();
    let squared = one_plus_sqrt2.power(2, &mut ctx).unwrap();
    let denested = squared.nth_root(2, &mut ctx).unwrap();
    let direct =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^2 - 2*x - 1", &mut ctx), 1, &mut ctx)
            .unwrap();
    assert!(one_plus_sqrt2.equals(&denested, &mut ctx).unwrap());
    assert!(direct.equals(&denested, &mut ctx).unwrap());
    assert_eq!(
        denested.format_display(&mut ctx).unwrap(),
        "root(-1 - 2*x + x^2, 1)"
    );

    // Case 4: rational folding across polynomial root, nth_root, and arithmetic.
    let two_direct = RealAlgebraic::from_rational(&Rational::from(2_i64), &mut ctx).unwrap();
    let two_from_poly =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^3 - 8", &mut ctx), 0, &mut ctx).unwrap();
    let two_from_mul = from_irred.multiply(&from_irred, &mut ctx).unwrap();
    for candidate in [&two_from_poly, &two_from_mul] {
        assert!(two_direct.equals(candidate, &mut ctx).unwrap());
        assert_eq!(candidate.as_rational(), Some(&Rational::from(2_i64)));
        assert_eq!(candidate.degree(), 1);
        assert_eq!(candidate.root_index(), 0);
        assert_eq!(candidate.format_display(&mut ctx).unwrap(), "2");
    }

    // Case 5: variable-name independence between rings Q[x] and Q[t].
    let cubic_x =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^3 - 3*x + 1", &mut ctx), 1, &mut ctx)
            .unwrap();
    let cubic_t =
        RealAlgebraic::from_root(&parse_poly(&ring_t, "t^3 - 3*t + 1", &mut ctx), 1, &mut ctx)
            .unwrap();
    assert!(cubic_x.equals(&cubic_t, &mut ctx).unwrap());
    assert_eq!(
        cubic_x.format_display(&mut ctx).unwrap(),
        cubic_t.format_display(&mut ctx).unwrap()
    );
    assert_eq!(
        cubic_t.format_display(&mut ctx).unwrap(),
        "root(1 - 3*x + x^3, 1)"
    );
}

#[test]
fn rational_function_algebraic_evaluation_preserves_excluded_points() {
    let mut ctx = roomy_context();
    let ring_t = PolynomialRing::new(Rationals, "t", &mut ctx).unwrap();
    let ring_x = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // (t^2 + 1) / (t - 1) at t = sqrt(2) -> 3 + 3*sqrt(2) = root(-9 - 6*x + x^2, 1).
    let rf_term = parse("(t^2 + 1)/(t - 1)", &mut ctx).unwrap();
    let rf = RationalFunction::from_term(&ring_t, &rf_term, &mut ctx).unwrap();
    let sqrt2_t =
        RealAlgebraic::from_root(&parse_poly(&ring_t, "t^2 - 2", &mut ctx), 1, &mut ctx).unwrap();
    let val = evaluate_rational_function(&rf, &sqrt2_t, &mut ctx).unwrap();
    assert_eq!(
        val.format_display(&mut ctx).unwrap(),
        "root(-9 - 6*x + x^2, 1)"
    );
    let expected = RealAlgebraic::from_rational(&Rational::from(3_i64), &mut ctx)
        .unwrap()
        .add(
            &RealAlgebraic::from_rational(&Rational::from(3_i64), &mut ctx)
                .unwrap()
                .multiply(&sqrt2_t, &mut ctx)
                .unwrap(),
            &mut ctx,
        )
        .unwrap();
    assert!(val.equals(&expected, &mut ctx).unwrap());

    // Removable hole 0/(x^2 - 2) and (x^2 - 2)/(x^2 - 2) at sqrt(2) -> OutsideDomain.
    for hole_src in ["0/(x^2 - 2)", "(x^2 - 2)/(x^2 - 2)"] {
        let hole_rf =
            RationalFunction::from_term(&ring_x, &parse(hole_src, &mut ctx).unwrap(), &mut ctx)
                .unwrap();
        assert_eq!(
            evaluate_rational_function(&hole_rf, &sqrt2_t, &mut ctx)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "removable hole {hole_src} must be rejected at sqrt(2)"
        );
    }

    // Away from the removable hole, (x^2 - 2)/(x^2 - 2) evaluates to 1 at sqrt(3).
    let hole_one = RationalFunction::from_term(
        &ring_x,
        &parse("(x^2 - 2)/(x^2 - 2)", &mut ctx).unwrap(),
        &mut ctx,
    )
    .unwrap();
    let sqrt3 =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^2 - 3", &mut ctx), 1, &mut ctx).unwrap();
    let at_sqrt3 = evaluate_rational_function(&hole_one, &sqrt3, &mut ctx).unwrap();
    assert_eq!(at_sqrt3.as_rational(), Some(&Rational::from(1_i64)));

    // Pole 1/(x^3 - 3*x + 1) at its root -> OutsideDomain.
    let pole_rf = RationalFunction::from_term(
        &ring_x,
        &parse("1/(x^3 - 3*x + 1)", &mut ctx).unwrap(),
        &mut ctx,
    )
    .unwrap();
    let cubic_r1 =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^3 - 3*x + 1", &mut ctx), 1, &mut ctx)
            .unwrap();
    assert_eq!(
        evaluate_rational_function(&pole_rf, &cubic_r1, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    // Polynomial evaluation at cubic root matches direct arithmetic r1^2 + r1 + 1.
    let q_poly = parse_poly(&ring_x, "x^2 + x + 1", &mut ctx);
    let eval_q = evaluate_polynomial(&q_poly, &cubic_r1, &mut ctx).unwrap();
    let one = RealAlgebraic::from_rational(&Rational::from(1_i64), &mut ctx).unwrap();
    let direct_q = cubic_r1
        .power(2, &mut ctx)
        .unwrap()
        .add(&cubic_r1, &mut ctx)
        .unwrap()
        .add(&one, &mut ctx)
        .unwrap();
    assert!(eval_q.equals(&direct_q, &mut ctx).unwrap());
}

#[test]
fn real_algebraic_display_is_deterministic_and_charges_exact_output_bytes() {
    let mut setup_ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut setup_ctx).unwrap();
    let rat = RealAlgebraic::from_rational(
        &Rational::new(Integer::from(-7_i64), Integer::from(3_i64), &mut setup_ctx).unwrap(),
        &mut setup_ctx,
    )
    .unwrap();
    let sqrt2 = RealAlgebraic::from_root(
        &parse_poly(&ring, "x^2 - 2", &mut setup_ctx),
        1,
        &mut setup_ctx,
    )
    .unwrap();
    let sqrt3 = RealAlgebraic::from_root(
        &parse_poly(&ring, "x^2 - 3", &mut setup_ctx),
        1,
        &mut setup_ctx,
    )
    .unwrap();
    let sum = sqrt2.add(&sqrt3, &mut setup_ctx).unwrap();

    for (val, expected) in [
        (&rat, "-7/3"),
        (&sqrt2, "root(-2 + x^2, 1)"),
        (&sum, "root(1 - 10*x^2 + x^4, 3)"),
    ] {
        let mut ctx1 = roomy_context();
        let text1 = val.format_display(&mut ctx1).unwrap();
        assert_eq!(text1, expected);
        assert_eq!(ctx1.output_used(), text1.len() as u64);
        assert_eq!(ctx1.retained(), Storage::ZERO);

        let mut ctx2 = roomy_context();
        let text2 = val.format_display(&mut ctx2).unwrap();
        assert_eq!(text1, text2);

        // Exact max_output_bytes succeeds; one below fails with OutputBytes limit.
        let mut exact_ctx = Context::new(
            roomy_limits().with_max_output_bytes(text1.len() as u64),
            CancelFlag::new(),
        );
        assert_eq!(val.format_display(&mut exact_ctx).unwrap(), expected);

        let mut below_ctx = Context::new(
            roomy_limits().with_max_output_bytes((text1.len() as u64) - 1),
            CancelFlag::new(),
        );
        let err = val.format_display(&mut below_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );
        assert_eq!(below_ctx.retained(), Storage::ZERO);
    }
}

#[test]
fn real_algebraic_exact_limits_and_one_below_preserve_state() {
    let mut setup = roomy_context();
    let ring_x = PolynomialRing::new(Rationals, "x", &mut setup).unwrap();
    let ring_t = PolynomialRing::new(Rationals, "t", &mut setup).unwrap();

    let sqrt2 =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^2 - 2", &mut setup), 1, &mut setup)
            .unwrap();
    let sqrt3 =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^2 - 3", &mut setup), 1, &mut setup)
            .unwrap();
    let cubic = parse_poly(&ring_x, "x^3 - 3*x + 1", &mut setup);
    let rf = RationalFunction::from_term(
        &ring_t,
        &parse("(t^2 + 1)/(t - 1)", &mut setup).unwrap(),
        &mut setup,
    )
    .unwrap();

    type OpRunner<'a> = (
        &'a str,
        Box<dyn Fn(&mut Context) -> kalyx::Result<Storage> + 'a>,
    );
    let ops: Vec<OpRunner<'_>> = vec![
        (
            "add_sqrt2_sqrt3",
            Box::new(|ctx| sqrt2.add(&sqrt3, ctx).map(|v| StorageCost::storage(&v))),
        ),
        (
            "from_root_cubic",
            Box::new(|ctx| RealAlgebraic::from_root(&cubic, 1, ctx).map(|v| v.storage())),
        ),
        (
            "nth_root_sqrt2_deg2",
            Box::new(|ctx| sqrt2.nth_root(2, ctx).map(|v| v.storage())),
        ),
        (
            "compare_sqrt2_sqrt3",
            Box::new(|ctx| {
                let _ = sqrt2.compare(&sqrt3, ctx)?;
                Ok(Storage::ZERO)
            }),
        ),
        (
            "minpoly_sqrt2_plus_sqrt3",
            Box::new(|ctx| {
                let sum = sqrt2.add(&sqrt3, ctx)?;
                let mp = sum.minimal_polynomial(&ring_x, ctx)?;
                Ok(ring_x.storage(&mp))
            }),
        ),
        (
            "eval_rational_function",
            Box::new(|ctx| evaluate_rational_function(&rf, &sqrt2, ctx).map(|v| v.storage())),
        ),
    ];

    let sentinel = Storage::new(7, 42);
    for (label, run) in &ops {
        let mut measure_ctx = roomy_context();
        let val_storage = run(&mut measure_ctx).unwrap();
        let exact_work = measure_ctx.work_used();
        assert!(exact_work > 0, "{label} must charge positive work");
        assert_eq!(measure_ctx.retained(), Storage::ZERO);

        // Exact work succeeds and preserves a non-zero caller retained baseline.
        let mut exact_ctx =
            Context::new(roomy_limits().with_max_work(exact_work), CancelFlag::new());
        let _token = exact_ctx.reserve(sentinel).unwrap();
        assert!(
            run(&mut exact_ctx).is_ok(),
            "{label} should succeed at exact max_work={exact_work}"
        );
        assert_eq!(exact_ctx.retained(), sentinel);

        // One below work fails with ResourceLimit(Work) and preserves non-zero retained storage.
        let mut below_ctx = Context::new(
            roomy_limits().with_max_work(exact_work - 1),
            CancelFlag::new(),
        );
        let _token = below_ctx.reserve(sentinel).unwrap();
        let err = run(&mut below_ctx).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::ResourceLimit,
            "{label} should hit work limit at {}",
            exact_work - 1
        );
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(below_ctx.retained(), sentinel);

        // Value storage below result's storage fails cleanly with Nodes / StorageBytes.
        if val_storage.nodes > 1 {
            let mut node_ctx = Context::new(
                roomy_limits().with_max_nodes(sentinel.nodes + val_storage.nodes - 1),
                CancelFlag::new(),
            );
            let _token = node_ctx.reserve(sentinel).unwrap();
            let nerr = run(&mut node_ctx).unwrap_err();
            assert_eq!(nerr.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                nerr.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Nodes)
            );
            assert_eq!(node_ctx.retained(), sentinel);
        }
        if val_storage.bytes > 1 {
            let mut byte_ctx = Context::new(
                roomy_limits().with_max_storage_bytes(sentinel.bytes + val_storage.bytes - 1),
                CancelFlag::new(),
            );
            let _token = byte_ctx.reserve(sentinel).unwrap();
            let berr = run(&mut byte_ctx).unwrap_err();
            assert_eq!(berr.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                berr.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::StorageBytes)
            );
            assert_eq!(byte_ctx.retained(), sentinel);
        }
    }
}

#[test]
fn real_algebraic_cancellation_at_every_charge_point_preserves_state() {
    let mut setup = roomy_context();
    let ring_x = PolynomialRing::new(Rationals, "x", &mut setup).unwrap();
    let ring_t = PolynomialRing::new(Rationals, "t", &mut setup).unwrap();

    let sqrt2 =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^2 - 2", &mut setup), 1, &mut setup)
            .unwrap();
    let sqrt3 =
        RealAlgebraic::from_root(&parse_poly(&ring_x, "x^2 - 3", &mut setup), 1, &mut setup)
            .unwrap();
    let cubic = parse_poly(&ring_x, "x^3 - 3*x + 1", &mut setup);
    let rf = RationalFunction::from_term(
        &ring_t,
        &parse("(t^2 + 1)/(t - 1)", &mut setup).unwrap(),
        &mut setup,
    )
    .unwrap();

    let sqrt2_before = sqrt2.format_display(&mut setup).unwrap();
    let sqrt3_before = sqrt3.format_display(&mut setup).unwrap();

    type CancelRunner<'a> = (&'a str, Box<dyn Fn(&mut Context) -> kalyx::Result<()> + 'a>);
    let ops: Vec<CancelRunner<'_>> = vec![
        (
            "from_root_cubic",
            Box::new(|ctx| RealAlgebraic::from_root(&cubic, 1, ctx).map(|_| ())),
        ),
        (
            "add_sqrt2_sqrt3",
            Box::new(|ctx| sqrt2.add(&sqrt3, ctx).map(|_| ())),
        ),
        (
            "multiply_sqrt2_sqrt3",
            Box::new(|ctx| sqrt2.multiply(&sqrt3, ctx).map(|_| ())),
        ),
        (
            "nth_root_sqrt2_deg2",
            Box::new(|ctx| sqrt2.nth_root(2, ctx).map(|_| ())),
        ),
        (
            "compare_sqrt2_sqrt3",
            Box::new(|ctx| sqrt2.compare(&sqrt3, ctx).map(|_| ())),
        ),
        (
            "eval_rational_function",
            Box::new(|ctx| evaluate_rational_function(&rf, &sqrt2, ctx).map(|_| ())),
        ),
        (
            "format_display_sqrt2",
            Box::new(|ctx| sqrt2.format_display(ctx).map(|_| ())),
        ),
    ];

    let sentinel = Storage::new(7, 42);
    for (label, run) in &ops {
        let probe = CountdownProbe::new(0);
        let mut count_ctx = Context::with_observers(
            roomy_limits(),
            Box::new(FixedClock),
            Box::new(probe.clone()),
        );
        let _token = count_ctx.reserve(sentinel).unwrap();
        run(&mut count_ctx).unwrap();
        assert_eq!(count_ctx.retained(), sentinel);
        let total_polls = probe.poll_count();
        assert!(total_polls > 0, "{label} must poll cancellation");

        let mut k = 1_u64;
        while k <= total_polls {
            let cancel_probe = CountdownProbe::new(k);
            let mut ctx = Context::with_observers(
                roomy_limits(),
                Box::new(FixedClock),
                Box::new(cancel_probe),
            );
            let _token = ctx.reserve(sentinel).unwrap();
            let err = run(&mut ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "{label} did not cancel at poll {k}/{total_polls}"
            );
            assert_eq!(
                ctx.retained(),
                sentinel,
                "{label} leaked temporary storage on cancel at poll {k}/{total_polls}"
            );
            k += 1;
        }
    }

    assert_eq!(sqrt2.format_display(&mut setup).unwrap(), sqrt2_before);
    assert_eq!(sqrt3.format_display(&mut setup).unwrap(), sqrt3_before);
}

#[test]
fn real_algebraic_deep_expression_passes_on_2mib_stack() {
    let handle = std::thread::Builder::new()
        .name(String::from("real-algebraic-2mib-stack"))
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut ctx = roomy_context();
            // Non-folding continued fraction 1/(1 + 1/(1 + ... + sqrt(2))) keeps
            // algebraic degree 2 while driving both `parse` and `evaluate_algebraic_term`
            // explicit heap stacks to depth >= 128 on a 2 MiB thread stack.
            let mut expr = String::from("sqrt(2)");
            for _ in 0..64 {
                expr = format!("1/(1 + {expr})");
            }
            let term = parse(&expr, &mut ctx).unwrap();
            assert!(
                term.depth() >= 128,
                "continued fraction must stay non-folding with depth >= 128, got {}",
                term.depth()
            );
            let val = evaluate_algebraic_term(&term, &mut ctx).unwrap();

            let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
            let one = RealAlgebraic::from_rational(&Rational::from(1_i64), &mut ctx).unwrap();
            let mut expected =
                RealAlgebraic::from_root(&parse_poly(&ring, "x^2 - 2", &mut ctx), 1, &mut ctx)
                    .unwrap();
            for _ in 0..64 {
                let denom = one.add(&expected, &mut ctx).unwrap();
                expected = denom.reciprocal(&mut ctx).unwrap();
            }
            assert_eq!(val.degree(), 2);
            assert!(val.equals(&expected, &mut ctx).unwrap());
        })
        .expect("spawning 2 MiB test thread must succeed");
    handle.join().expect("2 MiB stack test thread panicked");
}

#[test]
fn zero_test_uses_evidence_and_constants_use_term_core_constant_node() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. Exact zero testing returns `Evidence::Proved` / `Evidence::Refuted` with zero work.
    let zero = RealAlgebraic::from_rational(&Rational::from(0_i64), &mut ctx).unwrap();
    let three_sevenths =
        Rational::new(Integer::from(3_i64), Integer::from(7_i64), &mut ctx).unwrap();
    let nonzero_q = RealAlgebraic::from_rational(&three_sevenths, &mut ctx).unwrap();
    let sqrt2 =
        RealAlgebraic::from_root(&parse_poly(&ring, "x^2 - 2", &mut ctx), 1, &mut ctx).unwrap();
    let diff_zero = sqrt2.subtract(&sqrt2, &mut ctx).unwrap();
    let cubic =
        RealAlgebraic::from_root(&parse_poly(&ring, "x^3 - 3*x + 1", &mut ctx), 1, &mut ctx)
            .unwrap();

    let work_before = ctx.work_used();
    assert_eq!(zero.is_zero(), Evidence::Proved);
    assert_eq!(diff_zero.is_zero(), Evidence::Proved);
    assert_eq!(nonzero_q.is_zero(), Evidence::Refuted);
    assert_eq!(sqrt2.is_zero(), Evidence::Refuted);
    assert_eq!(cubic.is_zero(), Evidence::Refuted);
    assert_eq!(
        ctx.work_used(),
        work_before,
        "RealAlgebraic::is_zero charges zero work"
    );

    // 2. Non-binomial degree >= 3 real algebraic constants embed as `TermKind::Constant`.
    let cubic_term = Term::from_real_algebraic(&cubic, &mut ctx).unwrap();
    assert_eq!(cubic_term.kind(), TermKind::Constant);
    assert!(cubic_term.as_real_algebraic().is_some());
    assert_eq!(
        cubic_term.display(&mut ctx).unwrap(),
        "root(1 - 3*x + x^3, 1)"
    );

    // Degree 1 and quadratic embed via closed forms, not level-1 real algebraic constants.
    let zero_term = Term::from_real_algebraic(&zero, &mut ctx).unwrap();
    assert_eq!(zero_term.kind(), TermKind::Number);
    let sqrt2_term = Term::from_real_algebraic(&sqrt2, &mut ctx).unwrap();
    assert_eq!(sqrt2_term.kind(), TermKind::Call);
    assert!(sqrt2_term.as_real_algebraic().is_none());

    // 3. `docs/architecture.md` Shared result types row names algebraic zero tests under `Evidence`.
    let arch = include_str!("../docs/architecture.md");
    let shared_row = arch
        .lines()
        .find(|line| line.starts_with("| Shared result types:"))
        .expect("Shared result types row in docs/architecture.md");
    assert!(
        shared_row.contains("zero tests of algebraic numbers (`Evidence`)"),
        "Shared result types row must list algebraic zero tests: {shared_row}"
    );
}

#[test]
fn deep_nested_root_and_algebraic_expr_passes_on_2mib_stack() {
    let handle = std::thread::Builder::new()
        .name(String::from("real-algebraic-nested-root-2mib"))
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. Deeply nested parentheses inside `root(p, k)` polynomial argument (parser + build).
            let mut inner = String::from("x^2 - 2");
            for _ in 0..200 {
                inner = format!("({inner})");
            }
            let nested_root_src = format!("root({inner}, 1)");

            // Default max_depth = 128 rejects the 200-level nested `root(...)` cleanly.
            let mut default_ctx = Context::new(Limits::new(), CancelFlag::new());
            let err = parse(&nested_root_src, &mut default_ctx).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Depth)
            );
            assert_eq!(default_ctx.retained(), Storage::ZERO);

            // Raised depth succeeds through `execute("alg", ...)` and `serialize`.
            let raised = roomy_limits().with_max_depth(1_024);
            let mut root_ctx = Context::new(raised, CancelFlag::new());
            let out = execute(&Request::new("alg", "", &nested_root_src), &mut root_ctx);
            let Settled::Value(Answer::RealAlgebraic(val)) = out.result().as_ref().unwrap() else {
                panic!("expected Answer::RealAlgebraic");
            };
            assert_eq!(
                val.format_display(&mut roomy_context()).unwrap(),
                "root(-2 + x^2, 1)"
            );
            let line = serialize(&out, &mut root_ctx).unwrap();
            assert_eq!(
                line,
                b"answer\t0\t0\t0\treal-algebraic\troot(-2 + x^2, 1)\t-\t-\n"
            );
            assert_eq!(root_ctx.retained(), Storage::ZERO);

            // 2. Deep non-folding arithmetic with a non-binomial cubic `root(x^3 - 3*x + 1, 1)`
            //    through `execute("alg", ...)` on the 2 MiB stack.
            let mut deep_alg = String::from("root(x^3 - 3*x + 1, 1)");
            for _ in 0..64 {
                deep_alg = format!("1/(2 + {deep_alg})");
            }
            let mut default_alg_ctx = Context::new(Limits::new(), CancelFlag::new());
            let bounded = execute(&Request::new("alg", "", &deep_alg), &mut default_alg_ctx);
            let bounded_err = bounded.result().as_ref().unwrap_err();
            assert_eq!(bounded_err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                bounded_err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Depth)
            );
            assert_eq!(default_alg_ctx.retained(), Storage::ZERO);

            let mut alg_ctx = Context::new(raised, CancelFlag::new());
            let alg_out = execute(&Request::new("alg", "", &deep_alg), &mut alg_ctx);
            let Settled::Value(Answer::RealAlgebraic(cf_val)) = alg_out.result().as_ref().unwrap()
            else {
                panic!("expected Answer::RealAlgebraic for deep cubic continued fraction");
            };
            assert_eq!(cf_val.degree(), 3);
            let cf_line = serialize(&alg_out, &mut alg_ctx).unwrap();
            assert!(cf_line.starts_with(b"answer\t0\t0\t0\treal-algebraic\troot("));
            assert!(cf_line.ends_with(b"\t-\t-\n"));
            assert_eq!(alg_ctx.retained(), Storage::ZERO);
        })
        .expect("spawning 2 MiB test thread must succeed");
    handle
        .join()
        .expect("nested root 2 MiB stack test thread panicked");
}
