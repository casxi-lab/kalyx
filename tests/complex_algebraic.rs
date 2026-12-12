//! Integration, fixture-replay, isolation, three-grade ordering, resultant
//! arithmetic, principal-root, dedicated-projection, evaluation, display,
//! resource-bound, cancellation-rollback, and bounded-stack tests for
//! `kalyx::real_roots::ComplexAlgebraic` and `isolate_complex_roots`.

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

use kalyx::algebra::RationalFunction;
use kalyx::coefficient::Rationals;
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::real_roots::{
    ComplexAlgebraic, RealAlgebraic, evaluate_complex_polynomial,
    evaluate_complex_rational_function, evaluate_complex_term, isolate_complex_roots,
};
use kalyx::term::Term;
use kalyx::{
    Completeness, Context, ErrorKind, Evidence, FaultKind, LimitField, LimitId, Limits, parse,
};

const COMPLEX_ROOTS_FIXTURE: &str = include_str!("fixtures/complex_roots.tsv");
const COMPLEX_ROOTS_HEADER: &str = "# seed=212146176; independent exact product construction";

fn default_ctx() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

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

fn roomy_ctx() -> Context {
    Context::new(roomy_limits(), CancelFlag::new())
}

fn q(n: i64, d: i64) -> Rational {
    let mut c = default_ctx();
    Rational::new(Integer::from(n), Integer::from(d), &mut c).unwrap()
}

fn parse_rational(text: &str, ctx: &mut Context) -> Rational {
    let term = parse(text, ctx).unwrap();
    if let Some(val) = term.as_number() {
        return val.clone();
    }
    let ring = PolynomialRing::new(Rationals, "x", ctx).unwrap();
    let poly = ring.expand(&term, ctx).unwrap();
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

fn eval_complex(source: &str, ctx: &mut Context) -> ComplexAlgebraic {
    let term = parse(source, ctx).unwrap();
    evaluate_complex_term(&term, ctx).unwrap()
}

fn same_poly(a: &Polynomial<Rationals>, b: &Polynomial<Rationals>) -> bool {
    a.degrees() == b.degrees() && a.coefficients() == b.coefficients()
}

fn assert_rects_strictly_disjoint(a: &ComplexAlgebraic, b: &ComplexAlgebraic, ctx: &mut Context) {
    let (ax0, ax1, ay0, ay1) = a.isolating_rectangle();
    let (bx0, bx1, by0, by1) = b.isolating_rectangle();
    let disjoint = ax1.compare(bx0, ctx).unwrap() == Ordering::Less
        || bx1.compare(ax0, ctx).unwrap() == Ordering::Less
        || ay1.compare(by0, ctx).unwrap() == Ordering::Less
        || by1.compare(ay0, ctx).unwrap() == Ordering::Less;
    assert!(
        disjoint,
        "expected strictly disjoint isolating regions: ({ax0}, {ax1})x({ay0}, {ay1}) vs ({bx0}, {bx1})x({by0}, {by1})"
    );
}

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
fn cubic_x3_minus_2_complex_roots_finish_under_default_limits() {
    let mut ctx = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let poly = parse_poly(&ring, "x^3 - 2", &mut ctx);
    let isolated = isolate_complex_roots(&ring, &poly, &mut ctx).unwrap();

    assert_eq!(isolated.completeness(), Completeness::Complete);
    assert_eq!(isolated.variable(), "x");
    assert_eq!(isolated.count().distinct(), 3);
    assert_eq!(isolated.count().with_multiplicity(), 3);
    assert!(
        ctx.work_used() <= Limits::new().max_work,
        "x^3 - 2 must isolate well within default work limit"
    );

    let roots = isolated.roots();
    assert_eq!(
        roots[0].value().format_display(&mut ctx).unwrap(),
        "croot(-2 + x^3, 0)"
    );
    assert_eq!(
        roots[1].value().format_display(&mut ctx).unwrap(),
        "croot(-2 + x^3, 1)"
    );
    assert_eq!(
        roots[2].value().format_display(&mut ctx).unwrap(),
        "root(-2 + x^3, 0)"
    );

    // Pairwise disjoint rectangles and exact Vieta sum = 0 and product = 2.
    for i in 0..roots.len() {
        for j in (i + 1)..roots.len() {
            assert_rects_strictly_disjoint(roots[i].value(), roots[j].value(), &mut ctx);
        }
    }
    let sum = roots[0]
        .value()
        .add(roots[1].value(), &mut ctx)
        .unwrap()
        .add(roots[2].value(), &mut ctx)
        .unwrap();
    assert_eq!(sum.is_zero(), Evidence::Proved);

    let prod = roots[0]
        .value()
        .multiply(roots[1].value(), &mut ctx)
        .unwrap()
        .multiply(roots[2].value(), &mut ctx)
        .unwrap();
    assert_eq!(prod.as_rational(), Some(&q(2, 1)));
}

#[test]
fn isolated_complex_rectangles_are_pairwise_disjoint_and_contain_unique_roots() {
    let mut ctx = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let cases: &[(&str, usize, usize)] = &[
        ("7", 0, 0),
        ("x - 3/2", 1, 1),
        ("x^2 + 1", 2, 2),
        ("(x^2 + 1)^2 * (x - 1)^3", 3, 7),
        ("x^4 + 1", 4, 4),
        ("x^4 - 2", 4, 4),
        ("(x^2 - 2) * (x^2 + 2) * (x^2 + 3)", 6, 6),
        ("x^6 - 1", 6, 6),
        ("x^5 - x - 1", 5, 5),
    ];

    for &(expr, expected_distinct, expected_total) in cases {
        let poly = parse_poly(&ring, expr, &mut ctx);
        let isolated = isolate_complex_roots(&ring, &poly, &mut ctx).unwrap();
        assert_eq!(
            isolated.completeness(),
            Completeness::Complete,
            "case {expr}"
        );
        assert_eq!(
            isolated.count().distinct(),
            expected_distinct,
            "case {expr}"
        );
        assert_eq!(
            isolated.count().with_multiplicity(),
            expected_total,
            "case {expr}"
        );

        let roots = isolated.roots();
        for i in 0..roots.len() {
            // Every root must evaluate the source polynomial to exact zero.
            let val = evaluate_complex_polynomial(&poly, roots[i].value(), &mut ctx).unwrap();
            assert_eq!(val.is_zero(), Evidence::Proved, "case {expr} root {i}");

            // Every pair of distinct roots must have strictly disjoint regions
            // and evaluate equals() to Refuted.
            for j in (i + 1)..roots.len() {
                assert_rects_strictly_disjoint(roots[i].value(), roots[j].value(), &mut ctx);
                assert_eq!(
                    roots[i].value().equals(roots[j].value(), &mut ctx).unwrap(),
                    Evidence::Refuted,
                    "case {expr} roots {i} vs {j}"
                );
            }
        }
    }

    // Zero polynomial fails with OutsideDomain.
    let zero = parse_poly(&ring, "0", &mut ctx);
    assert_eq!(
        isolate_complex_roots(&ring, &zero, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
}

#[test]
fn conjugate_pairs_equal_real_parts_and_boundary_roots_isolate_and_order_exactly() {
    let mut ctx = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. Conjugate pair: x^2 + 1 -> (-i, +i).
    let p_i = parse_poly(&ring, "x^2 + 1", &mut ctx);
    let r_i = isolate_complex_roots(&ring, &p_i, &mut ctx).unwrap();
    assert_eq!(r_i.roots().len(), 2);
    assert_eq!(
        r_i.roots()[0]
            .value()
            .imag_part(&mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(-1, 1))
    );
    assert_eq!(
        r_i.roots()[1]
            .value()
            .imag_part(&mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(1, 1))
    );
    assert_eq!(
        r_i.roots()[0]
            .value()
            .conjugate(&mut ctx)
            .unwrap()
            .equals(r_i.roots()[1].value(), &mut ctx)
            .unwrap(),
        Evidence::Proved
    );

    // 2. Cross-factor equal real parts (Re = 0): (x^2 + 1)(x^2 + 4) -> -2i, -i, +i, +2i.
    let p_cross = parse_poly(&ring, "x^4 + 5*x^2 + 4", &mut ctx);
    let r_cross = isolate_complex_roots(&ring, &p_cross, &mut ctx).unwrap();
    assert_eq!(r_cross.roots().len(), 4);
    let expected_ims = [q(-2, 1), q(-1, 1), q(1, 1), q(2, 1)];
    for (root, exp_im) in r_cross.roots().iter().zip(expected_ims.iter()) {
        assert_eq!(
            root.value().real_part(&mut ctx).unwrap().as_rational(),
            Some(&q(0, 1))
        );
        assert_eq!(
            root.value().imag_part(&mut ctx).unwrap().as_rational(),
            Some(exp_im)
        );
    }

    // 3. Same-factor equal real parts (irreducible x^4 + 4x^2 + 2):
    //    4 purely imaginary roots -i*sqrt(2+sqrt(2)), -i*sqrt(2-sqrt(2)),
    //    +i*sqrt(2-sqrt(2)), +i*sqrt(2+sqrt(2)); conjugates are (0 <-> 3) and (1 <-> 2)!
    let p_same = parse_poly(&ring, "x^4 + 4*x^2 + 2", &mut ctx);
    let r_same = isolate_complex_roots(&ring, &p_same, &mut ctx).unwrap();
    assert_eq!(r_same.roots().len(), 4);
    for idx in 0..4 {
        assert_eq!(r_same.roots()[idx].value().root_index(), idx);
        assert_eq!(
            r_same.roots()[idx]
                .value()
                .real_part(&mut ctx)
                .unwrap()
                .as_rational(),
            Some(&q(0, 1))
        );
    }
    assert_eq!(
        r_same.roots()[0]
            .value()
            .conjugate(&mut ctx)
            .unwrap()
            .equals(r_same.roots()[3].value(), &mut ctx)
            .unwrap(),
        Evidence::Proved
    );
    assert_eq!(
        r_same.roots()[1]
            .value()
            .conjugate(&mut ctx)
            .unwrap()
            .equals(r_same.roots()[2].value(), &mut ctx)
            .unwrap(),
        Evidence::Proved
    );
    // Verify imaginary parts are strictly ascending.
    for pair in r_same.roots().windows(2) {
        let im0 = pair[0].value().imag_part(&mut ctx).unwrap();
        let im1 = pair[1].value().imag_part(&mut ctx).unwrap();
        assert_eq!(im0.compare(&im1, &mut ctx).unwrap(), Ordering::Less);
    }

    // 4. Split-line / boundary-root shifting cases:
    //    x^4 - 1 has roots -1, -i, +i, +1 (x = 0 and y = 0 hit roots directly).
    let p_x4m1 = parse_poly(&ring, "x^4 - 1", &mut ctx);
    let r_x4m1 = isolate_complex_roots(&ring, &p_x4m1, &mut ctx).unwrap();
    assert_eq!(r_x4m1.roots().len(), 4);
    assert_eq!(r_x4m1.roots()[0].value().as_rational(), Some(&q(-1, 1)));
    assert_eq!(
        r_x4m1.roots()[1]
            .value()
            .imag_part(&mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(-1, 1))
    );
    assert_eq!(
        r_x4m1.roots()[2]
            .value()
            .imag_part(&mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(1, 1))
    );
    assert_eq!(r_x4m1.roots()[3].value().as_rational(), Some(&q(1, 1)));

    //    x^2 - 2x + 2 has roots 1 - i, 1 + i (dyadic grid point (1, 1) is an exact root!).
    let p_dyadic = parse_poly(&ring, "x^2 - 2*x + 2", &mut ctx);
    let r_dyadic = isolate_complex_roots(&ring, &p_dyadic, &mut ctx).unwrap();
    assert_eq!(r_dyadic.roots().len(), 2);
    assert_eq!(
        r_dyadic.roots()[0]
            .value()
            .real_part(&mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(1, 1))
    );
    assert_eq!(
        r_dyadic.roots()[0]
            .value()
            .imag_part(&mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(-1, 1))
    );
    assert_eq!(
        r_dyadic.roots()[1]
            .value()
            .real_part(&mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(1, 1))
    );
    assert_eq!(
        r_dyadic.roots()[1]
            .value()
            .imag_part(&mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(1, 1))
    );
}

#[test]
fn grade3_equal_real_part_hits_resource_limit_cleanly_and_finishes_with_wider_bits() {
    // 1. Minimal polynomials of sqrt(2) + i (x^4 - 2x^2 + 9) and sqrt(2) + i*sqrt(2) (x^4 + 16):
    //    both have irrational real part sqrt(2), so Grade 3 refinement down to delta_Re (~2^-1469)
    //    exceeds default limits and fails cleanly with ResourceLimit, never giving a wrong answer.
    let mut default_c = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut default_c).unwrap();
    let prod_poly = parse_poly(&ring, "(x^4 - 2*x^2 + 9) * (x^4 + 16)", &mut default_c);

    let err = isolate_complex_roots(&ring, &prod_poly, &mut default_c).unwrap_err();
    assert_eq!(
        err.kind(),
        ErrorKind::ResourceLimit,
        "Grade 3 equal irrational real-part comparison must fail with ResourceLimit under default limits, never give an approximate answer"
    );

    // 2. Irrational real sqrt(2) (x^2 - 2) vs non-real sqrt(2) +/- i (x^4 - 2x^2 + 9):
    //    shares exact irrational real part +/- sqrt(2). Under tight max_integer_bits = 512,
    //    Grade 3 fails cleanly with ResourceLimit(IntegerBits); under widened limits it finishes
    //    and orders all 6 roots exactly:
    //    (-sqrt(2) - i, -sqrt(2), -sqrt(2) + i, sqrt(2) - i, sqrt(2), sqrt(2) + i).
    let mut tight_c = Context::new(roomy_limits().with_max_integer_bits(512), CancelFlag::new());
    let ring_t = PolynomialRing::new(Rationals, "x", &mut tight_c).unwrap();
    let p_real_nonreal = parse_poly(&ring_t, "(x^4 - 2*x^2 + 9) * (x^2 - 2)", &mut tight_c);
    let err2 = isolate_complex_roots(&ring_t, &p_real_nonreal, &mut tight_c).unwrap_err();
    assert_eq!(err2.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err2.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );

    let mut wide_c = roomy_ctx();
    let ring_w = PolynomialRing::new(Rationals, "x", &mut wide_c).unwrap();
    let p_w = parse_poly(&ring_w, "(x^4 - 2*x^2 + 9) * (x^2 - 2)", &mut wide_c);
    let isolated = isolate_complex_roots(&ring_w, &p_w, &mut wide_c).unwrap();
    assert_eq!(isolated.roots().len(), 6);

    // Verify exact (Re, Im) ordering across all 6 roots using projections as independent oracle.
    let mut pairs = Vec::new();
    for root in isolated.roots() {
        let re = root.value().real_part(&mut wide_c).unwrap();
        let im = root.value().imag_part(&mut wide_c).unwrap();
        pairs.push((re, im));
    }
    for win in pairs.windows(2) {
        let re_ord = win[0].0.compare(&win[1].0, &mut wide_c).unwrap();
        let ord = if re_ord != Ordering::Equal {
            re_ord
        } else {
            win[0].1.compare(&win[1].1, &mut wide_c).unwrap()
        };
        assert_eq!(ord, Ordering::Less);
    }
    // Middle roots in each vertical column are the real roots -sqrt(2) and +sqrt(2).
    assert!(isolated.roots()[1].value().as_real().is_some());
    assert!(isolated.roots()[4].value().as_real().is_some());
}

#[test]
fn complex_roots_fixture_32_rows_match_exact_radicals() {
    assert_eq!(
        COMPLEX_ROOTS_FIXTURE.len(),
        4_318,
        "complex_roots.tsv byte length must match byte-for-byte copy"
    );
    let mut lines = COMPLEX_ROOTS_FIXTURE.lines();
    assert_eq!(lines.next(), Some(COMPLEX_ROOTS_HEADER));

    let mut ctx = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let mut row_count = 0_usize;

    for line in lines {
        assert!(!line.is_empty() && !line.starts_with('#'));
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 2, "expected 2 columns on row {row_count}");

        let poly = parse_poly(&ring, cols[0], &mut ctx);
        let isolated = isolate_complex_roots(&ring, &poly, &mut ctx).unwrap();

        // Parse expected roots `re,im_sq,im_sign,mult` and sort by (Re, Im).
        let mut expected: Vec<(Rational, RealAlgebraic, u64)> = Vec::new();
        for rec in cols[1].split(';') {
            let parts: Vec<&str> = rec.split(',').collect();
            assert_eq!(parts.len(), 4, "bad root record {rec}");
            let re = parse_rational(parts[0], &mut ctx);
            let im_sq = parse_rational(parts[1], &mut ctx);
            let im_sign: i64 = parts[2].parse().unwrap();
            let mult: u64 = parts[3].parse().unwrap();
            let im = if im_sign == 0 {
                assert!(im_sq.is_zero());
                RealAlgebraic::from_rational(&q(0, 1), &mut ctx).unwrap()
            } else {
                let mag = RealAlgebraic::from_rational(&im_sq, &mut ctx)
                    .unwrap()
                    .nth_root(2, &mut ctx)
                    .unwrap();
                if im_sign < 0 {
                    mag.negate(&mut ctx).unwrap()
                } else {
                    mag
                }
            };
            expected.push((re, im, mult));
        }

        // Sort expected by (re, im) ascending.
        for i in 1..expected.len() {
            let mut j = i;
            while j > 0 {
                let re_ord = expected[j - 1].0.compare(&expected[j].0, &mut ctx).unwrap();
                let ord = if re_ord != Ordering::Equal {
                    re_ord
                } else {
                    expected[j - 1].1.compare(&expected[j].1, &mut ctx).unwrap()
                };
                if ord == Ordering::Less {
                    break;
                }
                expected.swap(j - 1, j);
                j -= 1;
            }
        }

        assert_eq!(
            isolated.roots().len(),
            expected.len(),
            "row {row_count} distinct root count mismatch"
        );

        for (idx, (got, (exp_re, exp_im, exp_mult))) in
            isolated.roots().iter().zip(expected.iter()).enumerate()
        {
            assert_eq!(
                got.multiplicity(),
                *exp_mult,
                "row {row_count} root {idx} multiplicity mismatch"
            );
            let got_re = got.value().real_part(&mut ctx).unwrap();
            let got_im = got.value().imag_part(&mut ctx).unwrap();
            let exp_re_alg = RealAlgebraic::from_rational(exp_re, &mut ctx).unwrap();
            assert!(
                got_re.equals(&exp_re_alg, &mut ctx).unwrap(),
                "row {row_count} root {idx} real part mismatch"
            );
            assert!(
                got_im.equals(exp_im, &mut ctx).unwrap(),
                "row {row_count} root {idx} imag part mismatch"
            );
        }

        for i in 0..isolated.roots().len() {
            for j in (i + 1)..isolated.roots().len() {
                assert_rects_strictly_disjoint(
                    isolated.roots()[i].value(),
                    isolated.roots()[j].value(),
                    &mut ctx,
                );
            }
        }

        row_count += 1;
    }

    assert_eq!(row_count, 32);
}

#[test]
fn complex_algebraic_arithmetic_conjugate_and_minpoly_match_oracles() {
    let mut ctx = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // Gaussian rational quotient: (1 + 2*i) / (3 - 4*i) = -1/5 + 2/5*i.
    let q_res = eval_complex("(1 + 2*i) / (3 - 4*i)", &mut ctx);
    assert_eq!(
        q_res.real_part(&mut ctx).unwrap().as_rational(),
        Some(&q(-1, 5))
    );
    assert_eq!(
        q_res.imag_part(&mut ctx).unwrap().as_rational(),
        Some(&q(2, 5))
    );
    assert_eq!(q_res.norm2(&mut ctx).unwrap().as_rational(), Some(&q(1, 5)));
    let exp_minpoly = parse_poly(&ring, "x^2 + 2/5*x + 1/5", &mut ctx);
    assert!(same_poly(
        &q_res.minimal_polynomial(&ring, &mut ctx).unwrap(),
        &exp_minpoly
    ));

    // Cancellation to exact real rational: (1 + i) + (1 - i) = 2, (1 + i)*(1 - i) = 2.
    let z = eval_complex("1 + i", &mut ctx);
    let z_bar = z.conjugate(&mut ctx).unwrap();
    assert_eq!(
        z.add(&z_bar, &mut ctx).unwrap().as_rational(),
        Some(&q(2, 1))
    );
    assert_eq!(
        z.multiply(&z_bar, &mut ctx).unwrap().as_rational(),
        Some(&q(2, 1))
    );
    assert_eq!(
        z.subtract(&z, &mut ctx).unwrap().is_zero(),
        Evidence::Proved
    );

    // Powers: 0^0 = 1, i^2 = -1, i^3 = -i, i^4 = 1, (1 + i)^4 = -4, (1 + i)^(-2) = -1/2*i.
    let zero = ComplexAlgebraic::from_rational(&q(0, 1), &mut ctx).unwrap();
    assert_eq!(
        zero.power(0, &mut ctx).unwrap().as_rational(),
        Some(&q(1, 1))
    );

    // Zero division & negative power of zero reject BEFORE charging work!
    let work_before = ctx.work_used();
    assert_eq!(
        zero.reciprocal(&mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(ctx.work_used(), work_before);
    assert_eq!(
        z.divide(&zero, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(ctx.work_used(), work_before);
    assert_eq!(
        zero.power(-1, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(ctx.work_used(), work_before);

    let i_unit = eval_complex("i", &mut ctx);
    assert_eq!(
        i_unit.power(2, &mut ctx).unwrap().as_rational(),
        Some(&q(-1, 1))
    );
    assert_eq!(
        i_unit
            .power(3, &mut ctx)
            .unwrap()
            .equals(&i_unit.negate(&mut ctx).unwrap(), &mut ctx)
            .unwrap(),
        Evidence::Proved
    );
    assert_eq!(
        i_unit.power(4, &mut ctx).unwrap().as_rational(),
        Some(&q(1, 1))
    );
    assert_eq!(z.power(4, &mut ctx).unwrap().as_rational(), Some(&q(-4, 1)));
    let inv_sq = z.power(-2, &mut ctx).unwrap();
    assert_eq!(
        inv_sq.real_part(&mut ctx).unwrap().as_rational(),
        Some(&q(0, 1))
    );
    assert_eq!(
        inv_sq.imag_part(&mut ctx).unwrap().as_rational(),
        Some(&q(-1, 2))
    );

    // Cubic non-real root: w = croot(-2 + x^3, 1), check w^3 = 2, (w + 1) - 1 = w,
    // w * w^{-1} = 1, and w * conj(w) is real 2^(2/3).
    let p_cubic = parse_poly(&ring, "x^3 - 2", &mut ctx);
    let w = ComplexAlgebraic::from_root(&p_cubic, 1, &mut ctx).unwrap();
    assert_eq!(w.power(3, &mut ctx).unwrap().as_rational(), Some(&q(2, 1)));
    let one = ComplexAlgebraic::from_rational(&q(1, 1), &mut ctx).unwrap();
    let w_rt = w
        .add(&one, &mut ctx)
        .unwrap()
        .subtract(&one, &mut ctx)
        .unwrap();
    assert_eq!(w_rt.equals(&w, &mut ctx).unwrap(), Evidence::Proved);
    let w_inv = w.reciprocal(&mut ctx).unwrap();
    assert_eq!(
        w.multiply(&w_inv, &mut ctx).unwrap().as_rational(),
        Some(&q(1, 1))
    );
    let w_bar = w.conjugate(&mut ctx).unwrap();
    let w_norm = w.multiply(&w_bar, &mut ctx).unwrap();
    assert!(w_norm.as_real().is_some());
    assert!(
        w_norm
            .as_real()
            .unwrap()
            .equals(&w.norm2(&mut ctx).unwrap(), &mut ctx)
            .unwrap()
    );

    // Non-real + irrational real: sqrt(2) + i has minpoly x^4 - 2*x^2 + 9.
    let s2_plus_i = eval_complex("sqrt(2) + i", &mut ctx);
    let exp_q4 = parse_poly(&ring, "x^4 - 2*x^2 + 9", &mut ctx);
    assert!(same_poly(
        &s2_plus_i.minimal_polynomial(&ring, &mut ctx).unwrap(),
        &exp_q4
    ));
}

#[test]
fn complex_algebraic_equality_and_zero_test_return_proved_or_refuted_evidence() {
    let mut ctx = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let zero = ComplexAlgebraic::from_rational(&q(0, 1), &mut ctx).unwrap();
    let work_before = ctx.work_used();
    assert_eq!(zero.is_zero(), Evidence::Proved);
    assert_eq!(ctx.work_used(), work_before);

    let i_unit = eval_complex("i", &mut ctx);
    let work_before = ctx.work_used();
    assert_eq!(i_unit.is_zero(), Evidence::Refuted);
    assert_eq!(ctx.work_used(), work_before);

    // Same value constructed via different polynomials: i from x^2 + 1 vs (x^2 + 1)*(x^2 - 2).
    let p1 = parse_poly(&ring, "x^2 + 1", &mut ctx);
    let p2 = parse_poly(&ring, "(x^2 + 1) * (x^2 - 2)", &mut ctx);
    let i_from_p1 = ComplexAlgebraic::from_root(&p1, 1, &mut ctx).unwrap();
    let i_from_p2 = ComplexAlgebraic::from_root(&p2, 2, &mut ctx).unwrap();
    assert_eq!(
        i_from_p1.equals(&i_from_p2, &mut ctx).unwrap(),
        Evidence::Proved
    );
    assert_eq!(
        i_from_p1.equals(&i_unit, &mut ctx).unwrap(),
        Evidence::Proved
    );

    // Algebraic cancellation to zero: (sqrt(3 + 4*i)) - (2 + i) = 0.
    let lhs = eval_complex("rootn(3 + 4*i, 2)", &mut ctx);
    let rhs = eval_complex("2 + i", &mut ctx);
    assert_eq!(lhs.equals(&rhs, &mut ctx).unwrap(), Evidence::Proved);
    assert_eq!(
        lhs.subtract(&rhs, &mut ctx).unwrap().is_zero(),
        Evidence::Proved
    );

    // Distinct values return Refuted (never Unknown/NumericEvidence).
    let neg_i = eval_complex("-i", &mut ctx);
    assert_eq!(i_unit.equals(&neg_i, &mut ctx).unwrap(), Evidence::Refuted);
    assert_eq!(i_unit.equals(&zero, &mut ctx).unwrap(), Evidence::Refuted);
}

#[test]
fn principal_root_divides_principal_argument_by_degree() {
    let mut ctx = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. principal_root(-8, 3) = 1 + i*sqrt(3) (minpoly x^2 - 2*x + 4, k_c = 1).
    let neg8 = ComplexAlgebraic::from_rational(&q(-8, 1), &mut ctx).unwrap();
    let cbrt_neg8 = neg8.principal_root(3, &mut ctx).unwrap();
    let exp_cbrt_neg8 = eval_complex("1 + i*sqrt(3)", &mut ctx);
    assert_eq!(
        cbrt_neg8.equals(&exp_cbrt_neg8, &mut ctx).unwrap(),
        Evidence::Proved
    );
    assert_eq!(cbrt_neg8.root_index(), 1);
    assert_eq!(
        cbrt_neg8.format_display(&mut ctx).unwrap(),
        "croot(4 - 2*x + x^2, 1)"
    );
    assert_eq!(
        cbrt_neg8.power(3, &mut ctx).unwrap().as_rational(),
        Some(&q(-8, 1))
    );

    // 2. principal_root(-1, 2) = i.
    let neg1 = ComplexAlgebraic::from_rational(&q(-1, 1), &mut ctx).unwrap();
    let sqrt_neg1 = neg1.principal_root(2, &mut ctx).unwrap();
    assert_eq!(
        sqrt_neg1
            .equals(&eval_complex("i", &mut ctx), &mut ctx)
            .unwrap(),
        Evidence::Proved
    );

    // 3. principal_root(-1, 4) = sqrt(2)/2 + i*sqrt(2)/2 (minpoly x^4 + 1, k_c = 3).
    let root4_neg1 = neg1.principal_root(4, &mut ctx).unwrap();
    let exp_r4 = eval_complex("sqrt(2)/2 + i*sqrt(2)/2", &mut ctx);
    assert_eq!(
        root4_neg1.equals(&exp_r4, &mut ctx).unwrap(),
        Evidence::Proved
    );
    assert_eq!(
        root4_neg1.power(4, &mut ctx).unwrap().as_rational(),
        Some(&q(-1, 1))
    );

    // 4. principal_root(3 + 4*i, 2) = 2 + i (also under default limits!).
    let mut def_c = default_ctx();
    let z34 = eval_complex("3 + 4*i", &mut def_c);
    let s34 = z34.principal_root(2, &mut def_c).unwrap();
    assert_eq!(
        s34.equals(&eval_complex("2 + i", &mut def_c), &mut def_c)
            .unwrap(),
        Evidence::Proved
    );

    // 5. principal_root(2, 2) folds to real sqrt(2).
    let two = ComplexAlgebraic::from_rational(&q(2, 1), &mut ctx).unwrap();
    let sqrt2 = two.principal_root(2, &mut ctx).unwrap();
    assert!(sqrt2.as_real().is_some());
    let p_x2m2 = parse_poly(&ring, "x^2 - 2", &mut ctx);
    let real_sqrt2 = RealAlgebraic::from_root(&p_x2m2, 1, &mut ctx).unwrap();
    assert!(
        sqrt2
            .as_real()
            .unwrap()
            .equals(&real_sqrt2, &mut ctx)
            .unwrap()
    );

    // 6. principal_root(0, n) = 0, principal_root(z, 1) = z, degree == 0 -> OutsideDomain,
    //    degree > max_exponent -> ResourceLimit(Exponent).
    let zero = ComplexAlgebraic::from_rational(&q(0, 1), &mut ctx).unwrap();
    assert_eq!(
        zero.principal_root(5, &mut ctx).unwrap().is_zero(),
        Evidence::Proved
    );
    assert_eq!(
        z34.principal_root(1, &mut ctx)
            .unwrap()
            .equals(&z34, &mut ctx)
            .unwrap(),
        Evidence::Proved
    );
    assert_eq!(
        z34.principal_root(0, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    let mut tiny_exp = Context::new(Limits::new().with_max_exponent(3), CancelFlag::new());
    let err = two.principal_root(4, &mut tiny_exp).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );
}

#[test]
fn complex_projections_match_exact_real_and_imaginary_oracles() {
    let mut ctx = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // Cubic x^3 - 2 root 1: Re = -2^(1/3)/2 = root(1/4 + x^3, 0),
    // Im = sqrt(3)*2^(1/3)/2 = root(-27/16 + x^6, 1), norm2 = 4^(1/3) = root(-4 + x^3, 0).
    let p_cubic = parse_poly(&ring, "x^3 - 2", &mut ctx);
    let w = ComplexAlgebraic::from_root(&p_cubic, 1, &mut ctx).unwrap();
    let re = w.real_part(&mut ctx).unwrap();
    let im = w.imag_part(&mut ctx).unwrap();
    let n2 = w.norm2(&mut ctx).unwrap();
    assert_eq!(re.format_display(&mut ctx).unwrap(), "root(1/4 + x^3, 0)");
    assert_eq!(
        im.format_display(&mut ctx).unwrap(),
        "root(-27/16 + x^6, 1)"
    );
    assert_eq!(n2.format_display(&mut ctx).unwrap(), "root(-4 + x^3, 0)");

    // Verify exact re^2 + im^2 == norm2 across cubic and quartic values.
    for expr in ["x^3 - 2", "x^4 + 1", "x^4 - 2*x^2 + 9"] {
        let p = parse_poly(&ring, expr, &mut ctx);
        let roots = isolate_complex_roots(&ring, &p, &mut ctx).unwrap();
        for root in roots.roots() {
            let r = root.value().real_part(&mut ctx).unwrap();
            let j = root.value().imag_part(&mut ctx).unwrap();
            let norm = root.value().norm2(&mut ctx).unwrap();
            let sum_sq = r
                .multiply(&r, &mut ctx)
                .unwrap()
                .add(&j.multiply(&j, &mut ctx).unwrap(), &mut ctx)
                .unwrap();
            assert!(
                sum_sq.equals(&norm, &mut ctx).unwrap(),
                "re^2 + im^2 != norm2 for {expr}"
            );
        }
    }
}

#[test]
fn complex_polynomial_rational_function_and_term_evaluation() {
    let mut ctx = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "t", &mut ctx).unwrap();

    // Polynomial evaluation at i: t^2 + 1 at i == 0.
    let poly = parse_poly(&ring, "t^2 + 1", &mut ctx);
    let i_unit = eval_complex("i", &mut ctx);
    assert_eq!(
        evaluate_complex_polynomial(&poly, &i_unit, &mut ctx)
            .unwrap()
            .is_zero(),
        Evidence::Proved
    );

    // Rational function with removable hole (t^2 + 1)/(t^2 + 1) rejects t = i with OutsideDomain!
    let hole_term = parse("(t^2 + 1)/(t^2 + 1)", &mut ctx).unwrap();
    let hole_fn = RationalFunction::from_term(&ring, &hole_term, &mut ctx).unwrap();
    assert_eq!(
        evaluate_complex_rational_function(&hole_fn, &i_unit, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    // At t = 2*i, (t^2 + 1)/(t^2 + 1) == 1.
    let two_i = eval_complex("2*i", &mut ctx);
    assert_eq!(
        evaluate_complex_rational_function(&hole_fn, &two_i, &mut ctx)
            .unwrap()
            .as_rational(),
        Some(&q(1, 1))
    );

    // Pole 1/(t^2 + 1) at t = i fails with OutsideDomain (from preserved denominator condition).
    let pole_term = parse("1/(t^2 + 1)", &mut ctx).unwrap();
    let pole_fn = RationalFunction::from_term(&ring, &pole_term, &mut ctx).unwrap();
    assert_eq!(
        evaluate_complex_rational_function(&pole_fn, &i_unit, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    // Term evaluation faults: free symbol -> UnknownSymbol, pi -> OutsideDomain,
    // unsupported call -> OutsideDomain, strict 0*(1/0) -> DivisionByZero.
    let sym = parse("x + i", &mut ctx).unwrap();
    assert_eq!(
        evaluate_complex_term(&sym, &mut ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    let pi_term = parse("pi + i", &mut ctx).unwrap();
    assert_eq!(
        evaluate_complex_term(&pi_term, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    let sin_term = parse("sin(i)", &mut ctx).unwrap();
    assert_eq!(
        evaluate_complex_term(&sin_term, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
}

#[test]
fn complex_display_determinism_and_exact_output_bytes() {
    let mut ctx = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let poly = parse_poly(&ring, "x^3 - 2", &mut ctx);
    let roots = isolate_complex_roots(&ring, &poly, &mut ctx).unwrap();

    // Measure exact output_used() for ComplexRoots::format_display.
    let mut c1 = default_ctx();
    let text1 = roots.format_display(&mut c1).unwrap();
    assert_eq!(c1.output_used(), text1.len() as u64);
    assert_eq!(
        text1,
        "croot(-2 + x^3, 0); multiplicity: 1; croot(-2 + x^3, 1); multiplicity: 1; root(-2 + x^3, 0); multiplicity: 1"
    );

    // Exact output limit passes; one below fails with OutputBytes and no partial output.
    let exact = text1.len() as u64;
    let mut c_exact = Context::new(
        Limits::new().with_max_output_bytes(exact),
        CancelFlag::new(),
    );
    assert_eq!(roots.format_display(&mut c_exact).unwrap(), text1);

    let mut c_short = Context::new(
        Limits::new().with_max_output_bytes(exact - 1),
        CancelFlag::new(),
    );
    let err = roots.format_display(&mut c_short).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );
}

#[test]
fn complex_algebraic_exact_limits_and_one_below_preserve_state() {
    let mut measure = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut measure).unwrap();
    let poly = parse_poly(&ring, "x^3 - 2", &mut measure);

    // Measure exact work of isolate_complex_roots(x^3 - 2).
    let mut run_ctx = Context::new(roomy_limits(), CancelFlag::new());
    let res = isolate_complex_roots(&ring, &poly, &mut run_ctx).unwrap();
    let exact_work = run_ctx.work_used();
    let val_storage = res.storage();
    assert!(exact_work > 0);
    assert!(val_storage.bytes > 0);

    // Exact work limit succeeds and preserves a non-zero retained storage sentinel.
    let mut exact_ctx = Context::new(roomy_limits().with_max_work(exact_work), CancelFlag::new());
    let sentinel = exact_ctx.reserve(Storage::new(3, 42)).unwrap();
    let retained_before = exact_ctx.retained();
    let _ok = isolate_complex_roots(&ring, &poly, &mut exact_ctx).unwrap();
    assert_eq!(exact_ctx.retained(), retained_before);
    exact_ctx.release(sentinel);

    // One below max_work fails with ResourceLimit(Work) and preserves sentinel.
    let mut tight_ctx = Context::new(
        roomy_limits().with_max_work(exact_work - 1),
        CancelFlag::new(),
    );
    let sentinel = tight_ctx.reserve(Storage::new(3, 42)).unwrap();
    let retained_before = tight_ctx.retained();
    let err = isolate_complex_roots(&ring, &poly, &mut tight_ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert_eq!(tight_ctx.retained(), retained_before);
    tight_ctx.release(sentinel);

    // One below Value storage bytes fails with StorageBytes and preserves sentinel.
    let mut tight_bytes = Context::new(
        roomy_limits().with_max_storage_bytes(val_storage.bytes + 41),
        CancelFlag::new(),
    );
    let sentinel = tight_bytes.reserve(Storage::new(3, 42)).unwrap();
    let retained_before = tight_bytes.retained();
    let err = isolate_complex_roots(&ring, &poly, &mut tight_bytes).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
    assert_eq!(tight_bytes.retained(), retained_before);
    tight_bytes.release(sentinel);
}

#[test]
fn complex_algebraic_cancellation_at_every_charge_point_preserves_state() {
    let mut setup = roomy_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut setup).unwrap();
    let poly = parse_poly(&ring, "x^2 + 1", &mut setup);
    let i_unit = ComplexAlgebraic::from_root(&poly, 1, &mut setup).unwrap();
    let one = ComplexAlgebraic::from_rational(&q(1, 1), &mut setup).unwrap();
    let two_plus_i = eval_complex("2 + i", &mut setup);

    // 1. Exhaustive 1..=K cancellation at EVERY charge point on `i_unit.add(&one)`.
    let probe = CountdownProbe::new(0);
    let mut count_ctx = Context::with_observers(
        roomy_limits(),
        Box::new(FixedClock),
        Box::new(probe.clone()),
    );
    let expected_sum = i_unit.add(&one, &mut count_ctx).unwrap();
    let total_polls = probe.poll_count();
    assert!(total_polls > 0);

    for trigger in 1..=total_polls {
        let cancel_probe = CountdownProbe::new(trigger);
        let mut c =
            Context::with_observers(roomy_limits(), Box::new(FixedClock), Box::new(cancel_probe));
        let sentinel = c.reserve(Storage::new(5, 77)).unwrap();
        let retained_before = c.retained();
        let err = i_unit.add(&one, &mut c).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Cancelled,
            "expected Cancelled at poll {trigger}/{total_polls}"
        );
        assert_eq!(c.retained(), retained_before);
        c.release(sentinel);
    }
    let recheck_sum = i_unit.add(&one, &mut setup).unwrap();
    assert_eq!(
        recheck_sum.equals(&expected_sum, &mut setup).unwrap(),
        Evidence::Proved
    );

    // 2. Deterministic head, strided, and tail cancellation points on general
    //    resultant multiplication `two_plus_i.multiply(&i_unit)`.
    let mul_probe = CountdownProbe::new(0);
    let mut mul_count_ctx = Context::with_observers(
        roomy_limits(),
        Box::new(FixedClock),
        Box::new(mul_probe.clone()),
    );
    let expected_mul = two_plus_i.multiply(&i_unit, &mut mul_count_ctx).unwrap();
    let mul_total = mul_probe.poll_count();
    assert!(mul_total > 0);

    let mut triggers = Vec::new();
    for t in 1..=mul_total.min(40) {
        triggers.push(t);
    }
    let stride = (mul_total / 40).max(1);
    let mut t = 41;
    while t < mul_total.saturating_sub(40) {
        triggers.push(t);
        t = t.saturating_add(stride);
    }
    for t in mul_total.saturating_sub(39).max(1)..=mul_total {
        triggers.push(t);
    }
    triggers.sort_unstable();
    triggers.dedup();

    for trigger in triggers {
        let cancel_probe = CountdownProbe::new(trigger);
        let mut c =
            Context::with_observers(roomy_limits(), Box::new(FixedClock), Box::new(cancel_probe));
        let sentinel = c.reserve(Storage::new(5, 77)).unwrap();
        let retained_before = c.retained();
        let err = two_plus_i.multiply(&i_unit, &mut c).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Cancelled,
            "expected Cancelled at multiply poll {trigger}/{mul_total}"
        );
        assert_eq!(c.retained(), retained_before);
        c.release(sentinel);
    }

    let recheck_mul = two_plus_i.multiply(&i_unit, &mut setup).unwrap();
    assert_eq!(
        recheck_mul.equals(&expected_mul, &mut setup).unwrap(),
        Evidence::Proved
    );
}

#[test]
fn complex_algebraic_deep_expression_passes_on_2mib_stack() {
    let handle = std::thread::Builder::new()
        .name("complex-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut ctx = roomy_ctx();
            // Deeply nested additive expression over i: (((i + 1) + 1) + ... + 1) depth 120.
            let mut expr = String::from("i");
            for _ in 0..120 {
                expr = format!("({expr} + 1)");
            }
            let term = parse(&expr, &mut ctx).unwrap();
            let val = evaluate_complex_term(&term, &mut ctx).unwrap();
            assert_eq!(
                val.real_part(&mut ctx).unwrap().as_rational(),
                Some(&q(120, 1))
            );
            assert_eq!(
                val.imag_part(&mut ctx).unwrap().as_rational(),
                Some(&q(1, 1))
            );
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn parsed_sqrt_2_and_principal_root_object_share_canonical_term() {
    let mut ctx = default_ctx();
    let parsed = parse("sqrt(2)", &mut ctx).unwrap();
    let real_obj = RealAlgebraic::from_rational(&q(2, 1), &mut ctx)
        .unwrap()
        .nth_root(2, &mut ctx)
        .unwrap();
    let complex_obj = ComplexAlgebraic::from_rational(&q(2, 1), &mut ctx)
        .unwrap()
        .principal_root(2, &mut ctx)
        .unwrap();
    let embedded_real = Term::from_real_algebraic(&real_obj, &mut ctx).unwrap();
    let embedded_complex = Term::from_complex_algebraic(&complex_obj, &mut ctx).unwrap();

    assert!(parsed.equals(&embedded_real, &mut ctx).unwrap());
    assert!(parsed.equals(&embedded_complex, &mut ctx).unwrap());
    assert!(embedded_real.equals(&embedded_complex, &mut ctx).unwrap());

    let parsed_text = parsed.display(&mut ctx).unwrap();
    let real_text = embedded_real.display(&mut ctx).unwrap();
    let complex_text = embedded_complex.display(&mut ctx).unwrap();
    assert_eq!(parsed_text, "sqrt(2)");
    assert_eq!(real_text, parsed_text);
    assert_eq!(complex_text, parsed_text);
}

#[test]
fn sin_of_embedded_minus_i_matches_parsed_sin_minus_i() {
    let mut ctx = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let poly = parse_poly(&ring, "x^2 + 1", &mut ctx);
    let minus_i = ComplexAlgebraic::from_root(&poly, 0, &mut ctx).unwrap();
    let embedded_minus_i = Term::from_complex_algebraic(&minus_i, &mut ctx).unwrap();
    let sin_embedded = Term::call("sin", &[embedded_minus_i], &mut ctx).unwrap();
    let sin_parsed = parse("sin(-i)", &mut ctx).unwrap();

    assert!(sin_embedded.equals(&sin_parsed, &mut ctx).unwrap());
    assert_eq!(sin_embedded.display(&mut ctx).unwrap(), "-sin(i)");
    assert_eq!(sin_parsed.display(&mut ctx).unwrap(), "-sin(i)");
}
