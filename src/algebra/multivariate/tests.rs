use crate::algebra::factorization::{FACTOR_MAX_PRIMES, foundation_counters};
use crate::coefficient::Rationals;
use crate::context::{CancelFlag, Storage};
use crate::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use crate::number::{Integer, Rational};
use crate::{
    Context, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, Limits, MathState, parse,
};

use super::display::{format_multivariate_polynomial, format_multivariate_ring};
use super::division::exact_divide;
use super::factor::{MultivariateFactor, factor_multivariate_with_limits, finalize_factorization};
use super::gcd::{
    MULTIVARIATE_GCD_MAX_PRIME_MODULUS, MULTIVARIATE_GCD_MAX_PRIMES, multivariate_gcd_with_limits,
};
use super::{factor_multivariate, multivariate_counters, multivariate_divide, multivariate_gcd};

fn default_ctx() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

fn roomy_ctx() -> Context {
    Context::new(
        Limits::new()
            .with_max_work(u64::MAX)
            .with_max_output_bytes(u64::MAX)
            .with_max_nodes(1 << 24)
            .with_max_storage_bytes(1 << 32)
            .with_max_integer_bits(1 << 14),
        CancelFlag::new(),
    )
}

fn expand_poly(
    ring: &MultivariateRing<Rationals>,
    source: &str,
    ctx: &mut Context,
) -> MultivariatePolynomial<Rationals> {
    let term = parse(source, ctx).expect("parse multivariate polynomial");
    ring.expand(&term, ctx)
        .expect("expand multivariate polynomial")
}

fn assert_poly_eq(
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    label: &str,
) {
    assert_eq!(left.monomials(), right.monomials(), "{label}: monomials");
    assert_eq!(
        left.coefficients(),
        right.coefficients(),
        "{label}: coefficients"
    );
}

/// Builds the linear-factor benchmark pair `(a_k, b_k, g_k)` in `Q[x, y]` for
/// even `k` (`m = k / 2`):
/// `g_k = prod_{j=1}^m (x + (2*j - 1)*y + 1)`,
/// `a_k = g_k * prod_{j=1}^m (x + 2*j*y + 3)`,
/// `b_k = g_k * prod_{j=1}^m (x + 2*j*y + 5)`.
fn build_linear_product_benchmark(
    ring: &MultivariateRing<Rationals>,
    k: u32,
    ctx: &mut Context,
) -> (
    MultivariatePolynomial<Rationals>,
    MultivariatePolynomial<Rationals>,
    MultivariatePolynomial<Rationals>,
) {
    let m = k / 2;
    let mut g = ring.one(ctx).unwrap();
    let mut cof_a = ring.one(ctx).unwrap();
    let mut cof_b = ring.one(ctx).unwrap();

    for j in 1..=m {
        let g_factor = ring
            .from_terms(
                &[
                    (&[1_u32, 0][..], Rational::from(1_i64)),
                    (&[0_u32, 1][..], Rational::from(i64::from(2 * j - 1))),
                    (&[0_u32, 0][..], Rational::from(1_i64)),
                ],
                ctx,
            )
            .unwrap();
        g = ring.multiply(&g, &g_factor, ctx).unwrap();

        let a_factor = ring
            .from_terms(
                &[
                    (&[1_u32, 0][..], Rational::from(1_i64)),
                    (&[0_u32, 1][..], Rational::from(i64::from(2 * j))),
                    (&[0_u32, 0][..], Rational::from(3_i64)),
                ],
                ctx,
            )
            .unwrap();
        cof_a = ring.multiply(&cof_a, &a_factor, ctx).unwrap();

        let b_factor = ring
            .from_terms(
                &[
                    (&[1_u32, 0][..], Rational::from(1_i64)),
                    (&[0_u32, 1][..], Rational::from(i64::from(2 * j))),
                    (&[0_u32, 0][..], Rational::from(5_i64)),
                ],
                ctx,
            )
            .unwrap();
        cof_b = ring.multiply(&cof_b, &b_factor, ctx).unwrap();
    }

    let a = ring.multiply(&g, &cof_a, ctx).unwrap();
    let b = ring.multiply(&g, &cof_b, ctx).unwrap();
    (a, b, g)
}

#[test]
fn multivariate_gcd_never_invokes_factorization_path() {
    let mut ctx = roomy_ctx();

    foundation_counters::reset();
    multivariate_counters::reset();

    // 0-variable ring Q[]
    let ring0 = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut ctx).unwrap();
    let z0 = ring0.zero(&mut ctx).unwrap();
    let c3 = ring0.constant(&Rational::from(3_i64), &mut ctx).unwrap();
    let c5 = ring0.constant(&Rational::from(5_i64), &mut ctx).unwrap();
    let one0 = ring0.one(&mut ctx).unwrap();
    assert_poly_eq(
        &multivariate_gcd(&ring0, &z0, &z0, &mut ctx).unwrap(),
        &z0,
        "Q[] gcd(0,0)",
    );
    assert_poly_eq(
        &multivariate_gcd(&ring0, &c3, &c5, &mut ctx).unwrap(),
        &one0,
        "Q[] gcd(3,5)",
    );
    assert_poly_eq(
        &multivariate_gcd(&ring0, &c3, &z0, &mut ctx).unwrap(),
        &one0,
        "Q[] gcd(3,0)",
    );

    // 1-variable ring Q[x]
    let ring1 = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut ctx).unwrap();
    let f1 = expand_poly(&ring1, "(x^2 - 1)*(2*x + 3)", &mut ctx);
    let g1 = expand_poly(&ring1, "(x - 1)*(x + 5)", &mut ctx);
    let expected1 = expand_poly(&ring1, "x - 1", &mut ctx);
    assert_poly_eq(
        &multivariate_gcd(&ring1, &f1, &g1, &mut ctx).unwrap(),
        &expected1,
        "Q[x] gcd",
    );

    // 2-variable ring Q[x, y] across lex, grlex, and grevlex
    for order in [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
    ] {
        let ring2 = MultivariateRing::new(Rationals, &["x", "y"], order, &mut ctx).unwrap();
        let common = expand_poly(&ring2, "x + 2*y - 1", &mut ctx);
        let left = expand_poly(&ring2, "(x + 2*y - 1)*(x - y + 3)", &mut ctx);
        let right = expand_poly(&ring2, "(x + 2*y - 1)*(2*x + y - 5)", &mut ctx);
        let expected = super::division::monic(&ring2, &common, &mut ctx).unwrap();
        assert_poly_eq(
            &multivariate_gcd(&ring2, &left, &right, &mut ctx).unwrap(),
            &expected,
            &format!("Q[x,y] {order}"),
        );
    }

    // 3-variable ring Q[x, y, z]
    let ring3 =
        MultivariateRing::new(Rationals, &["x", "y", "z"], MonomialOrder::Lex, &mut ctx).unwrap();
    let f3 = expand_poly(&ring3, "(x*y + z + 1)*(x - z)", &mut ctx);
    let g3 = expand_poly(&ring3, "(x*y + z + 1)*(y + 2*z - 1)", &mut ctx);
    let expected3 = expand_poly(&ring3, "x*y + z + 1", &mut ctx);
    assert_poly_eq(
        &multivariate_gcd(&ring3, &f3, &g3, &mut ctx).unwrap(),
        &expected3,
        "Q[x,y,z] gcd",
    );

    // Linear-factor product benchmarks for k = 4, 8, 12 in Q[x, y] lex
    let ring2_lex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();
    for k in [4_u32, 8, 12] {
        let (a_k, b_k, g_k) = build_linear_product_benchmark(&ring2_lex, k, &mut ctx);
        let got = multivariate_gcd(&ring2_lex, &a_k, &b_k, &mut ctx).unwrap();
        assert_poly_eq(&got, &g_k, &format!("linear product k={k}"));
    }

    let fac_counts = foundation_counters::snapshot();
    let mv_counts = multivariate_counters::snapshot();
    assert_eq!(
        fac_counts.factor_univariate, 0,
        "multivariate_gcd must never invoke univariate factorization"
    );
    assert_eq!(
        mv_counts.factor_multivariate, 0,
        "multivariate_gcd must never invoke multivariate factorization"
    );
    assert!(
        mv_counts.multivariate_ring > 0,
        "multivariate_gcd must exercise MultivariateRing"
    );
    assert!(
        mv_counts.monomial_order > 0,
        "multivariate_gcd must exercise MonomialOrder"
    );
    assert!(
        mv_counts.prime_field > 0,
        "multivariate_gcd must exercise PrimeField"
    );
    assert!(
        mv_counts.crt > 0,
        "multivariate_gcd must exercise integer CRT"
    );

    // Isolated nontrivial multivariate call verifying every foundation hook increments.
    foundation_counters::reset();
    multivariate_counters::reset();
    let left_iso = expand_poly(&ring2_lex, "(x + 3*y + 2)*(x - y + 5)", &mut ctx);
    let right_iso = expand_poly(&ring2_lex, "(x + 3*y + 2)*(2*x + y - 7)", &mut ctx);
    let got_iso = multivariate_gcd(&ring2_lex, &left_iso, &right_iso, &mut ctx).unwrap();
    assert_poly_eq(
        &got_iso,
        &expand_poly(&ring2_lex, "x + 3*y + 2", &mut ctx),
        "isolated nontrivial multivariate gcd",
    );
    let fac_iso = foundation_counters::snapshot();
    let mv_iso = multivariate_counters::snapshot();
    assert_eq!(fac_iso.factor_univariate, 0);
    assert_eq!(mv_iso.factor_multivariate, 0);
    assert!(mv_iso.multivariate_ring > 0);
    assert!(mv_iso.monomial_order > 0);
    assert!(mv_iso.prime_field > 0);
    assert!(mv_iso.crt > 0);
}

#[test]
fn format_multivariate_ring_covers_orders_and_output_boundary() {
    let mut ctx = default_ctx();

    let ring0_lex = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut ctx).unwrap();
    assert_eq!(
        format_multivariate_ring(&ring0_lex, &mut ctx).unwrap(),
        "Q[]; order: lex"
    );

    let ring0_grevlex =
        MultivariateRing::new(Rationals, &[], MonomialOrder::GradedReverseLex, &mut ctx).unwrap();
    assert_eq!(
        format_multivariate_ring(&ring0_grevlex, &mut ctx).unwrap(),
        "Q[]; order: grevlex"
    );

    let ring1 = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut ctx).unwrap();
    assert_eq!(
        format_multivariate_ring(&ring1, &mut ctx).unwrap(),
        "Q[x]; order: lex"
    );

    for (order, expected) in [
        (MonomialOrder::Lex, "Q[x,y]; order: lex"),
        (MonomialOrder::GradedLex, "Q[x,y]; order: grlex"),
        (MonomialOrder::GradedReverseLex, "Q[x,y]; order: grevlex"),
        (MonomialOrder::block(1), "Q[x,y]; order: block(1)"),
    ] {
        let ring = MultivariateRing::new(Rationals, &["x", "y"], order, &mut ctx).unwrap();
        let mut measure_ctx = default_ctx();
        let text = format_multivariate_ring(&ring, &mut measure_ctx).unwrap();
        assert_eq!(text, expected);
        let exact = u64::try_from(text.len()).unwrap();
        assert_eq!(measure_ctx.output_used(), exact);
        assert!(text.bytes().all(|b| (0x20..=0x7E).contains(&b)));

        let mut exact_ctx = Context::new(
            Limits::new().with_max_output_bytes(exact),
            CancelFlag::new(),
        );
        let exact_text = format_multivariate_ring(&ring, &mut exact_ctx).unwrap();
        assert_eq!(exact_text, expected);
        assert_eq!(exact_ctx.output_used(), exact);
        assert_eq!(exact_ctx.retained(), Storage::ZERO);

        let mut fail_ctx = Context::new(
            Limits::new().with_max_output_bytes(exact - 1),
            CancelFlag::new(),
        );
        let err = format_multivariate_ring(&ring, &mut fail_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        let exceeded = err.exceeded().unwrap();
        assert_eq!(exceeded.id(), &LimitId::Field(LimitField::OutputBytes));
        assert_eq!(exceeded.allowed(), exact - 1);
        assert!(fail_ctx.output_used() < exact);
        assert_eq!(fail_ctx.retained(), Storage::ZERO);
    }
}

#[test]
fn format_multivariate_polynomial_covers_forms_orders_dimension_and_boundary() {
    let mut ctx = default_ctx();

    let ring2_lex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();

    // Zero and constants
    let zero = ring2_lex.zero(&mut ctx).unwrap();
    assert_eq!(
        format_multivariate_polynomial(&ring2_lex, &zero, &mut ctx).unwrap(),
        "0"
    );
    for (src, expected) in [
        ("1", "1"),
        ("-1", "-1"),
        ("7", "7"),
        ("-3/5", "-3/5"),
        ("4/3", "4/3"),
    ] {
        let poly = expand_poly(&ring2_lex, src, &mut ctx);
        assert_eq!(
            format_multivariate_polynomial(&ring2_lex, &poly, &mut ctx).unwrap(),
            expected
        );
    }

    // Negative leading coefficients and fractions
    let neg_lead = expand_poly(&ring2_lex, "-x^2 + 2*x - 1", &mut ctx);
    assert_eq!(
        format_multivariate_polynomial(&ring2_lex, &neg_lead, &mut ctx).unwrap(),
        "-x^2 + 2*x - 1"
    );
    let neg_unit = expand_poly(&ring2_lex, "-x*y - y", &mut ctx);
    assert_eq!(
        format_multivariate_polynomial(&ring2_lex, &neg_unit, &mut ctx).unwrap(),
        "-x*y - y"
    );
    let frac = expand_poly(&ring2_lex, "1/2*x^2 - 3/4*x*y + 5/6", &mut ctx);
    let frac_text = format_multivariate_polynomial(&ring2_lex, &frac, &mut ctx).unwrap();
    assert_eq!(frac_text, "1/2*x^2 - 3/4*x*y + 5/6");

    // Descending monomial order under lex, grlex, and grevlex
    for (order, expected) in [
        (MonomialOrder::Lex, "x^2 + x*z^2 + y^2*z"),
        (MonomialOrder::GradedLex, "x*z^2 + y^2*z + x^2"),
        (MonomialOrder::GradedReverseLex, "y^2*z + x*z^2 + x^2"),
    ] {
        let ring3 = MultivariateRing::new(Rationals, &["x", "y", "z"], order, &mut ctx).unwrap();
        let poly = expand_poly(&ring3, "x^2 + x*z^2 + y^2*z", &mut ctx);
        assert_eq!(
            format_multivariate_polynomial(&ring3, &poly, &mut ctx).unwrap(),
            expected
        );
    }

    // Wrong exponent-vector dimension -> OutsideDomain
    let ring1 = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut ctx).unwrap();
    let poly1 = expand_poly(&ring1, "x^2 + 1", &mut ctx);
    let dim_err = format_multivariate_polynomial(&ring2_lex, &poly1, &mut ctx).unwrap_err();
    assert_eq!(dim_err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));

    // Exact max_output_bytes boundary
    let exact = u64::try_from(frac_text.len()).unwrap();
    let mut exact_ctx = Context::new(
        Limits::new().with_max_output_bytes(exact),
        CancelFlag::new(),
    );
    let exact_out = format_multivariate_polynomial(&ring2_lex, &frac, &mut exact_ctx).unwrap();
    assert_eq!(exact_out, frac_text);
    assert_eq!(exact_ctx.output_used(), exact);
    assert_eq!(exact_ctx.retained(), Storage::ZERO);

    let mut fail_ctx = Context::new(
        Limits::new().with_max_output_bytes(exact - 1),
        CancelFlag::new(),
    );
    let lim_err = format_multivariate_polynomial(&ring2_lex, &frac, &mut fail_ctx).unwrap_err();
    assert_eq!(lim_err.kind(), ErrorKind::ResourceLimit);
    let exceeded = lim_err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::OutputBytes));
    assert_eq!(exceeded.allowed(), exact - 1);
    assert!(fail_ctx.output_used() < exact);
    assert_eq!(fail_ctx.retained(), Storage::ZERO);
}

#[test]
fn exact_divide_covers_hits_misses_zero_and_faults() {
    let mut ctx = default_ctx();
    let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();

    // Exact hit with rational coefficients
    let f = expand_poly(&ring, "(1/2*x + 2*y - 1)*(2*x - 3/5*y + 3)", &mut ctx);
    let d = expand_poly(&ring, "1/2*x + 2*y - 1", &mut ctx);
    let expected_q = expand_poly(&ring, "2*x - 3/5*y + 3", &mut ctx);
    let quot = exact_divide(&ring, &f, &d, &mut ctx)
        .unwrap()
        .expect("exact quotient");
    assert_poly_eq(&quot, &expected_q, "exact_divide hit");

    // Early-exit non-dividing mismatches
    let non_div_a = expand_poly(&ring, "x^2 + y^2", &mut ctx);
    let non_div_b = expand_poly(&ring, "x + y", &mut ctx);
    assert!(
        exact_divide(&ring, &non_div_a, &non_div_b, &mut ctx)
            .unwrap()
            .is_none()
    );
    let smaller = expand_poly(&ring, "x + y", &mut ctx);
    let larger = expand_poly(&ring, "x^2 + 1", &mut ctx);
    assert!(
        exact_divide(&ring, &smaller, &larger, &mut ctx)
            .unwrap()
            .is_none()
    );

    // Zero dividend -> Some(0)
    let zero = ring.zero(&mut ctx).unwrap();
    let zero_q = exact_divide(&ring, &zero, &d, &mut ctx)
        .unwrap()
        .expect("zero dividend exact quotient");
    assert!(zero_q.is_zero());

    // Zero divisor -> DivisionByZero (for both nonzero and zero dividend)
    for dividend in [&f, &zero] {
        let err = exact_divide(&ring, dividend, &zero, &mut ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
        assert_eq!(err.message(), "zero multivariate divisor");
    }

    // Wrong dimension -> OutsideDomain
    let ring1 = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut ctx).unwrap();
    let poly1 = expand_poly(&ring1, "x + 1", &mut ctx);
    let dim_err = exact_divide(&ring, &poly1, &d, &mut ctx).unwrap_err();
    assert_eq!(dim_err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
}

#[test]
fn multivariate_gcd_with_limits_handles_prime_caps_and_unlucky_constructions() {
    let mut ctx = roomy_ctx();
    let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();

    // 1. Prime cap exhaustion on bad-leading-prime input:
    //    leading coeff divisible by 2 -> p = 2 skipped -> max_primes = 1 fails on 2nd prime.
    let bad_lc_a = expand_poly(&ring, "(2*x + y)*(x + 3*y)", &mut ctx);
    let bad_lc_b = expand_poly(&ring, "(2*x + y)*(x - 5*y)", &mut ctx);
    let err = multivariate_gcd_with_limits(
        &ring,
        &bad_lc_a,
        &bad_lc_b,
        1,
        MULTIVARIATE_GCD_MAX_PRIME_MODULUS,
        &mut ctx,
    )
    .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(exceeded.allowed(), 1);
    assert_eq!(exceeded.amount(), LimitAmount::Required(2));
    assert_eq!(ctx.retained(), Storage::ZERO);

    // 2. Prime cap exhaustion on multi-prime large-coefficient input:
    //    odd leading coeff passes p = 2, but single prime cannot reconstruct 100003.
    let big_c = Integer::from(100_003_i64);
    let big_g = ring
        .from_terms(
            &[
                (&[1_u32, 0][..], Rational::from(1_i64)),
                (
                    &[0_u32, 1][..],
                    Rational::new(big_c, Integer::from(1_i64), &mut ctx).unwrap(),
                ),
                (&[0_u32, 0][..], Rational::from(7_i64)),
            ],
            &mut ctx,
        )
        .unwrap();
    let big_a = ring
        .multiply(
            &big_g,
            &expand_poly(&ring, "x + 2*y + 1", &mut ctx),
            &mut ctx,
        )
        .unwrap();
    let big_b = ring
        .multiply(
            &big_g,
            &expand_poly(&ring, "x + 3*y + 5", &mut ctx),
            &mut ctx,
        )
        .unwrap();
    let mp_err = multivariate_gcd_with_limits(
        &ring,
        &big_a,
        &big_b,
        1,
        MULTIVARIATE_GCD_MAX_PRIME_MODULUS,
        &mut ctx,
    )
    .unwrap_err();
    assert_eq!(mp_err.kind(), ErrorKind::ResourceLimit);
    let mp_exceeded = mp_err.exceeded().unwrap();
    assert_eq!(mp_exceeded.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(mp_exceeded.allowed(), 1);
    assert_eq!(mp_exceeded.amount(), LimitAmount::Required(2));

    // With default limits, the same multi-prime input succeeds cleanly via CRT.
    let big_got = multivariate_gcd(&ring, &big_a, &big_b, &mut ctx).unwrap();
    assert_poly_eq(&big_got, &big_g, "multi-prime CRT reconstruction");

    // 3. Modulus cap exhaustion: leading coeff 30 = 2*3*5 requires prime >= 7.
    let mod_a = expand_poly(&ring, "(30*x + 7*y + 11)*(x + y + 1)", &mut ctx);
    let mod_b = expand_poly(&ring, "(30*x + 7*y + 11)*(x + 2*y + 3)", &mut ctx);
    let mod_err = multivariate_gcd_with_limits(
        &ring,
        &mod_a,
        &mod_b,
        MULTIVARIATE_GCD_MAX_PRIMES,
        5,
        &mut ctx,
    )
    .unwrap_err();
    assert_eq!(mod_err.kind(), ErrorKind::ResourceLimit);
    let mod_exc = mod_err.exceeded().unwrap();
    assert_eq!(mod_exc.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(mod_exc.allowed(), 5);
    assert_eq!(mod_exc.amount(), LimitAmount::Required(7));

    // 4. Unlucky primes (p = 2, 3, 5):
    //    (a) Leading coefficient vanishes mod 2, 3, 5.
    let expected_mod = super::division::monic(
        &ring,
        &expand_poly(&ring, "30*x + 7*y + 11", &mut ctx),
        &mut ctx,
    )
    .unwrap();
    assert_poly_eq(
        &multivariate_gcd(&ring, &mod_a, &mod_b, &mut ctx).unwrap(),
        &expected_mod,
        "unlucky leading primes p=2,3,5",
    );

    //    (b) Extra spurious factor mod 2, 3, 5 (cof_b - cof_a divisible by 30).
    let g_unlucky_p = expand_poly(&ring, "x + y + 1", &mut ctx);
    let cof_a_p = expand_poly(&ring, "x + 2*y + 1", &mut ctx);
    let cof_b_p = expand_poly(&ring, "(x + 2*y + 1) + 30*(x - y + 2)", &mut ctx);
    let a_unlucky_p = ring.multiply(&g_unlucky_p, &cof_a_p, &mut ctx).unwrap();
    let b_unlucky_p = ring.multiply(&g_unlucky_p, &cof_b_p, &mut ctx).unwrap();
    assert_poly_eq(
        &multivariate_gcd(&ring, &a_unlucky_p, &b_unlucky_p, &mut ctx).unwrap(),
        &g_unlucky_p,
        "unlucky extra-factor primes p=2,3,5",
    );

    // 5. Unlucky evaluation points (y = 0, 1):
    //    (a) Leading coefficient in x vanishes at y = 0 and y = 1.
    let g_eval = expand_poly(&ring, "x + y + 1", &mut ctx);
    let a_eval_lc = expand_poly(&ring, "(x + y + 1)*(y*(y - 1)*x + 3*y + 5)", &mut ctx);
    let b_eval_lc = expand_poly(&ring, "(x + y + 1)*(y*(y - 1)*x + 2*y + 7)", &mut ctx);
    assert_poly_eq(
        &multivariate_gcd(&ring, &a_eval_lc, &b_eval_lc, &mut ctx).unwrap(),
        &g_eval,
        "unlucky evaluation leading-coeff vanishing at y=0,1",
    );

    //    (b) Extra spurious factor at y = 0 and y = 1 (cof_b == cof_a at y = 0, 1).
    let cof_a_eval = expand_poly(&ring, "x + y + 2", &mut ctx);
    let cof_b_eval = expand_poly(&ring, "(x + y + 2) + y*(y - 1)*(x + 5)", &mut ctx);
    let a_eval_spurious = ring.multiply(&g_eval, &cof_a_eval, &mut ctx).unwrap();
    let b_eval_spurious = ring.multiply(&g_eval, &cof_b_eval, &mut ctx).unwrap();
    assert_poly_eq(
        &multivariate_gcd(&ring, &a_eval_spurious, &b_eval_spurious, &mut ctx).unwrap(),
        &g_eval,
        "unlucky evaluation extra-factor at y=0,1",
    );
}

#[test]
fn multivariate_gcd_edge_cases_block_order_dimensions_associates_and_unlucky_branches() {
    let mut ctx = roomy_ctx();

    // 1. Block elimination order monicity in Q[x, y, z] where Block(1) picks a
    //    distinct leading term from Lex/GradedLex/GradedReverseLex.
    let block_ring = MultivariateRing::new(
        Rationals,
        &["x", "y", "z"],
        MonomialOrder::block(1),
        &mut ctx,
    )
    .unwrap();
    let common_raw = expand_poly(&block_ring, "3*x + 2*y^2 + 5*z^3", &mut ctx);
    let cof1 = expand_poly(&block_ring, "x + y + 1", &mut ctx);
    let cof2 = expand_poly(&block_ring, "2*x - z + 3", &mut ctx);
    let a_block = block_ring.multiply(&common_raw, &cof1, &mut ctx).unwrap();
    let b_block = block_ring.multiply(&common_raw, &cof2, &mut ctx).unwrap();
    let got_block = multivariate_gcd(&block_ring, &a_block, &b_block, &mut ctx).unwrap();
    let expected_block = super::division::monic(&block_ring, &common_raw, &mut ctx).unwrap();
    assert_poly_eq(&got_block, &expected_block, "Block(1) monic GCD");
    assert!(block_ring.is_monic(&got_block, &mut ctx).unwrap());

    // 2. Wrong exponent-vector dimension rejected on both left and right operands.
    let ring_xy =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();
    let ring_x = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut ctx).unwrap();
    let p_xy = expand_poly(&ring_xy, "x + y", &mut ctx);
    let p_x = expand_poly(&ring_x, "x + 1", &mut ctx);
    let err_left = multivariate_gcd(&ring_xy, &p_x, &p_xy, &mut ctx).unwrap_err();
    assert_eq!(err_left.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    let err_right = multivariate_gcd(&ring_xy, &p_xy, &p_x, &mut ctx).unwrap_err();
    assert_eq!(err_right.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));

    // 3. Equal and negative-rational associate inputs: gcd(f, f) and gcd(f, -3/5 * f).
    let f = expand_poly(&ring_xy, "-6/7*x^2 + 3/5*x*y - 9/11*y^2 + 1/2", &mut ctx);
    let scale_coeff = Rational::new(Integer::from(-3_i64), Integer::from(5_i64), &mut ctx).unwrap();
    let scale = ring_xy.constant(&scale_coeff, &mut ctx).unwrap();
    let f_assoc = ring_xy.multiply(&f, &scale, &mut ctx).unwrap();
    let expected_f = super::division::monic(&ring_xy, &f, &mut ctx).unwrap();
    assert_poly_eq(
        &multivariate_gcd(&ring_xy, &f, &f, &mut ctx).unwrap(),
        &expected_f,
        "gcd(f, f) is monic(f)",
    );
    assert_poly_eq(
        &multivariate_gcd(&ring_xy, &f, &f_assoc, &mut ctx).unwrap(),
        &expected_f,
        "gcd(f, -3/5 * f) is monic(f)",
    );

    // 4. 3-variable evaluation point introducing spurious non-main-variable content
    //    so lc_{x_0}(g_a) does not divide gamma_a at z = 0.
    let ring_xyz =
        MultivariateRing::new(Rationals, &["x", "y", "z"], MonomialOrder::Lex, &mut ctx).unwrap();
    let a_spurious = expand_poly(&ring_xyz, "(x + 1)*((y + z)*x + y + 2*z)", &mut ctx);
    let b_spurious = expand_poly(&ring_xyz, "(x + 1)*((y + 2*z)*x + 2*y + z)", &mut ctx);
    let expected_spurious = expand_poly(&ring_xyz, "x + 1", &mut ctx);
    assert_poly_eq(
        &multivariate_gcd(&ring_xyz, &a_spurious, &b_spurious, &mut ctx).unwrap(),
        &expected_spurious,
        "3-variable lc_x0(g_a) not dividing gamma_a at z = 0",
    );

    // 5. Lucky-then-unlucky prime sequence: multi-prime GCD whose cofactors stay
    //    coprime at small primes (p = 2, 3, 5) so CRT state initializes at lucky
    //    degree, then become congruent modulo p = 7 (triggering gp_lm > state_lm skip).
    let g_multi = expand_poly(&ring_xy, "x + 100003*y + 100019", &mut ctx);
    let cof_a_lu = expand_poly(&ring_xy, "x + y + 1", &mut ctx);
    let cof_b_lu = expand_poly(&ring_xy, "(x + y + 1) + 7*(x + 2*y + 3)", &mut ctx);
    let a_lu = ring_xy.multiply(&g_multi, &cof_a_lu, &mut ctx).unwrap();
    let b_lu = ring_xy.multiply(&g_multi, &cof_b_lu, &mut ctx).unwrap();
    assert_poly_eq(
        &multivariate_gcd(&ring_xy, &a_lu, &b_lu, &mut ctx).unwrap(),
        &g_multi,
        "lucky prime initializes CRT then later unlucky prime p = 7 is skipped",
    );
}

#[test]
fn multivariate_fast_paths_enforce_receiving_context_limits_and_exact_divide_degree_bounds() {
    let mut build_ctx = roomy_ctx();
    let ring =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut build_ctx).unwrap();

    // 1. Receiving-context max_exponent enforced on empty-divisors divide and gcd(f, 0).
    let high_deg = expand_poly(&ring, "x^6 + y^2", &mut build_ctx);
    let mut tight_exp = Context::new(Limits::new().with_max_exponent(4), CancelFlag::new());
    let err_div_exp = multivariate_divide(&ring, &high_deg, &[], &mut tight_exp).unwrap_err();
    assert_eq!(err_div_exp.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_div_exp.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );
    let zero = ring.zero(&mut build_ctx).unwrap();
    let err_gcd_exp = multivariate_gcd(&ring, &high_deg, &zero, &mut tight_exp).unwrap_err();
    assert_eq!(err_gcd_exp.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_gcd_exp.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );

    // 2. Receiving-context max_integer_bits enforced on empty-divisors divide and monic gcd(f, 0).
    let wide_coeff = Rational::new(
        Integer::from(1_i64 << 40),
        Integer::from(1_i64),
        &mut build_ctx,
    )
    .unwrap();
    let wide_poly = ring
        .from_terms(
            &[(&[1, 0], Rational::from(1_i64)), (&[0, 0], wide_coeff)],
            &mut build_ctx,
        )
        .unwrap();
    let mut tight_bits = Context::new(Limits::new().with_max_integer_bits(16), CancelFlag::new());
    let err_div_bits = multivariate_divide(&ring, &wide_poly, &[], &mut tight_bits).unwrap_err();
    assert_eq!(err_div_bits.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_div_bits.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );
    let err_gcd_bits = multivariate_gcd(&ring, &wide_poly, &zero, &mut tight_bits).unwrap_err();
    assert_eq!(err_gcd_bits.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_gcd_bits.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );

    // 3. exact_divide returns Ok(None) rather than ResourceLimit(Exponent) when a
    //    non-divisible pair lies near max_exponent (both per-variable and total-degree bounds).
    let dividend_near = expand_poly(&ring, "x*y^5", &mut build_ctx);
    let divisor_near = expand_poly(&ring, "x + y^2", &mut build_ctx);
    let mut bound_ctx = Context::new(Limits::new().with_max_exponent(6), CancelFlag::new());
    let got = exact_divide(&ring, &dividend_near, &divisor_near, &mut bound_ctx).unwrap();
    assert!(
        got.is_none(),
        "non-divisible pair near max_exponent must return Ok(None) via per-variable degree bound"
    );

    let dividend_same_deg = expand_poly(&ring, "x^3 + y^3", &mut build_ctx);
    let divisor_same_deg = expand_poly(&ring, "x + y^3", &mut build_ctx);
    let mut tight_total_ctx = Context::new(Limits::new().with_max_exponent(3), CancelFlag::new());
    let got_same_deg = exact_divide(
        &ring,
        &dividend_same_deg,
        &divisor_same_deg,
        &mut tight_total_ctx,
    )
    .unwrap();
    assert!(
        got_same_deg.is_none(),
        "non-divisible same-degree pair near max_exponent must return Ok(None) via total-degree bound"
    );
}

#[test]
fn finalize_factorization_rejects_mismatched_recomposition_with_internal_fault() {
    let mut ctx = default_ctx();
    let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();
    let original = expand_poly(&ring, "x^2 - y^2", &mut ctx);
    let wrong_factor = expand_poly(&ring, "x + y", &mut ctx);

    let err = finalize_factorization(
        &ring,
        &original,
        Rational::from(1_i64),
        vec![MultivariateFactor::new_for_test(wrong_factor, 2)],
        &mut ctx,
    )
    .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));
    assert_eq!(ctx.retained(), Storage::ZERO);
}

#[test]
fn an_abandoned_univariate_factorization_settles_the_multivariate_one() {
    let mut ctx = roomy_ctx();
    let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();
    // x^5 - 2 needs the prime 11, the fifth one, to be proven irreducible: alone,
    // as the content in `x` of a product, and as the Kronecker image of the third
    // polynomial, in which x^4 and x*y have the same image.
    for source in ["x^5 - 2", "(x^5 - 2)*(x + y)", "x^4 + x^2*y - x*y - 2"] {
        let polynomial = expand_poly(&ring, source, &mut ctx);
        let retained = ctx.retained();
        let settled = factor_multivariate_with_limits(&ring, &polynomial, 4, &mut ctx).unwrap();
        assert_eq!(settled.state(), Some(MathState::NotApplicable), "{source}");
        assert_eq!(ctx.retained(), retained, "{source}");
        let settled =
            factor_multivariate_with_limits(&ring, &polynomial, FACTOR_MAX_PRIMES, &mut ctx)
                .unwrap();
        let factorization = settled.into_value().unwrap();
        assert_poly_eq(
            &factorization.recompose(&mut ctx).unwrap(),
            &polynomial,
            source,
        );
    }
}

#[test]
fn factor_multivariate_exercises_all_foundation_hooks() {
    let mut ctx = roomy_ctx();
    let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();

    // Repeated bivariate factor plus reducible square-free cofactor exercises
    // MultivariateRing, MonomialOrder, PrimeField, CRT, factor_multivariate, and factor_univariate.
    let poly = expand_poly(&ring, "(x + 3*y + 1)^2*(x^2 - y^2)", &mut ctx);

    foundation_counters::reset();
    multivariate_counters::reset();

    let fac = factor_multivariate(&ring, &poly, &mut ctx).unwrap();
    let recomposed = fac.recompose(&mut ctx).unwrap();
    assert_poly_eq(&recomposed, &poly, "foundation hook recomposition");
    assert_eq!(
        fac.format_display(&mut ctx).unwrap(),
        "ring: Q[x,y]; order: lex; coefficient: 1; factors: (x - y)^1, (x + y)^1, (x + 3*y + 1)^2"
    );

    let fac_counts = foundation_counters::snapshot();
    let mv_counts = multivariate_counters::snapshot();
    assert!(
        mv_counts.multivariate_ring > 0,
        "factor_multivariate must exercise MultivariateRing"
    );
    assert!(
        mv_counts.monomial_order > 0,
        "factor_multivariate must exercise MonomialOrder"
    );
    assert!(
        mv_counts.prime_field > 0,
        "factor_multivariate must exercise PrimeField"
    );
    assert!(
        mv_counts.crt > 0,
        "factor_multivariate must exercise integer CRT"
    );
    assert!(
        mv_counts.factor_multivariate > 0,
        "factor_multivariate must record multivariate factorization hook"
    );
    assert!(
        fac_counts.factor_univariate > 0,
        "factor_multivariate must delegate to factor_univariate"
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
}

#[test]
fn factor_multivariate_handles_kronecker_edge_cases_orders_and_limits() {
    let mut ctx = roomy_ctx();
    let ring_xy =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();

    // 1. Half-degree collapse: phi(1 + y - x^2) = 1 under B = 2.
    let collapse = expand_poly(&ring_xy, "(x + y)*(1 + y - x^2)", &mut ctx);
    let fac_collapse = factor_multivariate(&ring_xy, &collapse, &mut ctx).unwrap();
    assert_poly_eq(
        &fac_collapse.recompose(&mut ctx).unwrap(),
        &collapse,
        "half-degree collapse recomposition",
    );
    assert_eq!(fac_collapse.leading(), &Rational::from(-1_i64));
    assert_eq!(fac_collapse.factors().len(), 2);
    assert_eq!(
        fac_collapse.format_display(&mut ctx).unwrap(),
        "ring: Q[x,y]; order: lex; coefficient: -1; factors: (x + y)^1, (x^2 - y - 1)^1"
    );

    // 1a. Half-degree collapse where F(t) itself is irreducible (remaining.len() == 1):
    // phi((x + y + 1)*(1 + y - x^2)) = (t^2 + t + 1) * 1 = t^2 + t + 1.
    let collapse_irred_img = expand_poly(&ring_xy, "(x + y + 1)*(1 + y - x^2)", &mut ctx);
    let fac_collapse_irred = factor_multivariate(&ring_xy, &collapse_irred_img, &mut ctx).unwrap();
    assert_poly_eq(
        &fac_collapse_irred.recompose(&mut ctx).unwrap(),
        &collapse_irred_img,
        "half-degree irreducible-image collapse recomposition",
    );
    assert_eq!(fac_collapse_irred.leading(), &Rational::from(-1_i64));
    assert_eq!(fac_collapse_irred.factors().len(), 2);
    assert_eq!(
        fac_collapse_irred.format_display(&mut ctx).unwrap(),
        "ring: Q[x,y]; order: lex; coefficient: -1; factors: (x + y + 1)^1, (x^2 - y - 1)^1"
    );

    // 1b. Standalone half-degree constant-image irreducibility proof: 1 + y - x^2.
    let const_img = expand_poly(&ring_xy, "1 + y - x^2", &mut ctx);
    let fac_const_img = factor_multivariate(&ring_xy, &const_img, &mut ctx).unwrap();
    assert_poly_eq(
        &fac_const_img.recompose(&mut ctx).unwrap(),
        &const_img,
        "constant image irreducible",
    );
    assert_eq!(fac_const_img.factors().len(), 1);
    assert_eq!(fac_const_img.leading(), &Rational::from(-1_i64));

    // 2. Zero-image fallback: phi(y - x^2) = 0 under B = 2 triggers full-base fallback.
    let zero_img_irred = expand_poly(&ring_xy, "y - x^2", &mut ctx);
    let fac_z1 = factor_multivariate(&ring_xy, &zero_img_irred, &mut ctx).unwrap();
    assert_poly_eq(
        &fac_z1.recompose(&mut ctx).unwrap(),
        &zero_img_irred,
        "y - x^2 recomposition",
    );
    assert_eq!(fac_z1.factors().len(), 1);
    assert_eq!(
        fac_z1.format_display(&mut ctx).unwrap(),
        "ring: Q[x,y]; order: lex; coefficient: -1; factors: (x^2 - y)^1"
    );

    let zero_img_red = expand_poly(&ring_xy, "(y - x^2)*(x + y + 1)", &mut ctx);
    let fac_z2 = factor_multivariate(&ring_xy, &zero_img_red, &mut ctx).unwrap();
    assert_poly_eq(
        &fac_z2.recompose(&mut ctx).unwrap(),
        &zero_img_red,
        "(y - x^2)*(x + y + 1) recomposition",
    );
    assert_eq!(fac_z2.factors().len(), 2);
    assert_eq!(
        fac_z2.format_display(&mut ctx).unwrap(),
        "ring: Q[x,y]; order: lex; coefficient: -1; factors: (x + y + 1)^1, (x^2 - y)^1"
    );

    // 3. Repeated univariate factor t^2 in Kronecker image: x^2 - 4*y^2.
    let rep_t = expand_poly(&ring_xy, "x^2 - 4*y^2", &mut ctx);
    let fac_rep_t = factor_multivariate(&ring_xy, &rep_t, &mut ctx).unwrap();
    assert_poly_eq(
        &fac_rep_t.recompose(&mut ctx).unwrap(),
        &rep_t,
        "x^2 - 4*y^2 recomposition",
    );
    assert_eq!(
        fac_rep_t.format_display(&mut ctx).unwrap(),
        "ring: Q[x,y]; order: lex; coefficient: 1; factors: (x - 2*y)^1, (x + 2*y)^1"
    );

    // 4. 3-variable Kronecker: x^3 + y^3 + z^3 - 3*x*y*z.
    let ring_xyz =
        MultivariateRing::new(Rationals, &["x", "y", "z"], MonomialOrder::Lex, &mut ctx).unwrap();
    let cubic3 = expand_poly(&ring_xyz, "x^3 + y^3 + z^3 - 3*x*y*z", &mut ctx);
    let fac_cubic3 = factor_multivariate(&ring_xyz, &cubic3, &mut ctx).unwrap();
    assert_poly_eq(
        &fac_cubic3.recompose(&mut ctx).unwrap(),
        &cubic3,
        "x^3 + y^3 + z^3 - 3xyz recomposition",
    );
    assert_eq!(fac_cubic3.factors().len(), 2);
    assert_eq!(
        fac_cubic3.format_display(&mut ctx).unwrap(),
        "ring: Q[x,y,z]; order: lex; coefficient: 1; factors: (x + y + z)^1, (x^2 - x*y - x*z + y^2 - y*z + z^2)^1"
    );

    // 5. 0-variable ring Q[] (zero and nonzero constants).
    let ring0 = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut ctx).unwrap();
    let zero0 = ring0.zero(&mut ctx).unwrap();
    let fac_zero0 = factor_multivariate(&ring0, &zero0, &mut ctx).unwrap();
    assert_eq!(fac_zero0.leading(), &Rational::from(0_i64));
    assert!(fac_zero0.factors().is_empty());
    assert_poly_eq(
        &fac_zero0.recompose(&mut ctx).unwrap(),
        &zero0,
        "Q[] zero recomposition",
    );
    assert_eq!(
        fac_zero0.format_display(&mut ctx).unwrap(),
        "ring: Q[]; order: lex; coefficient: 0; factors: none"
    );

    let c_val = Rational::new(Integer::from(-7_i64), Integer::from(3_i64), &mut ctx).unwrap();
    let const0 = ring0.constant(&c_val, &mut ctx).unwrap();
    let fac_const0 = factor_multivariate(&ring0, &const0, &mut ctx).unwrap();
    assert_eq!(fac_const0.leading(), &c_val);
    assert!(fac_const0.factors().is_empty());
    assert_poly_eq(
        &fac_const0.recompose(&mut ctx).unwrap(),
        &const0,
        "Q[] constant recomposition",
    );
    assert_eq!(
        fac_const0.format_display(&mut ctx).unwrap(),
        "ring: Q[]; order: lex; coefficient: -7/3; factors: none"
    );

    // 6. Canonical factor ordering (x - y before x + y, degree-1 before degree-2) and exact output bytes.
    let ordered_poly = expand_poly(&ring_xy, "(x + y)^2*(x - y)*(x^2 + y^2)", &mut ctx);
    let fac_ordered = factor_multivariate(&ring_xy, &ordered_poly, &mut ctx).unwrap();
    assert_poly_eq(
        &fac_ordered.recompose(&mut ctx).unwrap(),
        &ordered_poly,
        "canonical ordered recomposition",
    );
    let expected_display =
        "ring: Q[x,y]; order: lex; coefficient: 1; factors: (x - y)^1, (x + y)^2, (x^2 + y^2)^1";
    let exact_bytes = u64::try_from(expected_display.len()).unwrap();
    let mut exact_ctx = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes),
        CancelFlag::new(),
    );
    assert_eq!(
        fac_ordered.format_display(&mut exact_ctx).unwrap(),
        expected_display
    );
    assert_eq!(exact_ctx.output_used(), exact_bytes);

    let mut short_ctx = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes - 1),
        CancelFlag::new(),
    );
    let out_err = fac_ordered.format_display(&mut short_ctx).unwrap_err();
    assert_eq!(out_err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        out_err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );
    assert_eq!(short_ctx.retained(), Storage::ZERO);

    // 7. Dimension mismatch -> Fault(OutsideDomain).
    let ring_x = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut ctx).unwrap();
    let p_x = expand_poly(&ring_x, "x^2 - 1", &mut ctx);
    let dim_err = factor_multivariate(&ring_xy, &p_x, &mut ctx).unwrap_err();
    assert_eq!(dim_err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(ctx.retained(), Storage::ZERO);

    // 8. Tight max_exponent during Kronecker mapping -> ResourceLimit(Exponent) with zero retained storage.
    let kronecker_heavy = expand_poly(&ring_xy, "(x^2 + y^2 + 1)*(x^2 - y^2 + 2)", &mut ctx);
    // Input total degree is 4, half-degree base is B = 3, W = [1, 3], max t-exp = 4*3 = 12 > 6.
    let mut tight_exp_ctx = Context::new(Limits::new().with_max_exponent(6), CancelFlag::new());
    let exp_err = factor_multivariate(&ring_xy, &kronecker_heavy, &mut tight_exp_ctx).unwrap_err();
    assert_eq!(exp_err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        exp_err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );
    assert_eq!(tight_exp_ctx.retained(), Storage::ZERO);
}
