use crate::coefficient::{IrreducibleCertificate, PrimeField, Rationals};
use crate::context::{CancelFlag, Storage};
use crate::number::{Integer, Rational};
use crate::polynomial::PolynomialRing;
use crate::{
    Context, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, Limits, MathState, Settled,
    parse,
};

use super::berlekamp::berlekamp_factor_mod_p;
use super::hensel::{hensel_lift, landau_mignotte_bound, verify_hensel_congruence};
use super::irreducible::{IndependentIrreducibility, verify_irreducible_up_to_five};
use super::{
    FACTOR_MAX_PRIME_MODULUS, FACTOR_MAX_PRIMES, FactorizationFailure, VerifiedIrreducible,
    factor_univariate, factor_univariate_with_limits, select_good_prime,
};
use crate::algebra::factorization_foundation_counters as foundation_counters;
use crate::algebra::primitive::{direct_exact_divide, to_primitive_integer_poly};

fn default_ctx() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

fn expand_poly(
    ring: &PolynomialRing<Rationals>,
    src: &str,
    ctx: &mut Context,
) -> crate::polynomial::Polynomial<Rationals> {
    let term = parse(src, ctx).expect("parse polynomial");
    ring.expand(&term, ctx).expect("expand polynomial")
}

#[test]
fn irreducible_certificate_rejects_invalid_structural_invariants() {
    let mut ctx = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let zero = ring.zero(&mut ctx).unwrap();
    let err = IrreducibleCertificate::new_checked(zero, VerifiedIrreducible::mint()).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));

    let constant = ring.constant(&Rational::from(1_i64), &mut ctx).unwrap();
    let err =
        IrreducibleCertificate::new_checked(constant, VerifiedIrreducible::mint()).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));

    let non_monic = expand_poly(&ring, "2*x + 1", &mut ctx);
    let err =
        IrreducibleCertificate::new_checked(non_monic, VerifiedIrreducible::mint()).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));

    let poly = expand_poly(&ring, "x^4 - 1", &mut ctx);
    let fac = factor_univariate(&ring, &poly, &mut ctx)
        .unwrap()
        .into_value()
        .unwrap();
    assert_eq!(fac.factors().len(), 3);
    for entry in fac.factors() {
        assert_eq!(
            entry.certificate().polynomial().degrees(),
            entry.factor().degrees()
        );
        assert_eq!(
            entry.certificate().polynomial().coefficients(),
            entry.factor().coefficients()
        );
        assert!(entry.factor().degree().unwrap() >= 1);
        assert_eq!(
            entry.factor().coefficients().last(),
            Some(&Rational::from(1_i64))
        );
    }
}

#[test]
fn deterministic_good_prime_selection_obeys_caps_and_tie_breaks() {
    let mut ctx = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 2*3*5*x^2 - 1 has bad leading primes 2, 3, 5; cap = 3 fails with ResourceLimit(Work).
    let poly = expand_poly(&ring, "30*x^2 - 1", &mut ctx);
    let prim = to_primitive_integer_poly(&poly, direct_exact_divide, &mut ctx).unwrap();
    let err =
        select_good_prime(&prim.terms, "x", 3, FACTOR_MAX_PRIME_MODULUS, &mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().expect("limit details");
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(exceeded.allowed(), 3);
    assert_eq!(exceeded.amount(), LimitAmount::Required(4));

    // Cap = 4 reaches p = 7 (good prime) and returns best even though < 3 good primes were seen.
    let (field, _, factors) =
        select_good_prime(&prim.terms, "x", 4, FACTOR_MAX_PRIME_MODULUS, &mut ctx).unwrap();
    assert_eq!(field.modulus(), 7);
    assert!(!factors.is_empty());

    // Modulus cap below 7 rejects 30*x^2 - 1 with ResourceLimit(Work) and required > allowed.
    let err = select_good_prime(&prim.terms, "x", FACTOR_MAX_PRIMES, 5, &mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let mod_exceeded = err.exceeded().expect("modulus cap limit details");
    assert_eq!(mod_exceeded.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(mod_exceeded.allowed(), 5);
    assert_eq!(mod_exceeded.amount(), LimitAmount::Required(7));
}

#[test]
fn factorization_failure_distinguishes_internal_self_check_from_not_applicable() {
    let mut ctx = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. SelfCheck -> FaultKind::Internal (direct mapping and corrupted Hensel lift).
    let direct_err = FactorizationFailure::SelfCheck("corrupted recomposition")
        .into_settled::<()>()
        .unwrap_err();
    assert_eq!(direct_err.kind(), ErrorKind::Fault(FaultKind::Internal));

    let poly = expand_poly(&ring, "x^2 - 1", &mut ctx);
    let prim = to_primitive_integer_poly(&poly, direct_exact_divide, &mut ctx).unwrap();
    let (field, fp_ring, mod_factors) = select_good_prime(
        &prim.terms,
        "x",
        FACTOR_MAX_PRIMES,
        FACTOR_MAX_PRIME_MODULUS,
        &mut ctx,
    )
    .unwrap();
    let bound = landau_mignotte_bound(&prim.terms, &mut ctx).unwrap();
    let (mut lifted, modulus) = hensel_lift(
        &prim.terms,
        &field,
        &fp_ring,
        &mod_factors,
        &bound,
        &mut ctx,
    )
    .unwrap();
    // Corrupt the constant term of the first lifted factor so congruence fails.
    lifted[0][0].1 = lifted[0][0].1.add(&Integer::from(1_i64), &mut ctx).unwrap();
    let lc = &prim.terms.last().unwrap().1;
    let err =
        verify_hensel_congruence(&prim.terms, lc, &lifted, &modulus, "x", &mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));

    // 2. MethodAbandoned -> Ok(Settled::State(MathState::NotApplicable)).
    // x^5 - 2 is irreducible over Q, splits or is non-square-free mod 2, 3, 5, 7,
    // and first stays irreducible mod 11. With max_primes = 4, Rabin legitimately
    // abandons without finding a prime witness.
    let quintic = expand_poly(&ring, "x^5 - 2", &mut ctx);
    let settled =
        factor_univariate_with_limits(&ring, &quintic, 4, FACTOR_MAX_PRIME_MODULUS, &mut ctx)
            .expect("method abandonment settles rather than faulting");
    assert_eq!(settled.state(), Some(MathState::NotApplicable));

    // Under default limits (512 primes), x^5 - 2 succeeds via p = 11.
    let full = factor_univariate(&ring, &quintic, &mut ctx)
        .unwrap()
        .into_value()
        .unwrap();
    assert_eq!(full.factors().len(), 1);
    assert_eq!(full.factors()[0].factor().degree(), Some(5));
}

#[test]
fn berlekamp_matrix_reservation_returns_resource_limit_without_panic_and_zero_leak() {
    // Raise work and exponent limits, keep max_nodes tight so d^2 = 120^2 = 14400 > 8192.
    let limits = Limits::new()
        .with_max_work(5_000_000)
        .with_max_exponent(512)
        .with_max_nodes(8_192)
        .with_max_storage_bytes(262_144);
    let mut ctx = Context::new(limits, CancelFlag::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let poly = expand_poly(&ring, "x^120 + x + 1", &mut ctx);

    let err = factor_univariate(&ring, &poly, &mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().expect("resource limit details");
    assert!(
        exceeded.id() == &LimitId::Field(LimitField::Nodes)
            || exceeded.id() == &LimitId::Field(LimitField::StorageBytes),
        "unexpected limit id: {:?}",
        exceeded.id()
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
}

#[test]
fn independent_irreducibility_verifier_handles_degrees_one_through_five() {
    let mut ctx = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // Irreducible cases (degrees 1..=5), including depressed & non-depressed quartics.
    for src in [
        "x - 1/3",
        "x^2 + 1",
        "x^2 - 2",
        "x^3 - 2",
        "x^3 - 3*x + 1",
        "x^4 + 1",
        "x^4 - 10*x^2 + 1",
        "x^4 + x + 1",
        "x^4 + x^3 + 1",
        "x^4 + x^3 + x^2 + x + 1",
        "x^5 - x - 1",
        "x^5 - 2",
    ] {
        let p = expand_poly(&ring, src, &mut ctx);
        let status = verify_irreducible_up_to_five(
            &ring,
            &p,
            FACTOR_MAX_PRIMES,
            FACTOR_MAX_PRIME_MODULUS,
            &mut ctx,
        )
        .unwrap();
        assert_eq!(
            status,
            IndependentIrreducibility::Irreducible,
            "expected irreducible for {src}"
        );
    }

    // Reducible cases (degrees 2..=4, including non-dyadic rational root 1/3,
    // Sophie Germain x^4 + 4, biquadratic (x^2+2)(x^2+3), minus_cand biquadratic
    // x^4 - 3*x^2 + 1 = (x^2 + x - 1)*(x^2 - x - 1), and q != 0 quartic
    // (x^2+x+1)*(x^2-x+2)).
    for src in [
        "(x - 1/3)*(x + 1/5)",
        "(x - 1/3)*(x^2 + 1)",
        "x^4 + 4",
        "(x^2 + 2)*(x^2 + 3)",
        "x^4 - 3*x^2 + 1",
        "(x^2 + x + 1)*(x^2 - x + 2)",
        "(x^2 + 2*x + 2)*(x^2 + 3*x + 5)",
        "x^4 - 2*x^3 + 3*x^2 - 2*x + 2",
        "(x - 2/7)*(x^4 + x + 1)",
    ] {
        let p = expand_poly(&ring, src, &mut ctx);
        let status = verify_irreducible_up_to_five(
            &ring,
            &p,
            FACTOR_MAX_PRIMES,
            FACTOR_MAX_PRIME_MODULUS,
            &mut ctx,
        )
        .unwrap();
        assert_eq!(
            status,
            IndependentIrreducibility::Reducible,
            "expected reducible for {src}"
        );
    }

    // A 2 + 3 reducible quintic has no rational roots and never has an
    // irreducible mod-p reduction; verify_quintic must abandon rather than
    // certify Irreducible.
    let reducible_quintic = expand_poly(&ring, "(x^2 + 1)*(x^3 - 2)", &mut ctx);
    let quintic_status = verify_irreducible_up_to_five(
        &ring,
        &reducible_quintic,
        8,
        FACTOR_MAX_PRIME_MODULUS,
        &mut ctx,
    )
    .unwrap();
    assert_eq!(quintic_status, IndependentIrreducibility::Abandoned);
}

#[test]
fn swinnerton_dyer_polynomials_do_not_panic_under_default_limits() {
    let cases: &[(&str, usize, bool)] = &[
        ("x^4 + 1", 1, true),
        ("x^4 - 10*x^2 + 1", 1, true),
        ("x^8 - 40*x^6 + 352*x^4 - 960*x^2 + 576", 1, true),
        ("x^6 - 12*x^4 + 21*x^2 - 2", 2, true),
        (
            "x^16 - 136*x^14 + 6476*x^12 - 141912*x^10 + 1513334*x^8 - 7453176*x^6 + 13950764*x^4 - 5596840*x^2 + 46225",
            1,
            false,
        ),
    ];

    for &(src, expected_count, must_succeed) in cases {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
        let poly = expand_poly(&ring, src, &mut ctx);
        match factor_univariate(&ring, &poly, &mut ctx) {
            Ok(Settled::Value(fac)) => {
                assert_eq!(
                    fac.factors().len(),
                    expected_count,
                    "factor count for {src}"
                );
                let recomposed = fac.recompose(&ring, &mut ctx).unwrap();
                assert_eq!(recomposed.degrees(), poly.degrees());
                assert_eq!(recomposed.coefficients(), poly.coefficients());
            }
            Ok(Settled::State(state)) => {
                panic!("unexpected settled state on {src}: {state:?}");
            }
            Err(err) if !must_succeed => {
                assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            }
            Err(err) => panic!("unexpected failure on {src}: {err}"),
        }
        assert_eq!(ctx.retained(), Storage::ZERO);
    }
}

#[test]
fn factor_univariate_exercises_prime_field_elimination_and_residue_ring() {
    foundation_counters::reset();
    let mut ctx = default_ctx();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let poly = expand_poly(&ring, "(2*x + 1)^2*(3*x - 2)^3*(x^4 - 1)", &mut ctx);
    let fac = factor_univariate(&ring, &poly, &mut ctx)
        .unwrap()
        .into_value()
        .unwrap();
    let (prime_calls, elim_calls, res_calls) = foundation_counters::counts();
    assert!(prime_calls > 0, "expected PrimeField calls");
    assert!(elim_calls > 0, "expected elimination skeleton calls");
    assert!(res_calls > 0, "expected ResidueRing calls");

    assert_eq!(fac.leading(), &Rational::from(108_i64));
    assert_eq!(fac.factors().len(), 5);
    assert_eq!(
        fac.format_display(&mut ctx).unwrap(),
        "108*(-1 + x)*(-2/3 + x)^3*(1/2 + x)^2*(1 + x)*(1 + x^2)"
    );
    let recomposed = fac.recompose(&ring, &mut ctx).unwrap();
    assert_eq!(recomposed.degrees(), poly.degrees());
    assert_eq!(recomposed.coefficients(), poly.coefficients());
}

#[test]
fn berlekamp_direct_mod_p_splits_known_polynomials() {
    let mut ctx = default_ctx();

    // p = 3: x^2 - 1 = (x - 1)(x + 1) and degree-1 base case x + 1.
    let field3 = PrimeField::new(3, &mut ctx).unwrap();
    let fp3_ring = PolynomialRing::new(field3, "x", &mut ctx).unwrap();
    let x3 = fp3_ring.generator(&mut ctx).unwrap();
    let one3 = fp3_ring.one(&mut ctx).unwrap();
    let lin3 = fp3_ring.add(&x3, &one3, &mut ctx).unwrap();
    let lin_factors = berlekamp_factor_mod_p(&field3, &fp3_ring, &lin3, &mut ctx).unwrap();
    assert_eq!(lin_factors.len(), 1);
    assert_eq!(lin_factors[0].degree(), Some(1));

    let x2 = fp3_ring.power(&x3, 2, &mut ctx).unwrap();
    let f3 = fp3_ring.subtract(&x2, &one3, &mut ctx).unwrap();
    let factors3 = berlekamp_factor_mod_p(&field3, &fp3_ring, &f3, &mut ctx).unwrap();
    assert_eq!(factors3.len(), 2);

    // p = 2: x^3 + 1 = (x + 1)(x^2 + x + 1) in F_2[x].
    let field2 = PrimeField::new(2, &mut ctx).unwrap();
    let fp2_ring = PolynomialRing::new(field2, "x", &mut ctx).unwrap();
    let x2_gen = fp2_ring.generator(&mut ctx).unwrap();
    let one2 = fp2_ring.one(&mut ctx).unwrap();
    let x2_cubed = fp2_ring.power(&x2_gen, 3, &mut ctx).unwrap();
    let f2 = fp2_ring.add(&x2_cubed, &one2, &mut ctx).unwrap();
    let factors2 = berlekamp_factor_mod_p(&field2, &fp2_ring, &f2, &mut ctx).unwrap();
    assert_eq!(factors2.len(), 2);
    assert_eq!(factors2[0].degree(), Some(1));
    assert_eq!(factors2[1].degree(), Some(2));

    // p = 5: x^5 - x splits completely into 5 linear factors over F_5[x].
    let field5 = PrimeField::new(5, &mut ctx).unwrap();
    let fp5_ring = PolynomialRing::new(field5, "x", &mut ctx).unwrap();
    let x5 = fp5_ring.generator(&mut ctx).unwrap();
    let x5_pow = fp5_ring.power(&x5, 5, &mut ctx).unwrap();
    let f5 = fp5_ring.subtract(&x5_pow, &x5, &mut ctx).unwrap();
    let factors5 = berlekamp_factor_mod_p(&field5, &fp5_ring, &f5, &mut ctx).unwrap();
    assert_eq!(factors5.len(), 5);
    for factor in &factors5 {
        assert_eq!(factor.degree(), Some(1));
    }
}

#[test]
fn factor_max_primes_cap_exceeded_returns_resource_limit() {
    use crate::algebra::primes::AscendingPrimes;

    // Multiply the first FACTOR_MAX_PRIMES = 512 primes into the leading
    // coefficient of lc * x^2 - 1 so every candidate prime up to the cap
    // divides the leading coefficient and no good prime is found.
    let limits = Limits::new()
        .with_max_work(5_000_000)
        .with_max_integer_bits(16_384);
    let mut ctx = Context::new(limits, CancelFlag::new());
    let mut primes = AscendingPrimes::new();
    let mut lc = Integer::from(1_i64);
    for _ in 0..FACTOR_MAX_PRIMES {
        let p = primes.next_prime().expect("first 512 primes exist");
        lc = lc.multiply(&Integer::from(u64::from(p)), &mut ctx).unwrap();
    }
    let prim_terms = vec![(0_u64, Integer::from(-1_i64)), (2_u64, lc)];

    let err = select_good_prime(
        &prim_terms,
        "x",
        FACTOR_MAX_PRIMES,
        FACTOR_MAX_PRIME_MODULUS,
        &mut ctx,
    )
    .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().expect("structured limit details");
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(exceeded.allowed(), FACTOR_MAX_PRIMES);
    assert_eq!(ctx.retained(), Storage::ZERO);
}
