//! Unit tests for rational univariate polynomial algebra.

use std::cell::Cell;

use super::compose::compose;
use super::gcd::{
    DirectFoundations, GcdFoundations, MULTIMODULAR_GCD_MAX_PRIMES, multimodular_gcd,
    multimodular_gcd_with_limit_and_foundations,
};
use super::primes::AscendingPrimes;
use super::resultant::{discriminant, subresultant_resultant};
use super::squarefree::yun_squarefree;
use super::{factor_univariate, multivariate_divide};
use crate::coefficient::{
    Integers, MapResult, PrimeField, RationalReduction, Rationals, RingQuotient,
};
use crate::context::{CancelFlag, Storage, StorageCost};
use crate::multivariate::{MonomialOrder, MultivariateRing};
use crate::number::{Congruence, CrtResult, Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, ErrorKind, LimitAmount, LimitField, LimitId, Limits, Result, parse};

fn ctx(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn poly(
    ring: &PolynomialRing<Rationals>,
    src: &str,
    context: &mut Context,
) -> Polynomial<Rationals> {
    let term = parse(src, context).unwrap();
    ring.expand(&term, context).unwrap()
}

fn assert_poly_eq(left: &Polynomial<Rationals>, right: &Polynomial<Rationals>) {
    assert_eq!(left.degrees(), right.degrees());
    assert_eq!(left.coefficients(), right.coefficients());
}

struct CountingFoundations {
    exact_divide_calls: Cell<usize>,
    crt_calls: Cell<usize>,
    map_calls: Cell<usize>,
    not_in_domain_skips: Cell<usize>,
    prime_gcd_calls: Cell<usize>,
    primes_attempted: Cell<usize>,
}

impl CountingFoundations {
    fn new() -> Self {
        Self {
            exact_divide_calls: Cell::new(0),
            crt_calls: Cell::new(0),
            map_calls: Cell::new(0),
            not_in_domain_skips: Cell::new(0),
            prime_gcd_calls: Cell::new(0),
            primes_attempted: Cell::new(0),
        }
    }
}

impl GcdFoundations for CountingFoundations {
    fn exact_divide_integer(
        &self,
        ring: &Integers,
        a: &Integer,
        b: &Integer,
        context: &mut Context,
    ) -> Result<RingQuotient<Integer>> {
        self.exact_divide_calls
            .set(self.exact_divide_calls.get() + 1);
        DirectFoundations.exact_divide_integer(ring, a, b, context)
    }

    fn crt(&self, congruences: &[Congruence], context: &mut Context) -> Result<CrtResult> {
        self.crt_calls.set(self.crt_calls.get() + 1);
        DirectFoundations.crt(congruences, context)
    }

    fn map_rational_poly(
        &self,
        ring: &PolynomialRing<PrimeField>,
        map: &RationalReduction,
        poly: &Polynomial<Rationals>,
        context: &mut Context,
    ) -> Result<MapResult<Polynomial<PrimeField>>> {
        self.map_calls.set(self.map_calls.get() + 1);
        let result = DirectFoundations.map_rational_poly(ring, map, poly, context)?;
        if matches!(result, MapResult::NotInDomain) {
            self.not_in_domain_skips
                .set(self.not_in_domain_skips.get() + 1);
        }
        Ok(result)
    }

    fn prime_field_gcd(
        &self,
        ring: &PolynomialRing<PrimeField>,
        left: &Polynomial<PrimeField>,
        right: &Polynomial<PrimeField>,
        context: &mut Context,
    ) -> Result<Polynomial<PrimeField>> {
        self.prime_gcd_calls.set(self.prime_gcd_calls.get() + 1);
        self.primes_attempted.set(self.primes_attempted.get() + 1);
        DirectFoundations.prime_field_gcd(ring, left, right, context)
    }
}

/// Independent Sylvester matrix determinant over Q via Gaussian elimination.
fn sylvester_determinant(
    f: &Polynomial<Rationals>,
    g: &Polynomial<Rationals>,
    context: &mut Context,
) -> Rational {
    let Some(m) = f.degree() else {
        return Rational::from(0_i64);
    };
    let Some(n) = g.degree() else {
        return Rational::from(0_i64);
    };
    if m == 0 && n == 0 {
        return Rational::from(1_i64);
    }
    let m = usize::try_from(m).unwrap();
    let n = usize::try_from(n).unwrap();
    let size = m + n;
    let mut matrix = vec![vec![Rational::from(0_i64); size]; size];

    let coeff_at = |p: &Polynomial<Rationals>, deg: usize| -> Rational {
        for (&d, c) in p.degrees().iter().zip(p.coefficients()) {
            if d == deg as u64 {
                return c.clone();
            }
        }
        Rational::from(0_i64)
    };

    for (row, matrix_row) in matrix.iter_mut().enumerate().take(n) {
        for col_deg in 0..=m {
            let col = row + (m - col_deg);
            matrix_row[col] = coeff_at(f, col_deg);
        }
    }
    for (row, matrix_row) in matrix[n..n + m].iter_mut().enumerate() {
        for col_deg in 0..=n {
            let col = row + (n - col_deg);
            matrix_row[col] = coeff_at(g, col_deg);
        }
    }

    let mut det = Rational::from(1_i64);
    for pivot in 0..size {
        let mut swap_row = None;
        for (row, matrix_row) in matrix.iter().enumerate().take(size).skip(pivot) {
            if !matrix_row[pivot].is_zero() {
                swap_row = Some(row);
                break;
            }
        }
        let Some(swap_row) = swap_row else {
            return Rational::from(0_i64);
        };
        if swap_row != pivot {
            matrix.swap(swap_row, pivot);
            det = det.negate(context).unwrap();
        }
        let pivot_val = matrix[pivot][pivot].clone();
        det = det.multiply(&pivot_val, context).unwrap();
        let (upper, lower) = matrix.split_at_mut(pivot + 1);
        let pivot_row = &upper[pivot];
        for matrix_row in lower {
            if matrix_row[pivot].is_zero() {
                continue;
            }
            let factor = matrix_row[pivot].divide(&pivot_val, context).unwrap();
            for (cell, pivot_cell) in matrix_row[pivot..size]
                .iter_mut()
                .zip(&pivot_row[pivot..size])
            {
                let prod = factor.multiply(pivot_cell, context).unwrap();
                *cell = cell.subtract(&prod, context).unwrap();
            }
        }
    }
    det
}

#[test]
fn ascending_primes_produces_exact_sequence() {
    let mut generator = AscendingPrimes::new();
    let mut primes = Vec::new();
    for _ in 0..512 {
        primes.push(generator.next_prime().unwrap());
    }
    assert_eq!(&primes[..12], &[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]);
    assert_eq!(primes[511], 3671);
}

#[test]
fn gcd_handles_zero_and_constant_cases() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let zero = ring.zero(&mut c).unwrap();
    let one = ring.one(&mut c).unwrap();
    let two_x_plus_one = poly(&ring, "2*x + 1", &mut c);
    let monic = ring.monic(&two_x_plus_one, &mut c).unwrap();
    let five = poly(&ring, "5", &mut c);

    assert_poly_eq(
        &multimodular_gcd(&ring, &zero, &zero, &mut c).unwrap(),
        &zero,
    );
    assert_poly_eq(
        &multimodular_gcd(&ring, &two_x_plus_one, &zero, &mut c).unwrap(),
        &monic,
    );
    assert_poly_eq(
        &multimodular_gcd(&ring, &zero, &two_x_plus_one, &mut c).unwrap(),
        &monic,
    );
    assert_poly_eq(
        &multimodular_gcd(&ring, &five, &two_x_plus_one, &mut c).unwrap(),
        &one,
    );
    assert_poly_eq(
        &multimodular_gcd(&ring, &two_x_plus_one, &five, &mut c).unwrap(),
        &one,
    );
}

#[test]
fn deterministic_prime_sequence_handles_unlucky_primes_within_bound() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let cases = [
        ("1/30*x^2 - 1/30", "x - 1", "x - 1"),
        ("(210*x + 1)*(x + 1)", "(210*x + 1)*(x + 2)", "x + 1/210"),
        ("x^2 - 1", "x^2 + 29", "1"),
        ("(x - 1)*(x^2 + 1)", "(x - 1)*(x^2 + 211)", "x - 1"),
        ("(x - 1)*(x^2 + 2)", "(x - 1)*(x^2 + 17)", "x - 1"),
        (
            "(x + 1)*(1000003*x - 999983)",
            "(x + 2)*(1000003*x - 999983)",
            "x - 999983/1000003",
        ),
        ("(x + 1)*(x^2 + 1)", "(x + 1)*(x^2 + 6469693231)", "x + 1"),
        (
            "(210*x - 10007)*(x^2 + 1)",
            "(210*x - 10007)*(x^2 + 3)",
            "x - 10007/210",
        ),
        ("x^2 + x + 1", "x^2 + x + 3", "1"),
        (
            "1/6*(x^3 - 7919*x + 1)*(x^2 + 1)",
            "1/10*(x^3 - 7919*x + 1)*(x^2 + 11)",
            "x^3 - 7919*x + 1",
        ),
    ];

    for (f_src, g_src, expected_src) in cases {
        let f = poly(&ring, f_src, &mut c);
        let g = poly(&ring, g_src, &mut c);
        let expected = poly(&ring, expected_src, &mut c);
        let actual = multimodular_gcd(&ring, &f, &g, &mut c).unwrap();
        assert_poly_eq(&actual, &expected);
        let euclid = ring.gcd(&f, &g, &mut c).unwrap();
        assert_poly_eq(&actual, &euclid);
    }
}

#[test]
fn gcd_prime_bound_exceeded_stops_without_random_or_rat_recon() {
    assert_eq!(MULTIMODULAR_GCD_MAX_PRIMES, 512);

    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let f = poly(&ring, "(x + 1)*(x^2 + 1)", &mut c);
    let g = poly(&ring, "(x + 1)*(x^2 + 6469693231)", &mut c);

    // The first 10 primes (2..=29) are all unlucky here; cap = 5 must fail deterministically
    // without falling back to random primes or rational reconstruction.
    let foundations = CountingFoundations::new();
    let err = multimodular_gcd_with_limit_and_foundations(&ring, &f, &g, 5, &foundations, &mut c)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(exceeded.allowed(), 5);
    assert_eq!(exceeded.amount(), LimitAmount::Required(6));
    assert_eq!(foundations.primes_attempted.get(), 5);

    // Repeating with the same cap produces the exact same error and work count.
    let mut c2 = ctx(Limits::new());
    let ring2 = PolynomialRing::new(Rationals, "x", &mut c2).unwrap();
    let f2 = poly(&ring2, "(x + 1)*(x^2 + 1)", &mut c2);
    let g2 = poly(&ring2, "(x + 1)*(x^2 + 6469693231)", &mut c2);
    let err2 = multimodular_gcd_with_limit_and_foundations(
        &ring2,
        &f2,
        &g2,
        5,
        &DirectFoundations,
        &mut c2,
    )
    .unwrap_err();
    assert_eq!(err2.kind(), ErrorKind::ResourceLimit);
    assert_eq!(c.work_used(), c2.work_used());

    // A single-prime cap on a multi-prime CRT problem also stops at cap = 1 without
    // falling back to rational reconstruction.
    let f_crt = poly(&ring, "(x + 1)*(1000003*x - 999983)", &mut c);
    let g_crt = poly(&ring, "(x + 2)*(1000003*x - 999983)", &mut c);
    let err_crt = multimodular_gcd_with_limit_and_foundations(
        &ring,
        &f_crt,
        &g_crt,
        1,
        &DirectFoundations,
        &mut c,
    )
    .unwrap_err();
    assert_eq!(err_crt.kind(), ErrorKind::ResourceLimit);
    let exceeded_crt = err_crt.exceeded().unwrap();
    assert_eq!(exceeded_crt.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(exceeded_crt.allowed(), 1);
    assert_eq!(exceeded_crt.amount(), LimitAmount::Required(2));
}

#[test]
fn gcd_calls_integers_crt_rational_reduction_and_shared_gcd() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();

    // Case 1: leading GCD divides small primes and requires multi-prime symmetric CRT.
    let f1 = poly(&ring, "1/6*(210*x - 10007)*(x^2 + 1)", &mut c);
    let g1 = poly(&ring, "1/10*(210*x - 10007)*(x^2 + 3)", &mut c);
    let expected1 = poly(&ring, "x - 10007/210", &mut c);

    let foundations1 = CountingFoundations::new();
    let actual1 = multimodular_gcd_with_limit_and_foundations(
        &ring,
        &f1,
        &g1,
        MULTIMODULAR_GCD_MAX_PRIMES,
        &foundations1,
        &mut c,
    )
    .unwrap();
    assert_poly_eq(&actual1, &expected1);
    assert!(foundations1.exact_divide_calls.get() > 0);
    assert!(foundations1.crt_calls.get() > 0);
    assert!(foundations1.map_calls.get() > 0);
    assert!(foundations1.prime_gcd_calls.get() > 0);
    assert!(foundations1.primes_attempted.get() <= MULTIMODULAR_GCD_MAX_PRIMES as usize);

    // Case 2: rational denominators trigger NotInDomain skips in map_rational_poly,
    // while still exercising exact division, CRT, and prime-field GCD.
    let f2 = poly(&ring, "1/6*(x^3 - 7919*x + 1)*(x^2 + 1)", &mut c);
    let g2 = poly(&ring, "1/10*(x^3 - 7919*x + 1)*(x^2 + 11)", &mut c);
    let expected2 = poly(&ring, "x^3 - 7919*x + 1", &mut c);

    let foundations2 = CountingFoundations::new();
    let actual2 = multimodular_gcd_with_limit_and_foundations(
        &ring,
        &f2,
        &g2,
        MULTIMODULAR_GCD_MAX_PRIMES,
        &foundations2,
        &mut c,
    )
    .unwrap();
    assert_poly_eq(&actual2, &expected2);
    assert_poly_eq(
        &multimodular_gcd(&ring, &f2, &g2, &mut c).unwrap(),
        &expected2,
    );
    assert!(foundations2.exact_divide_calls.get() > 0);
    assert!(foundations2.crt_calls.get() > 0);
    assert!(foundations2.map_calls.get() > 0);
    assert!(foundations2.not_in_domain_skips.get() > 0);
    assert!(foundations2.prime_gcd_calls.get() > 0);
    assert!(foundations2.primes_attempted.get() <= MULTIMODULAR_GCD_MAX_PRIMES as usize);
}

#[test]
fn sparse_multimodular_gcd_across_two_to_the_thirty_two() {
    let limits = Limits::new().with_max_exponent(10_000_000_000);
    let mut c = ctx(limits);
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let x = ring.generator(&mut c).unwrap();
    let one = ring.one(&mut c).unwrap();
    let x_high = ring.power(&x, 5_000_000_000, &mut c).unwrap();
    let f = ring.subtract(&x_high, &one, &mut c).unwrap();
    let g = ring
        .multiply(&f, &ring.add(&x, &one, &mut c).unwrap(), &mut c)
        .unwrap();

    let actual = multimodular_gcd(&ring, &f, &g, &mut c).unwrap();
    assert_poly_eq(&actual, &f);
}

#[test]
fn subresultant_resultant_matches_sylvester_determinant_cases() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let pairs = [
        ("0", "x^2 + 1"),
        ("x^2 + 1", "0"),
        ("3", "5/2"),
        ("3", "2*x^3 - x + 1"),
        ("2*x^3 - x + 1", "3"),
        ("2*x + 3", "5*x - 7"),
        ("x^2 + 3*x - 1", "2*x^2 - x + 5"),
        ("2*x^3 - x + 1", "3*x^2 + 5*x - 2"),
        ("3*x^2 + 5*x - 2", "2*x^3 - x + 1"),
        ("x^3 + 1", "2*x^3 + x + 5"),
        ("2*x^4 + 3*x^2 + 1", "3*x^2 + 5"),
        ("x^6 + 2*x^4 + x^2 + 1", "2*x^4 + 3*x^2 + 5"),
        ("1/3*x^2 + 1/3", "2*x + 2"),
        ("(x - 2)*(x^2 + 1)", "(x - 2)*(3*x + 4)"),
        ("x^5 + 2*x^2 - 1", "3*x^3 + x + 4"),
    ];

    for (f_src, g_src) in pairs {
        let f = poly(&ring, f_src, &mut c);
        let g = poly(&ring, g_src, &mut c);
        let actual = subresultant_resultant(&ring, &f, &g, &mut c).unwrap();
        let expected = sylvester_determinant(&f, &g, &mut c);
        assert_eq!(actual, expected, "mismatch for ({f_src}, {g_src})");
    }
}

#[test]
fn subresultant_rejects_intermediate_growth_before_computing() {
    let limits = Limits::new().with_max_integer_bits(64);
    let mut c = ctx(limits);
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let f = poly(&ring, "1000000007*x^2 + 1000000009*x + 1000000021", &mut c);
    let g = poly(&ring, "1000000033*x^2 + 1000000087*x + 1000000093", &mut c);
    let err = subresultant_resultant(&ring, &f, &g, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );
    assert_eq!(c.retained().nodes, 0);
    assert_eq!(c.retained().bytes, 0);
}

#[test]
fn discriminant_and_compose_and_squarefree_work() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let ring_t = PolynomialRing::new(Rationals, "t", &mut c).unwrap();

    assert_eq!(
        discriminant(&ring, &poly(&ring, "0", &mut c), &mut c).unwrap(),
        Rational::from(0_i64)
    );
    assert_eq!(
        discriminant(&ring, &poly(&ring, "7", &mut c), &mut c).unwrap(),
        Rational::from(0_i64)
    );
    assert_eq!(
        discriminant(&ring, &poly(&ring, "5*x - 2", &mut c), &mut c).unwrap(),
        Rational::from(1_i64)
    );
    assert_eq!(
        discriminant(&ring_t, &poly(&ring_t, "3*t^2 + t + 1", &mut c), &mut c).unwrap(),
        Rational::from(-11_i64)
    );
    assert_eq!(
        discriminant(&ring, &poly(&ring, "(x - 1)^2*(x + 2)", &mut c), &mut c).unwrap(),
        Rational::from(0_i64)
    );

    let outer = poly(&ring, "2*x^3 - x + 1", &mut c);
    let inner = poly(&ring_t, "t + 2", &mut c);
    let composed = compose(&ring, &outer, &ring_t, &inner, &mut c).unwrap();
    let expected_composed = poly(&ring_t, "15 + 23*t + 12*t^2 + 2*t^3", &mut c);
    assert_poly_eq(&composed, &expected_composed);

    let sq_in = poly(&ring, "(2*x + 1)^2*(3*x - 2)^3", &mut c);
    let decomp = yun_squarefree(&ring, &sq_in, &mut c).unwrap();
    assert_eq!(decomp.variable(), "x");
    assert_eq!(decomp.leading(), &Rational::from(108_i64));
    assert_eq!(decomp.factors().len(), 2);
    assert_eq!(decomp.factors()[0].multiplicity(), 2);
    assert_eq!(decomp.factors()[1].multiplicity(), 3);
    assert_eq!(
        decomp.format_display(&mut c).unwrap(),
        "108*(1/2 + x)^2*(-2/3 + x)^3"
    );

    let zero_decomp = yun_squarefree(&ring, &ring.zero(&mut c).unwrap(), &mut c).unwrap();
    assert_eq!(zero_decomp.format_display(&mut c).unwrap(), "0");
    assert!(zero_decomp.factors().is_empty());

    let const_decomp = yun_squarefree(&ring, &poly(&ring, "-2/3", &mut c), &mut c).unwrap();
    assert_eq!(const_decomp.format_display(&mut c).unwrap(), "-2/3");
    assert!(const_decomp.factors().is_empty());

    let single_decomp = yun_squarefree(&ring, &poly(&ring, "x^2 + 1", &mut c), &mut c).unwrap();
    assert_eq!(single_decomp.format_display(&mut c).unwrap(), "1 + x^2");
}

#[test]
fn squarefree_format_display_respects_max_output_bytes() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let sq_in = poly(&ring, "(2*x + 1)^2*(3*x - 2)^3", &mut c);
    let decomp = yun_squarefree(&ring, &sq_in, &mut c).unwrap();

    let mut tight = ctx(Limits::new().with_max_output_bytes(10));
    let err = decomp.format_display(&mut tight).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );
}

/// Computes a result at exactly its storage cost as a value, and with one node
/// and one byte less, which must fail with the limit of that field.
fn assert_checks_cost<T: StorageCost + std::fmt::Debug>(
    expected: Storage,
    run: impl Fn(&mut Context) -> Result<T>,
) {
    let bounded = |nodes, bytes| {
        let limits = Limits::new()
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes);
        run(&mut ctx(limits))
    };
    let result = bounded(expected.nodes, expected.bytes).unwrap();
    assert_eq!(StorageCost::storage(&result), expected);
    let field = |error: Error| error.exceeded().map(|exceeded| exceeded.id().clone());
    assert_eq!(
        field(bounded(expected.nodes - 1, expected.bytes).unwrap_err()),
        Some(LimitId::Field(LimitField::Nodes))
    );
    assert_eq!(
        field(bounded(expected.nodes, expected.bytes - 1).unwrap_err()),
        Some(LimitId::Field(LimitField::StorageBytes))
    );
}

#[test]
fn constant_factorizations_and_divisions_check_the_cost_of_their_names() {
    let mut context = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "abc", &mut context).unwrap();
    // The number costs (1, 4) and (1, 5), and the name of the variable 3 bytes.
    for (constant, bytes) in [("0", 7), ("1", 8)] {
        let polynomial = poly(&ring, constant, &mut context);
        let expected = Storage::new(1, bytes);
        assert_checks_cost(expected, |context| {
            yun_squarefree(&ring, &polynomial, context)
        });
        assert_checks_cost(expected, |context| {
            let settled = factor_univariate(&ring, &polynomial, context)?;
            Ok(settled.into_value().unwrap())
        });
    }
    // Three names of 6 bytes, a zero quotient of (1, 4) and a zero remainder.
    let names = ["a", "bc", "def"];
    let ring = MultivariateRing::new(Rationals, &names, MonomialOrder::Lex, &mut context).unwrap();
    let zero = ring.zero(&mut context).unwrap();
    let one = ring.one(&mut context).unwrap();
    assert_checks_cost(Storage::new(5, 14), |context| {
        multivariate_divide(&ring, &zero, std::slice::from_ref(&one), context)
    });
}
