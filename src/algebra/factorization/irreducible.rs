//! Independent irreducibility verification for monic univariate polynomials
//! over $\mathbb{Q}$ of degree at most
//! [`INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE`](super::INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE)
//! (`5`), using methods completely independent of Berlekamp factorization and
//! Hensel lifting.

use std::cmp::Ordering;

use crate::algebra::compose;
use crate::algebra::primes::AscendingPrimes;
use crate::algebra::primitive::{direct_exact_divide, integer_power, to_primitive_integer_poly};
use crate::coefficient::{ExactDivision, Integers, PrimeField, Rationals, RingQuotient};
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::isolate_real_roots;
use crate::{Context, Result};

use super::FactorizationFailure;
use super::hensel::reduce_int_terms_to_fp;

/// Outcome of the independent irreducibility verifier for degree $\le 5$.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IndependentIrreducibility {
    /// Proved irreducible over $\mathbb{Q}$.
    Irreducible,
    /// Proved reducible over $\mathbb{Q}$.
    Reducible,
    /// Bounded verification method gave up without a proof (for example,
    /// degree-5 Rabin prime search reached its prime cap).
    Abandoned,
}

/// Independently verifies irreducibility over $\mathbb{Q}$ for a monic
/// polynomial `poly` of degree $1 \le d \le 5$:
///
/// - $d = 1$: always irreducible;
/// - $d \in \{2, 3\}$: zero rational roots via `isolate_real_roots` + exact
///   denominator refinement;
/// - $d = 4$: zero rational roots plus exact depressed quartic
///   $y^4 + p y^2 + q y + r$ quadratic-factorization test (discriminant/square
///   test when $q = 0$, resolvent cubic positive-square-root test when
///   $q \ne 0$);
/// - $d = 5$: zero rational roots plus Rabin irreducibility test modulo
///   ascending good primes bounded by `max_primes` and `max_prime_modulus`.
pub(crate) fn verify_irreducible_up_to_five(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<IndependentIrreducibility> {
    let degree = match poly.degree() {
        Some(deg) => deg,
        None => return Ok(IndependentIrreducibility::Reducible),
    };
    match degree {
        0 => Ok(IndependentIrreducibility::Reducible),
        1 => Ok(IndependentIrreducibility::Irreducible),
        2 | 3 => {
            if find_rational_roots(ring, poly, context)?.is_empty() {
                Ok(IndependentIrreducibility::Irreducible)
            } else {
                Ok(IndependentIrreducibility::Reducible)
            }
        }
        4 => verify_quartic(ring, poly, context),
        5 => verify_quintic(ring, poly, max_primes, max_prime_modulus, context),
        _ => Ok(IndependentIrreducibility::Abandoned),
    }
}

/// Independent irreducibility decision for a monic degree-4 polynomial over
/// $\mathbb{Q}$.
fn verify_quartic(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<IndependentIrreducibility> {
    if !find_rational_roots(ring, poly, context)?.is_empty() {
        return Ok(IndependentIrreducibility::Reducible);
    }

    // Depress g(x) = x^4 + a*x^3 + ... via x = y - a/4 -> y^4 + p*y^2 + q*y + r.
    let a = coeff_at(poly, 3);
    let depressed = if a.is_zero() {
        poly.clone()
    } else {
        let shift = a.divide(&Rational::from(-4_i64), context)?;
        let y = ring.generator(context)?;
        let shift_poly = ring.constant(&shift, context)?;
        let inner = ring.add(&y, &shift_poly, context)?;
        compose(ring, poly, ring, &inner, context)?
    };
    if !coeff_at(&depressed, 3).is_zero() {
        return Err(
            FactorizationFailure::SelfCheck("depressed quartic has nonzero cubic term")
                .into_internal_error(),
        );
    }
    let p = coeff_at(&depressed, 2);
    let q = coeff_at(&depressed, 1);
    let r = coeff_at(&depressed, 0);

    let p_sq = p.multiply(&p, context)?;
    let four_r = r.multiply(&Rational::from(4_i64), context)?;
    let disc = p_sq.subtract(&four_r, context)?;

    if q.is_zero() {
        // Biquadratic y^4 + p*y^2 + r factors into two quadratics over Q iff
        // p^2 - 4*r is a rational square, OR r = t^2 (t >= 0) and either
        // 2*t - p or -2*t - p is a rational square.
        if exact_rational_sqrt(&disc, context)?.is_some() {
            return Ok(IndependentIrreducibility::Reducible);
        }
        if let Some(t) = exact_rational_sqrt(&r, context)? {
            let two_t = t.multiply(&Rational::from(2_i64), context)?;
            let plus_cand = two_t.subtract(&p, context)?;
            if exact_rational_sqrt(&plus_cand, context)?.is_some() {
                return Ok(IndependentIrreducibility::Reducible);
            }
            let neg_two_t = two_t.negate(context)?;
            let minus_cand = neg_two_t.subtract(&p, context)?;
            if exact_rational_sqrt(&minus_cand, context)?.is_some() {
                return Ok(IndependentIrreducibility::Reducible);
            }
        }
        return Ok(IndependentIrreducibility::Irreducible);
    }

    // When q != 0 and there are no rational roots, the quartic splits into two
    // quadratics over Q iff the resolvent cubic
    // R(z) = z^3 + 2*p*z^2 + (p^2 - 4*r)*z - q^2
    // has a positive rational root z that is a rational square.
    let two_p = p.multiply(&Rational::from(2_i64), context)?;
    let neg_q_sq = q.multiply(&q, context)?.negate(context)?;

    let z = ring.generator(context)?;
    let z2 = ring.power(&z, 2, context)?;
    let z3 = ring.power(&z, 3, context)?;
    let term2 = ring.multiply(&ring.constant(&two_p, context)?, &z2, context)?;
    let term1 = ring.multiply(&ring.constant(&disc, context)?, &z, context)?;
    let term0 = ring.constant(&neg_q_sq, context)?;
    let sum32 = ring.add(&z3, &term2, context)?;
    let sum321 = ring.add(&sum32, &term1, context)?;
    let resolvent = ring.add(&sum321, &term0, context)?;

    let roots = find_rational_roots(ring, &resolvent, context)?;
    for root in &roots {
        if root.is_positive() && exact_rational_sqrt(root, context)?.is_some() {
            return Ok(IndependentIrreducibility::Reducible);
        }
    }
    Ok(IndependentIrreducibility::Irreducible)
}

/// Independent irreducibility check for a monic degree-5 polynomial over
/// $\mathbb{Q}$: zero rational roots plus Rabin's irreducibility criterion
/// modulo ascending good primes bounded by `max_primes` and
/// `max_prime_modulus`.
fn verify_quintic(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<IndependentIrreducibility> {
    if !find_rational_roots(ring, poly, context)?.is_empty() {
        return Ok(IndependentIrreducibility::Reducible);
    }

    let prim = to_primitive_integer_poly(poly, direct_exact_divide, context)?;
    let lc = match prim.terms.last() {
        Some((_, c)) => c,
        None => {
            return Err(FactorizationFailure::SelfCheck(
                "quintic verifier received zero polynomial",
            )
            .into_internal_error());
        }
    };

    let mut primes = AscendingPrimes::new();
    let mut primes_tried = 0_u64;

    loop {
        if primes_tried >= max_primes {
            return Ok(IndependentIrreducibility::Abandoned);
        }
        let prime = match primes.next_prime() {
            Some(p) if p <= max_prime_modulus => p,
            _ => return Ok(IndependentIrreducibility::Abandoned),
        };
        primes_tried = primes_tried.saturating_add(1);
        context.charge(1)?;

        let prime_int = Integer::from(u64::from(prime));
        if matches!(
            Integers.exact_divide(lc, &prime_int, context)?,
            RingQuotient::Quotient(_)
        ) {
            continue;
        }

        let field = PrimeField::new(prime, context)?;
        let fp_ring = PolynomialRing::new(field, ring.variable(), context)?;
        let f_p = reduce_int_terms_to_fp(&prim.terms, &field, &fp_ring, context)?;
        if f_p.degree() != Some(5) {
            continue;
        }
        let g_p = fp_ring.monic(&f_p, context)?;

        if rabin_irreducible_degree_five(&fp_ring, &g_p, u64::from(prime), context)? {
            return Ok(IndependentIrreducibility::Irreducible);
        }
    }
}

/// Rabin irreducibility test for a monic degree-5 polynomial `g` over
/// $\mathbb{F}_p[x]$: checks $\gcd(x^{p^k} - x, g) = 1$ for $k = 1, 2$ and
/// $x^{p^5} \equiv x \pmod{g}$.
fn rabin_irreducible_degree_five(
    fp_ring: &PolynomialRing<PrimeField>,
    g: &Polynomial<PrimeField>,
    p: u64,
    context: &mut Context,
) -> Result<bool> {
    let x = fp_ring.generator(context)?;

    // k = 1: x^p mod g
    let mut cur = fp_ring.power_mod(&x, p, g, context)?;
    let diff1 = fp_ring.subtract(&cur, &x, context)?;
    if fp_ring.gcd(&diff1, g, context)?.degree() != Some(0) {
        return Ok(false);
    }

    // k = 2: x^{p^2} mod g
    cur = fp_ring.power_mod(&cur, p, g, context)?;
    let diff2 = fp_ring.subtract(&cur, &x, context)?;
    if fp_ring.gcd(&diff2, g, context)?.degree() != Some(0) {
        return Ok(false);
    }

    // k = 3, 4, 5: x^{p^5} mod g
    let mut step = 0_u8;
    while step < 3 {
        cur = fp_ring.power_mod(&cur, p, g, context)?;
        step += 1;
    }

    let diff5 = fp_ring.subtract(&cur, &x, context)?;
    Ok(diff5.is_zero())
}

/// Finds all distinct rational roots of a nonconstant polynomial `poly` in
/// `ring` using [`isolate_real_roots`] and exact rational-root refinement to
/// width at most $1 / (2 a_d)$ where $a_d > 0$ is the leading coefficient of
/// the primitive integer form of `poly`.
pub(crate) fn find_rational_roots(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Vec<Rational>> {
    if poly.degree().unwrap_or(0) < 1 {
        return Ok(Vec::new());
    }
    let prim = to_primitive_integer_poly(poly, direct_exact_divide, context)?;
    let leading_int = match prim.terms.last() {
        Some((_, lc)) => lc.clone(),
        None => {
            return Err(FactorizationFailure::SelfCheck(
                "rational root search on zero primitive polynomial",
            )
            .into_internal_error());
        }
    };
    let two_a = leading_int.multiply(&Integer::from(2_i64), context)?;
    let max_width = Rational::new(Integer::from(1_i64), two_a, context)?;
    let a_rat = Rational::from(leading_int.clone());
    let one_int = Integer::from(1_i64);

    let isolated = isolate_real_roots(ring, poly, context)?;
    let mut rational_roots = Vec::new();

    for root in isolated.roots() {
        context.charge(1)?;
        if let Some(r) = root.rational() {
            if ring.evaluate(poly, r, context)?.is_zero() {
                rational_roots.push(r.clone());
            }
            continue;
        }
        let refined = root.refine(&max_width, context)?;
        if let Some(r) = refined.rational() {
            if ring.evaluate(poly, r, context)?.is_zero() {
                rational_roots.push(r.clone());
            }
            continue;
        }
        let (lower, upper) = refined.interval();
        let scaled_l = lower.multiply(&a_rat, context)?;
        let scaled_u = upper.multiply(&a_rat, context)?;
        let floor_l = scaled_l
            .numerator()
            .divide_with_remainder(scaled_l.denominator(), context)?
            .quotient()
            .clone();
        let cand_num = floor_l.add(&one_int, context)?;
        let cand_scaled = Rational::from(cand_num.clone());
        if cand_scaled.compare(&scaled_u, context)? == Ordering::Less {
            let candidate = Rational::new(cand_num, leading_int.clone(), context)?;
            if ring.evaluate(poly, &candidate, context)?.is_zero() {
                rational_roots.push(candidate);
            }
        }
    }

    Ok(rational_roots)
}

/// Returns the exact nonnegative rational square root of `value` if `value` is
/// a rational square, or `None` otherwise.
fn exact_rational_sqrt(value: &Rational, context: &mut Context) -> Result<Option<Rational>> {
    if value.is_negative() {
        return Ok(None);
    }
    if value.is_zero() {
        return Ok(Some(Rational::from(0_i64)));
    }
    let Some(num_root) = exact_integer_sqrt(value.numerator(), context)? else {
        return Ok(None);
    };
    let Some(den_root) = exact_integer_sqrt(value.denominator(), context)? else {
        return Ok(None);
    };
    let root = Rational::new(num_root, den_root, context)?;
    Ok(Some(root))
}

/// Returns the exact nonnegative integer square root of a nonnegative integer
/// `n` via integer Newton iteration, or `None` if `n` is not a perfect square.
fn exact_integer_sqrt(n: &Integer, context: &mut Context) -> Result<Option<Integer>> {
    if n.is_negative() {
        return Ok(None);
    }
    if n.is_zero() {
        return Ok(Some(Integer::from(0_i64)));
    }
    let two = Integer::from(2_i64);
    let shift = n.bits().div_ceil(2);
    let mut x = integer_power(&two, shift, context)?;
    loop {
        context.charge(1)?;
        let q = n.divide_with_remainder(&x, context)?.quotient().clone();
        let sum = x.add(&q, context)?;
        let next = sum.divide_with_remainder(&two, context)?.quotient().clone();
        if next >= x {
            break;
        }
        x = next;
    }
    let sq = x.multiply(&x, context)?;
    if sq == *n { Ok(Some(x)) } else { Ok(None) }
}

/// Returns the coefficient of $x^{\text{degree}}$ in `poly`, or `0` if absent.
fn coeff_at(poly: &Polynomial<Rationals>, degree: u64) -> Rational {
    let degs = poly.degrees();
    let coeffs = poly.coefficients();
    let mut idx = 0_usize;
    while idx < degs.len() {
        if degs[idx] == degree {
            return coeffs[idx].clone();
        }
        if degs[idx] > degree {
            break;
        }
        idx += 1;
    }
    Rational::from(0_i64)
}
