//! Landau–Mignotte coefficient bound and linear Hensel lifting over
//! [`ResidueRing`] ($\mathbb{Z}/p^k$).

use crate::algebra::primitive::{IntegerPolyTerms, integer_power};
use crate::coefficient::{
    CoefficientRing, ExactDivision, Integers, PrimeField, PrimeResidue, ResidueRing, RingQuotient,
};
use crate::number::Integer;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, LimitField, Result};

use super::FactorizationFailure;
use super::berlekamp::build_fp_poly;

/// Computes the strictly sound Landau–Mignotte bound
/// $B = 2^{\deg f} \sum_{i} \lvert a_i \rvert$ for any scaled factor
/// $\mathrm{lc}(f) \cdot \mathrm{monic}(g) \in \mathbb{Z}[x]$ of a primitive
/// integer polynomial $f$, pre-checking `max_integer_bits` before forming $B$.
pub(crate) fn landau_mignotte_bound(
    terms: &[(u64, Integer)],
    context: &mut Context,
) -> Result<Integer> {
    let degree = match terms.last() {
        Some((deg, _)) => *deg,
        None => {
            return Err(FactorizationFailure::SelfCheck(
                "landau-mignotte bound on zero polynomial",
            )
            .into_internal_error());
        }
    };
    let mut norm1 = Integer::from(0_i64);
    for (_, coeff) in terms {
        context.charge(1)?;
        let abs = coeff.absolute(context)?;
        norm1 = norm1.add(&abs, context)?;
    }
    // Pre-check bit growth of 2^degree * norm1 before computing the shift.
    let bound_bits = norm1.bits().checked_add(degree);
    context.check_bound_at(LimitField::IntegerBits, bound_bits, None)?;
    let two_pow_deg = integer_power(&Integer::from(2_i64), degree, context)?;
    norm1.multiply(&two_pow_deg, context)
}

/// Lifts a complete modular factorization
/// $\mathrm{lc}(f) \prod_i u_i(x) \equiv f(x) \pmod{p}$ linearly over
/// [`ResidueRing`] ($\mathbb{Z}/p^k$) until $p^k \gt 2 B$, then independently
/// verifies the final congruence modulo $p^k$.
///
/// Each returned lifted factor is stored as sparse `(degree, Integer)` terms in
/// strictly increasing degree with residues in $[0, p^k)$ and leading
/// coefficient `1`.
pub(crate) fn hensel_lift(
    input_terms: &[(u64, Integer)],
    field: &PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    mod_factors: &[Polynomial<PrimeField>],
    bound: &Integer,
    context: &mut Context,
) -> Result<(Vec<IntegerPolyTerms>, Integer)> {
    let (input_deg, leading) = match input_terms.last() {
        Some((deg, lc)) if *deg >= 2 => (*deg, lc),
        _ => {
            return Err(
                FactorizationFailure::SelfCheck("hensel input must have degree >= 2")
                    .into_internal_error(),
            );
        }
    };
    if mod_factors.len() < 2 {
        return Err(FactorizationFailure::SelfCheck(
            "hensel lift requires at least two modular factors",
        )
        .into_internal_error());
    }

    let leading_mod = field.from_integer(leading, context)?;
    if leading_mod.value() == 0 {
        return Err(
            FactorizationFailure::SelfCheck("hensel prime divides leading coefficient")
                .into_internal_error(),
        );
    }
    let f_mod_p = reduce_int_terms_to_fp(input_terms, field, fp_ring, context)?;
    let f_monic_p = fp_ring.monic(&f_mod_p, context)?;
    let lc_poly_p = fp_ring.constant(&leading_mod, context)?;

    // Precompute Bezout cofactors t_i in F_p[x] satisfying
    // t_i * (lc(f) * prod_{j != i} u_j) == 1 (mod u_i).
    let mut cofactors: Vec<Polynomial<PrimeField>> = Vec::with_capacity(mod_factors.len());
    let mut lifted: Vec<Vec<(u64, Integer)>> = Vec::with_capacity(mod_factors.len());

    for factor in mod_factors {
        context.charge(1)?;
        let div = fp_ring.divide_with_remainder(&f_monic_p, factor, context)?;
        if !div.remainder().is_zero() {
            return Err(FactorizationFailure::SelfCheck(
                "hensel cofactor division left nonzero remainder",
            )
            .into_internal_error());
        }
        let other = fp_ring.multiply(div.quotient(), &lc_poly_p, context)?;
        let bezout = fp_ring.extended_gcd(&other, factor, context)?;
        if bezout.gcd().degree() != Some(0) {
            return Err(
                FactorizationFailure::SelfCheck("hensel modular factors are not coprime")
                    .into_internal_error(),
            );
        }
        let inv = fp_ring.remainder(bezout.left(), factor, context)?;
        cofactors.push(inv);

        // Initialize lifted factor U_i = u_i with integer residues in [0, p).
        let degs = factor.degrees();
        let coeffs = factor.coefficients();
        let mut terms = Vec::with_capacity(degs.len());
        let mut idx = 0_usize;
        while idx < degs.len() {
            context.charge(1)?;
            terms.push((degs[idx], Integer::from(u64::from(coeffs[idx].value()))));
            idx += 1;
        }
        lifted.push(terms);
    }

    let two = Integer::from(2_i64);
    let threshold = bound.multiply(&two, context)?;
    let prime_int = Integer::from(u64::from(field.modulus()));
    let mut modulus = prime_int.clone();
    let variable = fp_ring.variable();

    // Verify initial mod-p congruence over Z/p.
    verify_hensel_congruence(input_terms, leading, &lifted, &modulus, variable, context)?;

    while modulus <= threshold {
        context.charge(1)?;
        let next = modulus.multiply(&prime_int, context)?;

        // Compute P(x) = lc(f) * prod_i U_i(x) in (Z/next)[x] using ResidueRing.
        let product = product_mod_residue_ring(leading, &lifted, &next, variable, context)?;

        // Compute E(x) = ((f(x) - P(x)) / modulus) mod p in F_p[x].
        let error_poly = compute_lift_error(
            input_terms,
            &product,
            input_deg,
            &modulus,
            field,
            fp_ring,
            context,
        )?;

        if !error_poly.is_zero() {
            let mut i = 0_usize;
            while i < mod_factors.len() {
                context.charge(1)?;
                let prod_err = fp_ring.multiply(&error_poly, &cofactors[i], context)?;
                let delta = fp_ring.remainder(&prod_err, &mod_factors[i], context)?;
                if !delta.is_zero() {
                    lifted[i] = add_scaled_fp_delta(&lifted[i], &delta, &modulus, context)?;
                }
                i += 1;
            }
        }

        modulus = next;
    }

    // Independent verification of the final lifted congruence modulo p^k.
    verify_hensel_congruence(input_terms, leading, &lifted, &modulus, variable, context)?;

    Ok((lifted, modulus))
}

/// Independently verifies that `leading * prod lifted_i == input (mod modulus)`
/// in `(Z/modulus)[x]` using [`ResidueRing`].
pub(crate) fn verify_hensel_congruence(
    input_terms: &[(u64, Integer)],
    leading: &Integer,
    lifted: &[Vec<(u64, Integer)>],
    modulus: &Integer,
    variable: &str,
    context: &mut Context,
) -> Result<()> {
    let product = product_mod_residue_ring(leading, lifted, modulus, variable, context)?;
    let res_ring = new_residue_ring(modulus, context)?;
    let poly_ring = PolynomialRing::new(res_ring, variable, context)?;
    let expected = build_residue_poly(&poly_ring, input_terms, context)?;
    if !residue_polys_equal(&product, &expected) {
        return Err(
            FactorizationFailure::SelfCheck("hensel congruence verification failed")
                .into_internal_error(),
        );
    }
    Ok(())
}

/// Constructs a [`ResidueRing`] for `modulus` and records the CR call counter
/// in test builds.
pub(crate) fn new_residue_ring(modulus: &Integer, context: &mut Context) -> Result<ResidueRing> {
    #[cfg(test)]
    let () = super::cr_counters::record_residue_ring();
    ResidueRing::new(modulus, context)
}

/// Computes `leading * prod factors_i` in `(Z/modulus)[x]` using
/// [`ResidueRing`] and [`PolynomialRing<ResidueRing>`].
pub(crate) fn product_mod_residue_ring(
    leading: &Integer,
    factors: &[Vec<(u64, Integer)>],
    modulus: &Integer,
    variable: &str,
    context: &mut Context,
) -> Result<Polynomial<ResidueRing>> {
    let res_ring = new_residue_ring(modulus, context)?;
    let poly_ring = PolynomialRing::new(res_ring, variable, context)?;
    let lc_res = poly_ring
        .coefficient_ring()
        .from_integer(leading, context)?;
    let mut acc = poly_ring.constant(&lc_res, context)?;
    for factor in factors {
        context.charge(1)?;
        let factor_poly = build_residue_poly(&poly_ring, factor, context)?;
        acc = poly_ring.multiply(&acc, &factor_poly, context)?;
    }
    Ok(acc)
}

/// Builds a `Polynomial<ResidueRing>` from sparse integer terms `(degree, coeff)`
/// in strictly increasing degree, reducing each coefficient through
/// `ResidueRing::from_integer`.
pub(crate) fn build_residue_poly(
    poly_ring: &PolynomialRing<ResidueRing>,
    terms: &[(u64, Integer)],
    context: &mut Context,
) -> Result<Polynomial<ResidueRing>> {
    let mut reduced: Vec<(u64, Integer)> = Vec::with_capacity(terms.len());
    for (deg, coeff) in terms {
        context.charge(1)?;
        let r = poly_ring.coefficient_ring().from_integer(coeff, context)?;
        if !r.is_zero() {
            reduced.push((*deg, r));
        }
    }
    if reduced.is_empty() {
        return poly_ring.zero(context);
    }
    let last_idx = reduced.len() - 1;
    let (top_deg, ref top_coeff) = reduced[last_idx];
    let mut acc = poly_ring.constant(top_coeff, context)?;
    if reduced.len() == 1 {
        if top_deg == 0 {
            return Ok(acc);
        }
        let x = poly_ring.generator(context)?;
        let x_pow = if top_deg == 1 {
            x
        } else {
            poly_ring.power(&x, top_deg, context)?
        };
        return poly_ring.multiply(&acc, &x_pow, context);
    }

    let x = poly_ring.generator(context)?;
    let mut prev_deg = top_deg;
    let mut idx = last_idx;
    while idx > 0 {
        idx -= 1;
        context.charge(1)?;
        let (deg, ref coeff) = reduced[idx];
        let gap = prev_deg - deg;
        let x_gap = if gap == 1 {
            x.clone()
        } else {
            poly_ring.power(&x, gap, context)?
        };
        acc = poly_ring.multiply(&acc, &x_gap, context)?;
        let term = poly_ring.constant(coeff, context)?;
        acc = poly_ring.add(&acc, &term, context)?;
        prev_deg = deg;
    }
    if prev_deg > 0 {
        context.charge(1)?;
        let x_gap = if prev_deg == 1 {
            x
        } else {
            poly_ring.power(&x, prev_deg, context)?
        };
        acc = poly_ring.multiply(&acc, &x_gap, context)?;
    }
    Ok(acc)
}

/// Computes `((input - product) / modulus) mod p` in `fp_ring`.
fn compute_lift_error(
    input_terms: &[(u64, Integer)],
    product: &Polynomial<ResidueRing>,
    input_deg: u64,
    modulus: &Integer,
    field: &PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    context: &mut Context,
) -> Result<Polynomial<PrimeField>> {
    let p_degs = product.degrees();
    let p_coeffs = product.coefficients();
    let zero = Integer::from(0_i64);
    let mut i_idx = 0_usize;
    let mut p_idx = 0_usize;
    let mut error_terms: Vec<(u64, PrimeResidue)> = Vec::new();

    while i_idx < input_terms.len() || p_idx < p_degs.len() {
        context.charge(1)?;
        let (deg, lhs, rhs) = match (input_terms.get(i_idx), p_degs.get(p_idx)) {
            (Some(&(id, ref ic)), Some(&pd)) => {
                if id < pd {
                    i_idx += 1;
                    (id, ic, &zero)
                } else if pd < id {
                    let pc = &p_coeffs[p_idx];
                    p_idx += 1;
                    (pd, &zero, pc)
                } else {
                    let pc = &p_coeffs[p_idx];
                    i_idx += 1;
                    p_idx += 1;
                    (id, ic, pc)
                }
            }
            (Some(&(id, ref ic)), None) => {
                i_idx += 1;
                (id, ic, &zero)
            }
            (None, Some(&pd)) => {
                let pc = &p_coeffs[p_idx];
                p_idx += 1;
                (pd, &zero, pc)
            }
            (None, None) => {
                return Err(
                    FactorizationFailure::SelfCheck("hensel error cursor out of bounds")
                        .into_internal_error(),
                );
            }
        };

        let diff = lhs.subtract(rhs, context)?;
        if diff.is_zero() {
            continue;
        }
        let quot = match Integers.exact_divide(&diff, modulus, context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => {
                return Err(FactorizationFailure::SelfCheck(
                    "hensel intermediate congruence failed",
                )
                .into_internal_error());
            }
        };
        let err_coeff = field.from_integer(&quot, context)?;
        if err_coeff.value() != 0 {
            if deg >= input_deg {
                return Err(FactorizationFailure::SelfCheck(
                    "hensel error degree reached input degree",
                )
                .into_internal_error());
            }
            error_terms.push((deg, err_coeff));
        }
    }

    build_fp_poly(fp_ring, &error_terms, context)
}

/// Adds `modulus * delta` to sparse integer polynomial `current`, keeping terms
/// in strictly increasing degree and dropping any zero coefficients.
fn add_scaled_fp_delta(
    current: &[(u64, Integer)],
    delta: &Polynomial<PrimeField>,
    modulus: &Integer,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let d_degs = delta.degrees();
    let d_coeffs = delta.coefficients();
    let mut out = Vec::with_capacity(current.len().saturating_add(d_degs.len()));
    let mut c_idx = 0_usize;
    let mut d_idx = 0_usize;

    while c_idx < current.len() || d_idx < d_degs.len() {
        context.charge(1)?;
        match (current.get(c_idx), d_degs.get(d_idx)) {
            (Some(&(cd, ref cc)), Some(&dd)) => {
                if cd < dd {
                    out.push((cd, cc.clone()));
                    c_idx += 1;
                } else if dd < cd {
                    let step = modulus
                        .multiply(&Integer::from(u64::from(d_coeffs[d_idx].value())), context)?;
                    if !step.is_zero() {
                        out.push((dd, step));
                    }
                    d_idx += 1;
                } else {
                    let step = modulus
                        .multiply(&Integer::from(u64::from(d_coeffs[d_idx].value())), context)?;
                    let sum = cc.add(&step, context)?;
                    if !sum.is_zero() {
                        out.push((cd, sum));
                    }
                    c_idx += 1;
                    d_idx += 1;
                }
            }
            (Some(&(cd, ref cc)), None) => {
                out.push((cd, cc.clone()));
                c_idx += 1;
            }
            (None, Some(&dd)) => {
                let step = modulus
                    .multiply(&Integer::from(u64::from(d_coeffs[d_idx].value())), context)?;
                if !step.is_zero() {
                    out.push((dd, step));
                }
                d_idx += 1;
            }
            (None, None) => {
                return Err(
                    FactorizationFailure::SelfCheck("hensel delta cursor out of bounds")
                        .into_internal_error(),
                );
            }
        }
    }

    Ok(out)
}

/// Reduces a sparse integer polynomial into `fp_ring`.
pub(crate) fn reduce_int_terms_to_fp(
    terms: &[(u64, Integer)],
    field: &PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    context: &mut Context,
) -> Result<Polynomial<PrimeField>> {
    let mut fp_terms = Vec::with_capacity(terms.len());
    for (deg, coeff) in terms {
        context.charge(1)?;
        let reduced = field.from_integer(coeff, context)?;
        if reduced.value() != 0 {
            fp_terms.push((*deg, reduced));
        }
    }
    build_fp_poly(fp_ring, &fp_terms, context)
}

/// Structural equality on `Polynomial<ResidueRing>` values over the same
/// modulus.
fn residue_polys_equal(left: &Polynomial<ResidueRing>, right: &Polynomial<ResidueRing>) -> bool {
    left.degrees() == right.degrees() && left.coefficients() == right.coefficients()
}
