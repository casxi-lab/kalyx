//! Deterministic subset recombination and exact integer polynomial trial
//! division after Hensel lifting.

use crate::algebra::primitive::{
    IntegerPolyTerms, direct_exact_divide, make_primitive_terms, subtract_shifted_scaled,
};
use crate::coefficient::{CoefficientRing, ExactDivision, Integers, ResidueRing, RingQuotient};
use crate::number::{self, Integer};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Result};

use super::FactorizationFailure;
use super::hensel::{build_residue_poly, new_residue_ring};

/// Cached representation of one lifted modular factor in `(Z/modulus)[x]`.
struct LiftedFactor {
    degree: u64,
    const_term: Integer,
    poly: Polynomial<ResidueRing>,
}

/// Exact constant-term divisibility filter state for the current residual
/// polynomial `input`.
struct ConstFilter {
    lc_res: Integer,
    lc: Integer,
    lc_is_one: bool,
    c0: Integer,
    c0_abs: Integer,
}

/// One matched subset factorization step during recombination.
struct RecombinedMatch {
    selection: Vec<usize>,
    factor: IntegerPolyTerms,
    quotient: IntegerPolyTerms,
}

/// Recombines lifted monic factors modulo `modulus` into primitive irreducible
/// factors in $\mathbb{Z}[x]$ by deterministic lexicographic subset search and
/// exact integer polynomial trial division.
///
/// Every candidate subset charges work to `context`, so worst-case
/// recombination terminates with `ResourceLimit(Work)` without panicking.
pub(crate) fn recombine_factors(
    mut input: IntegerPolyTerms,
    lifted_terms: Vec<IntegerPolyTerms>,
    modulus: &Integer,
    variable: &str,
    context: &mut Context,
) -> Result<Vec<IntegerPolyTerms>> {
    let res_ring = new_residue_ring(modulus, context)?;
    let poly_ring = PolynomialRing::new(res_ring.clone(), variable, context)?;
    let two = Integer::from(2_i64);
    let half = modulus
        .divide_with_remainder(&two, context)?
        .quotient()
        .clone();

    let mut lifted = Vec::with_capacity(lifted_terms.len());
    for terms in &lifted_terms {
        context.charge(1)?;
        let poly = build_residue_poly(&poly_ring, terms, context)?;
        let degree = match poly.degree() {
            Some(deg) if deg >= 1 => deg,
            _ => {
                return Err(FactorizationFailure::self_check_error(
                    "recombination lifted factor has degree < 1",
                ));
            }
        };
        let const_term = constant_term_residue(&poly);
        lifted.push(LiftedFactor {
            degree,
            const_term,
            poly,
        });
    }

    let mut result: Vec<Vec<(u64, Integer)>> = Vec::new();
    let mut size = 1_usize;

    while lifted.len() > 1 && size <= lifted.len() / 2 {
        let input_deg = match input.last() {
            Some((deg, _)) => *deg,
            None => {
                return Err(FactorizationFailure::self_check_error(
                    "recombination residual became zero",
                ));
            }
        };
        let input_lc = match input.last() {
            Some((_, lc)) => lc.clone(),
            None => {
                return Err(FactorizationFailure::self_check_error(
                    "recombination residual missing leading coefficient",
                ));
            }
        };
        let lc_res = res_ring.from_integer(&input_lc, context)?;
        let lc_poly = poly_ring.constant(&lc_res, context)?;
        let filter = build_const_filter(&input, &input_lc, &lc_res, context)?;

        let mut selection: Vec<usize> = Vec::with_capacity(size);
        let mut init_idx = 0_usize;
        while init_idx < size {
            selection.push(init_idx);
            init_idx += 1;
        }

        let mut found: Option<RecombinedMatch> = None;

        loop {
            context.charge(1)?;
            let mut subset_deg = 0_u64;
            for &idx in &selection {
                subset_deg = subset_deg.saturating_add(lifted[idx].degree);
            }

            if subset_deg >= 1 && subset_deg < input_deg {
                let passes_filter = match &filter {
                    Some(f) => passes_const_filter(
                        f, &res_ring, modulus, &half, &lifted, &selection, context,
                    )?,
                    None => true,
                };

                if passes_filter {
                    let mut prod = lc_poly.clone();
                    for &idx in &selection {
                        prod = poly_ring.multiply(&prod, &lifted[idx].poly, context)?;
                    }
                    let sym_terms = symmetric_lift_poly(&prod, modulus, &half, context)?;
                    if !sym_terms.is_empty() {
                        let normalized =
                            make_primitive_terms(sym_terms, direct_exact_divide, context)?;
                        let cand_deg = normalized.terms.last().map_or(0, |(d, _)| *d);
                        if cand_deg >= 1
                            && cand_deg < input_deg
                            && let Some(quotient) =
                                exact_divide_int_poly_quotient(&input, &normalized.terms, context)?
                        {
                            found = Some(RecombinedMatch {
                                selection: selection.clone(),
                                factor: normalized.terms,
                                quotient,
                            });
                            break;
                        }
                    }
                }
            }

            if !next_selection(&mut selection, lifted.len(), context)? {
                break;
            }
        }

        if let Some(RecombinedMatch {
            selection: selected,
            factor,
            quotient,
        }) = found
        {
            result.push(factor);
            input = quotient;
            let mut remaining = Vec::with_capacity(lifted.len().saturating_sub(selected.len()));
            let mut sel_pos = 0_usize;
            for (idx, item) in lifted.into_iter().enumerate() {
                context.charge(1)?;
                if sel_pos < selected.len() && selected[sel_pos] == idx {
                    sel_pos += 1;
                } else {
                    remaining.push(item);
                }
            }
            lifted = remaining;
        } else {
            size += 1;
        }
    }

    let final_deg = input.last().map_or(0, |(d, _)| *d);
    if final_deg < 1 {
        return Err(FactorizationFailure::self_check_error(
            "constant recombination residual",
        ));
    }
    result.push(input);
    Ok(result)
}

/// Extracts the constant-term residue of `poly`, returning `0` if absent.
fn constant_term_residue(poly: &Polynomial<ResidueRing>) -> Integer {
    match (poly.degrees().first(), poly.coefficients().first()) {
        (Some(&0), Some(coeff)) => coeff.clone(),
        _ => Integer::from(0_i64),
    }
}

/// Builds the exact constant-term divisibility filter for `input` whenever its
/// constant term is nonzero.
///
/// The filter tests divisibility of `lc(input) * input(0)` without forming the
/// product `lc(input) * input(0)` and without consulting `context.limits()`, so
/// control flow and work charges depend solely on the operands.
fn build_const_filter(
    input: &[(u64, Integer)],
    input_lc: &Integer,
    lc_res: &Integer,
    context: &mut Context,
) -> Result<Option<ConstFilter>> {
    let const_coeff = match input.first() {
        Some((0, c)) if !c.is_zero() => c,
        _ => return Ok(None),
    };
    let c0_abs = const_coeff.absolute(context)?;
    let lc_is_one = *input_lc == Integer::from(1_i64);
    Ok(Some(ConstFilter {
        lc_res: lc_res.clone(),
        lc: input_lc.clone(),
        lc_is_one,
        c0: const_coeff.clone(),
        c0_abs,
    }))
}

/// Checks the exact necessary condition that the symmetric lift `sym` of
/// `lc(input) * prod_{i in selection} lifted[i](0) mod modulus` is nonzero and
/// divides `lc(input) * input(0)` in $\mathbb{Z}$.
///
/// By Euclid's lemma, `sym | lc * c0` iff `(sym / gcd(sym, lc)) | c0`, keeping
/// all intermediates bounded by `max(bits(sym), bits(lc), bits(c0))`.
fn passes_const_filter(
    filter: &ConstFilter,
    res_ring: &ResidueRing,
    modulus: &Integer,
    half: &Integer,
    lifted: &[LiftedFactor],
    selection: &[usize],
    context: &mut Context,
) -> Result<bool> {
    let mut prod = filter.lc_res.clone();
    for &idx in selection {
        prod = res_ring.multiply(&prod, &lifted[idx].const_term, context)?;
        if prod.is_zero() {
            return Ok(false);
        }
    }
    let sym = if prod > *half {
        prod.subtract(modulus, context)?
    } else {
        prod
    };
    if sym.is_zero() {
        return Ok(false);
    }
    let rem_sym = if filter.lc_is_one {
        sym
    } else {
        let g = number::gcd(&sym, &filter.lc, context)?;
        match Integers.exact_divide(&sym, &g, context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => {
                return Err(FactorizationFailure::self_check_error(
                    "gcd did not divide constant-term candidate",
                ));
            }
        }
    };
    let rem_abs = rem_sym.absolute(context)?;
    if rem_abs > filter.c0_abs {
        return Ok(false);
    }
    match Integers.exact_divide(&filter.c0, &rem_sym, context)? {
        RingQuotient::Quotient(_) => Ok(true),
        RingQuotient::Inexact => Ok(false),
    }
}

/// Symmetrically lifts every nonzero residue of `poly` into `(-modulus/2, modulus/2]`.
fn symmetric_lift_poly(
    poly: &Polynomial<ResidueRing>,
    modulus: &Integer,
    half: &Integer,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let degs = poly.degrees();
    let coeffs = poly.coefficients();
    let mut lifted = Vec::with_capacity(degs.len());
    let mut idx = 0_usize;
    while idx < degs.len() {
        context.charge(1)?;
        let c = &coeffs[idx];
        let sym = if c > half {
            c.subtract(modulus, context)?
        } else {
            c.clone()
        };
        if !sym.is_zero() {
            lifted.push((degs[idx], sym));
        }
        idx += 1;
    }
    Ok(lifted)
}

/// Advances `selection` to the next strictly increasing subset of `0..count` in
/// lexicographic order, returning `false` when exhausted.
fn next_selection(selection: &mut [usize], count: usize, context: &mut Context) -> Result<bool> {
    let len = selection.len();
    let mut i = len;
    while i > 0 {
        i -= 1;
        context.charge(1)?;
        if selection[i] < count - len + i {
            selection[i] += 1;
            let mut j = i + 1;
            while j < len {
                selection[j] = selection[j - 1] + 1;
                j += 1;
            }
            return Ok(true);
        }
    }
    Ok(false)
}

/// Exact integer polynomial division `dividend / divisor` in $\mathbb{Z}[x]$,
/// returning `Ok(Some(quotient))` when divisible and `Ok(None)` otherwise.
pub(crate) fn exact_divide_int_poly_quotient(
    dividend: &[(u64, Integer)],
    divisor: &[(u64, Integer)],
    context: &mut Context,
) -> Result<Option<Vec<(u64, Integer)>>> {
    let (div_deg, div_lc) = match divisor.last() {
        Some((d, c)) => (*d, c),
        None => {
            return Err(FactorizationFailure::self_check_error(
                "integer trial division by zero polynomial",
            ));
        }
    };
    let divd_deg = match dividend.last() {
        Some((d, _)) => *d,
        None => return Ok(Some(Vec::new())),
    };
    if divd_deg < div_deg {
        return Ok(None);
    }

    let mut rem = dividend.to_vec();
    let mut q_desc: Vec<(u64, Integer)> = Vec::new();
    while let Some(&(rem_deg, ref rem_lc)) = rem.last() {
        if rem_deg < div_deg {
            return Ok(None);
        }
        context.charge(1)?;
        let q_coeff = match Integers.exact_divide(rem_lc, div_lc, context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => return Ok(None),
        };
        let shift = rem_deg - div_deg;
        q_desc.push((shift, q_coeff.clone()));
        let next_rem = subtract_shifted_scaled(&rem, None, divisor, shift, &q_coeff, context)?;
        if let Some(&(next_deg, _)) = next_rem.last()
            && next_deg >= rem_deg
        {
            return Err(FactorizationFailure::self_check_error(
                "integer polynomial division step did not lower degree",
            ));
        }
        rem = next_rem;
    }

    q_desc.reverse();
    Ok(Some(q_desc))
}
