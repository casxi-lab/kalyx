//! Single-line printable ASCII formatters for multivariate rings and
//! polynomials over $\mathbb{Q}$ with exact per-byte output accounting.

use crate::coefficient::Rationals;
use crate::multivariate::{MultivariatePolynomial, MultivariateRing};
use crate::number::Rational;
use crate::{Context, Error, FaultKind, LimitField, Result};

/// Writes `piece` into `out` after charging its exact byte count to `context`.
pub(crate) fn write_piece(out: &mut String, piece: &str, context: &mut Context) -> Result<()> {
    if piece.is_empty() {
        return Ok(());
    }
    context.charge_output(piece.len() as u64)?;
    out.push_str(piece);
    Ok(())
}

/// Formats `ring` as single-line printable ASCII: `"Q[<v1>,<v2>]; order: <order>"`
/// (for example `"Q[x,y]; order: lex"` or `"Q[]; order: grevlex"`).
///
/// Charges every emitted byte via [`Context::charge_output`] before appending
/// it so any limit, cancellation, or deadline failure returns no partial output.
#[allow(
    dead_code,
    reason = "crate-internal formatter shared with command entry and multivariate factorization"
)]
pub(crate) fn format_multivariate_ring(
    ring: &MultivariateRing<Rationals>,
    context: &mut Context,
) -> Result<String> {
    let mut out = String::new();
    write_piece(&mut out, "Q[", context)?;
    let vars = ring.variables();
    for (idx, var) in vars.iter().enumerate() {
        if idx > 0 {
            write_piece(&mut out, ",", context)?;
        }
        write_piece(&mut out, var, context)?;
    }
    write_piece(&mut out, "]; order: ", context)?;
    let order_text = ring.order().to_string();
    write_piece(&mut out, &order_text, context)?;
    Ok(out)
}

/// Formats `poly` in `ring` as single-line printable ASCII in strictly
/// descending monomial order under `ring.order()`.
///
/// Returns `"0"` for the zero polynomial. Each term charges one work unit plus
/// exact bytes via [`Context::charge_output`] before appending, and checks
/// `max_integer_bits` before converting any rational coefficient to text.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when any term's exponent vector length differs
/// from `ring.variables().len()`, `ResourceLimit` when `max_output_bytes`,
/// `max_work`, or `max_integer_bits` is exceeded, and `Cancelled` or
/// `DeadlineExceeded` on request interruption.
pub(crate) fn format_multivariate_polynomial(
    ring: &MultivariateRing<Rationals>,
    poly: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<String> {
    let vars = ring.variables();
    let n_vars = vars.len();
    for exp in poly.monomials() {
        if exp.len() != n_vars {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "polynomial exponent vector length does not match ring variables",
            ));
        }
    }

    if poly.is_zero() {
        let mut out = String::with_capacity(1);
        write_piece(&mut out, "0", context)?;
        return Ok(out);
    }

    let mut out = String::new();
    for (idx, (exp, coeff)) in poly.terms().rev().enumerate() {
        context.charge(1)?;
        let is_first = idx == 0;
        let is_neg = coeff.is_negative();
        let has_vars = exp.iter().any(|&e| e > 0);

        let sign_prefix = if is_first {
            if is_neg { "-" } else { "" }
        } else if is_neg {
            " - "
        } else {
            " + "
        };
        write_piece(&mut out, sign_prefix, context)?;

        let bits = coeff.numerator().bits().max(coeff.denominator().bits());
        context.check(LimitField::IntegerBits, bits)?;

        if !has_vars {
            let raw = coeff.to_string();
            let mag = raw.strip_prefix('-').unwrap_or(&raw);
            write_piece(&mut out, mag, context)?;
            continue;
        }

        let mut need_star = false;
        if !is_unit_magnitude(coeff) {
            let raw = coeff.to_string();
            let mag = raw.strip_prefix('-').unwrap_or(&raw);
            write_piece(&mut out, mag, context)?;
            need_star = true;
        }

        for (var_idx, &power) in exp.iter().enumerate() {
            if power == 0 {
                continue;
            }
            if need_star {
                write_piece(&mut out, "*", context)?;
            }
            write_piece(&mut out, &vars[var_idx], context)?;
            if power > 1 {
                write_piece(&mut out, "^", context)?;
                let exp_text = power.to_string();
                write_piece(&mut out, &exp_text, context)?;
            }
            need_star = true;
        }
    }

    Ok(out)
}

/// Returns `true` iff `|value| == 1` (that is, `value == 1` or `value == -1`).
fn is_unit_magnitude(value: &Rational) -> bool {
    value.is_integer() && value.numerator().bits() == 1
}
