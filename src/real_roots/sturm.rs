//! Primitive integer Sturm polynomial remainder sequences, root counting,
//! and iterative Cauchy-bounded root isolation.

use std::cmp::Ordering;

use crate::coefficient::{ExactDivision, Integers, Rationals, RingQuotient};
use crate::context::{Storage, StorageCost};
use crate::number::{self, Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use super::sign::{evaluate_integer_poly_sign, integer_power, sign_at_infinity};

/// Sparse nonzero primitive integer polynomial with terms `(degree, coeff)`
/// in strictly increasing degree.
#[derive(Clone, Debug)]
pub(super) struct IntegerPoly {
    pub(super) terms: Vec<(u64, Integer)>,
}

impl IntegerPoly {
    pub(super) fn degree(&self) -> Result<u64> {
        self.terms
            .last()
            .map(|(deg, _)| *deg)
            .ok_or_else(|| internal("empty polynomial in Sturm sequence"))
    }

    pub(super) fn leading_coeff(&self) -> Result<&Integer> {
        self.terms
            .last()
            .map(|(_, coeff)| coeff)
            .ok_or_else(|| internal("empty polynomial in Sturm sequence"))
    }

    pub(super) fn storage(&self) -> Storage {
        let mut storage = Storage::ZERO;
        for (deg, coeff) in &self.terms {
            let term_bytes = coeff
                .bits()
                .saturating_add(bit_length(*deg))
                .saturating_add(8);
            storage = storage.saturating_add(Storage::new(1, term_bytes));
        }
        storage
    }
}

/// A root isolated from a single square-free polynomial component.
pub(super) enum IsolatedComponentRoot {
    Rational(Rational),
    Algebraic {
        polynomial: Polynomial<Rationals>,
        lower: Rational,
        upper: Rational,
    },
}

/// Primitive integer Sturm sequence for a nonzero square-free polynomial.
pub(super) struct Sturm {
    sequence: Vec<IntegerPoly>,
}

impl Sturm {
    /// Builds the primitive integer Sturm sequence for a nonzero square-free
    /// `polynomial`, preserving signs at every step and pre-checking
    /// `max_integer_bits`, `max_nodes`, and `max_storage_bytes`.
    pub(super) fn new(polynomial: &Polynomial<Rationals>, context: &mut Context) -> Result<Self> {
        let base = to_primitive_integer_poly(polynomial, context)?;
        let mut total_storage = base.storage();
        context.check_storage(total_storage, LimitScope::Temporary)?;

        let mut sequence = Vec::new();
        let deriv = derivative_primitive(&base, context)?;
        sequence.push(base);

        if let Some(d) = deriv {
            total_storage = total_storage.saturating_add(d.storage());
            context.check_storage(total_storage, LimitScope::Temporary)?;
            sequence.push(d);
        }

        while sequence.len() >= 2 {
            let last_idx = sequence.len() - 1;
            if sequence[last_idx].degree()? == 0 {
                break;
            }
            context.charge(1)?;
            let Some(rem) = next_remainder(&sequence[last_idx - 1], &sequence[last_idx], context)?
            else {
                break;
            };
            total_storage = total_storage.saturating_add(rem.storage());
            context.check_storage(total_storage, LimitScope::Temporary)?;
            sequence.push(rem);
        }

        Ok(Self { sequence })
    }

    /// Whether the polynomial has no repeated factor: the last member of the
    /// sequence, a greatest common divisor of the polynomial and its derivative,
    /// is a constant.
    pub(super) fn is_square_free(&self) -> Result<bool> {
        match self.sequence.last() {
            Some(last) => Ok(last.degree()? == 0),
            None => Err(internal("empty Sturm sequence")),
        }
    }

    /// Evaluates the sign of the base polynomial ($P_0$) at `point`.
    pub(super) fn evaluate_base_sign(
        &self,
        point: &Rational,
        context: &mut Context,
    ) -> Result<Ordering> {
        evaluate_integer_poly_sign(&self.sequence[0].terms, point, context)
    }

    /// Counts sign variations of the Sturm sequence at `point` (`Some(x)`) or
    /// at $\pm\infty$ (`None` with `positive_infinity`).
    pub(super) fn variations(
        &self,
        point: Option<&Rational>,
        positive_infinity: bool,
        context: &mut Context,
    ) -> Result<usize> {
        let mut previous: Option<bool> = None;
        let mut changes = 0_usize;

        for poly in &self.sequence {
            context.charge(1)?;
            let sign = match point {
                Some(pt) => evaluate_integer_poly_sign(&poly.terms, pt, context)?,
                None => sign_at_infinity(&poly.terms, positive_infinity)?,
            };
            if sign == Ordering::Equal {
                continue;
            }
            let positive = sign == Ordering::Greater;
            if previous.is_some_and(|prev| prev != positive) {
                changes += 1;
            }
            previous = Some(positive);
        }

        Ok(changes)
    }

    /// Counts distinct real roots of this square-free polynomial in the closed
    /// interval `[lower, upper]`, where `None` denotes $-\infty$ or $+\infty$.
    pub(super) fn closed_count(
        &self,
        lower: Option<&Rational>,
        upper: Option<&Rational>,
        context: &mut Context,
    ) -> Result<usize> {
        let left = self.variations(lower, false, context)?;
        let right = self.variations(upper, true, context)?;
        let correction = match lower {
            Some(pt) => usize::from(self.evaluate_base_sign(pt, context)? == Ordering::Equal),
            None => 0,
        };
        left.checked_sub(right)
            .and_then(|count| count.checked_add(correction))
            .ok_or_else(|| internal("negative Sturm root count"))
    }

    /// Isolates all real roots of `polynomial` (which must match `self.sequence[0]`
    /// and be monic, square-free, and of degree $\ge 2$) by iterative Cauchy-bound
    /// bisection with exact rational midpoint deflation.
    pub(super) fn isolate(
        self,
        ring: &PolynomialRing<Rationals>,
        polynomial: &Polynomial<Rationals>,
        context: &mut Context,
    ) -> Result<Vec<IsolatedComponentRoot>> {
        let mut cur_sturm = self;
        let mut cur_poly = polynomial.clone();

        let bound = cauchy_power_of_two_bound(&cur_sturm.sequence[0], context)?;
        let lower_init = bound.negate(context)?;
        let upper_init = bound;
        let v_left_init = cur_sturm.variations(Some(&lower_init), false, context)?;
        let v_right_init = cur_sturm.variations(Some(&upper_init), true, context)?;
        if v_left_init < v_right_init {
            return Err(internal("negative isolation count"));
        }

        let mut pending: Vec<(Rational, Rational, usize, usize)> = Vec::new();
        let mut emitted: Vec<IsolatedComponentRoot> = Vec::new();

        context.charge(1)?;
        if v_left_init > v_right_init {
            pending.push((lower_init, upper_init, v_left_init, v_right_init));
            check_worklist_storage(&pending, &emitted, context)?;
        }

        while let Some((lower, upper, v_left, v_right)) = pending.pop() {
            context.charge(1)?;
            let count = v_left
                .checked_sub(v_right)
                .ok_or_else(|| internal("negative isolation count"))?;
            if count == 0 {
                continue;
            }
            if count == 1 {
                emitted.push(IsolatedComponentRoot::Algebraic {
                    polynomial: cur_poly.clone(),
                    lower,
                    upper,
                });
                check_worklist_storage(&pending, &emitted, context)?;
                continue;
            }

            let mid = midpoint(&lower, &upper, context)?;
            let mid_sign = cur_sturm.evaluate_base_sign(&mid, context)?;

            if mid_sign == Ordering::Equal {
                emitted.push(IsolatedComponentRoot::Rational(mid.clone()));
                let quotient = deflate_linear_factor(ring, &cur_poly, &mid, context)?;
                match quotient.degree() {
                    Some(1) => {
                        let last_root = linear_root(&quotient, context)?;
                        emitted.push(IsolatedComponentRoot::Rational(last_root));
                        pending.clear();
                        check_worklist_storage(&pending, &emitted, context)?;
                        break;
                    }
                    Some(deg) if deg >= 2 => {
                        cur_sturm = Self::new(&quotient, context)?;
                        cur_poly = quotient;
                        let mut candidates = Vec::with_capacity(pending.len() + 2);
                        candidates.push((mid.clone(), upper));
                        candidates.push((lower, mid));
                        for (old_l, old_u, _, _) in pending.drain(..) {
                            candidates.push((old_l, old_u));
                        }
                        for (cand_l, cand_u) in candidates {
                            context.charge(1)?;
                            let vl = cur_sturm.variations(Some(&cand_l), false, context)?;
                            let vr = cur_sturm.variations(Some(&cand_u), true, context)?;
                            if vl < vr {
                                return Err(internal("negative isolation count after deflation"));
                            }
                            if vl > vr {
                                pending.push((cand_l, cand_u, vl, vr));
                            }
                        }
                        check_worklist_storage(&pending, &emitted, context)?;
                    }
                    _ => return Err(internal("unexpected polynomial degree after deflation")),
                }
            } else {
                let v_mid = cur_sturm.variations(Some(&mid), false, context)?;
                if v_mid < v_right || v_mid > v_left {
                    return Err(internal("nonmonotone Sturm variations"));
                }
                for (sub_l, sub_u, sub_vl, sub_vr) in [
                    (mid.clone(), upper, v_mid, v_right),
                    (lower, mid, v_left, v_mid),
                ] {
                    context.charge(1)?;
                    if sub_vl > sub_vr {
                        pending.push((sub_l, sub_u, sub_vl, sub_vr));
                    }
                }
                check_worklist_storage(&pending, &emitted, context)?;
            }
        }

        Ok(emitted)
    }
}

/// Converts a nonzero polynomial over $\mathbb{Q}[x]$ to a primitive integer
/// polynomial, multiplying only by a strictly positive rational scale
/// $\mathrm{lcm\_den} / \mathrm{content} > 0$ so all signs are preserved.
pub(super) fn to_primitive_integer_poly(
    polynomial: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<IntegerPoly> {
    let degrees = polynomial.degrees();
    let coefficients = polynomial.coefficients();
    if coefficients.is_empty() {
        return Err(internal("Sturm sequence requested for zero polynomial"));
    }

    let mut lcm_den = coefficients[0].denominator().clone();
    let mut index = 1_usize;
    while index < coefficients.len() {
        context.charge(1)?;
        lcm_den = number::lcm(&lcm_den, coefficients[index].denominator(), context)?;
        index += 1;
    }

    let mut scaled = Vec::with_capacity(coefficients.len());
    index = 0;
    while index < coefficients.len() {
        context.charge(1)?;
        let coeff = &coefficients[index];
        let multiplier = match Integers.exact_divide(&lcm_den, coeff.denominator(), context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => {
                return Err(internal("coefficient denominator does not divide lcm"));
            }
        };
        let int_coeff = coeff.numerator().multiply(&multiplier, context)?;
        scaled.push((degrees[index], int_coeff));
        index += 1;
    }

    let content = positive_content(&scaled, context)?;
    let terms = divide_by_positive_content(scaled, &content, false, context)?;
    Ok(IntegerPoly { terms })
}

/// Computes the primitive derivative $P'(x) / \mathrm{content}(P')$ with a
/// strictly positive content divisor, returning `None` for constants.
fn derivative_primitive(poly: &IntegerPoly, context: &mut Context) -> Result<Option<IntegerPoly>> {
    if poly.degree()? == 0 {
        return Ok(None);
    }

    let mut raw = Vec::with_capacity(poly.terms.len());
    for &(deg, ref coeff) in &poly.terms {
        if deg == 0 {
            continue;
        }
        context.charge(1)?;
        let deg_int = Integer::from(deg);
        context.check(LimitField::IntegerBits, deg_int.bits())?;
        let d_coeff = coeff.multiply(&deg_int, context)?;
        if !d_coeff.is_zero() {
            raw.push((deg - 1, d_coeff));
        }
    }
    if raw.is_empty() {
        return Ok(None);
    }

    let content = positive_content(&raw, context)?;
    let terms = divide_by_positive_content(raw, &content, false, context)?;
    Ok(Some(IntegerPoly { terms }))
}

/// Computes `-rem(a, b) / content` using strictly positive scaling `|lc(b)|`
/// in every elimination step and strictly positive `content = gcd > 0`.
fn next_remainder(
    a: &IntegerPoly,
    b: &IntegerPoly,
    context: &mut Context,
) -> Result<Option<IntegerPoly>> {
    let d_b = b.degree()?;
    if d_b == 0 {
        return Ok(None);
    }
    let b_lc = b.leading_coeff()?;
    let b_lc_abs = b_lc.absolute(context)?;
    let b_lc_pos = b_lc.is_positive();

    let mut rem = a.terms.clone();
    while let Some(&(rem_deg, ref rem_lc)) = rem.last() {
        if rem_deg < d_b {
            break;
        }
        context.charge(1)?;
        let shift = rem_deg - d_b;
        let right_scale = if b_lc_pos {
            rem_lc.clone()
        } else {
            rem_lc.negate(context)?
        };
        rem = subtract_shifted_scaled(&rem, &b_lc_abs, &b.terms, shift, &right_scale, context)?;
    }

    if rem.is_empty() {
        return Ok(None);
    }

    let content = positive_content(&rem, context)?;
    let terms = divide_by_positive_content(rem, &content, true, context)?;
    Ok(Some(IntegerPoly { terms }))
}

/// Computes `left_scale * left - right_scale * x^shift * right` for sparse
/// integer polynomials in strictly increasing degree, pre-checking
/// `max_integer_bits` inside `Integer` operations.
pub(super) fn subtract_shifted_scaled(
    left: &[(u64, Integer)],
    left_scale: &Integer,
    right: &[(u64, Integer)],
    shift: u64,
    right_scale: &Integer,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let mut result = Vec::with_capacity(left.len().saturating_add(right.len()));
    let mut l_idx = 0_usize;
    let mut r_idx = 0_usize;

    while l_idx < left.len() || r_idx < right.len() {
        context.charge(1)?;
        match (left.get(l_idx), right.get(r_idx)) {
            (Some(&(l_deg, ref l_coeff)), Some(&(r_deg, ref r_coeff))) => {
                let shifted_deg = shift
                    .checked_add(r_deg)
                    .ok_or_else(|| internal("shifted degree overflow in Sturm remainder"))?;
                match l_deg.cmp(&shifted_deg) {
                    Ordering::Less => {
                        let term = l_coeff.multiply(left_scale, context)?;
                        if !term.is_zero() {
                            result.push((l_deg, term));
                        }
                        l_idx += 1;
                    }
                    Ordering::Greater => {
                        let prod = right_scale.multiply(r_coeff, context)?;
                        let neg = prod.negate(context)?;
                        if !neg.is_zero() {
                            result.push((shifted_deg, neg));
                        }
                        r_idx += 1;
                    }
                    Ordering::Equal => {
                        let lhs = l_coeff.multiply(left_scale, context)?;
                        let rhs = right_scale.multiply(r_coeff, context)?;
                        let diff = lhs.subtract(&rhs, context)?;
                        if !diff.is_zero() {
                            result.push((l_deg, diff));
                        }
                        l_idx += 1;
                        r_idx += 1;
                    }
                }
            }
            (Some(&(l_deg, ref l_coeff)), None) => {
                let term = l_coeff.multiply(left_scale, context)?;
                if !term.is_zero() {
                    result.push((l_deg, term));
                }
                l_idx += 1;
            }
            (None, Some(&(r_deg, ref r_coeff))) => {
                let shifted_deg = shift
                    .checked_add(r_deg)
                    .ok_or_else(|| internal("shifted degree overflow in Sturm remainder"))?;
                let prod = right_scale.multiply(r_coeff, context)?;
                let neg = prod.negate(context)?;
                if !neg.is_zero() {
                    result.push((shifted_deg, neg));
                }
                r_idx += 1;
            }
            (None, None) => return Err(internal("Sturm remainder cursor out of bounds")),
        }
    }

    Ok(result)
}

/// Strictly positive GCD of the coefficients of nonempty `terms`.
pub(super) fn positive_content(terms: &[(u64, Integer)], context: &mut Context) -> Result<Integer> {
    let Some((_, first)) = terms.first() else {
        return Err(internal("content requested for empty polynomial"));
    };
    let mut content = first.absolute(context)?;
    let mut index = 1_usize;
    while index < terms.len() {
        context.charge(1)?;
        content = number::gcd(&content, &terms[index].1, context)?;
        index += 1;
    }
    if !content.is_positive() {
        return Err(internal("integer polynomial content is not positive"));
    }
    Ok(content)
}

/// Divides every term coefficient by strictly positive `content`, optionally
/// negating each quotient.
pub(super) fn divide_by_positive_content(
    terms: Vec<(u64, Integer)>,
    content: &Integer,
    negate: bool,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let mut out = Vec::with_capacity(terms.len());
    for (deg, coeff) in terms {
        context.charge(1)?;
        let reduced = match Integers.exact_divide(&coeff, content, context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => {
                return Err(internal("content does not divide Sturm coefficient"));
            }
        };
        let final_coeff = if negate {
            reduced.negate(context)?
        } else {
            reduced
        };
        out.push((deg, final_coeff));
    }
    Ok(out)
}

/// Computes a strict power-of-two Cauchy bound $B = 2^k \ge 2$ such that every
/// root $\alpha$ satisfies $|\alpha| < B$.
pub(super) fn cauchy_power_of_two_bound(
    poly: &IntegerPoly,
    context: &mut Context,
) -> Result<Rational> {
    let lc_bits = poly.leading_coeff()?.bits();
    let mut max_other_bits = 0_u64;
    let last_idx = poly.terms.len() - 1;
    let mut idx = 0_usize;
    while idx < last_idx {
        context.charge(1)?;
        let bits = poly.terms[idx].1.bits();
        if bits > max_other_bits {
            max_other_bits = bits;
        }
        idx += 1;
    }

    let shift = if max_other_bits == 0 {
        1_u64
    } else {
        max_other_bits
            .saturating_add(2)
            .saturating_sub(lc_bits)
            .max(1)
    };
    context.check(LimitField::IntegerBits, shift.saturating_add(1))?;
    let bound_int = integer_power(&Integer::from(2_i64), shift, context)?;
    Ok(Rational::from(bound_int))
}

/// Divides `poly` by `(x - root)` and returns the monic quotient.
fn deflate_linear_factor(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    root: &Rational,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let x = ring.generator(context)?;
    let c = ring.constant(root, context)?;
    let divisor = ring.subtract(&x, &c, context)?;
    let division = ring.divide_with_remainder(poly, &divisor, context)?;
    if !division.remainder().is_zero() {
        return Err(internal("midpoint root deflation left a nonzero remainder"));
    }
    ring.monic(division.quotient(), context)
}

/// Extracts the exact rational root $-b/a$ of a degree-1 polynomial $a x + b$.
pub(super) fn linear_root(
    polynomial: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Rational> {
    if polynomial.degree() != Some(1) {
        return Err(internal("linear_root called on non-linear polynomial"));
    }
    let degrees = polynomial.degrees();
    let coeffs = polynomial.coefficients();
    let (c0, c1) = match (degrees.len(), coeffs.len()) {
        (1, 1) if degrees[0] == 1 => return Ok(Rational::from(0_i64)),
        (2, 2) if degrees[0] == 0 && degrees[1] == 1 => (&coeffs[0], &coeffs[1]),
        _ => return Err(internal("malformed degree-1 polynomial terms")),
    };
    let neg_c0 = c0.negate(context)?;
    if c1 == &Rational::from(1_i64) {
        Ok(neg_c0)
    } else {
        neg_c0.divide(c1, context)
    }
}

/// Midpoint `(lower + upper) / 2`.
pub(super) fn midpoint(
    lower: &Rational,
    upper: &Rational,
    context: &mut Context,
) -> Result<Rational> {
    let sum = lower.add(upper, context)?;
    sum.divide(&Rational::from(2_i64), context)
}

/// Checks temporary storage used by the pending worklist and emitted intervals.
fn check_worklist_storage(
    pending: &[(Rational, Rational, usize, usize)],
    emitted: &[IsolatedComponentRoot],
    context: &Context,
) -> Result<()> {
    let mut total = Storage::ZERO;
    for (l, u, _, _) in pending {
        total = total
            .saturating_add(l.storage())
            .saturating_add(u.storage());
    }
    for root in emitted {
        match root {
            IsolatedComponentRoot::Rational(r) => {
                total = total.saturating_add(r.storage());
            }
            IsolatedComponentRoot::Algebraic {
                polynomial,
                lower,
                upper,
            } => {
                total = total
                    .saturating_add(lower.storage())
                    .saturating_add(upper.storage())
                    .saturating_add(polynomial_storage_no_var(polynomial));
            }
        }
    }
    context.check_storage(total, LimitScope::Temporary)
}

/// Logical storage cost of `polynomial` without a variable name (`var_len = 0`).
pub(super) fn polynomial_storage_no_var(polynomial: &Polynomial<Rationals>) -> Storage {
    sparse_storage_no_var(polynomial.degrees(), polynomial.coefficients())
}

/// [`polynomial_storage_no_var`] of the polynomial with these degrees and
/// coefficients.
pub(super) fn sparse_storage_no_var(degrees: &[u64], coeffs: &[Rational]) -> Storage {
    if coeffs.is_empty() {
        return Storage::new(1, 4);
    }
    let mut nodes = 0_u64;
    let mut bytes = 0_u64;
    for (i, (&deg, coeff)) in degrees.iter().zip(coeffs.iter()).enumerate() {
        if i > 0 {
            nodes = nodes.saturating_add(1);
            bytes = bytes.saturating_add(4);
        }
        let c = coeff.storage();
        if deg == 0 {
            nodes = nodes.saturating_add(c.nodes);
            bytes = bytes.saturating_add(c.bytes);
        } else if deg == 1 {
            nodes = nodes.saturating_add(c.nodes).saturating_add(2);
            bytes = bytes.saturating_add(c.bytes).saturating_add(4);
        } else {
            nodes = nodes.saturating_add(c.nodes).saturating_add(4);
            bytes = bytes
                .saturating_add(c.bytes)
                .saturating_add(bit_length(deg))
                .saturating_add(12);
        }
    }
    Storage::new(nodes, bytes)
}

/// Bit length of `value`: `0` for `0`, otherwise $\lfloor \log_2 v \rfloor + 1$.
pub(super) const fn bit_length(value: u64) -> u64 {
    let mut rest = value;
    let mut bits = 0_u64;
    while rest > 0 {
        rest >>= 1;
        bits += 1;
    }
    bits
}

pub(super) fn internal(message: &str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}
