//! The shared algorithms of the polynomial ring $K\[x\]$ over a coefficient
//! field $K$: division with remainder, the remainder alone, the monic form,
//! the monic GCD by the Euclidean algorithm, the extended GCD and modular
//! powers, once for every coefficient field.
//!
//! The algorithms reach the coefficients only through the methods of the
//! coefficient-field traits, as those of `arithmetic` do: the element
//! operations, the zero test, `measure`, and `inverse`, the only division of
//! coefficients, which inverts a leading coefficient once for each long
//! division and each monic form. No coefficient is divided by an integer.
//! They need the zero test to decide, so they are bounded by
//! `CoefficientField<Undecided = Infallible>`.
//!
//! Division with remainder and the remainder alone test the divisor for the
//! zero polynomial first, before any check or charge, and then check both
//! operands as a result is checked, before any charge. A step of long
//! division subtracts the shifted multiple of the divisor from the working
//! remainder in one loop over the terms of both, and the quotient is written
//! once, after the last step. The GCDs and modular powers are composed of the
//! checked operations, so every polynomial that they form is checked and
//! charged as a result is.

use std::convert::Infallible;

use crate::coefficient::{CoefficientField, CoefficientRing};
use crate::{Context, Error, FaultKind, Result};

use super::arithmetic::{self, PolynomialCursor, STEP_CHARGE};
use super::terms::{self, PolynomialTerms, internal};
use super::{Polynomial, PolynomialBezout, PolynomialDivision, PolynomialRing};

/// Whether a long division keeps its quotient.
#[derive(Clone, Copy)]
enum PolynomialQuotient {
    /// The quotient and the remainder.
    Kept,
    /// The remainder alone.
    Dropped,
}

/// A state of the extended Euclidean algorithm on $a$ and $b$: a remainder
/// $r$ with its cofactors $s$ and $t$, so that $s a + t b = r$.
struct BezoutState<K: CoefficientRing> {
    left: Polynomial<K>,
    right: Polynomial<K>,
    remainder: Polynomial<K>,
}

/// The quotient terms of a long division, in decreasing degree, and the
/// terms of its remainder.
type LongDivision<E> = (Vec<(u64, E)>, PolynomialTerms<E>);

/// The fault of a division by the zero polynomial, without a span.
fn division_by_zero() -> Error {
    Error::new(
        FaultKind::DivisionByZero,
        None,
        "division by the zero polynomial",
    )
}

// ---------------------------------------------------------------------------
// Division with remainder

/// $(q, r)$ with $a = q b + r$ and $\deg r \lt \deg b$: `DivisionByZero` for
/// the zero polynomial $b$, before any check or charge; then the checks of
/// both operands, the long division, the quotient written in increasing
/// degree, one unit per term, and the quotient and the remainder admitted in
/// this order.
pub(super) fn divide_with_remainder<K>(
    ring: &PolynomialRing<K>,
    dividend: &Polynomial<K>,
    divisor: &Polynomial<K>,
    context: &mut Context,
) -> Result<PolynomialDivision<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let (collected, remainder) =
        long_division(ring, dividend, divisor, PolynomialQuotient::Kept, context)?;
    let quotient = quotient_terms(ring, collected, context)?;
    let quotient = arithmetic::admit(ring, quotient, context)?;
    let remainder = arithmetic::admit(ring, remainder, context)?;
    Ok(PolynomialDivision {
        quotient,
        remainder,
    })
}

/// The remainder $r$ of [`divide_with_remainder`], by the same steps without
/// the quotient: its coefficients are formed, since the steps need them, but
/// no quotient is written or admitted.
pub(super) fn remainder<K>(
    ring: &PolynomialRing<K>,
    dividend: &Polynomial<K>,
    divisor: &Polynomial<K>,
    context: &mut Context,
) -> Result<Polynomial<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let (_, remainder) = long_division(
        ring,
        dividend,
        divisor,
        PolynomialQuotient::Dropped,
        context,
    )?;
    arithmetic::admit(ring, remainder, context)
}

/// Checks `dividend` and then `divisor` against the limits of the context as
/// a result is checked: the degree against `max_exponent` and the width of
/// `i64`, then the storage cost at scope `Value`. Charges nothing.
fn check_operands<K>(
    ring: &PolynomialRing<K>,
    dividend: &Polynomial<K>,
    divisor: &Polynomial<K>,
    context: &Context,
) -> Result<()>
where
    K: CoefficientRing,
{
    terms::check(&dividend.terms, &ring.variable, context)?;
    terms::check(&divisor.terms, &ring.variable, context)
}

/// The long division of `dividend` by `divisor`: the zero test of the
/// divisor, the checks of the operands, the inverse $u$ of the leading
/// coefficient of the divisor, and then the steps. The first step reads the
/// dividend; without a step, the remainder is a copy of the dividend, one
/// unit per term.
fn long_division<K>(
    ring: &PolynomialRing<K>,
    dividend: &Polynomial<K>,
    divisor: &Polynomial<K>,
    quotient: PolynomialQuotient,
    context: &mut Context,
) -> Result<LongDivision<K::Element>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let leading = match divisor.terms.last_term() {
        Some((_, leading)) => leading,
        None => return Err(division_by_zero()),
    };
    check_operands(ring, dividend, divisor, context)?;
    let inverse = ring.coefficients.inverse(leading, context)?;
    let mut collected = Vec::new();
    let remainder = match step_shift(&dividend.terms, &divisor.terms) {
        None => copied_terms(&dividend.terms, context)?,
        Some(shift) => {
            context.charge(STEP_CHARGE)?;
            let working = division_step(
                ring,
                &dividend.terms,
                (&divisor.terms, &inverse),
                shift,
                (&mut collected, quotient),
                context,
            )?;
            remaining_steps(
                ring,
                working,
                (&divisor.terms, &inverse),
                &mut collected,
                quotient,
                context,
            )?
        }
    };
    Ok((collected, remainder))
}

/// The terms of `terms` copied: one unit per term.
fn copied_terms<E: Clone>(
    terms: &PolynomialTerms<E>,
    context: &mut Context,
) -> Result<PolynomialTerms<E>> {
    context.charge(terms.len() as u64)?;
    Ok(terms.clone())
}

/// The shift $d - m$ of the next step of long division on the working
/// remainder `working`, of degree $d$, by `divisor`, of degree $m$; `None`
/// when `working` is zero or $d \lt m$, and the division is done.
fn step_shift<E>(working: &PolynomialTerms<E>, divisor: &PolynomialTerms<E>) -> Option<u64> {
    match (working.last_degree(), divisor.last_degree()) {
        (Some(degree), Some(divisor_degree)) => {
            if degree < divisor_degree {
                None
            } else {
                Some(degree - divisor_degree)
            }
        }
        _ => None,
    }
}

/// The steps of long division after the first, from the working remainder
/// `working`, while it has a step; each charges one unit. Returns the last
/// working remainder, the remainder.
fn remaining_steps<K>(
    ring: &PolynomialRing<K>,
    working: PolynomialTerms<K::Element>,
    divisor: (&PolynomialTerms<K::Element>, &K::Element),
    collected: &mut Vec<(u64, K::Element)>,
    quotient: PolynomialQuotient,
    context: &mut Context,
) -> Result<PolynomialTerms<K::Element>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let mut working = working;
    while let Some(shift) = step_shift(&working, divisor.0) {
        context.charge(STEP_CHARGE)?;
        working = division_step(
            ring,
            &working,
            divisor,
            shift,
            (&mut *collected, quotient),
            context,
        )?;
    }
    Ok(working)
}

/// One step of long division on the working remainder `working`, whose
/// leading term is $c x^d$, by `divisor` $= b$, with $u$ the inverse of its
/// leading coefficient and `shift` $= d - \deg b$: the quotient coefficient
/// $c u$, tested for zero and recorded at the degree `shift` when the
/// quotient is kept, and `working` minus $(c u) x^{\mathrm{shift}} b$, formed
/// in one loop over the terms of both. The step must lower the degree of the
/// working remainder; a step that does not is a broken invariant.
fn division_step<K>(
    ring: &PolynomialRing<K>,
    working: &PolynomialTerms<K::Element>,
    divisor: (&PolynomialTerms<K::Element>, &K::Element),
    shift: u64,
    quotient: (&mut Vec<(u64, K::Element)>, PolynomialQuotient),
    context: &mut Context,
) -> Result<PolynomialTerms<K::Element>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let (divisor, inverse) = divisor;
    let (collected, kept) = quotient;
    let (degree, leading) = match working.last_term() {
        Some(term) => term,
        None => return Err(internal("a division step on the zero polynomial")),
    };
    let factor = ring.coefficients.multiply(leading, inverse, context)?;
    if arithmetic::is_zero(&ring.coefficients, &factor, context)? {
        return Err(internal("a quotient coefficient that is zero"));
    }
    let difference = subtract_shifted(ring, working, divisor, (shift, &factor), context)?;
    if lowers_degree(&difference, degree) {
        match kept {
            PolynomialQuotient::Kept => collected.push((shift, factor)),
            PolynomialQuotient::Dropped => {}
        }
        Ok(difference)
    } else {
        Err(internal("a division step that does not lower the degree"))
    }
}

/// Whether the degree of `terms` lies below `degree`; the zero polynomial has
/// no degree and does.
fn lowers_degree<E>(terms: &PolynomialTerms<E>, degree: u64) -> bool {
    match terms.last_degree() {
        Some(last) => last < degree,
        None => true,
    }
}

/// The terms of `working` minus `factor` $= f x^s$ times `divisor`, merged
/// in increasing degree. Each step charges one unit and takes the next term
/// of `working`, which is copied, or of the shifted `divisor`, whose
/// coefficient is multiplied by $f$ and negated, or both when their degrees
/// are equal, whose difference is tested for zero.
fn subtract_shifted<K>(
    ring: &PolynomialRing<K>,
    working: &PolynomialTerms<K::Element>,
    divisor: &PolynomialTerms<K::Element>,
    factor: (u64, &K::Element),
    context: &mut Context,
) -> Result<PolynomialTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut difference =
        PolynomialTerms::with_capacity(working.len().saturating_add(divisor.len()));
    let mut cursor = PolynomialCursor { left: 0, right: 0 };
    while cursor.left < working.len() || cursor.right < divisor.len() {
        context.charge(STEP_CHARGE)?;
        shifted_step(
            ring,
            (working, divisor),
            factor,
            &mut cursor,
            &mut difference,
            context,
        )?;
    }
    Ok(difference)
}

/// One step of [`subtract_shifted`] at the cursor: the term of `working` of
/// lower degree is copied, the term of the shifted divisor of lower degree is
/// subtracted from nothing, and two terms of the same degree are subtracted.
///
/// In a step of long division both operands end at the degree of the working
/// remainder, so neither runs out before the other and the two arms for one
/// operand alone are not reached; they keep the difference right for any
/// operands, as the arms of a merge do.
fn shifted_step<K>(
    ring: &PolynomialRing<K>,
    operands: (&PolynomialTerms<K::Element>, &PolynomialTerms<K::Element>),
    factor: (u64, &K::Element),
    cursor: &mut PolynomialCursor,
    difference: &mut PolynomialTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let (working, divisor) = operands;
    let (shift, scale) = factor;
    match (working.term(cursor.left), divisor.term(cursor.right)) {
        (Some((low, value)), None) => {
            difference.push(&ring.coefficients, low, value.clone())?;
            cursor.left += 1;
            Ok(())
        }
        (None, Some((degree, value))) => {
            let high = shifted_degree(shift, degree)?;
            push_subtracted(ring, high, None, (scale, value), difference, context)?;
            cursor.right += 1;
            Ok(())
        }
        (Some((low, first)), Some((degree, second))) => {
            let high = shifted_degree(shift, degree)?;
            if low < high {
                difference.push(&ring.coefficients, low, first.clone())?;
                cursor.left += 1;
            } else if high < low {
                push_subtracted(ring, high, None, (scale, second), difference, context)?;
                cursor.right += 1;
            } else {
                push_subtracted(ring, low, Some(first), (scale, second), difference, context)?;
                cursor.left += 1;
                cursor.right += 1;
            }
            Ok(())
        }
        (None, None) => Err(internal("a division step past both operands")),
    }
}

/// The degree `degree` of a term of the divisor, shifted by `shift`. The
/// shifted degree is at most the degree of the working remainder, so the sum
/// fits; a sum that does not is a broken invariant.
fn shifted_degree(shift: u64, degree: u64) -> Result<u64> {
    match shift.checked_add(degree) {
        Some(shifted) => Ok(shifted),
        None => Err(internal("a shifted degree beyond u64::MAX")),
    }
}

/// Appends at `degree` the term `minuend` minus the product of `factor`:
/// the product of the two coefficients, tested for zero; then the negation
/// of a product that is not zero when there is no `minuend`, and otherwise
/// `minuend` less the product, tested for zero, or `minuend` itself when the
/// product is zero.
fn push_subtracted<K>(
    ring: &PolynomialRing<K>,
    degree: u64,
    minuend: Option<&K::Element>,
    factor: (&K::Element, &K::Element),
    difference: &mut PolynomialTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let (scale, value) = factor;
    let product = ring.coefficients.multiply(scale, value, context)?;
    let vanishes = arithmetic::is_zero(&ring.coefficients, &product, context)?;
    match (minuend, vanishes) {
        (None, true) => Ok(()),
        (None, false) => {
            let negated = ring.coefficients.negate(&product, context)?;
            difference.push(&ring.coefficients, degree, negated)
        }
        (Some(first), true) => difference.push(&ring.coefficients, degree, first.clone()),
        (Some(first), false) => {
            let value = ring.coefficients.subtract(first, &product, context)?;
            if !arithmetic::is_zero(&ring.coefficients, &value, context)? {
                difference.push(&ring.coefficients, degree, value)?;
            }
            Ok(())
        }
    }
}

/// The quotient of a long division from its terms `collected`, which come
/// in decreasing degree: written in increasing degree, one unit per term.
fn quotient_terms<K>(
    ring: &PolynomialRing<K>,
    collected: Vec<(u64, K::Element)>,
    context: &mut Context,
) -> Result<PolynomialTerms<K::Element>>
where
    K: CoefficientRing,
{
    let mut collected = collected;
    let mut quotient = PolynomialTerms::with_capacity(collected.len());
    while let Some((degree, coefficient)) = collected.pop() {
        context.charge(STEP_CHARGE)?;
        quotient.push(&ring.coefficients, degree, coefficient)?;
    }
    Ok(quotient)
}

// ---------------------------------------------------------------------------
// The monic form and the monic GCD

/// The monic form of `polynomial`: the zero polynomial for the zero
/// polynomial, admitted; otherwise the inverse $u$ of its leading
/// coefficient, and the polynomial scaled by $u$, admitted.
pub(super) fn monic<K>(
    ring: &PolynomialRing<K>,
    polynomial: &Polynomial<K>,
    context: &mut Context,
) -> Result<Polynomial<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let leading = match polynomial.terms.last_term() {
        Some((_, leading)) => leading,
        None => return arithmetic::admit(ring, PolynomialTerms::new(), context),
    };
    let inverse = ring.coefficients.inverse(leading, context)?;
    scaled(ring, polynomial, &inverse, context)
}

/// `polynomial` times the element `factor`: for each term, one unit, the
/// product of `factor` and its coefficient and the zero test of the
/// product, as a row of a product; then admitted.
fn scaled<K>(
    ring: &PolynomialRing<K>,
    polynomial: &Polynomial<K>,
    factor: &K::Element,
    context: &mut Context,
) -> Result<Polynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let terms = arithmetic::scaled_terms(ring, (0, factor), &polynomial.terms, context)?;
    arithmetic::admit(ring, terms, context)
}

/// The monic GCD of `left` and `right` by the Euclidean algorithm: while the
/// second of two remainders is not zero, one unit and the remainder of the
/// first by the second, as [`remainder`]; then the monic form of the last
/// remainder that is not zero, or of zero. The first two rounds read the
/// operands.
pub(super) fn gcd<K>(
    ring: &PolynomialRing<K>,
    left: &Polynomial<K>,
    right: &Polynomial<K>,
    context: &mut Context,
) -> Result<Polynomial<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    if right.is_zero() {
        return monic(ring, left, context);
    }
    context.charge(STEP_CHARGE)?;
    let first = remainder(ring, left, right, context)?;
    if first.is_zero() {
        return monic(ring, right, context);
    }
    context.charge(STEP_CHARGE)?;
    let second = remainder(ring, right, &first, context)?;
    let last = euclid(ring, first, second, context)?;
    monic(ring, &last, context)
}

/// The rounds of the Euclidean algorithm from the remainders `previous` and
/// `current`, while `current` is not zero; each charges one unit. Returns
/// the last remainder that is not zero.
fn euclid<K>(
    ring: &PolynomialRing<K>,
    previous: Polynomial<K>,
    current: Polynomial<K>,
    context: &mut Context,
) -> Result<Polynomial<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let mut previous = previous;
    let mut current = current;
    while !current.is_zero() {
        context.charge(STEP_CHARGE)?;
        let next = remainder(ring, &previous, &current, context)?;
        previous = current;
        current = next;
    }
    Ok(previous)
}

// ---------------------------------------------------------------------------
// The extended GCD

/// The extended GCD $(s, t, g)$ of `left` $= a$ and `right` $= b$, with
/// $s a + t b = g$ and the cofactors of lowest degree: the polynomials one
/// and zero, as `one` and `zero` build them; then the extended Euclidean
/// algorithm from the states $(1, 0, a)$ and $(0, 1, b)$, each round one
/// unit and [`bezout_round`]; then the last state with a remainder that is
/// not zero, scaled to its monic form, or $(0, 0, 0)$. The first two rounds
/// read the operands.
pub(super) fn extended_gcd<K>(
    ring: &PolynomialRing<K>,
    left: &Polynomial<K>,
    right: &Polynomial<K>,
    context: &mut Context,
) -> Result<PolynomialBezout<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let one = ring.one(context)?;
    let zero = ring.zero(context)?;
    if right.is_zero() {
        return bezout_result(ring, (&one, &zero, left), context);
    }
    context.charge(STEP_CHARGE)?;
    let first = bezout_round(ring, (&one, &zero, left), (&zero, &one, right), context)?;
    if first.remainder.is_zero() {
        return bezout_result(ring, (&zero, &one, right), context);
    }
    context.charge(STEP_CHARGE)?;
    let second = bezout_round(ring, (&zero, &one, right), parts(&first), context)?;
    let last = bezout_rounds(ring, first, second, context)?;
    bezout_result(ring, parts(&last), context)
}

/// The cofactors and the remainder of `state`.
const fn parts<K: CoefficientRing>(
    state: &BezoutState<K>,
) -> (&Polynomial<K>, &Polynomial<K>, &Polynomial<K>) {
    (&state.left, &state.right, &state.remainder)
}

/// One round of the extended Euclidean algorithm on the states `previous`
/// $= (s_0, t_0, r_0)$ and `current` $= (s_1, t_1, r_1)$: the division
/// with remainder $(q, r)$ of $r_0$ by $r_1$, then $s_0 - q s_1$ and
/// $t_0 - q t_1$, each a product and a difference, as `multiply` and
/// `subtract`. Returns the state $(s_0 - q s_1, t_0 - q t_1, r)$.
fn bezout_round<K>(
    ring: &PolynomialRing<K>,
    previous: (&Polynomial<K>, &Polynomial<K>, &Polynomial<K>),
    current: (&Polynomial<K>, &Polynomial<K>, &Polynomial<K>),
    context: &mut Context,
) -> Result<BezoutState<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let division = divide_with_remainder(ring, previous.2, current.2, context)?;
    let product = arithmetic::multiply(ring, &division.quotient, current.0, context)?;
    let left = arithmetic::subtract(ring, previous.0, &product, context)?;
    let product = arithmetic::multiply(ring, &division.quotient, current.1, context)?;
    let right = arithmetic::subtract(ring, previous.1, &product, context)?;
    Ok(BezoutState {
        left,
        right,
        remainder: division.remainder,
    })
}

/// The rounds of the extended Euclidean algorithm from the states
/// `previous` and `current`, while the remainder of `current` is not zero;
/// each charges one unit. Returns the last state whose remainder is not
/// zero.
fn bezout_rounds<K>(
    ring: &PolynomialRing<K>,
    previous: BezoutState<K>,
    current: BezoutState<K>,
    context: &mut Context,
) -> Result<BezoutState<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let mut previous = previous;
    let mut current = current;
    while !current.remainder.is_zero() {
        context.charge(STEP_CHARGE)?;
        let next = bezout_round(ring, parts(&previous), parts(&current), context)?;
        previous = current;
        current = next;
    }
    Ok(previous)
}

/// The extended GCD of the last state `last` $= (s, t, r)$: $(0, 0, 0)$, each
/// admitted, when $r$ is zero; otherwise the inverse $u$ of the leading
/// coefficient of $r$, and $s$, $t$ and $r$, in this order, each scaled by
/// $u$ as the monic form scales and admitted.
fn bezout_result<K>(
    ring: &PolynomialRing<K>,
    last: (&Polynomial<K>, &Polynomial<K>, &Polynomial<K>),
    context: &mut Context,
) -> Result<PolynomialBezout<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let (left, right, remainder) = last;
    match remainder.terms.last_term() {
        None => {
            let left = arithmetic::admit(ring, PolynomialTerms::new(), context)?;
            let right = arithmetic::admit(ring, PolynomialTerms::new(), context)?;
            let gcd = arithmetic::admit(ring, PolynomialTerms::new(), context)?;
            Ok(PolynomialBezout { left, right, gcd })
        }
        Some((_, leading)) => {
            let inverse = ring.coefficients.inverse(leading, context)?;
            let left = scaled(ring, left, &inverse, context)?;
            let right = scaled(ring, right, &inverse, context)?;
            let gcd = scaled(ring, remainder, &inverse, context)?;
            Ok(PolynomialBezout { left, right, gcd })
        }
    }
}

// ---------------------------------------------------------------------------
// Modular powers

/// $a^k$ modulo $m$: `DivisionByZero` for the zero polynomial $m$, before
/// any check or charge. For $k = 0$, the remainder of the polynomial one by
/// $m$, without reading $a$. For $k \ge 1$, the remainder $a'$ of $a$ by
/// $m$, and then each bit of $k$ below its highest one, from the top, one
/// unit, the square of the power and its remainder by $m$, and when the bit
/// is set the product with $a'$ and its remainder by $m$, each as
/// `multiply` and [`remainder`].
pub(super) fn power_mod<K>(
    ring: &PolynomialRing<K>,
    base: &Polynomial<K>,
    exponent: u64,
    modulus: &Polynomial<K>,
    context: &mut Context,
) -> Result<Polynomial<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    if modulus.is_zero() {
        return Err(division_by_zero());
    }
    if exponent == 0 {
        let one = ring.one(context)?;
        return remainder(ring, &one, modulus, context);
    }
    let reduced = remainder(ring, base, modulus, context)?;
    let bit = arithmetic::highest_bit(exponent) / 2;
    if bit == 0 {
        return Ok(reduced);
    }
    context.charge(STEP_CHARGE)?;
    let power = modular_step(
        ring,
        (&reduced, &reduced),
        modulus,
        exponent & bit != 0,
        context,
    )?;
    modular_bits(ring, power, (&reduced, modulus), exponent, bit / 2, context)
}

/// The bits of `exponent` from `bit` down, each one unit and
/// [`modular_step`] on `power`, with the reduced base and the modulus of
/// `operands`.
fn modular_bits<K>(
    ring: &PolynomialRing<K>,
    power: Polynomial<K>,
    operands: (&Polynomial<K>, &Polynomial<K>),
    exponent: u64,
    bit: u64,
    context: &mut Context,
) -> Result<Polynomial<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let (reduced, modulus) = operands;
    let mut power = power;
    let mut bit = bit;
    while bit > 0 {
        context.charge(STEP_CHARGE)?;
        power = modular_step(
            ring,
            (&power, reduced),
            modulus,
            exponent & bit != 0,
            context,
        )?;
        bit /= 2;
    }
    Ok(power)
}

/// One bit of a modular power: the square of the power of `factors` and its
/// remainder by `modulus`, and when `set`, the product of that remainder
/// with the reduced base of `factors` and its remainder by `modulus`.
fn modular_step<K>(
    ring: &PolynomialRing<K>,
    factors: (&Polynomial<K>, &Polynomial<K>),
    modulus: &Polynomial<K>,
    set: bool,
    context: &mut Context,
) -> Result<Polynomial<K>>
where
    K: CoefficientField<Undecided = Infallible>,
{
    let (power, reduced) = factors;
    let square = arithmetic::multiply(ring, power, power, context)?;
    let squared = remainder(ring, &square, modulus, context)?;
    if set {
        let product = arithmetic::multiply(ring, &squared, reduced, context)?;
        remainder(ring, &product, modulus, context)
    } else {
        Ok(squared)
    }
}
