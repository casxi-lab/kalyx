//! Numerical kernel and evaluation framework: exact dyadic rounding, precision
//! configuration, rational-endpoint real and complex enclosures, series
//! summation, evaluation target trait and elementary kernel dispatch, and
//! numerical result types.
//!
//! Every operation validates its domain and precision bounds before charging
//! work, bounds working precision by `Limits::max_integer_bits`, checks
//! storage through `Context::check_storage` at `LimitScope::Value`, and
//! charges every arithmetic and series step deterministically through
//! `Context`.

pub(crate) mod driver;
pub(crate) mod elementary;
pub(crate) mod framework;
mod interval;
mod result;
mod summer;

#[cfg(test)]
mod dyadic_tests;
#[cfg(test)]
mod rb_tests;

use std::cmp::Ordering;
use std::fmt;

use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, MathState, Result, Settled};

pub use driver::{CertifiedEnclosure, approximate};
pub use framework::{
    ComplexBallTarget, ComplexKernel, EvalTarget, RealBallTarget, RealKernel, dispatch_complex,
    dispatch_complex_abs, dispatch_complex_argument, dispatch_complex_power, dispatch_real,
    dispatch_real_pi,
};
pub use interval::ComplexBall;
pub use interval::RealBall;
pub use result::{NumericMethod, NumericResult, NumericStatus, assess_complex, assess_real};

/// Rounding mode for exact dyadic rounding of rationals.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Rounding {
    NearestEven,
    Down,
    Up,
    TowardZero,
    AwayFromZero,
}

/// Reads `nearest`, `down`, `up`, `zero` or `away`, the names used by
/// `Display`; any other text is a syntax error without a span.
impl std::str::FromStr for Rounding {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self> {
        match text {
            "nearest" => Ok(Self::NearestEven),
            "down" => Ok(Self::Down),
            "up" => Ok(Self::Up),
            "zero" => Ok(Self::TowardZero),
            "away" => Ok(Self::AwayFromZero),
            _ => Err(Error::new(
                FaultKind::Syntax,
                None,
                "expected nearest, down, up, zero or away rounding",
            )),
        }
    }
}

impl Rounding {
    /// Whether rounding by this mode can give `value` when it stands in
    /// `relation` to the exact value. The exponent has no lower bound, so only
    /// an exact zero rounds to zero.
    fn allows(self, value: &Rational, relation: Ordering) -> bool {
        if value.is_zero() || matches!(relation, Ordering::Equal) {
            return matches!(relation, Ordering::Equal);
        }
        let grows = matches!(relation, Ordering::Greater);
        match self {
            Self::NearestEven => true,
            Self::Up => grows,
            Self::Down => !grows,
            Self::TowardZero => grows == value.is_negative(),
            Self::AwayFromZero => grows != value.is_negative(),
        }
    }
}

impl fmt::Display for Rounding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NearestEven => "nearest",
            Self::Down => "down",
            Self::Up => "up",
            Self::TowardZero => "zero",
            Self::AwayFromZero => "away",
        })
    }
}

/// A finite rational rounded to a binary significand precision, together with
/// the exact comparison of the rounded value against the original input.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoundedReal {
    value: Rational,
    bits: u32,
    rounding: Rounding,
    relation: Ordering,
}

impl RoundedReal {
    /// The rounded value with these fields, which were decoded and are taken as
    /// they are. The caller checked them against its limits and keeps the value
    /// only when [`is_attainable`](Self::is_attainable) holds.
    pub(crate) const fn from_fields(
        value: Rational,
        bits: u32,
        rounding: Rounding,
        relation: Ordering,
    ) -> Self {
        Self {
            value,
            bits,
            rounding,
            relation,
        }
    }

    /// Whether [`round_rational`] can give this value: it is representable in
    /// its bits, and its rounding mode allows its relation to the exact value.
    pub(crate) fn is_attainable(&self) -> bool {
        self.value.is_dyadic_within(u64::from(self.bits))
            && self.rounding.allows(&self.value, self.relation)
    }

    /// Whether `self` and `other` hold the same fields, for one unit and one for
    /// the value.
    pub(crate) fn same_fields(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(2)?;
        Ok(self == other)
    }

    pub fn value(&self) -> &Rational {
        &self.value
    }

    pub fn bits(&self) -> u32 {
        self.bits
    }

    pub fn rounding(&self) -> Rounding {
        self.rounding
    }

    /// Comparison of the rounded value with the exact input value.
    pub fn relation(&self) -> Ordering {
        self.relation
    }

    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "used by the round command entry in release 0.3")
    )]
    pub(crate) fn storage_cost(&self, context: &mut Context) -> Result<Storage> {
        precision_bits(self.bits, context)?;
        storage_of(&self.value, context)
    }
}

impl StorageCost for RoundedReal {
    fn storage(&self) -> Storage {
        Storage::new(1, 1).saturating_add(self.value.storage())
    }
}

impl fmt::Display for RoundedReal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}; bits: {}; rounding: {}; relation: {:?}",
            self.value, self.bits, self.rounding, self.relation
        )
    }
}

/// Correctly rounds a finite exact rational to a binary significand precision.
pub fn round_rational(
    value: &Rational,
    bits: u32,
    rounding: Rounding,
    context: &mut Context,
) -> Result<RoundedReal> {
    check_precision_bits(bits, context)?;
    validate_rational(value, context)?;
    context.charge(1)?;
    let value = canonical(value, context)?;
    let result = round(&value, bits, rounding, context)?;
    let relation = compare(&result, &value, context)?;
    Ok(RoundedReal {
        value: result,
        bits,
        rounding,
        relation,
    })
}

/// Precision, tolerance, guard-bit, and iteration settings for numerical
/// evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Precision {
    bits: u32,
    rounding: Rounding,
    absolute_tolerance: Rational,
    relative_tolerance: Rational,
    initial_guard_bits: u32,
    max_guard_bits: u32,
    max_iterations: usize,
}

impl Precision {
    /// The settings with these fields, which were decoded and are taken as they
    /// are; `guards` holds the initial and the maximum guard bits. The caller
    /// checked the fields against its limits and keeps the settings only when
    /// [`is_admissible`](Self::is_admissible) holds.
    pub(crate) const fn from_fields(
        bits: u32,
        rounding: Rounding,
        absolute_tolerance: Rational,
        relative_tolerance: Rational,
        guards: (u32, u32),
        max_iterations: usize,
    ) -> Self {
        Self {
            bits,
            rounding,
            absolute_tolerance,
            relative_tolerance,
            initial_guard_bits: guards.0,
            max_guard_bits: guards.1,
            max_iterations,
        }
    }

    /// Whether the tolerances are nonnegative and not both zero, and the
    /// initial guard is at most the maximum: the conditions of
    /// [`with_tolerances`](Self::with_tolerances) and
    /// [`with_guard_bits`](Self::with_guard_bits).
    pub(crate) fn is_admissible(&self) -> bool {
        !self.absolute_tolerance.is_negative()
            && !self.relative_tolerance.is_negative()
            && !(self.absolute_tolerance.is_zero() && self.relative_tolerance.is_zero())
            && self.initial_guard_bits <= self.max_guard_bits
    }

    /// Whether `self` and `other` hold the same fields, for one unit and one per
    /// tolerance.
    pub(crate) fn same_fields(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(3)?;
        Ok(self == other)
    }

    pub fn new(bits: u32, rounding: Rounding, context: &mut Context) -> Result<Self> {
        precision_bits(bits, context)?;
        let tolerance = power_two(1 - (bits as i64), context)?;
        let max_bits = context.limits().max_integer_bits;
        let cap = if max_bits < u32::MAX as u64 {
            max_bits
        } else {
            u32::MAX as u64
        };
        let spare = cap.saturating_sub(bits as u64) as u32;
        let initial_guard_bits = if 16 < spare { 16 } else { spare };
        let max_guard_bits = if 256 < spare { 256 } else { spare };
        let result = Self {
            bits,
            rounding,
            absolute_tolerance: tolerance.clone(),
            relative_tolerance: tolerance,
            initial_guard_bits,
            max_guard_bits,
            max_iterations: 4_096,
        };
        result.storage_cost(context)?;
        Ok(result)
    }

    pub fn with_tolerances(
        &self,
        absolute: &Rational,
        relative: &Rational,
        context: &mut Context,
    ) -> Result<Self> {
        if absolute.is_negative()
            || relative.is_negative()
            || (absolute.is_zero() && relative.is_zero())
        {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "numeric tolerances must be nonnegative and not both zero",
            ));
        }
        self.storage_cost(context)?;
        let absolute = canonical(absolute, context)?;
        let relative = canonical(relative, context)?;
        let mut result = self.clone();
        result.absolute_tolerance = absolute;
        result.relative_tolerance = relative;
        result.storage_cost(context)?;
        Ok(result)
    }

    pub fn with_guard_bits(
        &self,
        initial: u32,
        maximum: u32,
        context: &mut Context,
    ) -> Result<Self> {
        if initial > maximum {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "initial guard precision exceeds the maximum",
            ));
        }
        let total_bits = (self.bits as u64) + (maximum as u64);
        context.check_width_at(
            LimitField::IntegerBits,
            u32::MAX as u64,
            Some(total_bits),
            None,
        )?;
        self.storage_cost(context)?;
        let mut result = self.clone();
        result.initial_guard_bits = initial;
        result.max_guard_bits = maximum;
        result.storage_cost(context)?;
        Ok(result)
    }

    pub fn with_max_iterations(&self, maximum: usize, context: &mut Context) -> Result<Self> {
        self.storage_cost(context)?;
        let mut result = self.clone();
        result.max_iterations = maximum;
        result.storage_cost(context)?;
        Ok(result)
    }

    pub fn bits(&self) -> u32 {
        self.bits
    }

    pub fn rounding(&self) -> Rounding {
        self.rounding
    }

    pub fn absolute_tolerance(&self) -> &Rational {
        &self.absolute_tolerance
    }

    pub fn relative_tolerance(&self) -> &Rational {
        &self.relative_tolerance
    }

    pub fn initial_guard_bits(&self) -> u32 {
        self.initial_guard_bits
    }

    pub fn max_guard_bits(&self) -> u32 {
        self.max_guard_bits
    }

    pub fn max_iterations(&self) -> usize {
        self.max_iterations
    }

    pub(crate) fn storage_cost(&self, context: &mut Context) -> Result<Storage> {
        precision_bits(self.bits, context)?;
        let total_bits = (self.bits as u64) + (self.max_guard_bits as u64);
        context.check_width_at(
            LimitField::IntegerBits,
            u32::MAX as u64,
            Some(total_bits),
            None,
        )?;
        storage_of_pair(&self.absolute_tolerance, &self.relative_tolerance, context)
    }
}

impl StorageCost for Precision {
    fn storage(&self) -> Storage {
        Storage::new(1, 1)
            .saturating_add(self.absolute_tolerance.storage())
            .saturating_add(self.relative_tolerance.storage())
    }
}

impl fmt::Display for Precision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "bits: {}; rounding: {}; abs: {}; rel: {}; guards: {}..{}; iterations: {}",
            self.bits,
            self.rounding,
            self.absolute_tolerance,
            self.relative_tolerance,
            self.initial_guard_bits,
            self.max_guard_bits,
            self.max_iterations
        )
    }
}

/// The fault `kind` with the text `message` and no span.
fn fault(kind: FaultKind, message: &str) -> Error {
    Error::new(kind, None, message)
}

/// Validates that `bits` is positive and within `max_integer_bits`, without
/// charging work.
pub(crate) fn check_precision_bits(bits: u32, context: &Context) -> Result<()> {
    if bits == 0 {
        return Err(fault(
            FaultKind::OutsideDomain,
            "numeric precision must be positive",
        ));
    }
    context.check(LimitField::IntegerBits, bits as u64)
}

/// Validates `bits` at zero work and then charges one work unit.
pub(crate) fn precision_bits(bits: u32, context: &mut Context) -> Result<()> {
    check_precision_bits(bits, context)?;
    context.charge(1)
}

/// Checks that the parts of `q` fit within `max_integer_bits`.
pub(crate) fn validate_rational(q: &Rational, context: &Context) -> Result<()> {
    context.check(LimitField::IntegerBits, q.bit_length())
}

/// Checks a rational against the receiving integer-bit limit and charges work
/// proportional to its bit length. Rationals in kalyx are always canonical.
pub(crate) fn canonical(q: &Rational, context: &mut Context) -> Result<Rational> {
    validate_rational(q, context)?;
    let work = q
        .numerator()
        .bits()
        .saturating_add(q.denominator().bits())
        .saturating_add(1);
    context.charge(work)?;
    context.charge(0)?;
    Ok(q.clone())
}

/// Compares two rationals through the charged comparison of `Rational`.
pub(crate) fn compare(a: &Rational, b: &Rational, context: &mut Context) -> Result<Ordering> {
    a.compare(b, context)
}

/// The exact rational `2^exponent`, checking `max_integer_bits` before
/// charging `|exponent| + 1` work units.
pub(crate) fn power_two(exponent: i64, context: &mut Context) -> Result<Rational> {
    let shift = magnitude(exponent);
    context.check(LimitField::IntegerBits, shift.saturating_add(1))?;
    if shift > usize::MAX as u64 {
        context.check_width_at(
            LimitField::IntegerBits,
            usize::MAX as u64,
            Some(shift),
            None,
        )?;
    }
    context.charge(shift.saturating_add(1))?;
    let shift = shift as usize;
    Ok(Rational::power_of_two_unchecked(exponent >= 0, shift))
}

/// The floor of the base-2 logarithm of a positive rational `q`.
pub(crate) fn floor_log2(q: &Rational, context: &mut Context) -> Result<i64> {
    debug_assert!(q.is_positive());
    let numer_bits = q.numerator().bits();
    let denom_bits = q.denominator().bits();
    context.check_width_at(
        LimitField::IntegerBits,
        i64::MAX as u64,
        Some(numer_bits),
        None,
    )?;
    context.check_width_at(
        LimitField::IntegerBits,
        i64::MAX as u64,
        Some(denom_bits),
        None,
    )?;
    let a = numer_bits as i64;
    let b = denom_bits as i64;
    let guess = a - b;
    let comparison = compare(q, &power_two(guess, context)?, context)?;
    Ok(match comparison {
        Ordering::Less => guess - 1,
        Ordering::Equal | Ordering::Greater => guess,
    })
}

/// The magnitude of `value` as a `u64`, equal to `i64::unsigned_abs`,
/// computed in arithmetic that cannot overflow: a negative value is first
/// moved one step towards zero, so that `i64::MIN` becomes `i64::MAX` before
/// it is negated.
pub(crate) fn magnitude(value: i64) -> u64 {
    if value >= 0 {
        value as u64
    } else {
        (-(value + 1)) as u64 + 1
    }
}

/// Rounds `q` to `bits` significant binary digits in the mode `mode`.
pub(crate) fn round(
    q: &Rational,
    bits: u32,
    mode: Rounding,
    context: &mut Context,
) -> Result<Rational> {
    check_precision_bits(bits, context)?;
    validate_rational(q, context)?;
    context.charge(1)?;
    if q.is_zero() {
        return Ok(Rational::from(0_i64));
    }
    let absolute = q.abs_unchecked();
    let floor = floor_log2(&absolute, context)?;
    let exponent = match floor.checked_sub(bits as i64 - 1) {
        Some(exponent) => exponent,
        None => {
            context.check_width_at(LimitField::IntegerBits, i64::MAX as u64, None, None)?;
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "numeric rounding exponent overflow",
            ));
        }
    };
    let shift = magnitude(exponent);
    let shifted_bits = if exponent < 0 {
        absolute.numerator().bits()
    } else {
        absolute.denominator().bits()
    }
    .saturating_add(shift);
    context.check(LimitField::IntegerBits, shifted_bits)?;
    if shift > usize::MAX as u64 {
        context.check_width_at(
            LimitField::IntegerBits,
            usize::MAX as u64,
            Some(shift),
            None,
        )?;
    }
    context.charge(shifted_bits.saturating_add(1))?;
    let shift_usize = shift as usize;
    let (numerator, denominator) = if exponent < 0 {
        (
            absolute.numerator().shl_bits(shift_usize),
            absolute.denominator().clone(),
        )
    } else {
        (
            absolute.numerator().clone(),
            absolute.denominator().shl_bits(shift_usize),
        )
    };
    let (mut significand, remainder) = numerator.div_rem_rounded(&denominator)?;
    let up = if remainder.is_zero() {
        false
    } else {
        match mode {
            Rounding::NearestEven => {
                context.check(LimitField::IntegerBits, remainder.bits().saturating_add(1))?;
                let twice = remainder.shl_bits(1);
                match twice.cmp(&denominator) {
                    Ordering::Greater => true,
                    Ordering::Equal => significand.is_odd(),
                    Ordering::Less => false,
                }
            }
            Rounding::Down => q.is_negative(),
            Rounding::Up => q.is_positive(),
            Rounding::TowardZero => false,
            Rounding::AwayFromZero => true,
        }
    };
    if up {
        context.check(
            LimitField::IntegerBits,
            significand.bits().saturating_add(1),
        )?;
        significand = significand.increment();
    }
    if q.is_negative() {
        significand = significand.negated();
    }
    let result = if exponent >= 0 {
        context.check(
            LimitField::IntegerBits,
            significand.bits().saturating_add(shift),
        )?;
        Rational::from(significand.shl_bits(shift_usize))
    } else {
        context.check(LimitField::IntegerBits, shift.saturating_add(1))?;
        Rational::dyadic_unchecked(significand, shift)
    };
    context.charge(1)?;
    validate_rational(&result, context)?;
    Ok(result)
}

/// The storage of `values`: one node and one byte, and for each value, in
/// order, its `Rational` storage cost, checked against the request limits
/// after each value and at the end. Each value is validated and charged one
/// unit first.
fn storage(values: &[Rational], context: &mut Context) -> Result<Storage> {
    let mut cost = Storage::new(1, 1);
    let mut index = 0;
    while index < values.len() {
        cost = stored(&values[index], cost, context)?;
        index += 1;
    }
    bound(cost, context)
}

/// The storage of the single value `q`, as `storage` measures a slice that
/// holds only `q`.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "used by RoundedReal::storage_cost for the round command entry in release 0.3"
    )
)]
fn storage_of(q: &Rational, context: &mut Context) -> Result<Storage> {
    bound(stored(q, Storage::new(1, 1), context)?, context)
}

/// The storage of `a` and then `b`, as `storage` measures a slice that holds
/// them in this order.
fn storage_of_pair(a: &Rational, b: &Rational, context: &mut Context) -> Result<Storage> {
    let cost = stored(a, Storage::new(1, 1), context)?;
    bound(stored(b, cost, context)?, context)
}

/// `cost` with the storage of `q` added, after validating `q` and charging
/// one unit; the sum is checked against the request limits.
fn stored(q: &Rational, cost: Storage, context: &mut Context) -> Result<Storage> {
    validate_rational(q, context)?;
    context.charge(1)?;
    bound(cost.saturating_add(q.storage()), context)
}

/// Checks `cost` against `max_nodes` and `max_storage_bytes` at
/// `LimitScope::Value`, accounting for open frames and reserved temporaries.
pub(crate) fn bound(cost: Storage, context: &Context) -> Result<Storage> {
    context.check_storage(cost, LimitScope::Value)?;
    Ok(cost)
}

#[cfg(test)]
mod keyword_tests {
    use super::*;
    use crate::ErrorKind;

    #[test]
    fn rounding_names_round_trip_and_unknown_names_are_syntax_errors() {
        for rounding in [
            Rounding::NearestEven,
            Rounding::Down,
            Rounding::Up,
            Rounding::TowardZero,
            Rounding::AwayFromZero,
        ] {
            assert_eq!(rounding.to_string().parse::<Rounding>().unwrap(), rounding);
        }
        for name in ["", "Nearest", "nearest-even", "upward"] {
            let error = name.parse::<Rounding>().unwrap_err();
            assert_eq!(
                (error.kind(), error.span()),
                (ErrorKind::Fault(FaultKind::Syntax), None)
            );
        }
    }
}
