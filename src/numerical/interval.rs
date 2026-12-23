//! Rational-endpoint real and complex enclosures.
//!
//! `RealBall` represents a closed finite interval `[lower, upper]` with exact
//! dyadic rational endpoints rounded outward to `bits` binary digits;
//! `ComplexBall` represents a finite axis-aligned rectangle in the complex
//! plane. Division by a point zero returns `FaultKind::DivisionByZero`, while
//! division by a non-point enclosure containing zero settles to
//! `Settled::State(MathState::Undecided)`.

use super::*;

#[cfg(test)]
mod tests;

/// A finite real enclosure with dyadic endpoints.
#[derive(Clone, Debug)]
#[cfg_attr(test, derive(Eq, PartialEq))]
pub struct RealBall {
    lower: Rational,
    upper: Rational,
    bits: u32,
}

impl RealBall {
    /// The enclosure with these fields, which were decoded and are taken as they
    /// are, unlike [`from_bounds`](Self::from_bounds), which rounds. The caller
    /// checked them against its limits, found `lower` at most `upper`, and keeps
    /// the enclosure only when [`is_rounded`](Self::is_rounded) holds.
    pub(crate) const fn from_fields(lower: Rational, upper: Rational, bits: u32) -> Self {
        Self { lower, upper, bits }
    }

    /// Whether the endpoints are representable in the bits of the ball, which
    /// are positive.
    pub(crate) fn is_rounded(&self) -> bool {
        let bits = u64::from(self.bits);
        bits > 0 && self.lower.is_dyadic_within(bits) && self.upper.is_dyadic_within(bits)
    }

    /// Whether `self` and `other` have the same endpoints and bits, for one unit
    /// per endpoint.
    pub(crate) fn same_fields(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(2)?;
        Ok(self.lower == other.lower && self.upper == other.upper && self.bits == other.bits)
    }

    pub fn from_bounds(
        lower: &Rational,
        upper: &Rational,
        bits: u32,
        context: &mut Context,
    ) -> Result<Self> {
        precision_bits(bits, context)?;
        let lower = canonical(lower, context)?;
        let upper = canonical(upper, context)?;
        match compare(&lower, &upper, context)? {
            Ordering::Greater => {
                return Err(Error::new(
                    FaultKind::InvalidInterval,
                    None,
                    "numeric lower endpoint exceeds upper endpoint",
                ));
            }
            Ordering::Less | Ordering::Equal => {}
        }
        let result = Self {
            lower: round(&lower, bits, Rounding::Down, context)?,
            upper: round(&upper, bits, Rounding::Up, context)?,
            bits,
        };
        result.storage_cost(context)?;
        Ok(result)
    }

    pub fn from_rational(value: &Rational, bits: u32, context: &mut Context) -> Result<Self> {
        Self::from_bounds(value, value, bits, context)
    }

    pub fn lower(&self) -> &Rational {
        &self.lower
    }

    pub fn upper(&self) -> &Rational {
        &self.upper
    }

    pub fn bits(&self) -> u32 {
        self.bits
    }

    pub fn is_singleton(&self) -> bool {
        self.lower == self.upper
    }

    pub fn contains_zero(&self) -> bool {
        !self.lower.is_positive() && !self.upper.is_negative()
    }

    pub fn contains(&self, value: &Rational, context: &mut Context) -> Result<bool> {
        self.storage_cost(context)?;
        let value = canonical(value, context)?;
        // The upper endpoint is compared only when the lower one is at most
        // the value.
        match compare(&self.lower, &value, context)? {
            Ordering::Greater => Ok(false),
            Ordering::Less | Ordering::Equal => match compare(&value, &self.upper, context)? {
                Ordering::Greater => Ok(false),
                Ordering::Less | Ordering::Equal => Ok(true),
            },
        }
    }

    pub fn width(&self, context: &mut Context) -> Result<Rational> {
        self.storage_cost(context)?;
        self.upper.subtract(&self.lower, context)
    }

    pub fn midpoint(&self, context: &mut Context) -> Result<Rational> {
        self.storage_cost(context)?;
        let sum = self.lower.add(&self.upper, context)?;
        sum.divide(&Rational::from(2_i64), context)
    }

    pub fn radius(&self, context: &mut Context) -> Result<Rational> {
        let width = self.width(context)?;
        width.divide(&Rational::from(2_i64), context)
    }

    pub fn round(&self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        Self::from_bounds(&self.lower, &self.upper, bits, context)
    }

    pub fn negate(&self, context: &mut Context) -> Result<Self> {
        self.storage_cost(context)?;
        Ok(Self {
            lower: self.upper.negated_unchecked(),
            upper: self.lower.negated_unchecked(),
            bits: self.bits,
        })
    }

    pub fn add(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.pair(other, context)?;
        let lower = self.lower.add(&other.lower, context)?;
        let upper = self.upper.add(&other.upper, context)?;
        Self::from_bounds(&lower, &upper, bits, context)
    }

    pub fn subtract(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.pair(other, context)?;
        let lower = self.lower.subtract(&other.upper, context)?;
        let upper = self.upper.subtract(&other.lower, context)?;
        Self::from_bounds(&lower, &upper, bits, context)
    }

    pub fn multiply(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.pair(other, context)?;
        // The four endpoint products, in the order lower-lower, lower-upper,
        // upper-lower, upper-upper.
        let a = self.lower.multiply(&other.lower, context)?;
        let b = self.lower.multiply(&other.upper, context)?;
        let c = self.upper.multiply(&other.lower, context)?;
        let d = self.upper.multiply(&other.upper, context)?;
        let (lower, upper) = extrema(&[a, b, c, d], context)?;
        Self::from_bounds(&lower, &upper, bits, context)
    }

    pub fn reciprocal(&self, bits: u32, context: &mut Context) -> Result<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if self.contains_zero() && self.is_singleton() {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "numeric divisor enclosure is zero",
            ));
        }
        self.storage_cost(context)?;
        if self.contains_zero() {
            return Ok(Settled::State(MathState::Undecided));
        }
        let one = Rational::from(1_i64);
        let lower = one.divide(&self.upper, context)?;
        let upper = one.divide(&self.lower, context)?;
        Ok(Settled::Value(Self::from_bounds(
            &lower, &upper, bits, context,
        )?))
    }

    pub fn divide(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if other.contains_zero() && other.is_singleton() {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "numeric divisor enclosure is zero",
            ));
        }
        self.pair(other, context)?;
        match other.reciprocal(bits, context)? {
            Settled::Value(inverse) => Ok(Settled::Value(self.multiply(&inverse, bits, context)?)),
            Settled::State(state) => Ok(Settled::State(state)),
        }
    }

    pub fn square(&self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        let a = self.lower.multiply(&self.lower, context)?;
        let b = self.upper.multiply(&self.upper, context)?;
        let (mut lower, upper) = extrema(&[a, b], context)?;
        if self.contains_zero() {
            lower = Rational::from(0_i64);
        }
        Self::from_bounds(&lower, &upper, bits, context)
    }

    pub fn abs(&self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        let (mut lower, upper) = extrema(
            &[self.lower.abs_unchecked(), self.upper.abs_unchecked()],
            context,
        )?;
        if self.contains_zero() {
            lower = Rational::from(0_i64);
        }
        Self::from_bounds(&lower, &upper, bits, context)
    }

    pub fn hull(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.pair(other, context)?;
        let (lower, upper) = extrema(
            &[
                self.lower.clone(),
                self.upper.clone(),
                other.lower.clone(),
                other.upper.clone(),
            ],
            context,
        )?;
        Self::from_bounds(&lower, &upper, bits, context)
    }

    pub fn pow(&self, exponent: i64, bits: u32, context: &mut Context) -> Result<Settled<Self>> {
        check_precision_bits(bits, context)?;
        let n = magnitude(exponent);
        context.check(LimitField::Exponent, n)?;
        if exponent < 0 && self.contains_zero() && self.is_singleton() {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "numeric divisor enclosure is zero",
            ));
        }
        self.storage_cost(context)?;
        if exponent < 0 && self.contains_zero() {
            return Ok(Settled::State(MathState::Undecided));
        }
        let base = self.round(bits, context)?;
        let one = Self::from_rational(&Rational::from(1_i64), bits, context)?;
        let result = real_power(one, base, n, bits, context)?;
        if exponent < 0 {
            result.reciprocal(bits, context)
        } else {
            Ok(Settled::Value(result))
        }
    }

    pub(crate) fn storage_cost(&self, context: &mut Context) -> Result<Storage> {
        precision_bits(self.bits, context)?;
        storage_of_pair(&self.lower, &self.upper, context)
    }

    fn pair(&self, other: &Self, context: &mut Context) -> Result<()> {
        let a = self.storage_cost(context)?;
        let b = other.storage_cost(context)?;
        bound(a.saturating_add(b), context)?;
        Ok(())
    }
}

impl StorageCost for RealBall {
    fn storage(&self) -> Storage {
        Storage::new(1, 1)
            .saturating_add(self.lower.storage())
            .saturating_add(self.upper.storage())
    }
}

/// `result` times `base` to the power `n`, by binary powering: each step
/// charges one unit, multiplies `result` by `base` when the low bit of `n` is
/// set, halves `n` and squares `base` while `n` is not zero. Every operation
/// rounds outward to `bits`.
fn real_power(
    mut result: RealBall,
    mut base: RealBall,
    mut n: u64,
    bits: u32,
    context: &mut Context,
) -> Result<RealBall> {
    while n != 0 {
        context.charge(1)?;
        if n % 2 == 1 {
            result = result.multiply(&base, bits, context)?;
        }
        n /= 2;
        if n != 0 {
            base = base.square(bits, context)?;
        }
    }
    Ok(result)
}

/// The least and the greatest of the nonempty `values`, after their storage
/// is checked: each value after the first is compared with the least and then
/// with the greatest found so far, and replaces them when it is smaller or
/// greater.
fn extrema(values: &[Rational], context: &mut Context) -> Result<(Rational, Rational)> {
    storage(values, context)?;
    let mut lower = values[0].clone();
    let mut upper = lower.clone();
    let mut index = 1;
    while index < values.len() {
        let value = &values[index];
        match compare(value, &lower, context)? {
            Ordering::Less => lower = value.clone(),
            Ordering::Equal | Ordering::Greater => {}
        }
        match compare(value, &upper, context)? {
            Ordering::Greater => upper = value.clone(),
            Ordering::Less | Ordering::Equal => {}
        }
        index += 1;
    }
    Ok((lower, upper))
}

impl fmt::Display for RealBall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}, {}]", self.lower, self.upper)
    }
}

/// A finite rectangular enclosure in C, without an ordering operation.
#[derive(Clone, Debug)]
#[cfg_attr(test, derive(Eq, PartialEq))]
pub struct ComplexBall {
    real: RealBall,
    imaginary: RealBall,
}

impl ComplexBall {
    /// The enclosure with these parts, which were decoded and are taken as they
    /// are; see [`RealBall::from_fields`].
    pub(crate) const fn from_fields(real: RealBall, imaginary: RealBall) -> Self {
        Self { real, imaginary }
    }

    /// Whether `self` and `other` have the same parts, for one unit per
    /// endpoint that is compared.
    pub(crate) fn same_fields(&self, other: &Self, context: &mut Context) -> Result<bool> {
        Ok(self.real.same_fields(&other.real, context)?
            && self.imaginary.same_fields(&other.imaginary, context)?)
    }

    pub fn new(real: &RealBall, imaginary: &RealBall, context: &mut Context) -> Result<Self> {
        let result = Self {
            real: real.clone(),
            imaginary: imaginary.clone(),
        };
        result.storage_cost(context)?;
        Ok(result)
    }

    pub fn from_real(real: &RealBall, context: &mut Context) -> Result<Self> {
        Self::new(
            real,
            &RealBall::from_rational(&Rational::from(0_i64), real.bits, context)?,
            context,
        )
    }

    pub fn from_rational(value: &Rational, bits: u32, context: &mut Context) -> Result<Self> {
        Self::from_real(&RealBall::from_rational(value, bits, context)?, context)
    }

    pub fn real(&self) -> &RealBall {
        &self.real
    }

    pub fn imaginary(&self) -> &RealBall {
        &self.imaginary
    }

    pub fn is_real(&self) -> bool {
        self.imaginary.lower.is_zero() && self.imaginary.upper.is_zero()
    }

    pub fn contains_zero(&self) -> bool {
        self.real.contains_zero() && self.imaginary.contains_zero()
    }

    pub fn is_singleton(&self) -> bool {
        self.real.is_singleton() && self.imaginary.is_singleton()
    }

    pub fn round(&self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        Self::new(
            &self.real.round(bits, context)?,
            &self.imaginary.round(bits, context)?,
            context,
        )
    }

    pub fn negate(&self, context: &mut Context) -> Result<Self> {
        self.storage_cost(context)?;
        Self::new(
            &self.real.negate(context)?,
            &self.imaginary.negate(context)?,
            context,
        )
    }

    pub fn conjugate(&self, context: &mut Context) -> Result<Self> {
        self.storage_cost(context)?;
        Self::new(&self.real, &self.imaginary.negate(context)?, context)
    }

    pub fn add(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.pair(other, context)?;
        Self::new(
            &self.real.add(&other.real, bits, context)?,
            &self.imaginary.add(&other.imaginary, bits, context)?,
            context,
        )
    }

    pub fn subtract(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.pair(other, context)?;
        Self::new(
            &self.real.subtract(&other.real, bits, context)?,
            &self.imaginary.subtract(&other.imaginary, bits, context)?,
            context,
        )
    }

    pub fn multiply(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.pair(other, context)?;
        let ac = self.real.multiply(&other.real, bits, context)?;
        let bd = self.imaginary.multiply(&other.imaginary, bits, context)?;
        let ad = self.real.multiply(&other.imaginary, bits, context)?;
        let bc = self.imaginary.multiply(&other.real, bits, context)?;
        Self::new(
            &ac.subtract(&bd, bits, context)?,
            &ad.add(&bc, bits, context)?,
            context,
        )
    }

    pub fn norm_squared(&self, bits: u32, context: &mut Context) -> Result<RealBall> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        let real_sq = self.real.square(bits, context)?;
        let imag_sq = self.imaginary.square(bits, context)?;
        real_sq.add(&imag_sq, bits, context)
    }

    pub fn reciprocal(&self, bits: u32, context: &mut Context) -> Result<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if self.contains_zero() && self.is_singleton() {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "numeric divisor enclosure is zero",
            ));
        }
        self.storage_cost(context)?;
        if self.contains_zero() {
            return Ok(Settled::State(MathState::Undecided));
        }
        let norm = self.norm_squared(bits, context)?;
        let real = match self.real.divide(&norm, bits, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        let neg_imag = self.imaginary.negate(context)?;
        let imag = match neg_imag.divide(&norm, bits, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        Ok(Settled::Value(Self::new(&real, &imag, context)?))
    }

    pub fn divide(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if other.contains_zero() && other.is_singleton() {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "numeric divisor enclosure is zero",
            ));
        }
        self.pair(other, context)?;
        match other.reciprocal(bits, context)? {
            Settled::Value(inverse) => Ok(Settled::Value(self.multiply(&inverse, bits, context)?)),
            Settled::State(state) => Ok(Settled::State(state)),
        }
    }

    pub fn pow(&self, exponent: i64, bits: u32, context: &mut Context) -> Result<Settled<Self>> {
        check_precision_bits(bits, context)?;
        let n = magnitude(exponent);
        context.check(LimitField::Exponent, n)?;
        if exponent < 0 && self.contains_zero() && self.is_singleton() {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "numeric divisor enclosure is zero",
            ));
        }
        self.storage_cost(context)?;
        if exponent < 0 && self.contains_zero() {
            return Ok(Settled::State(MathState::Undecided));
        }
        if self.is_real() {
            return match self.real.pow(exponent, bits, context)? {
                Settled::Value(value) => Ok(Settled::Value(Self::from_real(&value, context)?)),
                Settled::State(state) => Ok(Settled::State(state)),
            };
        }
        let base = self.round(bits, context)?;
        let one = Self::from_rational(&Rational::from(1_i64), bits, context)?;
        let result = complex_power(one, base, n, bits, context)?;
        if exponent < 0 {
            result.reciprocal(bits, context)
        } else {
            Ok(Settled::Value(result))
        }
    }

    pub fn hull(&self, other: &Self, bits: u32, context: &mut Context) -> Result<Self> {
        check_precision_bits(bits, context)?;
        self.pair(other, context)?;
        Self::new(
            &self.real.hull(&other.real, bits, context)?,
            &self.imaginary.hull(&other.imaginary, bits, context)?,
            context,
        )
    }

    pub(crate) fn storage_cost(&self, context: &mut Context) -> Result<Storage> {
        let a = self.real.storage_cost(context)?;
        let b = self.imaginary.storage_cost(context)?;
        bound(a.saturating_add(b), context)
    }

    fn pair(&self, other: &Self, context: &mut Context) -> Result<()> {
        let a = self.storage_cost(context)?;
        let b = other.storage_cost(context)?;
        bound(a.saturating_add(b), context)?;
        Ok(())
    }
}

impl StorageCost for ComplexBall {
    fn storage(&self) -> Storage {
        self.real.storage().saturating_add(self.imaginary.storage())
    }
}

/// `result` times `base` to the power `n`, by binary powering as
/// `real_power` does, with the square of `base` computed as the product of
/// `base` with itself.
fn complex_power(
    mut result: ComplexBall,
    mut base: ComplexBall,
    mut n: u64,
    bits: u32,
    context: &mut Context,
) -> Result<ComplexBall> {
    while n != 0 {
        context.charge(1)?;
        if n % 2 == 1 {
            result = result.multiply(&base, bits, context)?;
        }
        n /= 2;
        if n != 0 {
            base = base.multiply(&base, bits, context)?;
        }
    }
    Ok(result)
}

impl fmt::Display for ComplexBall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "real: {}; imaginary: {}", self.real, self.imaginary)
    }
}
