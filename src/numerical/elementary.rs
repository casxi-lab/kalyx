//! Elementary enclosure kernels for real and complex rational-endpoint balls.
//!
//! Every kernel validates precision (`bits`), root degree, exponent bounds, and
//! strict domain conditions before charging work or computing `pi`, `2*pi`, or
//! a complex modulus. Undecided outcomes (straddling a branch cut, zero, or
//! domain edge) settle to `Settled::State(MathState::Undecided)`, and bounded
//! series that do not reach their error target within the caller's iteration
//! bound settle to `Settled::State(MathState::IterationLimit)` through
//! [`crate::error::settle`] without clamping the bound.

use super::summer::{PartialSum, Series, sum_series};
use super::*;
use crate::error::{Run, settle};
use crate::number::Integer;

#[cfg(test)]
mod enclosures_tests;
#[cfg(test)]
mod tests;

fn integer(n: i64) -> Rational {
    Rational::from(n)
}

/// The integer `n`.
fn natural(n: u64) -> Integer {
    Integer::from(n)
}

/// The rational `n / 1`.
fn whole(n: Integer) -> Rational {
    Rational::from(n)
}

/// The rational 1/2.
fn half() -> Rational {
    Rational::dyadic_unchecked(Integer::from(1_i64), 1)
}

/// The rational `n / d`, checked and charged as by `Rational::new`.
fn fraction(n: i64, d: i64, context: &mut Context) -> Result<Rational> {
    Rational::new(Integer::from(n), Integer::from(d), context)
}

fn point(q: &Rational, bits: u32, context: &mut Context) -> Result<RealBall> {
    RealBall::from_rational(q, bits, context)
}

fn int(n: i64, bits: u32, context: &mut Context) -> Result<RealBall> {
    point(&integer(n), bits, context)
}

fn widen(x: &RealBall, radius: &Rational, bits: u32, context: &mut Context) -> Result<RealBall> {
    let lower = x.lower().subtract(radius, context)?;
    let upper = x.upper().add(radius, context)?;
    RealBall::from_bounds(&lower, &upper, bits, context)
}

fn outside(message: &str) -> Error {
    fault(FaultKind::OutsideDomain, message)
}

/// Settles an internal computation whose value is itself a [`Settled`]
/// outcome (for kernels that can both stop at an elementary-series iteration
/// cap and settle to `MathState::Undecided`).
fn settle_nested<T>(run: Run<Settled<T>>) -> Result<Settled<T>> {
    match settle(run)? {
        Settled::Value(inner) => Ok(inner),
        Settled::State(state) => Ok(Settled::State(state)),
    }
}

/// Divides `numerator` by a strictly positive enclosure `denominator`.
fn divide_positive(
    numerator: &RealBall,
    denominator: &RealBall,
    bits: u32,
    context: &mut Context,
) -> Result<RealBall> {
    match numerator.divide(denominator, bits, context)? {
        Settled::Value(value) => Ok(value),
        Settled::State(_) => Err(fault(
            FaultKind::Internal,
            "positive divisor enclosure contained zero",
        )),
    }
}

/// Reciprocal of a strictly positive enclosure.
fn reciprocal_positive(value: &RealBall, bits: u32, context: &mut Context) -> Result<RealBall> {
    match value.reciprocal(bits, context)? {
        Settled::Value(inverse) => Ok(inverse),
        Settled::State(_) => Err(fault(
            FaultKind::Internal,
            "positive enclosure contained zero",
        )),
    }
}

/// Floor division `floor(a / d)` for a positive divisor `d >= 1`.
fn floor_div_pos(a: i64, d: i64) -> i64 {
    let quotient = a / d;
    let remainder = a % d;
    if remainder < 0 {
        quotient - 1
    } else {
        quotient
    }
}

/// Whether the canonical rational `q = n/d` (`d > 0`) satisfies `q > 1`,
/// checked without charging work or forming cross products.
fn above_one(q: &Rational) -> bool {
    q.is_positive()
        && match q.numerator().cmp(q.denominator()) {
            Ordering::Greater => true,
            Ordering::Less | Ordering::Equal => false,
        }
}

/// Whether the canonical rational `q = n/d` (`d > 0`) satisfies `q < -1`,
/// checked without charging work or forming cross products.
fn below_neg_one(q: &Rational) -> bool {
    q.is_negative()
        && match q.negated_unchecked().numerator().cmp(q.denominator()) {
            Ordering::Greater => true,
            Ordering::Less | Ordering::Equal => false,
        }
}

/// Validates that `ball` is not wholly outside `[-1, 1]` at zero work.
/// Returns `Ok(true)` when `ball` lies inside `[-1, 1]`, `Ok(false)` when
/// `ball` straddles `-1` or `1`, and `Err(OutsideDomain)` otherwise.
fn check_unit_domain(ball: &RealBall, message: &str) -> Result<bool> {
    if below_neg_one(ball.upper()) || above_one(ball.lower()) {
        return Err(outside(message));
    }
    if below_neg_one(ball.lower()) || above_one(ball.upper()) {
        return Ok(false);
    }
    Ok(true)
}

/// Positive integer `index + 1` as a point enclosure, without `i64` overflow.
fn step_plus_one(index: usize, bits: u32, context: &mut Context) -> Result<RealBall> {
    let n = match (index as u64).checked_add(1) {
        Some(value) => natural(value),
        None => natural(u64::MAX).increment(),
    };
    point(&whole(n), bits, context)
}

/// Positive odd integer `2 * index + 1` as a point enclosure, without
/// overflow.
fn step_odd(index: usize, bits: u32, context: &mut Context) -> Result<RealBall> {
    let n = match (index as u64).checked_mul(2) {
        Some(twice) => match twice.checked_add(1) {
            Some(value) => natural(value),
            None => natural(index as u64).shl_bits(1).increment(),
        },
        None => natural(index as u64).shl_bits(1).increment(),
    };
    point(&whole(n), bits, context)
}

/// Positive integer `order * (order - 1)` for `order = 2 * index + (2 or 3)`
/// as a point enclosure, without `i64` or `u64` overflow.
fn trig_divisor(index: usize, cosine: bool, bits: u32, context: &mut Context) -> Result<RealBall> {
    let base = if cosine { 2_u64 } else { 3_u64 };
    let order = match (index as u64).checked_mul(2) {
        Some(twice) => twice.checked_add(base),
        None => None,
    };
    match order {
        Some(order) => match order.checked_mul(order - 1) {
            Some(product) => point(&Rational::from(Integer::from(product)), bits, context),
            None => {
                let order_q = Rational::from(Integer::from(order));
                let prev_q = Rational::from(Integer::from(order - 1));
                let product = order_q.multiply(&prev_q, context)?;
                point(&product, bits, context)
            }
        },
        None => {
            let order_q = Rational::from(Integer::from(index as u64).shl_bits(1))
                .add(&integer(base as i64), context)?;
            let prev_q = order_q.subtract(&integer(1), context)?;
            let product = order_q.multiply(&prev_q, context)?;
            point(&product, bits, context)
        }
    }
}

/// Exact integer-root bracketing on a dyadic grid. No floating-point seed is
/// used.
fn root_point(q: &Rational, n: u32, bits: u32, context: &mut Context) -> Result<RealBall> {
    check_precision_bits(bits, context)?;
    if n == 0 {
        return Err(outside("root degree must be positive"));
    }
    context.check(LimitField::Exponent, n as u64)?;
    if q.is_negative() {
        return Err(outside("real root kernel requires a nonnegative value"));
    }
    if q.is_zero() {
        return point(q, bits, context);
    }
    let exponent = floor_div_pos(floor_log2(q, context)?, n as i64);
    let unit = match exponent.checked_sub(bits as i64 - 1) {
        Some(unit) => unit,
        None => {
            context.check_width_at(LimitField::IntegerBits, i64::MAX as u64, None, None)?;
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "numeric root exponent overflow",
            ));
        }
    };
    let shift = match unit.checked_mul(n as i64) {
        Some(shift) => shift,
        None => {
            context.check_width_at(LimitField::IntegerBits, i64::MAX as u64, None, None)?;
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "numeric root shift overflow",
            ));
        }
    };
    let count_u64 = magnitude(shift);
    let shifted_bits = if shift < 0 {
        q.numerator().bits()
    } else {
        q.denominator().bits()
    }
    .saturating_add(count_u64);
    context.check(LimitField::IntegerBits, shifted_bits)?;
    if count_u64 > usize::MAX as u64 {
        context.check_width_at(
            LimitField::IntegerBits,
            usize::MAX as u64,
            Some(count_u64),
            None,
        )?;
    }
    context.charge(count_u64.saturating_add(n as u64).saturating_add(1))?;
    let count = count_u64 as usize;
    let (a, b) = if shift < 0 {
        (q.numerator().shl_bits(count), q.denominator().clone())
    } else {
        (q.numerator().clone(), q.denominator().shl_bits(count))
    };
    let (quotient, _) = a.div_rem_rounded(&b)?;
    let m = quotient.nth_root_unchecked(n)?;
    context.check(
        LimitField::IntegerBits,
        m.bits().saturating_mul(n as u64).saturating_add(b.bits()),
    )?;
    context.charge(m.bits().saturating_mul(n as u64).saturating_add(1))?;
    let exact = m.pow_mul_equals_unchecked(n, &b, &a);
    context.charge(0)?;
    let scale = power_two(unit, context)?;
    let lower = Rational::from(m.clone()).multiply(&scale, context)?;
    let upper = if exact {
        lower.clone()
    } else {
        context.check(LimitField::IntegerBits, m.bits().saturating_add(1))?;
        let next = m.increment();
        Rational::from(next).multiply(&scale, context)?
    };
    RealBall::from_bounds(&lower, &upper, bits, context)
}

/// The shape of the remainder of a truncated series: nonnegative,
/// `0 <= y - s <= T`, or symmetric, `|y - s| <= T`.
#[derive(Clone, Copy)]
enum Remainder {
    Nonnegative,
    Symmetric,
}

/// The partial sum `sum` plus the remainder interval of the tail bound `tail`:
/// `[lower, upper + T]` for a nonnegative remainder and
/// `[lower - T, upper + T]` for a symmetric one, rounded outward once.
fn enclose(
    sum: &RealBall,
    tail: &Rational,
    remainder: Remainder,
    bits: u32,
    context: &mut Context,
) -> Result<RealBall> {
    match remainder {
        Remainder::Nonnegative => {
            let upper = sum.upper().add(tail, context)?;
            RealBall::from_bounds(sum.lower(), &upper, bits, context)
        }
        Remainder::Symmetric => widen(sum, tail, bits, context),
    }
}

/// The Taylor series of `exp(x)` for the reduced argument `0 <= x <= 1/2`.
/// The initial partial sum is the term `t_0 = 1`, and the candidate of step
/// `i` is `t_(i+1) = t_i x / (i + 1)`, which charges one unit first; the tail
/// bound is twice its upper endpoint.
struct ExpSeries {
    x: RealBall,
    term: RealBall,
}

impl Series<RealBall, Rational, Context> for ExpSeries {
    fn term(&mut self, index: usize, bits: u32, context: &mut Context) -> Run<RealBall> {
        context.charge(1)?;
        let product = self.term.multiply(&self.x, bits, context)?;
        let divisor = step_plus_one(index, bits, context)?;
        Ok(divide_positive(&product, &divisor, bits, context)?)
    }

    fn tail(&self, _index: usize, term: &RealBall, context: &mut Context) -> Run<Rational> {
        Ok(term.upper().multiply(&integer(2), context)?)
    }

    fn accumulate(
        &self,
        _index: usize,
        sum: RealBall,
        term: &RealBall,
        bits: u32,
        context: &mut Context,
    ) -> Run<RealBall> {
        Ok(sum.add(term, bits, context)?)
    }

    fn advance(
        &mut self,
        _index: usize,
        term: RealBall,
        _bits: u32,
        _context: &mut Context,
    ) -> Run<()> {
        self.term = term;
        Ok(())
    }
}

/// The series `sum z^(2j+1)/(2j+1)` of `log((1+z)/(1-z))/2` for
/// `0 <= z <= 1/3`. `term` holds the power `z^(2i+1)` of step `i`, whose
/// candidate is that power divided by `2i + 1`; the tail bound is three times
/// its upper endpoint, which bounds twice the geometric tail.
struct LogSeries {
    square: RealBall,
    term: RealBall,
}

impl Series<RealBall, Rational, Context> for LogSeries {
    fn term(&mut self, index: usize, bits: u32, context: &mut Context) -> Run<RealBall> {
        let divisor = step_odd(index, bits, context)?;
        Ok(divide_positive(&self.term, &divisor, bits, context)?)
    }

    fn tail(&self, _index: usize, term: &RealBall, context: &mut Context) -> Run<Rational> {
        Ok(term.upper().multiply(&integer(3), context)?)
    }

    fn accumulate(
        &self,
        _index: usize,
        sum: RealBall,
        term: &RealBall,
        bits: u32,
        context: &mut Context,
    ) -> Run<RealBall> {
        Ok(sum.add(term, bits, context)?)
    }

    fn advance(
        &mut self,
        _index: usize,
        _term: RealBall,
        bits: u32,
        context: &mut Context,
    ) -> Run<()> {
        self.term = self.term.multiply(&self.square, bits, context)?;
        Ok(())
    }
}

/// The alternating series `sum (-1)^j x^(2j+1)/(2j+1)` of `atan(x)` for
/// `0 <= x <= 1/2`. `term` holds the power `x^(2i+1)` of step `i`, whose
/// candidate is that power divided by `2i + 1`; the tail bound is twice its
/// upper endpoint, and even steps add the candidate while odd steps subtract
/// it.
struct AtanSeries {
    square: RealBall,
    term: RealBall,
}

impl Series<RealBall, Rational, Context> for AtanSeries {
    fn term(&mut self, index: usize, bits: u32, context: &mut Context) -> Run<RealBall> {
        let divisor = step_odd(index, bits, context)?;
        Ok(divide_positive(&self.term, &divisor, bits, context)?)
    }

    fn tail(&self, _index: usize, term: &RealBall, context: &mut Context) -> Run<Rational> {
        Ok(term.upper().multiply(&integer(2), context)?)
    }

    fn accumulate(
        &self,
        index: usize,
        sum: RealBall,
        term: &RealBall,
        bits: u32,
        context: &mut Context,
    ) -> Run<RealBall> {
        Ok(if index % 2 == 1 {
            sum.subtract(term, bits, context)?
        } else {
            sum.add(term, bits, context)?
        })
    }

    fn advance(
        &mut self,
        _index: usize,
        _term: RealBall,
        bits: u32,
        context: &mut Context,
    ) -> Run<()> {
        self.term = self.term.multiply(&self.square, bits, context)?;
        Ok(())
    }
}

/// The alternating Taylor series of `sin(x)` or `cos(x)` on a reduced
/// enclosure `|x| <= 4`, carrying the Lagrange remainder bound alongside the
/// term enclosure so that [`sum_series`] drives both in one loop.
struct TrigSeries {
    cosine: bool,
    square: RealBall,
    max_square: RealBall,
    term: RealBall,
    bound_term: RealBall,
}

impl Series<RealBall, Rational, Context> for TrigSeries {
    fn term(&mut self, index: usize, bits: u32, context: &mut Context) -> Run<RealBall> {
        let divisor = trig_divisor(index, self.cosine, bits, context)?;
        let next_term = divide_positive(
            &self.term.multiply(&self.square, bits, context)?,
            &divisor,
            bits,
            context,
        )?;
        let next_bound = divide_positive(
            &self.bound_term.multiply(&self.max_square, bits, context)?,
            &divisor,
            bits,
            context,
        )?;
        self.bound_term = next_bound;
        Ok(next_term)
    }

    fn tail(&self, _index: usize, _term: &RealBall, _context: &mut Context) -> Run<Rational> {
        Ok(self.bound_term.upper().clone())
    }

    fn accumulate(
        &self,
        index: usize,
        sum: RealBall,
        term: &RealBall,
        bits: u32,
        context: &mut Context,
    ) -> Run<RealBall> {
        // The parity test uses `%`, which the proof tools translate.
        Ok(if index % 2 == 1 {
            sum.add(term, bits, context)?
        } else {
            sum.subtract(term, bits, context)?
        })
    }

    fn advance(
        &mut self,
        _index: usize,
        term: RealBall,
        _bits: u32,
        _context: &mut Context,
    ) -> Run<()> {
        self.term = term;
        Ok(())
    }
}

/// Whether `x` exceeds `bound`, compared exactly with `compare`.
fn above(x: &Rational, bound: &Rational, context: &mut Context) -> Result<bool> {
    Ok(match compare(x, bound, context)? {
        Ordering::Greater => true,
        Ordering::Less | Ordering::Equal => false,
    })
}

/// Halves `|q|` until it is at most 1/2 and counts the halvings. The magnitude
/// bound that `exp_point` checks first bounds their number.
fn halve(q: &Rational, context: &mut Context) -> Result<(Rational, u32)> {
    let mut x = q.abs_unchecked();
    let half = half();
    let two = integer(2);
    let mut squares = 0_u32;
    while above(&x, &half, context)? {
        x = x.divide(&two, context)?;
        squares += 1;
    }
    Ok((x, squares))
}

/// Squares `result` `squares` times, undoing the halvings of `halve`.
fn square_repeatedly(
    mut result: RealBall,
    squares: u32,
    bits: u32,
    context: &mut Context,
) -> Result<RealBall> {
    let mut done = 0_u32;
    while done < squares {
        result = result.square(bits, context)?;
        done += 1;
    }
    Ok(result)
}

fn exp_point(q: &Rational, bits: u32, maximum: usize, context: &mut Context) -> Run<RealBall> {
    if q.is_zero() {
        return Ok(int(1, bits, context)?);
    }
    let abs_q = q.abs_unchecked();
    let limit = whole(natural(context.limits().max_integer_bits));
    if above(&abs_q, &limit, context)? {
        let (quot, rem) = abs_q.numerator().div_rem_rounded(abs_q.denominator())?;
        let needed = if rem.is_zero() {
            quot
        } else {
            quot.increment()
        };
        context.check_bound_at(LimitField::IntegerBits, needed.magnitude_u64(), None)?;
        return Err(fault(
            FaultKind::Internal,
            "numeric exponential magnitude check did not reject oversized argument",
        )
        .into());
    }
    let (x, squares) = halve(q, context)?;
    let x = point(&x, bits, context)?;
    let term = int(1, bits, context)?;
    let initial = term.clone();
    let PartialSum { sum, tail } =
        sum_series(&mut ExpSeries { x, term }, initial, bits, maximum, context)?;
    let result = enclose(&sum, &tail, Remainder::Nonnegative, bits, context)?;
    let result = square_repeatedly(result, squares, bits, context)?;
    Ok(if q.is_negative() {
        reciprocal_positive(&result, bits, context)?
    } else {
        result
    })
}

/// For `0 <= z <= 1/3`, `log((1+z)/(1-z)) = 2 sum z^(2j+1)/(2j+1)`.
fn log_series(z: &Rational, bits: u32, maximum: usize, context: &mut Context) -> Run<RealBall> {
    if z.is_zero() {
        return Ok(int(0, bits, context)?);
    }
    let z = point(z, bits, context)?;
    let square = z.square(bits, context)?;
    let initial = int(0, bits, context)?;
    let PartialSum { sum, tail } = sum_series(
        &mut LogSeries { square, term: z },
        initial,
        bits,
        maximum,
        context,
    )?;
    let doubled = sum.multiply(&int(2, bits, context)?, bits, context)?;
    Ok(enclose(
        &doubled,
        &tail,
        Remainder::Nonnegative,
        bits,
        context,
    )?)
}

fn log_point(q: &Rational, bits: u32, maximum: usize, context: &mut Context) -> Run<RealBall> {
    if !q.is_positive() {
        return Err(outside("real logarithm requires a positive value").into());
    }
    let exponent = floor_log2(q, context)?;
    let m = q.divide(&power_two(exponent, context)?, context)?;
    let one = integer(1);
    let num = m.subtract(&one, context)?;
    let den = m.add(&one, context)?;
    let z = num.divide(&den, context)?;
    let result = log_series(&z, bits, maximum, context)?;
    if exponent == 0 {
        return Ok(result);
    }
    let third = fraction(1, 3, context)?;
    let log_two = log_series(&third, bits, maximum, context)?;
    let scaled = log_two.multiply(&int(exponent, bits, context)?, bits, context)?;
    Ok(result.add(&scaled, bits, context)?)
}

fn atan_series(q: &Rational, bits: u32, maximum: usize, context: &mut Context) -> Run<RealBall> {
    if q.is_zero() {
        return Ok(int(0, bits, context)?);
    }
    let x = point(&q.abs_unchecked(), bits, context)?;
    let square = x.square(bits, context)?;
    let initial = int(0, bits, context)?;
    let PartialSum { sum, tail } = sum_series(
        &mut AtanSeries { square, term: x },
        initial,
        bits,
        maximum,
        context,
    )?;
    let result = enclose(&sum, &tail, Remainder::Symmetric, bits, context)?;
    Ok(if q.is_negative() {
        result.negate(context)?
    } else {
        result
    })
}

/// Evaluates `atan(q)` for `0 <= q <= 1`.
fn atan_unit(
    q: &Rational,
    half: &Rational,
    one: &Rational,
    bits: u32,
    maximum: usize,
    context: &mut Context,
) -> Run<RealBall> {
    if above(q, half, context)? {
        let quarter_pi = divide_positive(
            &RealBall::pi_run(bits, maximum, context)?,
            &int(4, bits, context)?,
            bits,
            context,
        )?;
        let num = q.subtract(one, context)?;
        let den = q.add(one, context)?;
        let z = num.divide(&den, context)?;
        let tail = atan_series(&z, bits, maximum, context)?;
        return Ok(quarter_pi.add(&tail, bits, context)?);
    }
    atan_series(q, bits, maximum, context)
}

/// Evaluates `atan(q)` for `q >= 0`.
fn atan_positive(q: &Rational, bits: u32, maximum: usize, context: &mut Context) -> Run<RealBall> {
    let half = half();
    let one = integer(1);
    if above(q, &one, context)? {
        let half_pi = divide_positive(
            &RealBall::pi_run(bits, maximum, context)?,
            &int(2, bits, context)?,
            bits,
            context,
        )?;
        let reciprocal = one.divide(q, context)?;
        let inner = atan_unit(&reciprocal, &half, &one, bits, maximum, context)?;
        return Ok(half_pi.subtract(&inner, bits, context)?);
    }
    atan_unit(q, &half, &one, bits, maximum, context)
}

fn atan_point(q: &Rational, bits: u32, maximum: usize, context: &mut Context) -> Run<RealBall> {
    if q.is_negative() {
        let positive = atan_positive(&q.abs_unchecked(), bits, maximum, context)?;
        return Ok(positive.negate(context)?);
    }
    atan_positive(q, bits, maximum, context)
}

/// Evaluates `asin(q)` for a single rational endpoint `q` in `[-1, 1]`.
fn asin_endpoint(
    q: &Rational,
    bits: u32,
    maximum: usize,
    context: &mut Context,
) -> Run<Settled<RealBall>> {
    let one = integer(1);
    if q.abs_unchecked() == one {
        let pi = RealBall::pi_run(bits, maximum, context)?;
        let scaled = pi.multiply(&point(q, bits, context)?, bits, context)?;
        return Ok(Settled::Value(divide_positive(
            &scaled,
            &int(2, bits, context)?,
            bits,
            context,
        )?));
    }
    let square = q.multiply(q, context)?;
    let radicand = point(&one.subtract(&square, context)?, bits, context)?;
    let denominator = match radicand.root(2, bits, context)? {
        Settled::Value(value) => value,
        Settled::State(state) => return Ok(Settled::State(state)),
    };
    let ratio = match point(q, bits, context)?.divide(&denominator, bits, context)? {
        Settled::Value(value) => value,
        Settled::State(state) => return Ok(Settled::State(state)),
    };
    Ok(Settled::Value(ratio.atan_run(bits, maximum, context)?))
}

impl RealBall {
    pub fn root(&self, degree: u32, bits: u32, context: &mut Context) -> Result<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if degree == 0 {
            return Err(outside("root degree must be positive"));
        }
        context.check(LimitField::Exponent, degree as u64)?;
        if self.upper().is_negative() {
            return Err(outside("real root requires a nonnegative interval"));
        }
        self.storage_cost(context)?;
        precision_bits(bits, context)?;
        if self.lower().is_negative() {
            return Ok(Settled::State(MathState::Undecided));
        }
        let lo = root_point(self.lower(), degree, bits, context)?;
        let hi = root_point(self.upper(), degree, bits, context)?;
        Ok(Settled::Value(Self::from_bounds(
            lo.lower(),
            hi.upper(),
            bits,
            context,
        )?))
    }

    /// Machin's identity, with bounded rational arctangent series.
    pub fn pi(bits: u32, maximum: usize, context: &mut Context) -> Result<Settled<Self>> {
        settle(Self::pi_run(bits, maximum, context))
    }

    pub(crate) fn pi_run(bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        precision_bits(bits, context)?;
        let fifth = fraction(1, 5, context)?;
        let inv_239 = fraction(1, 239, context)?;
        let a = atan_series(&fifth, bits, maximum, context)?;
        let b = atan_series(&inv_239, bits, maximum, context)?;
        let left = a.multiply(&int(16, bits, context)?, bits, context)?;
        let right = b.multiply(&int(4, bits, context)?, bits, context)?;
        Ok(left.subtract(&right, bits, context)?)
    }

    pub fn enclose_exp(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle(self.exp_run(bits, maximum, context))
    }

    pub(crate) fn exp_run(&self, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        precision_bits(bits, context)?;
        let lo = exp_point(self.lower(), bits, maximum, context)?;
        let hi = exp_point(self.upper(), bits, maximum, context)?;
        Ok(Self::from_bounds(lo.lower(), hi.upper(), bits, context)?)
    }

    pub fn enclose_log(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle_nested(self.log_run(bits, maximum, context))
    }

    pub(crate) fn log_run(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if !self.upper().is_positive() {
            return Err(outside("real logarithm requires positive values").into());
        }
        self.storage_cost(context)?;
        precision_bits(bits, context)?;
        if !self.lower().is_positive() {
            return Ok(Settled::State(MathState::Undecided));
        }
        let lo = log_point(self.lower(), bits, maximum, context)?;
        let hi = log_point(self.upper(), bits, maximum, context)?;
        Ok(Settled::Value(Self::from_bounds(
            lo.lower(),
            hi.upper(),
            bits,
            context,
        )?))
    }

    pub fn enclose_atan(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle(self.atan_run(bits, maximum, context))
    }

    pub(crate) fn atan_run(&self, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        precision_bits(bits, context)?;
        let lo = atan_point(self.lower(), bits, maximum, context)?;
        let hi = atan_point(self.upper(), bits, maximum, context)?;
        Ok(Self::from_bounds(lo.lower(), hi.upper(), bits, context)?)
    }

    pub fn enclose_asin(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle_nested(self.asin_run(bits, maximum, context))
    }

    pub(crate) fn asin_run(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<Self>> {
        check_precision_bits(bits, context)?;
        let inside = check_unit_domain(self, "arcsine is real only on [-1,1]")?;
        self.storage_cost(context)?;
        if !inside {
            return Ok(Settled::State(MathState::Undecided));
        }
        let lo = match asin_endpoint(self.lower(), bits, maximum, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        let hi = match asin_endpoint(self.upper(), bits, maximum, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        Ok(Settled::Value(Self::from_bounds(
            lo.lower(),
            hi.upper(),
            bits,
            context,
        )?))
    }

    pub fn enclose_acos(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle_nested(self.acos_run(bits, maximum, context))
    }

    pub(crate) fn acos_run(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<Self>> {
        check_precision_bits(bits, context)?;
        let inside = check_unit_domain(self, "arccosine is real only on [-1,1]")?;
        self.storage_cost(context)?;
        if !inside {
            return Ok(Settled::State(MathState::Undecided));
        }
        let half_pi = divide_positive(
            &RealBall::pi_run(bits, maximum, context)?,
            &int(2, bits, context)?,
            bits,
            context,
        )?;
        let arc = match self.asin_run(bits, maximum, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        Ok(Settled::Value(half_pi.subtract(&arc, bits, context)?))
    }

    pub fn enclose_sin(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle(self.sin_run(bits, maximum, context))
    }

    pub(crate) fn sin_run(&self, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        self.trig(false, bits, maximum, context)
    }

    pub fn enclose_cos(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle(self.cos_run(bits, maximum, context))
    }

    pub(crate) fn cos_run(&self, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        self.trig(true, bits, maximum, context)
    }

    pub fn enclose_tan(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle_nested(self.tan_run(bits, maximum, context))
    }

    pub(crate) fn tan_run(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<Self>> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        let sine = self.sin_run(bits, maximum, context)?;
        let cosine = self.cos_run(bits, maximum, context)?;
        Ok(sine.divide(&cosine, bits, context)?)
    }

    fn trig(&self, cosine: bool, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        if self.is_singleton() && self.lower().is_zero() {
            return Ok(int(if cosine { 1 } else { 0 }, bits, context)?);
        }
        // Any interval wider than 8 cannot reduce into [-4, 4], so return
        // [-1, 1] before computing 2*pi.
        let width = self.width(context)?;
        if above(&width, &integer(8), context)? {
            return Ok(Self::from_bounds(&integer(-1), &integer(1), bits, context)?);
        }
        let period = RealBall::pi_run(bits, maximum, context)?.multiply(
            &int(2, bits, context)?,
            bits,
            context,
        )?;
        let ratio = self
            .midpoint(context)?
            .divide(&period.midpoint(context)?, context)?;
        context.check(
            LimitField::IntegerBits,
            ratio.bit_length().saturating_add(2),
        )?;
        context.charge(1)?;
        let k = Rational::from(ratio.round_to_integer_unchecked());
        validate_rational(&k, context)?;
        let shift = period.multiply(&point(&k, bits, context)?, bits, context)?;
        let x = self.subtract(&shift, bits, context)?;
        let mag = x.abs(bits, context)?;
        if above(mag.upper(), &integer(4), context)? {
            return Ok(Self::from_bounds(&integer(-1), &integer(1), bits, context)?);
        }
        let square = x.square(bits, context)?;
        let max_square = point(mag.upper(), bits, context)?.square(bits, context)?;
        let term = if cosine { int(1, bits, context)? } else { x };
        let bound_term = if cosine {
            int(1, bits, context)?
        } else {
            point(mag.upper(), bits, context)?
        };
        let initial = term.clone();
        let PartialSum { sum, tail } = sum_series(
            &mut TrigSeries {
                cosine,
                square,
                max_square,
                term,
                bound_term,
            },
            initial,
            bits,
            maximum,
            context,
        )?;
        // Taylor's theorem, using |sin^(j)|, |cos^(j)| <= 1 on R.
        let value = enclose(&sum, &tail, Remainder::Symmetric, bits, context)?;
        let neg_one = integer(-1);
        let one = integer(1);
        let lo = match compare(value.lower(), &neg_one, context)? {
            Ordering::Less => neg_one,
            Ordering::Equal | Ordering::Greater => value.lower().clone(),
        };
        let hi = match compare(value.upper(), &one, context)? {
            Ordering::Greater => one,
            Ordering::Less | Ordering::Equal => value.upper().clone(),
        };
        Ok(Self::from_bounds(&lo, &hi, bits, context)?)
    }
}

impl ComplexBall {
    pub fn enclose_exp(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle(self.exp_run(bits, maximum, context))
    }

    pub(crate) fn exp_run(&self, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        let modulus = self.real().exp_run(bits, maximum, context)?;
        let cos_part = self.imaginary().cos_run(bits, maximum, context)?;
        let sin_part = self.imaginary().sin_run(bits, maximum, context)?;
        let real = modulus.multiply(&cos_part, bits, context)?;
        let imag = modulus.multiply(&sin_part, bits, context)?;
        Ok(Self::new(&real, &imag, context)?)
    }

    pub fn abs(&self, bits: u32, context: &mut Context) -> Result<RealBall> {
        check_precision_bits(bits, context)?;
        match self.norm_squared(bits, context)?.root(2, bits, context)? {
            Settled::Value(value) => Ok(value),
            Settled::State(_) => Err(Error::new(
                FaultKind::Internal,
                None,
                "complex norm squared enclosure contained negative values",
            )),
        }
    }

    pub fn argument(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<RealBall>> {
        settle_nested(self.argument_run(bits, maximum, context))
    }

    pub(crate) fn argument_run(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<RealBall>> {
        check_precision_bits(bits, context)?;
        if self.contains_zero() && self.is_singleton() {
            return Err(outside("argument of zero is undefined").into());
        }
        self.storage_cost(context)?;
        if self.contains_zero() {
            return Ok(Settled::State(MathState::Undecided));
        }
        let x = self.real();
        let y = self.imaginary();
        if x.lower().is_positive() {
            let ratio = match y.divide(x, bits, context)? {
                Settled::Value(value) => value,
                Settled::State(state) => return Ok(Settled::State(state)),
            };
            return Ok(Settled::Value(ratio.atan_run(bits, maximum, context)?));
        }
        let pi = RealBall::pi_run(bits, maximum, context)?;
        if x.upper().is_negative() {
            if !y.lower().is_negative() {
                let ratio = match y.divide(x, bits, context)? {
                    Settled::Value(value) => value,
                    Settled::State(state) => return Ok(Settled::State(state)),
                };
                let angle = ratio.atan_run(bits, maximum, context)?;
                return Ok(Settled::Value(pi.add(&angle, bits, context)?));
            }
            if y.upper().is_negative() {
                let ratio = match y.divide(x, bits, context)? {
                    Settled::Value(value) => value,
                    Settled::State(state) => return Ok(Settled::State(state)),
                };
                let angle = ratio.atan_run(bits, maximum, context)?;
                return Ok(Settled::Value(
                    pi.negate(context)?.add(&angle, bits, context)?,
                ));
            }
            // A rectangle across the negative real cut covers both one-sided
            // arguments.
            return Ok(Settled::Value(RealBall::from_bounds(
                &pi.upper().negated_unchecked(),
                pi.upper(),
                bits,
                context,
            )?));
        }
        let half = divide_positive(&pi, &int(2, bits, context)?, bits, context)?;
        if y.lower().is_positive() {
            let ratio = match x.divide(y, bits, context)? {
                Settled::Value(value) => value,
                Settled::State(state) => return Ok(Settled::State(state)),
            };
            let angle = ratio.atan_run(bits, maximum, context)?;
            return Ok(Settled::Value(half.subtract(&angle, bits, context)?));
        }
        if y.upper().is_negative() {
            let ratio = match x.divide(y, bits, context)? {
                Settled::Value(value) => value,
                Settled::State(state) => return Ok(Settled::State(state)),
            };
            let angle = ratio.atan_run(bits, maximum, context)?;
            return Ok(Settled::Value(
                half.negate(context)?.subtract(&angle, bits, context)?,
            ));
        }
        Ok(Settled::State(MathState::Undecided))
    }

    pub fn enclose_log(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle_nested(self.log_run(bits, maximum, context))
    }

    pub(crate) fn log_run(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if self.contains_zero() && self.is_singleton() {
            return Err(outside("complex logarithm of zero is undefined").into());
        }
        self.storage_cost(context)?;
        if self.contains_zero() {
            return Ok(Settled::State(MathState::Undecided));
        }
        // Validate and evaluate the argument before the modulus.
        let imaginary = match self.argument_run(bits, maximum, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        let norm_sq = self.norm_squared(bits, context)?;
        let log_norm_sq = match norm_sq.log_run(bits, maximum, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        let real = divide_positive(&log_norm_sq, &int(2, bits, context)?, bits, context)?;
        Ok(Settled::Value(Self::new(&real, &imaginary, context)?))
    }

    pub fn root(
        &self,
        degree: u32,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle_nested(self.root_run(degree, bits, maximum, context))
    }

    pub(crate) fn root_run(
        &self,
        degree: u32,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if degree == 0 {
            return Err(outside("root degree must be positive").into());
        }
        context.check(LimitField::Exponent, degree as u64)?;
        self.storage_cost(context)?;
        if self.is_real() && !self.real().lower().is_negative() {
            let root = match self.real().root(degree, bits, context)? {
                Settled::Value(value) => value,
                Settled::State(state) => return Ok(Settled::State(state)),
            };
            return Ok(Settled::Value(Self::from_real(&root, context)?));
        }
        if self.is_singleton() && self.contains_zero() {
            return Ok(Settled::Value(Self::from_rational(
                &integer(0),
                bits,
                context,
            )?));
        }
        if degree == 2 && self.is_real() && self.real().upper().is_negative() {
            let imag = match self.real().negate(context)?.root(2, bits, context)? {
                Settled::Value(value) => value,
                Settled::State(state) => return Ok(Settled::State(state)),
            };
            return Ok(Settled::Value(Self::new(
                &int(0, bits, context)?,
                &imag,
                context,
            )?));
        }
        let inv_degree =
            Rational::new(Integer::from(1_i64), Integer::from(degree as u64), context)?;
        let scale = Self::from_rational(&inv_degree, bits, context)?;
        let logged = match self.log_run(bits, maximum, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        let scaled = logged.multiply(&scale, bits, context)?;
        Ok(Settled::Value(scaled.exp_run(bits, maximum, context)?))
    }

    pub fn enclose_sin(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle(self.sin_run(bits, maximum, context))
    }

    pub(crate) fn sin_run(&self, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        self.trig(false, bits, maximum, context)
    }

    pub fn enclose_cos(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle(self.cos_run(bits, maximum, context))
    }

    pub(crate) fn cos_run(&self, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        self.trig(true, bits, maximum, context)
    }

    fn trig(&self, cosine: bool, bits: u32, maximum: usize, context: &mut Context) -> Run<Self> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        if self.is_real() {
            let real = if cosine {
                self.real().cos_run(bits, maximum, context)?
            } else {
                self.real().sin_run(bits, maximum, context)?
            };
            return Ok(Self::from_real(&real, context)?);
        }
        let positive = self.imaginary().exp_run(bits, maximum, context)?;
        let negative = self
            .imaginary()
            .negate(context)?
            .exp_run(bits, maximum, context)?;
        let two = int(2, bits, context)?;
        let cosh = divide_positive(
            &positive.add(&negative, bits, context)?,
            &two,
            bits,
            context,
        )?;
        let sinh = divide_positive(
            &positive.subtract(&negative, bits, context)?,
            &two,
            bits,
            context,
        )?;
        let sine = self.real().sin_run(bits, maximum, context)?;
        let cos_val = self.real().cos_run(bits, maximum, context)?;
        Ok(if cosine {
            Self::new(
                &cos_val.multiply(&cosh, bits, context)?,
                &sine.multiply(&sinh, bits, context)?.negate(context)?,
                context,
            )?
        } else {
            Self::new(
                &sine.multiply(&cosh, bits, context)?,
                &cos_val.multiply(&sinh, bits, context)?,
                context,
            )?
        })
    }

    pub fn enclose_tan(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle_nested(self.tan_run(bits, maximum, context))
    }

    pub(crate) fn tan_run(
        &self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<Self>> {
        check_precision_bits(bits, context)?;
        self.storage_cost(context)?;
        let sine = self.sin_run(bits, maximum, context)?;
        let cosine = self.cos_run(bits, maximum, context)?;
        Ok(sine.divide(&cosine, bits, context)?)
    }

    pub fn power(
        &self,
        exponent: &Self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Result<Settled<Self>> {
        settle_nested(self.power_run(exponent, bits, maximum, context))
    }

    pub(crate) fn power_run(
        &self,
        exponent: &Self,
        bits: u32,
        maximum: usize,
        context: &mut Context,
    ) -> Run<Settled<Self>> {
        check_precision_bits(bits, context)?;
        if exponent.is_real()
            && exponent.real().is_singleton()
            && exponent.real().lower().is_integer()
        {
            let integer_exp = exponent.real().lower().numerator();
            let n = match integer_exp.to_i64() {
                Some(n) => n,
                None => {
                    context.check_width_at(
                        LimitField::Exponent,
                        i64::MAX as u64,
                        integer_exp.magnitude_u64(),
                        None,
                    )?;
                    return Err(Error::new(
                        FaultKind::Internal,
                        None,
                        "numeric exponent conversion overflow",
                    )
                    .into());
                }
            };
            context.check(LimitField::Exponent, magnitude(n))?;
            if n < 0 && self.contains_zero() && self.is_singleton() {
                return Err(Error::new(
                    FaultKind::DivisionByZero,
                    None,
                    "numeric divisor enclosure is zero",
                )
                .into());
            }
            self.storage_cost(context)?;
            exponent.storage_cost(context)?;
            return Ok(self.pow(n, bits, context)?);
        }
        self.storage_cost(context)?;
        exponent.storage_cost(context)?;
        if self.is_singleton() && self.contains_zero() {
            if exponent.is_real() && exponent.real().lower().is_positive() {
                return Ok(Settled::Value(Self::from_rational(
                    &integer(0),
                    bits,
                    context,
                )?));
            }
            return Ok(Settled::State(MathState::Undecided));
        }
        let logged = match self.log_run(bits, maximum, context)? {
            Settled::Value(value) => value,
            Settled::State(state) => return Ok(Settled::State(state)),
        };
        let product = logged.multiply(exponent, bits, context)?;
        Ok(Settled::Value(product.exp_run(bits, maximum, context)?))
    }
}
