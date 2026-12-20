//! Numerical evaluation framework: evaluation target trait with blanket
//! [`CoefficientRing`] support, certified real and complex ball targets, and
//! elementary kernel dispatch with method echo.
//!
//! Exact rings ([`Rationals`](crate::coefficient::Rationals),
//! [`Integers`](crate::coefficient::Integers),
//! [`PrimeField`](crate::coefficient::PrimeField),
//! [`ResidueRing`](crate::coefficient::ResidueRing),
//! [`NumberField`](crate::coefficient::NumberField), and polynomial rings)
//! implement [`EvalTarget`] automatically through the blanket implementation
//! `impl<R: CoefficientRing> EvalTarget for R`. Certified enclosures use
//! [`RealBallTarget`] and [`ComplexBallTarget`], which implement [`EvalTarget`]
//! without implementing [`CoefficientRing`]: neither [`RealBall`] nor
//! [`ComplexBall`] is a coefficient ring because enclosures round outward at a
//! working precision and have neither structural equality nor a decidable zero
//! test.

use crate::coefficient::CoefficientRing;
use crate::context::{Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::numerical::result::{assess_complex, assess_real, check_result_metadata};
use crate::numerical::{
    ComplexBall, NumericMethod, NumericResult, NumericStatus, Precision, RealBall,
    check_precision_bits, precision_bits,
};
use crate::registry::{self, FunctionId, FunctionKernel, FunctionRequirement};
use crate::{Context, Error, FaultKind, Guarantee, LimitField, MathState, Result, Settled};

mod sealed {
    use super::{ComplexBallTarget, RealBallTarget};
    use crate::coefficient::CoefficientRing;

    pub trait Sealed {}

    impl<R: CoefficientRing> Sealed for R {}
    impl Sealed for RealBallTarget {}
    impl Sealed for ComplexBallTarget {}
}

/// An evaluation target for ring arithmetic expressions.
///
/// Every [`CoefficientRing`] implements `EvalTarget` automatically with
/// [`Guarantee::Exact`]; certified enclosure targets ([`RealBallTarget`] and
/// [`ComplexBallTarget`]) implement `EvalTarget` with [`Guarantee::Certified`].
///
/// Enclosures and their targets deliberately do NOT implement
/// [`CoefficientRing`]:
///
/// ```compile_fail,E0277
/// use kalyx::coefficient::CoefficientRing;
/// use kalyx::numerical::RealBall;
///
/// fn require_ring<R: CoefficientRing>() {}
/// fn check() {
///     require_ring::<RealBall>();
/// }
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::coefficient::CoefficientRing;
/// use kalyx::numerical::ComplexBall;
///
/// fn require_ring<R: CoefficientRing>() {}
/// fn check() {
///     require_ring::<ComplexBall>();
/// }
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::coefficient::CoefficientRing;
/// use kalyx::numerical::RealBallTarget;
///
/// fn require_ring<R: CoefficientRing>() {}
/// fn check() {
///     require_ring::<RealBallTarget>();
/// }
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::coefficient::CoefficientRing;
/// use kalyx::numerical::ComplexBallTarget;
///
/// fn require_ring<R: CoefficientRing>() {}
/// fn check() {
///     require_ring::<ComplexBallTarget>();
/// }
/// ```
///
/// The trait is sealed so external crates cannot implement it:
///
/// ```compile_fail,E0603
/// use kalyx::context::Storage;
/// use kalyx::number::Integer;
/// use kalyx::numerical::EvalTarget;
/// use kalyx::{Context, Guarantee, Result};
///
/// struct Custom;
///
/// impl kalyx::numerical::framework::sealed::Sealed for Custom {}
/// impl EvalTarget for Custom {
///     type Element = ();
///     fn guarantee(&self) -> Guarantee { Guarantee::Exact }
///     fn zero(&self, _: &mut Context) -> Result<()> { Ok(()) }
///     fn one(&self, _: &mut Context) -> Result<()> { Ok(()) }
///     fn from_integer(&self, _: &Integer, _: &mut Context) -> Result<()> { Ok(()) }
///     fn negate(&self, _: &(), _: &mut Context) -> Result<()> { Ok(()) }
///     fn add(&self, _: &(), _: &(), _: &mut Context) -> Result<()> { Ok(()) }
///     fn subtract(&self, _: &(), _: &(), _: &mut Context) -> Result<()> { Ok(()) }
///     fn multiply(&self, _: &(), _: &(), _: &mut Context) -> Result<()> { Ok(()) }
///     fn power_u64(&self, _: &(), _: u64, _: &mut Context) -> Result<()> { Ok(()) }
///     fn measure(&self, _: &()) -> Storage { Storage::new(1, 0) }
/// }
/// ```
pub trait EvalTarget: sealed::Sealed {
    /// The element type produced by evaluation in this target.
    type Element: Clone;

    /// The guarantee level of elements produced by this target.
    fn guarantee(&self) -> Guarantee;

    /// The additive identity `0`.
    ///
    /// # Errors
    ///
    /// Propagates limits and request failures from `context`.
    fn zero(&self, context: &mut Context) -> Result<Self::Element>;

    /// The multiplicative identity `1`.
    ///
    /// # Errors
    ///
    /// Propagates limits and request failures from `context`.
    fn one(&self, context: &mut Context) -> Result<Self::Element>;

    /// Embeds the exact integer `n` into this target.
    ///
    /// # Errors
    ///
    /// Propagates limits and request failures from `context`.
    #[allow(
        clippy::wrong_self_convention,
        reason = "embedding an integer into the target described by `self` requires the target"
    )]
    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<Self::Element>;

    /// Additive inverse `-a`.
    ///
    /// # Errors
    ///
    /// Propagates limits and request failures from `context`.
    fn negate(&self, a: &Self::Element, context: &mut Context) -> Result<Self::Element>;

    /// Sum `a + b`.
    ///
    /// # Errors
    ///
    /// Propagates limits and request failures from `context`.
    fn add(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element>;

    /// Difference `a - b`.
    ///
    /// # Errors
    ///
    /// Propagates limits and request failures from `context`.
    fn subtract(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element>;

    /// Product `a * b`.
    ///
    /// # Errors
    ///
    /// Propagates limits and request failures from `context`.
    fn multiply(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element>;

    /// Nonnegative integer power `a^exponent` with `0^0 = 1`.
    ///
    /// # Errors
    ///
    /// Fails with `ResourceLimit` when `exponent` exceeds `max_exponent`, or
    /// on any context failure during binary powering.
    fn power_u64(
        &self,
        a: &Self::Element,
        exponent: u64,
        context: &mut Context,
    ) -> Result<Self::Element>;

    /// The storage cost of `a`, taking no context and charging nothing.
    fn measure(&self, a: &Self::Element) -> Storage;
}

impl<R: CoefficientRing> EvalTarget for R {
    type Element = R::Element;

    fn guarantee(&self) -> Guarantee {
        Guarantee::Exact
    }

    fn zero(&self, context: &mut Context) -> Result<Self::Element> {
        CoefficientRing::zero(self, context)
    }

    fn one(&self, context: &mut Context) -> Result<Self::Element> {
        CoefficientRing::one(self, context)
    }

    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<Self::Element> {
        CoefficientRing::from_integer(self, n, context)
    }

    fn negate(&self, a: &Self::Element, context: &mut Context) -> Result<Self::Element> {
        CoefficientRing::negate(self, a, context)
    }

    fn add(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element> {
        CoefficientRing::add(self, a, b, context)
    }

    fn subtract(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element> {
        CoefficientRing::subtract(self, a, b, context)
    }

    fn multiply(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element> {
        CoefficientRing::multiply(self, a, b, context)
    }

    fn power_u64(
        &self,
        a: &Self::Element,
        exponent: u64,
        context: &mut Context,
    ) -> Result<Self::Element> {
        context.check(LimitField::Exponent, exponent)?;
        let mut result = CoefficientRing::one(self, context)?;
        let mut base = a.clone();
        let mut n = exponent;
        while n != 0 {
            context.charge(1)?;
            if n % 2 == 1 {
                result = CoefficientRing::multiply(self, &result, &base, context)?;
            }
            n /= 2;
            if n != 0 {
                base = CoefficientRing::multiply(self, &base, &base, context)?;
            }
        }
        Ok(result)
    }

    fn measure(&self, a: &Self::Element) -> Storage {
        CoefficientRing::measure(self, a)
    }
}

/// Evaluation target for certified [`RealBall`] arithmetic at a fixed working
/// precision.
///
/// This target implements [`EvalTarget`] with [`Guarantee::Certified`] and
/// does not implement [`CoefficientRing`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RealBallTarget {
    bits: u32,
}

impl RealBallTarget {
    /// Builds a real-ball target at working precision `bits`.
    ///
    /// # Errors
    ///
    /// Fails at zero work with `Fault(OutsideDomain)` when `bits == 0` or
    /// `ResourceLimit` when `bits` exceeds `max_integer_bits`.
    pub fn new(bits: u32, context: &mut Context) -> Result<Self> {
        precision_bits(bits, context)?;
        Ok(Self { bits })
    }

    /// Working precision in bits.
    #[must_use]
    pub const fn bits(&self) -> u32 {
        self.bits
    }

    /// Embeds an exact rational into a certified [`RealBall`] at `self.bits()`.
    ///
    /// # Errors
    ///
    /// Propagates precision, bit-width, storage, and work failures from
    /// `context`.
    pub fn from_rational(&self, value: &Rational, context: &mut Context) -> Result<RealBall> {
        RealBall::from_rational(value, self.bits, context)
    }

    /// Divides `a` by `b` at `self.bits()`, returning `DivisionByZero` for a
    /// point-zero divisor and `Settled::State(MathState::Undecided)` for a
    /// non-point divisor containing zero.
    ///
    /// # Errors
    ///
    /// Fails with `Fault(DivisionByZero)` on a point-zero divisor, or on
    /// context failures.
    pub fn divide(
        &self,
        a: &RealBall,
        b: &RealBall,
        context: &mut Context,
    ) -> Result<Settled<RealBall>> {
        a.divide(b, self.bits, context)
    }

    /// Signed integer power `a^exponent` at `self.bits()`.
    ///
    /// # Errors
    ///
    /// Fails with `Fault(DivisionByZero)` for a negative power of point zero,
    /// or on context failures.
    pub fn pow(
        &self,
        a: &RealBall,
        exponent: i64,
        context: &mut Context,
    ) -> Result<Settled<RealBall>> {
        a.pow(exponent, self.bits, context)
    }
}

impl EvalTarget for RealBallTarget {
    type Element = RealBall;

    fn guarantee(&self) -> Guarantee {
        Guarantee::Certified
    }

    fn zero(&self, context: &mut Context) -> Result<RealBall> {
        RealBall::from_rational(&Rational::from(0_i64), self.bits, context)
    }

    fn one(&self, context: &mut Context) -> Result<RealBall> {
        RealBall::from_rational(&Rational::from(1_i64), self.bits, context)
    }

    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<RealBall> {
        let q = Rational::from(n.clone());
        RealBall::from_rational(&q, self.bits, context)
    }

    fn negate(&self, a: &RealBall, context: &mut Context) -> Result<RealBall> {
        a.negate(context)
    }

    fn add(&self, a: &RealBall, b: &RealBall, context: &mut Context) -> Result<RealBall> {
        a.add(b, self.bits, context)
    }

    fn subtract(&self, a: &RealBall, b: &RealBall, context: &mut Context) -> Result<RealBall> {
        a.subtract(b, self.bits, context)
    }

    fn multiply(&self, a: &RealBall, b: &RealBall, context: &mut Context) -> Result<RealBall> {
        a.multiply(b, self.bits, context)
    }

    fn power_u64(&self, a: &RealBall, exponent: u64, context: &mut Context) -> Result<RealBall> {
        context.check(LimitField::Exponent, exponent)?;
        check_precision_bits(self.bits, context)?;
        a.storage_cost(context)?;
        let mut base = a.round(self.bits, context)?;
        let mut result = RealBall::from_rational(&Rational::from(1_i64), self.bits, context)?;
        let mut n = exponent;
        while n != 0 {
            context.charge(1)?;
            if n % 2 == 1 {
                result = result.multiply(&base, self.bits, context)?;
            }
            n /= 2;
            if n != 0 {
                base = base.square(self.bits, context)?;
            }
        }
        Ok(result)
    }

    fn measure(&self, a: &RealBall) -> Storage {
        a.storage()
    }
}

/// Evaluation target for certified [`ComplexBall`] arithmetic at a fixed
/// working precision.
///
/// This target implements [`EvalTarget`] with [`Guarantee::Certified`] and
/// does not implement [`CoefficientRing`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComplexBallTarget {
    bits: u32,
}

impl ComplexBallTarget {
    /// Builds a complex-ball target at working precision `bits`.
    ///
    /// # Errors
    ///
    /// Fails at zero work with `Fault(OutsideDomain)` when `bits == 0` or
    /// `ResourceLimit` when `bits` exceeds `max_integer_bits`.
    pub fn new(bits: u32, context: &mut Context) -> Result<Self> {
        precision_bits(bits, context)?;
        Ok(Self { bits })
    }

    /// Working precision in bits.
    #[must_use]
    pub const fn bits(&self) -> u32 {
        self.bits
    }

    /// Embeds an exact rational into a certified [`ComplexBall`] at `self.bits()`.
    ///
    /// # Errors
    ///
    /// Propagates precision, bit-width, storage, and work failures from
    /// `context`.
    pub fn from_rational(&self, value: &Rational, context: &mut Context) -> Result<ComplexBall> {
        ComplexBall::from_rational(value, self.bits, context)
    }

    /// Embeds a [`RealBall`] into a [`ComplexBall`] with zero imaginary part,
    /// rounded outward to `self.bits()`.
    ///
    /// # Errors
    ///
    /// Propagates precision, storage, and work failures from `context`.
    pub fn from_real(&self, real: &RealBall, context: &mut Context) -> Result<ComplexBall> {
        let rounded = real.round(self.bits, context)?;
        ComplexBall::from_real(&rounded, context)
    }

    /// Divides `a` by `b` at `self.bits()`.
    ///
    /// # Errors
    ///
    /// Fails with `Fault(DivisionByZero)` on a point-zero divisor, or on
    /// context failures.
    pub fn divide(
        &self,
        a: &ComplexBall,
        b: &ComplexBall,
        context: &mut Context,
    ) -> Result<Settled<ComplexBall>> {
        a.divide(b, self.bits, context)
    }

    /// Signed integer power `a^exponent` at `self.bits()`.
    ///
    /// # Errors
    ///
    /// Fails with `Fault(DivisionByZero)` for a negative power of point zero,
    /// or on context failures.
    pub fn pow(
        &self,
        a: &ComplexBall,
        exponent: i64,
        context: &mut Context,
    ) -> Result<Settled<ComplexBall>> {
        a.pow(exponent, self.bits, context)
    }
}

impl EvalTarget for ComplexBallTarget {
    type Element = ComplexBall;

    fn guarantee(&self) -> Guarantee {
        Guarantee::Certified
    }

    fn zero(&self, context: &mut Context) -> Result<ComplexBall> {
        ComplexBall::from_rational(&Rational::from(0_i64), self.bits, context)
    }

    fn one(&self, context: &mut Context) -> Result<ComplexBall> {
        ComplexBall::from_rational(&Rational::from(1_i64), self.bits, context)
    }

    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<ComplexBall> {
        let q = Rational::from(n.clone());
        ComplexBall::from_rational(&q, self.bits, context)
    }

    fn negate(&self, a: &ComplexBall, context: &mut Context) -> Result<ComplexBall> {
        a.negate(context)
    }

    fn add(&self, a: &ComplexBall, b: &ComplexBall, context: &mut Context) -> Result<ComplexBall> {
        a.add(b, self.bits, context)
    }

    fn subtract(
        &self,
        a: &ComplexBall,
        b: &ComplexBall,
        context: &mut Context,
    ) -> Result<ComplexBall> {
        a.subtract(b, self.bits, context)
    }

    fn multiply(
        &self,
        a: &ComplexBall,
        b: &ComplexBall,
        context: &mut Context,
    ) -> Result<ComplexBall> {
        a.multiply(b, self.bits, context)
    }

    fn power_u64(
        &self,
        a: &ComplexBall,
        exponent: u64,
        context: &mut Context,
    ) -> Result<ComplexBall> {
        context.check(LimitField::Exponent, exponent)?;
        check_precision_bits(self.bits, context)?;
        a.storage_cost(context)?;
        if a.is_real() {
            let real_target = RealBallTarget { bits: self.bits };
            let real = real_target.power_u64(a.real(), exponent, context)?;
            return ComplexBall::from_real(&real, context);
        }
        let mut base = a.round(self.bits, context)?;
        let mut result = ComplexBall::from_rational(&Rational::from(1_i64), self.bits, context)?;
        let mut n = exponent;
        while n != 0 {
            context.charge(1)?;
            if n % 2 == 1 {
                result = result.multiply(&base, self.bits, context)?;
            }
            n /= 2;
            if n != 0 {
                base = base.multiply(&base, self.bits, context)?;
            }
        }
        Ok(result)
    }

    fn measure(&self, a: &ComplexBall) -> Storage {
        a.storage()
    }
}

/// Unary real elementary kernel selector for [`dispatch_real`].
///
/// ```compile_fail,E0004
/// use kalyx::numerical::RealKernel;
///
/// fn is_trig(kernel: RealKernel) -> bool {
///     match kernel {
///         RealKernel::Sin | RealKernel::Cos | RealKernel::Tan => true,
///         RealKernel::Abs
///         | RealKernel::Sqrt
///         | RealKernel::Root(_)
///         | RealKernel::Exp
///         | RealKernel::Log
///         | RealKernel::Atan
///         | RealKernel::Asin
///         | RealKernel::Acos => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum RealKernel {
    /// Absolute value (`RealBall::abs`).
    Abs,
    /// Principal square root (`RealBall::root(2, ...)`).
    Sqrt,
    /// Principal integer `n`-th root (`RealBall::root(n, ...)`).
    Root(u32),
    /// Real exponential (`RealBall::enclose_exp`).
    Exp,
    /// Real natural logarithm (`RealBall::enclose_log`).
    Log,
    /// Real arctangent (`RealBall::enclose_atan`).
    Atan,
    /// Real arcsine (`RealBall::enclose_asin`).
    Asin,
    /// Real arccosine (`RealBall::enclose_acos`).
    Acos,
    /// Real sine (`RealBall::enclose_sin`).
    Sin,
    /// Real cosine (`RealBall::enclose_cos`).
    Cos,
    /// Real tangent (`RealBall::enclose_tan`).
    Tan,
}

impl RealKernel {
    /// The [`NumericMethod`] echoed when this kernel runs.
    #[must_use]
    pub const fn method(self) -> NumericMethod {
        match self {
            Self::Abs => NumericMethod::Interval,
            Self::Sqrt | Self::Root(_) => NumericMethod::IntegerRoot,
            Self::Exp => NumericMethod::ExpSeries,
            Self::Log => NumericMethod::LogSeries,
            Self::Atan => NumericMethod::AtanSeries,
            Self::Asin => NumericMethod::AsinAtan,
            Self::Acos => NumericMethod::AcosAtan,
            Self::Sin | Self::Cos => NumericMethod::TrigSeries,
            Self::Tan => NumericMethod::TanQuotient,
        }
    }
}

/// Unary complex-to-complex elementary kernel selector for [`dispatch_complex`].
///
/// ```compile_fail,E0004
/// use kalyx::numerical::ComplexKernel;
///
/// fn is_trig(kernel: ComplexKernel) -> bool {
///     match kernel {
///         ComplexKernel::Sin | ComplexKernel::Cos | ComplexKernel::Tan => true,
///         ComplexKernel::Exp
///         | ComplexKernel::Log
///         | ComplexKernel::Sqrt
///         | ComplexKernel::Root(_) => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ComplexKernel {
    /// Complex exponential (`ComplexBall::enclose_exp`).
    Exp,
    /// Complex principal logarithm (`ComplexBall::enclose_log`).
    Log,
    /// Complex principal square root (`ComplexBall::root(2, ...)`).
    Sqrt,
    /// Complex principal integer `n`-th root (`ComplexBall::root(n, ...)`).
    Root(u32),
    /// Complex sine (`ComplexBall::enclose_sin`).
    Sin,
    /// Complex cosine (`ComplexBall::enclose_cos`).
    Cos,
    /// Complex tangent (`ComplexBall::enclose_tan`).
    Tan,
}

impl ComplexKernel {
    /// The [`NumericMethod`] echoed when this kernel runs.
    #[must_use]
    pub const fn method(self) -> NumericMethod {
        match self {
            Self::Exp => NumericMethod::ComplexExp,
            Self::Log => NumericMethod::ComplexLog,
            Self::Sqrt | Self::Root(_) => NumericMethod::ComplexRoot,
            Self::Sin | Self::Cos => NumericMethod::ComplexTrig,
            Self::Tan => NumericMethod::ComplexTan,
        }
    }
}

/// Converts a kernel's [`MathState`] stop into the corresponding non-converged
/// [`NumericStatus`].
fn kernel_state_to_status(state: MathState) -> Result<NumericStatus> {
    match state {
        MathState::Undecided => Ok(NumericStatus::IndeterminateDomain),
        MathState::IterationLimit => Ok(NumericStatus::IterationLimit),
        MathState::NotApplicable => Ok(NumericStatus::NoBracket),
        MathState::NotConverged | MathState::Unevaluated => Err(Error::new(
            FaultKind::Internal,
            None,
            "elementary kernel emitted an unexpected mathematical state",
        )),
    }
}

fn settle_real_kernel(
    settled: Settled<RealBall>,
    precision: &Precision,
    method: NumericMethod,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<RealBall>> {
    match settled {
        Settled::Value(ball) => assess_real(ball, precision, method, working_bits, 1, context),
        Settled::State(state) => {
            let status = kernel_state_to_status(state)?;
            NumericResult::from_validated_state(
                status,
                None,
                method,
                precision.bits(),
                working_bits,
                1,
            )
        }
    }
}

fn settle_complex_kernel(
    settled: Settled<ComplexBall>,
    precision: &Precision,
    method: NumericMethod,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<ComplexBall>> {
    match settled {
        Settled::Value(ball) => assess_complex(ball, precision, method, working_bits, 1, context),
        Settled::State(state) => {
            let status = kernel_state_to_status(state)?;
            NumericResult::from_validated_state(
                status,
                None,
                method,
                precision.bits(),
                working_bits,
                1,
            )
        }
    }
}

/// Dispatches a unary real elementary kernel at `working_bits`, assesses the
/// enclosure against `precision`, and echoes the kernel's [`NumericMethod`]
/// alongside [`Guarantee::Certified`].
///
/// # Errors
///
/// Fails at zero work on invalid precision metadata or invalid kernel domain
/// arguments; propagates context resource, cancellation, and deadline errors.
pub fn dispatch_real(
    kernel: RealKernel,
    argument: &RealBall,
    precision: &Precision,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<RealBall>> {
    check_result_metadata(precision.bits(), working_bits, 1, context)?;
    let max_iter = precision.max_iterations();
    let settled = match kernel {
        RealKernel::Abs => Settled::Value(argument.abs(working_bits, context)?),
        RealKernel::Sqrt => argument.root(2, working_bits, context)?,
        RealKernel::Root(degree) => argument.root(degree, working_bits, context)?,
        RealKernel::Exp => argument.enclose_exp(working_bits, max_iter, context)?,
        RealKernel::Log => argument.enclose_log(working_bits, max_iter, context)?,
        RealKernel::Atan => argument.enclose_atan(working_bits, max_iter, context)?,
        RealKernel::Asin => argument.enclose_asin(working_bits, max_iter, context)?,
        RealKernel::Acos => argument.enclose_acos(working_bits, max_iter, context)?,
        RealKernel::Sin => argument.enclose_sin(working_bits, max_iter, context)?,
        RealKernel::Cos => argument.enclose_cos(working_bits, max_iter, context)?,
        RealKernel::Tan => argument.enclose_tan(working_bits, max_iter, context)?,
    };
    settle_real_kernel(settled, precision, kernel.method(), working_bits, context)
}

/// Dispatches the Machin arctangent-series enclosure for `pi` at
/// `working_bits`, echoing [`NumericMethod::MachinSeries`] and
/// [`Guarantee::Certified`].
///
/// # Errors
///
/// Fails at zero work on invalid precision metadata; propagates context errors.
pub fn dispatch_real_pi(
    precision: &Precision,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<RealBall>> {
    check_result_metadata(precision.bits(), working_bits, 1, context)?;
    let settled = RealBall::pi(working_bits, precision.max_iterations(), context)?;
    settle_real_kernel(
        settled,
        precision,
        NumericMethod::MachinSeries,
        working_bits,
        context,
    )
}

/// Dispatches a unary complex-to-complex elementary kernel at `working_bits`,
/// assesses both components against `precision`, and echoes the kernel's
/// [`NumericMethod`] alongside [`Guarantee::Certified`].
///
/// # Errors
///
/// Fails at zero work on invalid precision metadata or invalid kernel domain
/// arguments; propagates context errors.
pub fn dispatch_complex(
    kernel: ComplexKernel,
    argument: &ComplexBall,
    precision: &Precision,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<ComplexBall>> {
    check_result_metadata(precision.bits(), working_bits, 1, context)?;
    let max_iter = precision.max_iterations();
    let settled = match kernel {
        ComplexKernel::Exp => argument.enclose_exp(working_bits, max_iter, context)?,
        ComplexKernel::Log => argument.enclose_log(working_bits, max_iter, context)?,
        ComplexKernel::Sqrt => argument.root(2, working_bits, max_iter, context)?,
        ComplexKernel::Root(degree) => argument.root(degree, working_bits, max_iter, context)?,
        ComplexKernel::Sin => argument.enclose_sin(working_bits, max_iter, context)?,
        ComplexKernel::Cos => argument.enclose_cos(working_bits, max_iter, context)?,
        ComplexKernel::Tan => argument.enclose_tan(working_bits, max_iter, context)?,
    };
    settle_complex_kernel(settled, precision, kernel.method(), working_bits, context)
}

/// Dispatches the complex modulus `ComplexBall::abs` at `working_bits`,
/// echoing [`NumericMethod::IntegerRoot`] and [`Guarantee::Certified`].
///
/// # Errors
///
/// Fails at zero work on invalid precision metadata; propagates context errors.
pub fn dispatch_complex_abs(
    argument: &ComplexBall,
    precision: &Precision,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<RealBall>> {
    check_result_metadata(precision.bits(), working_bits, 1, context)?;
    let ball = argument.abs(working_bits, context)?;
    assess_real(
        ball,
        precision,
        NumericMethod::IntegerRoot,
        working_bits,
        1,
        context,
    )
}

/// Dispatches the complex principal argument `ComplexBall::argument` at
/// `working_bits`, echoing [`NumericMethod::ComplexArg`] and
/// [`Guarantee::Certified`].
///
/// # Errors
///
/// Fails at zero work on invalid precision metadata or point-zero input;
/// propagates context errors.
pub fn dispatch_complex_argument(
    argument: &ComplexBall,
    precision: &Precision,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<RealBall>> {
    check_result_metadata(precision.bits(), working_bits, 1, context)?;
    let settled = argument.argument(working_bits, precision.max_iterations(), context)?;
    settle_real_kernel(
        settled,
        precision,
        NumericMethod::ComplexArg,
        working_bits,
        context,
    )
}

/// Dispatches complex exponentiation `ComplexBall::power` at `working_bits`,
/// echoing [`NumericMethod::ComplexPower`] and [`Guarantee::Certified`].
///
/// # Errors
///
/// Fails at zero work on invalid precision metadata or invalid domain inputs;
/// propagates context errors.
pub fn dispatch_complex_power(
    base: &ComplexBall,
    exponent: &ComplexBall,
    precision: &Precision,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<ComplexBall>> {
    check_result_metadata(precision.bits(), working_bits, 1, context)?;
    let settled = base.power(exponent, working_bits, precision.max_iterations(), context)?;
    settle_complex_kernel(
        settled,
        precision,
        NumericMethod::ComplexPower,
        working_bits,
        context,
    )
}

/// Echoed [`NumericMethod`] for a registry enclosure kernel slot.
const fn registry_kernel_method(kernel: FunctionKernel) -> Option<NumericMethod> {
    match kernel {
        FunctionKernel::Sine | FunctionKernel::Cosine => Some(NumericMethod::ComplexTrig),
        FunctionKernel::Tangent => Some(NumericMethod::ComplexTan),
        FunctionKernel::Arcsine => Some(NumericMethod::AsinAtan),
        FunctionKernel::Arccosine => Some(NumericMethod::AcosAtan),
        FunctionKernel::Arctangent => Some(NumericMethod::AtanSeries),
        FunctionKernel::Exponential => Some(NumericMethod::ComplexExp),
        FunctionKernel::Logarithm => Some(NumericMethod::ComplexLog),
        FunctionKernel::Root => Some(NumericMethod::ComplexRoot),
        FunctionKernel::Modulus => Some(NumericMethod::IntegerRoot),
        FunctionKernel::Empty => None,
    }
}

/// Dispatches certified enclosure evaluation for a registered function by
/// reading its `kernel` and `requirement` slots from `crate::registry::items`
/// and routing exclusively to the certified elementary enclosure kernels in
/// `crate::numerical::elementary`.
///
/// The return type `NumericResult<ComplexBall>` carries [`Guarantee::Certified`]
/// and the echoed [`NumericMethod`] of the underlying certified elementary
/// kernel; `binary64` and `f64` are never invoked.
///
/// For `FunctionId::Sqrt`, `degree` may be `None` or `Some(2)`. For
/// `FunctionId::Rootn`, `degree` must be `Some(n)` with `n >= 1`. For all
/// other registered functions, `degree` must be `None`.
///
/// # Errors
///
/// Fails at zero work with `Fault(OutsideDomain)` on invalid precision
/// metadata, mismatched or missing root degree, or a strictly non-real
/// argument for a `RealEnclosure` function; propagates kernel domain faults
/// and context resource, cancellation, and deadline errors.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "registry-driven numerical dispatch is called by release 0.3 numerical evaluation commands"
    )
)]
pub(crate) fn dispatch_registered(
    id: FunctionId,
    argument: &ComplexBall,
    degree: Option<u32>,
    precision: &Precision,
    working_bits: u32,
    context: &mut Context,
) -> Result<NumericResult<ComplexBall>> {
    check_result_metadata(precision.bits(), working_bits, 1, context)?;
    let entry = registry::items(id);
    let Some(method) = registry_kernel_method(entry.kernel) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "function registry kernel slot is empty",
        ));
    };

    let root_degree = match entry.kernel {
        FunctionKernel::Root => match (id, degree) {
            (FunctionId::Sqrt, None | Some(2)) => Some(2),
            (FunctionId::Rootn, Some(n)) => Some(n),
            _ => {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "root kernel requires a matching degree",
                ));
            }
        },
        _ => {
            if degree.is_some() {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "unexpected degree for unary registered function",
                ));
            }
            None
        }
    };

    match entry.requirement {
        FunctionRequirement::NoRequirement => {}
        FunctionRequirement::RealEnclosure => {
            if !argument.is_real() {
                if argument.imaginary().contains_zero() {
                    return NumericResult::from_validated_state(
                        NumericStatus::IndeterminateDomain,
                        None,
                        method,
                        precision.bits(),
                        working_bits,
                        1,
                    );
                }
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "function requires a real argument enclosure",
                ));
            }
        }
        FunctionRequirement::Empty => {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "function registry requirement slot is empty",
            ));
        }
    }

    let max_iter = precision.max_iterations();
    let settled = match entry.kernel {
        FunctionKernel::Sine => {
            let out = argument.enclose_sin(working_bits, max_iter, context)?;
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Cosine => {
            let out = argument.enclose_cos(working_bits, max_iter, context)?;
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Tangent => {
            let out = argument.enclose_tan(working_bits, max_iter, context)?;
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Arcsine => {
            let out = match argument
                .real()
                .enclose_asin(working_bits, max_iter, context)?
            {
                Settled::Value(real) => Settled::Value(ComplexBall::from_real(&real, context)?),
                Settled::State(state) => Settled::State(state),
            };
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Arccosine => {
            let out = match argument
                .real()
                .enclose_acos(working_bits, max_iter, context)?
            {
                Settled::Value(real) => Settled::Value(ComplexBall::from_real(&real, context)?),
                Settled::State(state) => Settled::State(state),
            };
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Arctangent => {
            let out = match argument
                .real()
                .enclose_atan(working_bits, max_iter, context)?
            {
                Settled::Value(real) => Settled::Value(ComplexBall::from_real(&real, context)?),
                Settled::State(state) => Settled::State(state),
            };
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Exponential => {
            let out = argument.enclose_exp(working_bits, max_iter, context)?;
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Logarithm => {
            let out = argument.enclose_log(working_bits, max_iter, context)?;
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Root => {
            let Some(n) = root_degree else {
                return Err(Error::new(
                    FaultKind::Internal,
                    None,
                    "missing validated root degree",
                ));
            };
            let out = argument.root(n, working_bits, max_iter, context)?;
            #[cfg(test)]
            registry_numerical_counters::record(id);
            out
        }
        FunctionKernel::Modulus => {
            let real = argument.abs(working_bits, context)?;
            let ball = ComplexBall::from_real(&real, context)?;
            #[cfg(test)]
            registry_numerical_counters::record(id);
            Settled::Value(ball)
        }
        FunctionKernel::Empty => {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "function registry kernel slot is empty",
            ));
        }
    };
    settle_complex_kernel(settled, precision, method, working_bits, context)
}

// ---------------------------------------------------------------------------
// Test-only 11-slot registry numerical kernel dispatch counters

#[cfg(test)]
pub(crate) fn reset_registry_numerical_counters() {
    registry_numerical_counters::reset();
}

#[cfg(test)]
pub(crate) fn registry_numerical_slot_counts() -> [u64; 11] {
    registry_numerical_counters::counts()
}

#[cfg(test)]
mod registry_numerical_counters {
    use std::cell::RefCell;

    use crate::registry::FunctionId;

    thread_local! {
        static SLOTS: RefCell<[u64; 11]> = const { RefCell::new([0; 11]) };
    }

    const fn slot_index(id: FunctionId) -> usize {
        match id {
            FunctionId::Sin => 0,
            FunctionId::Cos => 1,
            FunctionId::Tan => 2,
            FunctionId::Asin => 3,
            FunctionId::Acos => 4,
            FunctionId::Atan => 5,
            FunctionId::Exp => 6,
            FunctionId::Log => 7,
            FunctionId::Sqrt => 8,
            FunctionId::Rootn => 9,
            FunctionId::Abs => 10,
        }
    }

    pub(super) fn record(id: FunctionId) {
        let idx = slot_index(id);
        SLOTS.with(|slots| {
            let mut counts = slots.borrow_mut();
            counts[idx] = counts[idx].saturating_add(1);
        });
    }

    pub(super) fn reset() {
        SLOTS.with(|slots| {
            *slots.borrow_mut() = [0; 11];
        });
    }

    pub(super) fn counts() -> [u64; 11] {
        SLOTS.with(|slots| *slots.borrow())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coefficient::{Integers, PrimeField, Rationals, ResidueRing};
    use crate::context::CancelFlag;
    use crate::numerical::Rounding;
    use crate::{ErrorKind, Limits};

    fn ctx() -> Context {
        Context::new(Limits::new().with_max_work(5_000_000), CancelFlag::new())
    }

    fn rat(n: i64, d: i64, context: &mut Context) -> Rational {
        Rational::new(Integer::from(n), Integer::from(d), context).unwrap()
    }

    // Evaluates `x^2 + 3*x - 5` generically over any EvalTarget.
    fn eval_quadratic<T: EvalTarget>(
        target: &T,
        x: &T::Element,
        context: &mut Context,
    ) -> Result<T::Element> {
        let x2 = target.power_u64(x, 2, context)?;
        let three = target.from_integer(&Integer::from(3_i64), context)?;
        let five = target.from_integer(&Integer::from(5_i64), context)?;
        let three_x = target.multiply(&three, x, context)?;
        let sum = target.add(&x2, &three_x, context)?;
        target.subtract(&sum, &five, context)
    }

    // Trait-bound probe using autoref specialization to verify at test time
    // whether a type implements CoefficientRing.
    trait NotRingFallback {
        fn is_coefficient_ring(&self) -> bool {
            false
        }
    }
    impl<T> NotRingFallback for &std::marker::PhantomData<T> {}

    struct Probe<T>(std::marker::PhantomData<T>);
    impl<T: CoefficientRing> Probe<T> {
        fn is_coefficient_ring(&self) -> bool {
            true
        }
    }

    fn assert_is_eval_target<T: EvalTarget>() {}

    #[test]
    fn balls_do_not_implement_coefficient_ring_while_rings_implement_eval_target() {
        // Exact rings implement both CoefficientRing and EvalTarget (blanket impl).
        assert!(Probe::<Rationals>(std::marker::PhantomData).is_coefficient_ring());
        assert!(Probe::<Integers>(std::marker::PhantomData).is_coefficient_ring());
        assert!(Probe::<PrimeField>(std::marker::PhantomData).is_coefficient_ring());
        assert!(Probe::<ResidueRing>(std::marker::PhantomData).is_coefficient_ring());
        assert_is_eval_target::<Rationals>();
        assert_is_eval_target::<Integers>();
        assert_is_eval_target::<PrimeField>();
        assert_is_eval_target::<ResidueRing>();

        // RealBall, ComplexBall, and their evaluation targets do NOT implement
        // CoefficientRing, while the targets do implement EvalTarget.
        assert!(!(&std::marker::PhantomData::<RealBall>).is_coefficient_ring());
        assert!(!(&std::marker::PhantomData::<ComplexBall>).is_coefficient_ring());
        assert!(!(&std::marker::PhantomData::<RealBallTarget>).is_coefficient_ring());
        assert!(!(&std::marker::PhantomData::<ComplexBallTarget>).is_coefficient_ring());
        assert_is_eval_target::<RealBallTarget>();
        assert_is_eval_target::<ComplexBallTarget>();
    }

    #[test]
    fn generic_eval_target_runs_on_exact_rings_and_certified_ball_targets() {
        let mut c = ctx();

        // Exact Rationals: (1/2)^2 + 3*(1/2) - 5 = 1/4 + 6/4 - 20/4 = -13/4.
        let q = Rationals;
        assert_eq!(q.guarantee(), Guarantee::Exact);
        let half = rat(1, 2, &mut c);
        let q_val = eval_quadratic(&q, &half, &mut c).unwrap();
        assert_eq!(q_val, rat(-13, 4, &mut c));
        assert_eq!(EvalTarget::measure(&q, &q_val), q_val.storage());

        // Exact Integers: 4^2 + 3*4 - 5 = 23.
        let z = Integers;
        assert_eq!(z.guarantee(), Guarantee::Exact);
        let z_val = eval_quadratic(&z, &Integer::from(4_i64), &mut c).unwrap();
        assert_eq!(z_val, Integer::from(23_i64));

        // Exact PrimeField(7): 4^2 + 3*4 - 5 = 23 = 2 mod 7.
        let fp = PrimeField::new(7, &mut c).unwrap();
        assert_eq!(fp.guarantee(), Guarantee::Exact);
        let four_mod_7 = EvalTarget::from_integer(&fp, &Integer::from(4_i64), &mut c).unwrap();
        let fp_val = eval_quadratic(&fp, &four_mod_7, &mut c).unwrap();
        assert_eq!(fp_val.value(), 2);

        // RealBallTarget at 64 bits: encloses -13/4 with Guarantee::Certified.
        let rt = RealBallTarget::new(64, &mut c).unwrap();
        assert_eq!(rt.guarantee(), Guarantee::Certified);
        let r_half = rt.from_rational(&half, &mut c).unwrap();
        let r_val = eval_quadratic(&rt, &r_half, &mut c).unwrap();
        assert!(r_val.contains(&rat(-13, 4, &mut c), &mut c).unwrap());
        assert_eq!(rt.measure(&r_val), r_val.storage());

        // ComplexBallTarget at 64 bits at z = 1 + i:
        // (1+i)^2 + 3(1+i) - 5 = 2i + 3 + 3i - 5 = -2 + 5i.
        let ct = ComplexBallTarget::new(64, &mut c).unwrap();
        assert_eq!(ct.guarantee(), Guarantee::Certified);
        let one = RealBall::from_rational(&Rational::from(1_i64), 64, &mut c).unwrap();
        let z_point = ComplexBall::new(&one, &one, &mut c).unwrap();
        let c_val = eval_quadratic(&ct, &z_point, &mut c).unwrap();
        assert!(
            c_val
                .real()
                .contains(&Rational::from(-2_i64), &mut c)
                .unwrap()
        );
        assert!(
            c_val
                .imaginary()
                .contains(&Rational::from(5_i64), &mut c)
                .unwrap()
        );
        assert_eq!(ct.measure(&c_val), c_val.storage());
    }

    #[test]
    fn elementary_kernel_dispatch_echoes_method_and_certified_guarantee_for_all_kernels() {
        let mut c = ctx();
        let precision = Precision::new(32, Rounding::NearestEven, &mut c).unwrap();
        let w = 64_u32;

        let half = RealBall::from_rational(&rat(1, 2, &mut c), w, &mut c).unwrap();
        let two = RealBall::from_rational(&Rational::from(2_i64), w, &mut c).unwrap();
        let neg_half = RealBall::from_rational(&rat(-1, 2, &mut c), w, &mut c).unwrap();

        let real_cases: [(RealKernel, &RealBall, NumericMethod); 11] = [
            (RealKernel::Abs, &neg_half, NumericMethod::Interval),
            (RealKernel::Sqrt, &two, NumericMethod::IntegerRoot),
            (RealKernel::Root(3), &two, NumericMethod::IntegerRoot),
            (RealKernel::Exp, &half, NumericMethod::ExpSeries),
            (RealKernel::Log, &two, NumericMethod::LogSeries),
            (RealKernel::Atan, &half, NumericMethod::AtanSeries),
            (RealKernel::Asin, &half, NumericMethod::AsinAtan),
            (RealKernel::Acos, &half, NumericMethod::AcosAtan),
            (RealKernel::Sin, &half, NumericMethod::TrigSeries),
            (RealKernel::Cos, &half, NumericMethod::TrigSeries),
            (RealKernel::Tan, &half, NumericMethod::TanQuotient),
        ];

        for (kernel, arg, expected_method) in real_cases {
            let mut kc = ctx();
            let res = dispatch_real(kernel, arg, &precision, w, &mut kc).unwrap();
            assert_eq!(res.status(), NumericStatus::Converged, "{kernel:?}");
            assert_eq!(res.guarantee(), Guarantee::Certified, "{kernel:?}");
            assert_eq!(res.method(), expected_method, "{kernel:?}");
            assert_eq!(res.requested_bits(), 32, "{kernel:?}");
            assert_eq!(res.working_bits(), w, "{kernel:?}");
            assert_eq!(res.attempts(), 1, "{kernel:?}");
            assert!(res.enclosure().is_some(), "{kernel:?}");
        }

        // Pi constant kernel.
        let mut kc = ctx();
        let pi_res = dispatch_real_pi(&precision, w, &mut kc).unwrap();
        assert_eq!(pi_res.status(), NumericStatus::Converged);
        assert_eq!(pi_res.guarantee(), Guarantee::Certified);
        assert_eq!(pi_res.method(), NumericMethod::MachinSeries);
        assert!(pi_res.enclosure().is_some());

        // Complex kernels (all 10 operations).
        let z = ComplexBall::new(&half, &half, &mut c).unwrap();
        let exponent = ComplexBall::from_rational(&Rational::from(2_i64), w, &mut c).unwrap();

        let complex_cases: [(ComplexKernel, NumericMethod); 7] = [
            (ComplexKernel::Exp, NumericMethod::ComplexExp),
            (ComplexKernel::Log, NumericMethod::ComplexLog),
            (ComplexKernel::Sqrt, NumericMethod::ComplexRoot),
            (ComplexKernel::Root(3), NumericMethod::ComplexRoot),
            (ComplexKernel::Sin, NumericMethod::ComplexTrig),
            (ComplexKernel::Cos, NumericMethod::ComplexTrig),
            (ComplexKernel::Tan, NumericMethod::ComplexTan),
        ];

        for (kernel, expected_method) in complex_cases {
            let mut kc = ctx();
            let res = dispatch_complex(kernel, &z, &precision, w, &mut kc).unwrap();
            assert_eq!(res.status(), NumericStatus::Converged, "{kernel:?}");
            assert_eq!(res.guarantee(), Guarantee::Certified, "{kernel:?}");
            assert_eq!(res.method(), expected_method, "{kernel:?}");
            assert!(res.enclosure().is_some(), "{kernel:?}");
        }

        let mut kc = ctx();
        let abs_res = dispatch_complex_abs(&z, &precision, w, &mut kc).unwrap();
        assert_eq!(abs_res.status(), NumericStatus::Converged);
        assert_eq!(abs_res.guarantee(), Guarantee::Certified);
        assert_eq!(abs_res.method(), NumericMethod::IntegerRoot);

        let mut kc = ctx();
        let arg_res = dispatch_complex_argument(&z, &precision, w, &mut kc).unwrap();
        assert_eq!(arg_res.status(), NumericStatus::Converged);
        assert_eq!(arg_res.guarantee(), Guarantee::Certified);
        assert_eq!(arg_res.method(), NumericMethod::ComplexArg);

        let mut kc = ctx();
        let pow_res = dispatch_complex_power(&z, &exponent, &precision, w, &mut kc).unwrap();
        assert_eq!(pow_res.status(), NumericStatus::Converged);
        assert_eq!(pow_res.guarantee(), Guarantee::Certified);
        assert_eq!(pow_res.method(), NumericMethod::ComplexPower);
    }

    #[test]
    fn dispatch_propagates_non_converged_states_and_zero_work_domain_errors() {
        let mut c = ctx();
        let precision = Precision::new(32, Rounding::NearestEven, &mut c).unwrap();
        let w = 64_u32;

        // Wide interval -> InsufficientPrecision (retaining enclosure) -> NotConverged.
        let wide = RealBall::from_bounds(&Rational::from(0_i64), &Rational::from(1_i64), w, &mut c)
            .unwrap();
        let wide_res = dispatch_real(RealKernel::Exp, &wide, &precision, w, &mut c).unwrap();
        assert_eq!(wide_res.status(), NumericStatus::InsufficientPrecision);
        assert_eq!(wide_res.guarantee(), Guarantee::Certified);
        assert_eq!(wide_res.method(), NumericMethod::ExpSeries);
        assert!(wide_res.enclosure().is_some());
        assert_eq!(
            wide_res.into_settled().state(),
            Some(MathState::NotConverged)
        );

        // Straddling interval for log -> IndeterminateDomain -> Undecided.
        let straddling =
            RealBall::from_bounds(&Rational::from(-1_i64), &Rational::from(1_i64), w, &mut c)
                .unwrap();
        let und_res = dispatch_real(RealKernel::Log, &straddling, &precision, w, &mut c).unwrap();
        assert_eq!(und_res.status(), NumericStatus::IndeterminateDomain);
        assert_eq!(und_res.method(), NumericMethod::LogSeries);
        assert!(und_res.enclosure().is_none());
        assert_eq!(und_res.into_settled().state(), Some(MathState::Undecided));

        // Low iteration bound -> IterationLimit -> IterationLimit.
        let low_iter = precision.with_max_iterations(1, &mut c).unwrap();
        let one = RealBall::from_rational(&Rational::from(1_i64), w, &mut c).unwrap();
        let cap_res = dispatch_real(RealKernel::Exp, &one, &low_iter, w, &mut c).unwrap();
        assert_eq!(cap_res.status(), NumericStatus::IterationLimit);
        assert_eq!(cap_res.method(), NumericMethod::ExpSeries);
        assert_eq!(
            cap_res.into_settled().state(),
            Some(MathState::IterationLimit)
        );

        // Invalid working_bits < requested_bits fails at zero work.
        let mut c_zero = ctx();
        let err = dispatch_real(RealKernel::Exp, &one, &precision, 16, &mut c_zero).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c_zero.work_used(), 0);

        // Strictly negative interval for real log fails with OutsideDomain at zero work.
        let neg =
            RealBall::from_bounds(&Rational::from(-2_i64), &Rational::from(-1_i64), w, &mut c)
                .unwrap();
        let mut c_dom = ctx();
        let err = dispatch_real(RealKernel::Log, &neg, &precision, w, &mut c_dom).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c_dom.work_used(), 0);
    }

    #[test]
    fn ball_targets_power_u64_validate_precision_bits_at_zero_work() {
        let mut setup = ctx();
        let rt = RealBallTarget::new(64, &mut setup).unwrap();
        let ct = ComplexBallTarget::new(64, &mut setup).unwrap();
        let r_two = RealBall::from_rational(&Rational::from(2_i64), 32, &mut setup).unwrap();
        let c_two = ComplexBall::from_rational(&Rational::from(2_i64), 32, &mut setup).unwrap();

        let tight_limits = Limits::new().with_max_integer_bits(32);

        let mut c_real = Context::new(tight_limits, CancelFlag::new());
        let err = rt.power_u64(&r_two, 2, &mut c_real).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &crate::LimitId::Field(LimitField::IntegerBits)
        );
        assert_eq!(c_real.work_used(), 0);

        let mut c_complex = Context::new(tight_limits, CancelFlag::new());
        let err = ct.power_u64(&c_two, 2, &mut c_complex).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &crate::LimitId::Field(LimitField::IntegerBits)
        );
        assert_eq!(c_complex.work_used(), 0);
    }
}
