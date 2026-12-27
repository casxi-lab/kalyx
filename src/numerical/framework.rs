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

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::assumptions::{Assumptions, Property};
use crate::coefficient::{CoefficientRing, Rationals};
use crate::context::{Storage, StorageCost};
use crate::functions::FunctionValue;
use crate::number::{Integer, Rational};
use crate::numerical::result::{assess_complex, assess_real, check_result_metadata};
use crate::numerical::{
    ComplexBall, NumericMethod, NumericResult, NumericStatus, Precision, RealBall, approximate,
    bound, check_precision_bits, power_two, precision_bits, validate_rational,
};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::{ComplexAlgebraic, RealAlgebraic, isolate_real_roots};
use crate::registry::{self, FunctionId, FunctionKernel, FunctionRequirement};
use crate::term::{CallClass, CondShape, Relation, Term, TermKind};
use crate::{
    Context, Error, ErrorKind, FaultKind, Guarantee, LimitField, LimitId, MathState, Result,
    Settled, Truth,
};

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
// Certified approximate evaluation of function values (single precision driver
// + registry kernel dispatch)

/// A bound numeric input supplied to [`approximate_function_value`].
#[derive(Clone, Debug)]
pub(crate) enum ApproxInput {
    /// An exact rational binding value (`x = 2`, `x = -1/3`).
    Rational(Rational),
    /// A certified enclosure literal (`x = [lo, hi]` or `z = ([rlo, rhi], [ilo, ihi])`).
    Enclosure(Box<ComplexBall>),
    /// A general closed expression binding (`x = sqrt(2)`, `x = pi/4`), with the
    /// balls that its symbols stand for, which only a session has.
    Expression(FunctionValue, BTreeMap<String, ApproxInput>),
}

impl ApproxInput {
    fn storage_cost(&self, context: &mut Context) -> Result<Storage> {
        match self {
            Self::Rational(q) => {
                validate_rational(q, context)?;
                context.charge(1)?;
                bound(Storage::new(1, 1).saturating_add(q.storage()), context)
            }
            Self::Enclosure(ball) => ball.storage_cost(context),
            Self::Expression(fv, balls) => {
                context.charge(1)?;
                let mut cost = fv
                    .term()
                    .storage()
                    .saturating_add(fv.condition().storage())
                    .saturating_add(fv.assumptions().storage());
                for (name, ball) in balls {
                    let ball = ball.storage_cost(context)?;
                    cost = cost
                        .saturating_add(ball)
                        .saturating_add(Storage::new(0, name.len() as u64));
                }
                bound(cost, context)
            }
        }
    }
}

const fn negate_truth(t: Truth) -> Truth {
    match t {
        Truth::True => Truth::False,
        Truth::False => Truth::True,
        Truth::Unknown => Truth::Unknown,
    }
}

const fn conjunction(a: Truth, b: Truth) -> Truth {
    match (a, b) {
        (Truth::False, _) | (_, Truth::False) => Truth::False,
        (Truth::True, Truth::True) => Truth::True,
        _ => Truth::Unknown,
    }
}

const fn proved_truth(yes: bool, no: bool) -> Truth {
    if yes {
        Truth::True
    } else if no {
        Truth::False
    } else {
        Truth::Unknown
    }
}

const fn relation_property(relation: Relation) -> Property {
    match relation {
        Relation::Eq => Property::Zero,
        Relation::Ne => Property::Nonzero,
        Relation::Lt => Property::Negative,
        Relation::Le => Property::Nonpositive,
        Relation::Gt => Property::Positive,
        Relation::Ge => Property::Nonnegative,
    }
}

fn exact_input_property(
    input: &ApproxInput,
    property: Property,
    context: &mut Context,
) -> Result<Option<Truth>> {
    let ApproxInput::Rational(q) = input else {
        return Ok(None);
    };
    validate_rational(q, context)?;
    context.charge(1)?;
    let holds = match property {
        Property::Complex | Property::Real => true,
        Property::Integer => q.is_integer(),
        Property::Zero => q.is_zero(),
        Property::Nonzero => !q.is_zero(),
        Property::Positive => q.is_positive(),
        Property::Negative => q.is_negative(),
        Property::Nonnegative => !q.is_negative(),
        Property::Nonpositive => !q.is_positive(),
    };
    Ok(Some(if holds { Truth::True } else { Truth::False }))
}

fn floor_rational_int(q: &Rational, context: &mut Context) -> Result<Integer> {
    context.charge(1)?;
    let abs_n = q.numerator().abs_scratch(context)?;
    let (abs_q, rem) = abs_n.div_rem_scratch(q.denominator(), context)?;
    if q.numerator().is_negative() {
        if rem.is_zero() {
            Ok(abs_q.negated())
        } else {
            Ok(abs_q.add_scratch(&Integer::from(1_u64), context)?.negated())
        }
    } else {
        Ok(abs_q)
    }
}

fn ceil_rational_int(q: &Rational, context: &mut Context) -> Result<Integer> {
    context.charge(1)?;
    let abs_n = q.numerator().abs_scratch(context)?;
    let (abs_q, rem) = abs_n.div_rem_scratch(q.denominator(), context)?;
    if q.numerator().is_negative() {
        Ok(abs_q.negated())
    } else if rem.is_zero() {
        Ok(abs_q)
    } else {
        abs_q.add_scratch(&Integer::from(1_u64), context)
    }
}

fn ball_property(ball: &ComplexBall, property: Property, context: &mut Context) -> Result<Truth> {
    ball.storage_cost(context)?;
    let real = if ball.is_real() {
        Truth::True
    } else if !ball.imaginary().contains_zero() {
        Truth::False
    } else {
        Truth::Unknown
    };
    let zero = if ball.is_singleton() && ball.contains_zero() {
        Truth::True
    } else if !ball.contains_zero() {
        Truth::False
    } else {
        Truth::Unknown
    };
    let r = ball.real();
    Ok(match property {
        Property::Complex => Truth::True,
        Property::Real => real,
        Property::Zero => zero,
        Property::Nonzero => negate_truth(zero),
        Property::Integer => {
            let int_part = if r.is_singleton() {
                if r.lower().is_integer() {
                    Truth::True
                } else {
                    Truth::False
                }
            } else {
                let lo_ceil = ceil_rational_int(r.lower(), context)?;
                let hi_floor = floor_rational_int(r.upper(), context)?;
                let empty = matches!(lo_ceil.cmp_scratch(&hi_floor, context)?, Ordering::Greater);
                proved_truth(false, empty)
            };
            conjunction(real, int_part)
        }
        Property::Positive => conjunction(
            real,
            proved_truth(r.lower().is_positive(), !r.upper().is_positive()),
        ),
        Property::Negative => conjunction(
            real,
            proved_truth(r.upper().is_negative(), !r.lower().is_negative()),
        ),
        Property::Nonnegative => conjunction(
            real,
            proved_truth(!r.lower().is_negative(), r.upper().is_negative()),
        ),
        Property::Nonpositive => conjunction(
            real,
            proved_truth(!r.upper().is_positive(), r.lower().is_positive()),
        ),
    })
}

fn enclose_real_algebraic(
    alg: &RealAlgebraic,
    bits: u32,
    context: &mut Context,
) -> Result<RealBall> {
    if let Some(q) = alg.as_rational() {
        return RealBall::from_rational(q, bits, context);
    }
    let Some(minpoly) = alg.irrational_minpoly() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "irrational real algebraic constant is missing minimal polynomial",
        ));
    };
    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let isolated = isolate_real_roots(&ring, minpoly, context)?;
    let width = power_two(-(i64::from(bits)), context)?;
    let refined = isolated.refine(&width, context)?;
    let Some(root) = refined.roots().get(alg.root_index()) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "real algebraic root index is out of range",
        ));
    };
    let (lo, hi) = root.interval();
    RealBall::from_bounds(lo, hi, bits, context)
}

fn build_minpoly(coeffs: &[Rational], context: &mut Context) -> Result<Polynomial<Rationals>> {
    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let x = ring.generator(context)?;
    let mut acc = ring.zero(context)?;
    let mut idx = coeffs.len();
    while idx > 0 {
        idx -= 1;
        acc = ring.multiply(&acc, &x, context)?;
        let c = ring.constant(&coeffs[idx], context)?;
        acc = ring.add(&acc, &c, context)?;
    }
    Ok(acc)
}

fn enclose_real_algebraic_id(
    coeffs: &[Rational],
    index: u64,
    bits: u32,
    context: &mut Context,
) -> Result<ComplexBall> {
    let poly = build_minpoly(coeffs, context)?;
    let alg = RealAlgebraic::from_root(&poly, index, context)?;
    let real = enclose_real_algebraic(&alg, bits, context)?;
    ComplexBall::from_real(&real, context)
}

fn enclose_complex_algebraic_id(
    coeffs: &[Rational],
    index: u64,
    bits: u32,
    context: &mut Context,
) -> Result<ComplexBall> {
    let poly = build_minpoly(coeffs, context)?;
    let alg = ComplexAlgebraic::from_root(&poly, index, context)?;
    let re_alg = alg.real_part(context)?;
    let im_alg = alg.imag_part(context)?;
    let re = enclose_real_algebraic(&re_alg, bits, context)?;
    let im = enclose_real_algebraic(&im_alg, bits, context)?;
    ComplexBall::new(&re, &im, context)
}

enum EvalTask {
    Term(Term),
    /// A whole condition: that of a `piecewise` or of a function value.
    Guard(Term),
    Cond(Term),
    AddScaled(Rational),
    Multiply,
    Power(i64),
    CallRegistered {
        id: FunctionId,
        degree: Option<u32>,
    },
    CallRootnDynamic,
    SelectPiecewise {
        then_branch: Term,
        else_branch: Term,
    },
    // `unwind` can go on at the tasks with a `base`, the number of the values that were
    // there before their operands: at a predicate and a comparison where an operand is
    // undecided, at a `defined` also where it has no value, and at a connective also
    // where it ends in another state.
    FinishDefined {
        base: usize,
    },
    FinishPredicate {
        property: Property,
        base: usize,
    },
    /// Compares the last two values, or with `same` the last one with itself.
    FinishCompare {
        relation: Relation,
        same: bool,
        base: usize,
    },
    FinishNot,
    FinishJoin(Join),
}

/// An `and` or an `or` whose operands are being evaluated.
struct Join {
    condition: Term,
    next: usize,
    base: usize,
    /// The truth of an operand that leaves it to the others.
    neutral: Truth,
    /// How it ends if no operand decides it.
    end: Result<Settled<Truth>>,
}

impl Join {
    /// Takes the end of one more operand. A state is kept before an unknown truth,
    /// which can still decide at a higher precision, and that before the first fault.
    fn keep(&mut self, end: Result<Settled<Truth>>) {
        let rank = |end: &Result<Settled<Truth>>| match end {
            Ok(Settled::State(_)) => 3,
            Ok(Settled::Value(Truth::Unknown)) => 2,
            Err(_) => 1,
            Ok(Settled::Value(_)) => 0,
        };
        if rank(&end) > rank(&self.end) {
            self.end = end;
        }
    }
}

/// Unwinds `tasks` from an operand that `ended` in a state or a fault to the innermost
/// condition that can go on without its value. Only faults that depend on the point or
/// on a missing numerical rule are taken; the others, and an end that no condition
/// takes, are returned.
fn unwind(
    ended: Result<MathState>,
    tasks: &mut Vec<EvalTask>,
    vals: &mut Vec<ComplexBall>,
    truths: &mut Vec<Truth>,
) -> Result<Option<MathState>> {
    let (undefined, unknown) = match &ended {
        Ok(state) => (false, *state == MathState::Undecided),
        Err(error) => match error.kind() {
            ErrorKind::Fault(FaultKind::OutsideDomain | FaultKind::DivisionByZero) => (true, false),
            ErrorKind::Fault(FaultKind::Unsupported) => (false, true),
            _ => return ended.map(Some),
        },
    };
    while let Some(task) = tasks.pop() {
        let (base, truth) = match task {
            EvalTask::FinishDefined { base } if undefined => (base, Truth::False),
            EvalTask::FinishDefined { base }
            | EvalTask::FinishPredicate { base, .. }
            | EvalTask::FinishCompare { base, .. }
                if unknown =>
            {
                (base, Truth::Unknown)
            }
            EvalTask::FinishJoin(mut join) => {
                let resumed = (join.base, join.neutral);
                join.keep(if unknown {
                    Ok(Settled::Value(Truth::Unknown))
                } else {
                    ended.map(Settled::State)
                });
                tasks.push(EvalTask::FinishJoin(join));
                resumed
            }
            _ => continue,
        };
        vals.truncate(base);
        truths.push(truth);
        return Ok(None);
    }
    ended.map(Some)
}

/// The working bits at which the first attempt tries every whole condition before it
/// evaluates it at its own. Most conditions are decided there, for a small part of the
/// work.
const COARSE_BITS: u32 = 8;

/// Whether an evaluation at [`COARSE_BITS`] that failed with `error` settles how the
/// attempt goes on. The two faults mean that there is no value, and at any number of bits
/// they are reported only when there is none. The other three end the request. Any other
/// error may be one that the attempt does not meet: where an operand is undecided at
/// fewer bits only, the evaluation goes on to names and limits that the attempt does not
/// reach.
fn is_final(error: &Error) -> bool {
    match error.kind() {
        ErrorKind::Fault(kind) => {
            matches!(kind, FaultKind::OutsideDomain | FaultKind::DivisionByZero)
        }
        ErrorKind::Cancelled | ErrorKind::DeadlineExceeded => true,
        ErrorKind::ResourceLimit => error
            .exceeded()
            .is_some_and(|exceeded| *exceeded.id() == LimitId::Field(LimitField::Work)),
    }
}

/// What the evaluation of a name came to.
type NameEnd = Result<Settled<ComplexBall>>;

const fn has_value(end: &NameEnd) -> bool {
    matches!(end, Ok(Settled::Value(_)))
}

/// What the names came to at one precision, so that each is evaluated once there.
#[derive(Default)]
struct Names {
    ends: BTreeMap<String, NameEnd>,
    /// The storage of `ends`, for the coarse tries: not kept up once there are no more.
    storage: Storage,
}

struct FunctionEvaluator<'a> {
    inputs: &'a BTreeMap<String, ApproxInput>,
    precision: &'a Precision,
    working_bits: u32,
    target: ComplexBallTarget,
    names: Names,
    /// Whether whole conditions are tried at [`COARSE_BITS`] first. Cleared when what is
    /// kept does not fit; in a try, where it has no other use, it reports that.
    tries_coarse: bool,
    /// The precision of these tries, and what the names came to in them.
    coarse: Option<(Precision, Names)>,
    /// In such a try, and only there, the storage of the names of the evaluator that
    /// makes it.
    beside: Option<Storage>,
}

impl<'a> FunctionEvaluator<'a> {
    fn new(
        inputs: &'a BTreeMap<String, ApproxInput>,
        precision: &'a Precision,
        working_bits: u32,
        context: &mut Context,
    ) -> Result<Self> {
        let target = ComplexBallTarget::new(working_bits, context)?;
        Ok(Self {
            inputs,
            precision,
            working_bits,
            target,
            names: Names::default(),
            tries_coarse: false,
            coarse: None,
            beside: None,
        })
    }

    /// The truth of a whole condition if [`COARSE_BITS`] are enough to decide it, and its
    /// error if they show that it has no value.
    ///
    /// At any number of bits a ball contains the value that it stands for. So a truth that
    /// holds for all numbers in the balls is that of the condition, and more bits cannot
    /// change it. Every other end of the try, such as an undecided condition, is dropped,
    /// and the caller evaluates the condition at the bits of the attempt.
    fn try_coarse(&mut self, condition: &Term, context: &mut Context) -> Result<Option<Truth>> {
        if !self.tries_coarse
            || self.working_bits <= COARSE_BITS
            || matches!(condition.as_condition(), Some((CondShape::Truth(_), _)))
        {
            return Ok(None);
        }
        let mark = context.mark();
        let ended = self.eval_coarse(condition, context);
        // An error that is dropped may have left frames open.
        context.restore(mark);
        match ended {
            Ok(Settled::Value(truth)) if truth != Truth::Unknown => Ok(Some(truth)),
            Err(error) if is_final(&error) => Err(error),
            _ => Ok(None),
        }
    }

    fn eval_coarse(&mut self, condition: &Term, context: &mut Context) -> Result<Settled<Truth>> {
        let (precision, names) = match self.coarse.take() {
            Some(coarse) => coarse,
            // Not the bits of the request: a kernel that is asked for more bits than it
            // works at fails with `OutsideDomain`, which would read as "no value".
            None => {
                let precision = Precision::new(1, self.precision.rounding(), context)?;
                let iterations = self.precision.max_iterations();
                let precision = precision.with_max_iterations(iterations, context)?;
                (precision, Names::default())
            }
        };
        let mut evaluator = FunctionEvaluator::new(self.inputs, &precision, COARSE_BITS, context)?;
        evaluator.names = names;
        evaluator.tries_coarse = true;
        evaluator.beside = Some(self.names.storage);
        let ended = evaluator.eval_condition_iterative(condition, context);
        let (names, fits) = (evaluator.names, evaluator.tries_coarse);
        if fits {
            self.coarse = Some((precision, names));
        } else {
            self.stop_coarse();
        }
        ended
    }

    /// Makes no more coarse tries, and drops all that is kept only to save work: the names
    /// of these tries, and those without a value.
    fn stop_coarse(&mut self) {
        (self.tries_coarse, self.coarse) = (false, None);
        self.names.ends.retain(|_, end| has_value(end));
    }

    /// Keeps what `name` came to, with all that is kept within the storage limits. The
    /// values have to fit. The rest only saves work and is dropped when it does not: the
    /// names without a value, and the coarse tries with their names. A try fails instead,
    /// so that it does not evaluate again what it could not keep.
    fn keep(&mut self, name: &str, end: &NameEnd, context: &mut Context) -> Result<()> {
        let beside = self.beside.unwrap_or(Storage::ZERO);
        let (mut values, mut all) = (beside, beside);
        let kept = self
            .names
            .ends
            .iter()
            .map(|(name, end)| (name.as_str(), end));
        for (name, end) in kept.chain([(name, end)]) {
            let cost = if let Ok(Settled::Value(ball)) = end {
                ball.storage_cost(context)?
            } else {
                context.charge(1)?;
                Storage::new(1, 1)
            };
            let cost = cost.saturating_add(Storage::new(0, name.len() as u64));
            all = all.saturating_add(cost);
            if has_value(end) {
                values = values.saturating_add(cost);
                bound(values, context)?;
            }
        }
        let coarse = self.coarse.as_ref();
        let coarse = coarse.map_or(Storage::ZERO, |(_, names)| names.storage);
        let fits = match bound(all.saturating_add(coarse), context) {
            Err(error) if self.beside.is_some() => return Err(error),
            fits => fits.is_ok(),
        };
        if !fits {
            self.stop_coarse();
        }
        if fits || has_value(end) {
            self.names.ends.insert(String::from(name), end.clone());
        }
        self.names.storage = all.saturating_sub(beside);
        Ok(())
    }

    fn eval_symbol(&mut self, name: &str, context: &mut Context) -> NameEnd {
        if let Some(end) = self.names.ends.get(name) {
            if let Ok(Settled::Value(ball)) = end {
                ball.storage_cost(context)?;
            } else {
                context.charge(1)?;
            }
            return end.clone();
        }
        let Some(input) = self.inputs.get(name) else {
            return Err(Error::new(
                FaultKind::UnknownSymbol,
                None,
                "no numeric value for symbol",
            ));
        };
        let end = match input {
            ApproxInput::Rational(q) => {
                ComplexBall::from_rational(q, self.working_bits, context).map(Settled::Value)
            }
            ApproxInput::Enclosure(enc) => {
                enc.storage_cost(context)?;
                Ok(Settled::Value((**enc).clone()))
            }
            ApproxInput::Expression(fv, balls) => {
                let mut sub =
                    FunctionEvaluator::new(balls, self.precision, self.working_bits, context)?;
                sub.tries_coarse = self.tries_coarse;
                sub.eval_function_value(fv, context)
            }
        };
        // A condition can go on after these ends and come to the name again.
        let can_recur = match &end {
            Ok(_) => true,
            Err(error) => matches!(
                error.kind(),
                ErrorKind::Fault(
                    FaultKind::OutsideDomain | FaultKind::DivisionByZero | FaultKind::Unsupported
                )
            ),
        };
        if can_recur {
            let kept = self.keep(name, &end, context);
            self.tries_coarse &= kept.is_ok();
            kept?;
        }
        end
    }

    fn eval_function_value(
        &mut self,
        fv: &FunctionValue,
        context: &mut Context,
    ) -> Result<Settled<ComplexBall>> {
        // 1. Check all captured assumptions against the bound numeric inputs.
        for (sym_name, mask) in fv.assumptions().entries() {
            let value = match self.eval_symbol(sym_name, context)? {
                Settled::Value(v) => v,
                Settled::State(state) => return Ok(Settled::State(state)),
            };
            let Some(basis) = Assumptions::mask_basis(mask) else {
                return Err(Error::new(
                    FaultKind::Internal,
                    None,
                    "invalid assumption mask in function value",
                ));
            };
            let Some(input) = self.inputs.get(sym_name) else {
                return Err(Error::new(
                    FaultKind::UnknownSymbol,
                    None,
                    "no numeric value for symbol",
                ));
            };
            for &(prop, expected_holds) in basis {
                let actual = match exact_input_property(input, prop, context)? {
                    Some(t) => t,
                    None => ball_property(&value, prop, context)?,
                };
                let effective = if expected_holds {
                    actual
                } else {
                    negate_truth(actual)
                };
                match effective {
                    Truth::True => {}
                    Truth::False => {
                        return Err(Error::new(
                            FaultKind::OutsideDomain,
                            None,
                            "numeric input violates the expression domain or captured assumptions",
                        ));
                    }
                    Truth::Unknown => return Ok(Settled::State(MathState::Undecided)),
                }
            }
        }

        // 2. Check the preserved domain condition.
        match self.eval_condition_iterative(fv.condition(), context)? {
            Settled::Value(Truth::True) => {}
            Settled::Value(Truth::False) => {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "numeric input violates the expression domain or captured assumptions",
                ));
            }
            Settled::Value(Truth::Unknown) => return Ok(Settled::State(MathState::Undecided)),
            Settled::State(state) => return Ok(Settled::State(state)),
        }

        // 3. Evaluate the canonical value term.
        self.eval_term_iterative(fv.term(), context)
    }

    fn eval_condition_iterative(
        &mut self,
        root: &Term,
        context: &mut Context,
    ) -> Result<Settled<Truth>> {
        let mut tasks = vec![EvalTask::Guard(root.clone())];
        let mut vals = Vec::new();
        let mut truths = Vec::new();
        if let Some(state) = self.run(&mut tasks, &mut vals, &mut truths, context)? {
            return Ok(Settled::State(state));
        }
        let Some(truth) = truths.pop() else {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "condition evaluation ended without a truth value",
            ));
        };
        Ok(Settled::Value(truth))
    }

    fn eval_term_iterative(
        &mut self,
        root: &Term,
        context: &mut Context,
    ) -> Result<Settled<ComplexBall>> {
        let mut tasks = vec![EvalTask::Term(root.clone())];
        let mut vals = Vec::new();
        let mut truths = Vec::new();
        if let Some(state) = self.run(&mut tasks, &mut vals, &mut truths, context)? {
            return Ok(Settled::State(state));
        }
        let Some(val) = vals.pop() else {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "term evaluation ended without a numeric enclosure",
            ));
        };
        Ok(Settled::Value(val))
    }

    /// The truth of `lhs relation rhs`, which are the ball of one operand with `same`.
    fn compare(
        &self,
        lhs: &ComplexBall,
        rhs: &ComplexBall,
        relation: Relation,
        same: bool,
        context: &mut Context,
    ) -> Result<Truth> {
        if !matches!(relation, Relation::Eq | Relation::Ne) {
            if !lhs.imaginary().contains_zero() || !rhs.imaginary().contains_zero() {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "an ordered comparison requires real operands",
                ));
            }
            if !lhs.is_real() || !rhs.is_real() {
                return Ok(Truth::Unknown);
            }
        }
        if same {
            let holds = matches!(relation, Relation::Eq | Relation::Le | Relation::Ge);
            return Ok(proved_truth(holds, !holds));
        }
        let diff = self.target.subtract(lhs, rhs, context)?;
        ball_property(&diff, relation_property(relation), context)
    }

    /// Runs `tasks` to the end, or to a state or a fault that ends all of them.
    fn run(
        &mut self,
        tasks: &mut Vec<EvalTask>,
        vals: &mut Vec<ComplexBall>,
        truths: &mut Vec<Truth>,
        context: &mut Context,
    ) -> Result<Option<MathState>> {
        loop {
            let ended = match self.run_tasks(tasks, vals, truths, context) {
                Ok(None) => return Ok(None),
                Ok(Some(state)) => Ok(state),
                Err(error) => Err(error),
            };
            if let Some(state) = unwind(ended, tasks, vals, truths)? {
                return Ok(Some(state));
            }
        }
    }

    fn run_tasks(
        &mut self,
        tasks: &mut Vec<EvalTask>,
        vals: &mut Vec<ComplexBall>,
        truths: &mut Vec<Truth>,
        context: &mut Context,
    ) -> Result<Option<MathState>> {
        let bits = self.working_bits;
        let max_iter = self.precision.max_iterations();
        while let Some(task) = tasks.pop() {
            match task {
                EvalTask::Term(term) => {
                    context.charge(1)?;
                    match term.kind() {
                        TermKind::Number => {
                            let Some(q) = term.as_number() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "number term is missing its rational value",
                                ));
                            };
                            vals.push(self.target.from_rational(q, context)?);
                        }
                        TermKind::Constant => {
                            if let Some(cname) = term.as_constant() {
                                match cname {
                                    "pi" => match RealBall::pi(bits, max_iter, context)? {
                                        Settled::Value(pi) => {
                                            vals.push(self.target.from_real(&pi, context)?);
                                        }
                                        Settled::State(state) => return Ok(Some(state)),
                                    },
                                    "i" => {
                                        let zero = RealBall::from_rational(
                                            &Rational::from(0_i64),
                                            bits,
                                            context,
                                        )?;
                                        let one = RealBall::from_rational(
                                            &Rational::from(1_i64),
                                            bits,
                                            context,
                                        )?;
                                        vals.push(ComplexBall::new(&zero, &one, context)?);
                                    }
                                    _ => {
                                        return Err(Error::new(
                                            FaultKind::Unsupported,
                                            None,
                                            "unsupported named constant in numerical evaluation",
                                        ));
                                    }
                                }
                            } else if let Some((coeffs, idx)) = term.as_real_algebraic() {
                                vals.push(enclose_real_algebraic_id(coeffs, idx, bits, context)?);
                            } else if let Some((coeffs, idx)) = term.as_complex_algebraic() {
                                vals.push(enclose_complex_algebraic_id(
                                    coeffs, idx, bits, context,
                                )?);
                            } else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "constant term has unknown representation",
                                ));
                            }
                        }
                        TermKind::Symbol => {
                            let Some(sym) = term.as_symbol() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "symbol term is missing its name",
                                ));
                            };
                            match self.eval_symbol(sym, context)? {
                                Settled::Value(val) => vals.push(val),
                                Settled::State(state) => return Ok(Some(state)),
                            }
                        }
                        TermKind::Sum => {
                            let Some((constant, coeffs, cores)) = term.as_sum() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "sum term is missing its summands",
                                ));
                            };
                            vals.push(self.target.from_rational(constant, context)?);
                            let mut idx = cores.len();
                            while idx > 0 {
                                idx -= 1;
                                tasks.push(EvalTask::AddScaled(coeffs[idx].clone()));
                                tasks.push(EvalTask::Term(cores[idx].clone()));
                            }
                        }
                        TermKind::Product => {
                            let Some((coeff, factors)) = term.as_product() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "product term is missing its factors",
                                ));
                            };
                            vals.push(self.target.from_rational(coeff, context)?);
                            let mut idx = factors.len();
                            while idx > 0 {
                                idx -= 1;
                                tasks.push(EvalTask::Multiply);
                                tasks.push(EvalTask::Term(factors[idx].clone()));
                            }
                        }
                        TermKind::Power => {
                            let Some((base, exp)) = term.as_power() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "power term is missing its base and exponent",
                                ));
                            };
                            tasks.push(EvalTask::Power(exp));
                            tasks.push(EvalTask::Term(base.clone()));
                        }
                        TermKind::Call => {
                            let Some(head) = term.as_call() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "call term is missing its function name",
                                ));
                            };
                            let args = term.children();
                            match term.call_class() {
                                Some(CallClass::Registered) => {
                                    let Some(id) = registry::lookup(head.as_bytes()) else {
                                        return Err(Error::new(
                                            FaultKind::Internal,
                                            None,
                                            "registered call is missing from the function registry",
                                        ));
                                    };
                                    if id == FunctionId::Rootn {
                                        if args.len() != 2 {
                                            return Err(Error::new(
                                                FaultKind::Internal,
                                                None,
                                                "rootn call requires two arguments",
                                            ));
                                        }
                                        if let Some(q) = args[1].as_number() {
                                            let deg = extract_root_degree(q, context)?;
                                            tasks.push(EvalTask::CallRegistered {
                                                id,
                                                degree: Some(deg),
                                            });
                                            tasks.push(EvalTask::Term(args[0].clone()));
                                        } else {
                                            tasks.push(EvalTask::CallRootnDynamic);
                                            tasks.push(EvalTask::Term(args[1].clone()));
                                            tasks.push(EvalTask::Term(args[0].clone()));
                                        }
                                    } else {
                                        if args.len() != 1 {
                                            return Err(Error::new(
                                                FaultKind::Internal,
                                                None,
                                                "unary registered call requires one argument",
                                            ));
                                        }
                                        tasks.push(EvalTask::CallRegistered { id, degree: None });
                                        tasks.push(EvalTask::Term(args[0].clone()));
                                    }
                                }
                                Some(CallClass::Formal) => match head {
                                    "piecewise" if args.len() == 3 => {
                                        tasks.push(EvalTask::SelectPiecewise {
                                            then_branch: args[1].clone(),
                                            else_branch: args[2].clone(),
                                        });
                                        tasks.push(EvalTask::Guard(args[0].clone()));
                                    }
                                    "undefined" => {
                                        return Err(Error::new(
                                            FaultKind::OutsideDomain,
                                            None,
                                            "undefined function value",
                                        ));
                                    }
                                    _ => {
                                        return Err(Error::new(
                                            FaultKind::Unsupported,
                                            None,
                                            "formal call has no numerical evaluation rule",
                                        ));
                                    }
                                },
                                None => {
                                    return Err(Error::new(
                                        FaultKind::Internal,
                                        None,
                                        "call term is missing its call class",
                                    ));
                                }
                            }
                        }
                        TermKind::Condition => {
                            return Err(Error::new(
                                FaultKind::Syntax,
                                None,
                                "a condition cannot be evaluated numerically",
                            ));
                        }
                    }
                }
                EvalTask::AddScaled(coeff) => {
                    let Some(rhs) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing right summand on evaluation stack",
                        ));
                    };
                    let Some(acc) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing sum accumulator on evaluation stack",
                        ));
                    };
                    let scaled = if coeff == Rational::from(1_i64) {
                        rhs
                    } else if coeff == Rational::from(-1_i64) {
                        self.target.negate(&rhs, context)?
                    } else {
                        let c_ball = self.target.from_rational(&coeff, context)?;
                        self.target.multiply(&c_ball, &rhs, context)?
                    };
                    vals.push(self.target.add(&acc, &scaled, context)?);
                }
                EvalTask::Multiply => {
                    let Some(rhs) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing right factor on evaluation stack",
                        ));
                    };
                    let Some(acc) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing product accumulator on evaluation stack",
                        ));
                    };
                    vals.push(self.target.multiply(&acc, &rhs, context)?);
                }
                EvalTask::Power(exp) => {
                    let Some(base) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing power base on evaluation stack",
                        ));
                    };
                    match self.target.pow(&base, exp, context)? {
                        Settled::Value(val) => vals.push(val),
                        Settled::State(state) => return Ok(Some(state)),
                    }
                }
                EvalTask::CallRegistered { id, degree } => {
                    let Some(arg) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing function argument on evaluation stack",
                        ));
                    };
                    let res = dispatch_registered(id, &arg, degree, self.precision, bits, context)?;
                    if let Some(ball) = res.enclosure() {
                        vals.push(ball.clone());
                    } else if let Some(state) = res.status().math_state() {
                        return Ok(Some(state));
                    } else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "converged registered kernel returned no enclosure",
                        ));
                    }
                }
                EvalTask::CallRootnDynamic => {
                    let Some(deg_ball) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing rootn degree on evaluation stack",
                        ));
                    };
                    let Some(arg) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing rootn argument on evaluation stack",
                        ));
                    };
                    if !deg_ball.is_real() || !deg_ball.real().is_singleton() {
                        if deg_ball.is_real() || deg_ball.imaginary().contains_zero() {
                            return Ok(Some(MathState::Undecided));
                        }
                        return Err(Error::new(
                            FaultKind::OutsideDomain,
                            None,
                            "root degree must be a positive integer",
                        ));
                    }
                    let deg = extract_root_degree(deg_ball.real().lower(), context)?;
                    let res = dispatch_registered(
                        FunctionId::Rootn,
                        &arg,
                        Some(deg),
                        self.precision,
                        bits,
                        context,
                    )?;
                    if let Some(ball) = res.enclosure() {
                        vals.push(ball.clone());
                    } else if let Some(state) = res.status().math_state() {
                        return Ok(Some(state));
                    } else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "converged registered kernel returned no enclosure",
                        ));
                    }
                }
                EvalTask::SelectPiecewise {
                    then_branch,
                    else_branch,
                } => {
                    let Some(guard) = truths.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing piecewise condition truth on stack",
                        ));
                    };
                    match guard {
                        Truth::True => tasks.push(EvalTask::Term(then_branch)),
                        Truth::False => tasks.push(EvalTask::Term(else_branch)),
                        Truth::Unknown => return Ok(Some(MathState::Undecided)),
                    }
                }
                EvalTask::Guard(condition) => match self.try_coarse(&condition, context)? {
                    Some(truth) => truths.push(truth),
                    None => tasks.push(EvalTask::Cond(condition)),
                },
                EvalTask::Cond(cond) => {
                    context.charge(1)?;
                    let Some((shape, children)) = cond.as_condition() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "expected a condition term during evaluation",
                        ));
                    };
                    match shape {
                        CondShape::Truth(b) => {
                            truths.push(if *b { Truth::True } else { Truth::False });
                        }
                        CondShape::Predicate(prop_name) => {
                            let prop = prop_name.parse::<Property>()?;
                            let Some(child) = children.first() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "predicate condition is missing its operand",
                                ));
                            };
                            if let Some(sym) = child.as_symbol()
                                && let Some(input) = self.inputs.get(sym)
                                && let Some(exact) = exact_input_property(input, prop, context)?
                            {
                                truths.push(exact);
                            } else {
                                tasks.push(EvalTask::FinishPredicate {
                                    property: prop,
                                    base: vals.len(),
                                });
                                tasks.push(EvalTask::Term(child.clone()));
                            }
                        }
                        CondShape::Comparison(rel) => {
                            if children.len() != 2 {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "comparison condition requires two operands",
                                ));
                            }
                            let same = children[0].equals(&children[1], context)?;
                            tasks.push(EvalTask::FinishCompare {
                                relation: *rel,
                                same,
                                base: vals.len(),
                            });
                            if !same {
                                tasks.push(EvalTask::Term(children[1].clone()));
                            }
                            tasks.push(EvalTask::Term(children[0].clone()));
                        }
                        CondShape::Defined => {
                            let Some(child) = children.first() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "defined condition is missing its operand",
                                ));
                            };
                            tasks.push(EvalTask::FinishDefined { base: vals.len() });
                            tasks.push(EvalTask::Term(child.clone()));
                        }
                        CondShape::Not => {
                            let Some(child) = children.first() else {
                                return Err(Error::new(
                                    FaultKind::Internal,
                                    None,
                                    "negated condition is missing its operand",
                                ));
                            };
                            tasks.push(EvalTask::FinishNot);
                            tasks.push(EvalTask::Cond(child.clone()));
                        }
                        CondShape::And | CondShape::Or => {
                            let neutral = proved_truth(matches!(shape, CondShape::And), true);
                            tasks.push(EvalTask::FinishJoin(Join {
                                condition: cond.clone(),
                                next: 0,
                                base: vals.len(),
                                neutral,
                                end: Ok(Settled::Value(neutral)),
                            }));
                            truths.push(neutral);
                        }
                    }
                }
                EvalTask::FinishDefined { base } => {
                    vals.truncate(base);
                    truths.push(Truth::True);
                }
                EvalTask::FinishPredicate { property, .. } => {
                    let Some(val) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing predicate operand on evaluation stack",
                        ));
                    };
                    truths.push(ball_property(&val, property, context)?);
                }
                EvalTask::FinishCompare { relation, same, .. } => {
                    let Some(rhs) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing right comparison operand on evaluation stack",
                        ));
                    };
                    if same {
                        truths.push(self.compare(&rhs, &rhs, relation, same, context)?);
                        continue;
                    }
                    let Some(lhs) = vals.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing left comparison operand on evaluation stack",
                        ));
                    };
                    truths.push(self.compare(&lhs, &rhs, relation, same, context)?);
                }
                EvalTask::FinishNot => {
                    let Some(t) = truths.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing negated condition truth on stack",
                        ));
                    };
                    truths.push(negate_truth(t));
                }
                EvalTask::FinishJoin(mut join) => {
                    let Some(t) = truths.pop() else {
                        return Err(Error::new(
                            FaultKind::Internal,
                            None,
                            "missing connective operand truth on stack",
                        ));
                    };
                    if t == negate_truth(join.neutral) {
                        truths.push(t);
                        continue;
                    }
                    join.keep(Ok(Settled::Value(t)));
                    let operand = join.condition.children().get(join.next).cloned();
                    if let Some(operand) = operand {
                        join.next += 1;
                        tasks.push(EvalTask::FinishJoin(join));
                        tasks.push(EvalTask::Cond(operand));
                        continue;
                    }
                    match join.end? {
                        Settled::Value(truth) => truths.push(truth),
                        Settled::State(state) => return Ok(Some(state)),
                    }
                }
            }
        }
        Ok(None)
    }
}

fn extract_root_degree(q: &Rational, context: &mut Context) -> Result<u32> {
    if !q.is_integer() || !q.is_positive() {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "root degree must be a positive integer",
        ));
    }
    let mag = q.numerator().magnitude_u64();
    context.check_width_at(LimitField::Exponent, u64::from(u32::MAX), mag, None)?;
    let Some(deg_u64) = mag else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "root degree magnitude exceeded u64 after width check",
        ));
    };
    context.check(LimitField::Exponent, deg_u64)?;
    Ok(deg_u64 as u32)
}

/// Evaluates `value` numerically with bound `inputs` and `precision` through
/// [`approximate`] (the crate's sole precision-escalation driver), echoing
/// [`NumericMethod::Evaluation`] and [`Guarantee::Certified`] and dispatching
/// every registered function call through [`dispatch_registered`].
pub(crate) fn approximate_function_value(
    value: &FunctionValue,
    inputs: &BTreeMap<String, ApproxInput>,
    precision: &Precision,
    context: &mut Context,
) -> Result<NumericResult<ComplexBall>> {
    // Validate input storage upfront before entering the precision driver.
    let mut total = value
        .term()
        .storage()
        .saturating_add(value.condition().storage())
        .saturating_add(value.assumptions().storage());
    bound(total, context)?;
    for (name, input) in inputs {
        let cost = input.storage_cost(context)?;
        total = total.saturating_add(Storage::new(
            cost.nodes,
            cost.bytes.saturating_add(name.len() as u64),
        ));
        bound(total, context)?;
    }

    let mut is_first = true;
    approximate(
        precision,
        NumericMethod::Evaluation,
        |working_bits, ctx| {
            let mut evaluator = FunctionEvaluator::new(inputs, precision, working_bits, ctx)?;
            evaluator.tries_coarse = std::mem::take(&mut is_first);
            evaluator.eval_function_value(value, ctx)
        },
        context,
    )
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

    // The two parts of each value are given as numbers of units of 10^(-18), rounded
    // down; a part given as 0 is exactly 0.
    #[test]
    fn every_enclosure_of_the_evaluator_holds_the_value_at_few_bits() {
        use FunctionId::{Abs, Acos, Asin, Atan, Cos, Exp, Log, Rootn, Sin, Sqrt, Tan};
        type Enclose = fn(u32, &mut Context) -> Result<Settled<ComplexBall>>;

        /// `re/21 + im/21*i`
        fn ball(re: i64, im: i64, bits: u32, c: &mut Context) -> ComplexBall {
            let [re, im] =
                [re, im].map(|n| RealBall::from_rational(&rat(n, 21, c), bits, c).unwrap());
            ComplexBall::new(&re, &im, c).unwrap()
        }
        fn call(
            id: FunctionId,
            (re, im): (i64, i64),
            degree: Option<u32>,
            bits: u32,
            c: &mut Context,
        ) -> Result<Settled<ComplexBall>> {
            let argument = ball(re, im, bits, c);
            call_at(id, &argument, degree, bits, c)
        }
        fn call_at(
            id: FunctionId,
            argument: &ComplexBall,
            degree: Option<u32>,
            bits: u32,
            c: &mut Context,
        ) -> Result<Settled<ComplexBall>> {
            let precision = Precision::new(1, Rounding::NearestEven, c)?;
            let found = dispatch_registered(id, argument, degree, &precision, bits, c)?;
            Ok(match found.enclosure() {
                Some(ball) => Settled::Value(ball.clone()),
                None => Settled::State(found.status().math_state().unwrap()),
            })
        }
        const Z: (i64, i64) = (7, 15);
        const MINUS_Z: (i64, i64) = (-7, -15);
        let rows: [(&str, (i64, i64), Enclose); 27] = [
            ("rational", (333_333_333_333_333_333, 0), |bits, c| {
                ComplexBall::from_rational(&rat(1, 3, c), bits, c).map(Settled::Value)
            }),
            (
                "parts",
                (333_333_333_333_333_333, 714_285_714_285_714_285),
                |bits, c| Ok(Settled::Value(ball(7, 15, bits, c))),
            ),
            (
                "rounding",
                (333_333_333_333_333_333, 714_285_714_285_714_285),
                |bits, c| ball(7, 15, 100, c).round(bits, c).map(Settled::Value),
            ),
            (
                "negation",
                (-333_333_333_333_333_334, -714_285_714_285_714_286),
                |bits, c| {
                    let target = ComplexBallTarget::new(bits, c)?;
                    target.negate(&ball(7, 15, bits, c), c).map(Settled::Value)
                },
            ),
            (
                "sum",
                (-47_619_047_619_047_620, 1_285_714_285_714_285_714),
                |bits, c| {
                    let target = ComplexBallTarget::new(bits, c)?;
                    let (a, b) = (ball(7, 15, bits, c), ball(-8, 12, bits, c));
                    target.add(&a, &b, c).map(Settled::Value)
                },
            ),
            (
                "difference",
                (714_285_714_285_714_285, 142_857_142_857_142_857),
                |bits, c| {
                    let target = ComplexBallTarget::new(bits, c)?;
                    let (a, b) = (ball(7, 15, bits, c), ball(-8, 12, bits, c));
                    target.subtract(&a, &b, c).map(Settled::Value)
                },
            ),
            (
                "product",
                (-535_147_392_290_249_434, -81_632_653_061_224_490),
                |bits, c| {
                    let target = ComplexBallTarget::new(bits, c)?;
                    let (a, b) = (ball(7, 15, bits, c), ball(-8, 12, bits, c));
                    target.multiply(&a, &b, c).map(Settled::Value)
                },
            ),
            (
                "power",
                (-1_972_779_602_800_548_972, 526_734_855_152_131_970),
                |bits, c| ComplexBallTarget::new(bits, c)?.pow(&ball(7, 15, bits, c), -3, c),
            ),
            ("pi", (3_141_592_653_589_793_238, 0), |bits, c| {
                Ok(match RealBall::pi(bits, 4_096, c)? {
                    Settled::Value(pi) => {
                        Settled::Value(ComplexBallTarget::new(bits, c)?.from_real(&pi, c)?)
                    }
                    Settled::State(state) => Settled::State(state),
                })
            }),
            (
                "real algebraic number",
                (-1_414_213_562_373_095_049, 0),
                |bits, c| {
                    let coefficients = [-2, 0, 1].map(|n| rat(n, 1, c));
                    enclose_real_algebraic_id(&coefficients, 0, bits, c).map(Settled::Value)
                },
            ),
            (
                "complex algebraic number",
                (-629_960_524_947_436_583, -1_091_123_635_971_721_404),
                |bits, c| {
                    let coefficients = [-2, 0, 0, 1].map(|n| rat(n, 1, c));
                    enclose_complex_algebraic_id(&coefficients, 0, bits, c).map(Settled::Value)
                },
            ),
            // From here on 7 is within 4 of 0 only after the subtraction of 2 pi.
            ("sin", (656_986_598_718_789_090, 0), |bits, c| {
                call(Sin, (147, 0), None, bits, c)
            }),
            (
                "complex sin",
                (831_833_309_924_211_804, 585_474_991_273_394_530),
                |bits, c| call(Sin, (147, 15), None, bits, c),
            ),
            (
                "complex cos",
                (954_541_552_008_344_055, -510_211_000_080_737_780),
                |bits, c| call(Cos, (147, 15), None, bits, c),
            ),
            ("tan", (871_447_982_724_318_736, 0), |bits, c| {
                call(Tan, (147, 0), None, bits, c)
            }),
            ("asin", (339_836_909_454_121_937, 0), |bits, c| {
                call(Asin, (7, 0), None, bits, c)
            }),
            ("acos", (1_230_959_417_340_774_682, 0), |bits, c| {
                call(Acos, (7, 0), None, bits, c)
            }),
            ("atan", (620_249_485_982_821_471, 0), |bits, c| {
                call(Atan, (15, 0), None, bits, c)
            }),
            (
                "exp",
                (1_054_470_803_370_270_849, 914_234_852_701_608_312),
                |bits, c| call(Exp, Z, None, bits, c),
            ),
            (
                "log",
                (-237_958_384_529_387_885, 1_134_169_166_981_355_291),
                |bits, c| call(Log, Z, None, bits, c),
            ),
            (
                "log below the cut",
                (-237_958_384_529_387_885, -2_007_423_486_608_437_947),
                |bits, c| call(Log, MINUS_Z, None, bits, c),
            ),
            ("abs", (788_235_493_202_230_885, 0), |bits, c| {
                call(Abs, Z, None, bits, c)
            }),
            ("sqrt", (577_350_269_189_625_764, 0), |bits, c| {
                call(Sqrt, (7, 0), None, bits, c)
            }),
            (
                "rootn",
                (858_513_436_210_694_200, 340_967_874_991_916_450),
                |bits, c| call(Rootn, Z, Some(3), bits, c),
            ),
            (
                "rootn below the cut",
                (724_543_559_722_743_544, -573_010_507_752_774_131),
                |bits, c| call(Rootn, MINUS_Z, Some(3), bits, c),
            ),
            // At 8 bits the partial sum is one point, and only the bound on the rest of
            // the series makes a ball that contains the value.
            ("cos(1/8)", (992_197_667_229_329_053, 0), |bits, c| {
                let argument = ComplexBall::from_rational(&rat(1, 8, c), bits, c)?;
                call_at(Cos, &argument, None, bits, c)
            }),
            ("sin(1/16)", (62_459_317_842_380_198, 0), |bits, c| {
                let argument = ComplexBall::from_rational(&rat(1, 16, c), bits, c)?;
                call_at(Sin, &argument, None, bits, c)
            }),
        ];
        let c = &mut ctx();
        for (name, (re, im), enclose) in rows {
            for bits in [COARSE_BITS, 1, 2, 3, 5, 24] {
                // No operation may claim that there is no value.
                let found = enclose(bits, c).unwrap();
                let Settled::Value(ball) = found else {
                    assert!(bits < COARSE_BITS, "{name} at {bits} bits");
                    continue;
                };
                for (part, units) in [(ball.real(), re), (ball.imaginary(), im)] {
                    for units in [units, units + i64::from(units != 0)] {
                        let value = rat(units, 1_000_000_000_000_000_000, c);
                        assert!(
                            part.contains(&value, c).unwrap(),
                            "{name} at {bits} bits: {ball}"
                        );
                    }
                    let width = part.width(c).unwrap().compare(&rat(1, 1, c), c);
                    assert!(
                        bits < COARSE_BITS || width.unwrap() == Ordering::Less,
                        "{name} at {bits} bits: {ball}"
                    );
                }
            }
        }
        // At a point without a value none returns a ball.
        let without_value: [(&str, Enclose); 6] = [
            ("asin", |bits, c| call(Asin, (22, 0), None, bits, c)),
            ("acos", |bits, c| call(Acos, (-22, 0), None, bits, c)),
            ("atan", |bits, c| call(Atan, (0, 1), None, bits, c)),
            ("log", |bits, c| call(Log, (0, 0), None, bits, c)),
            ("rootn", |bits, c| call(Rootn, Z, Some(0), bits, c)),
            ("power", |bits, c| {
                ComplexBallTarget::new(bits, c)?.pow(&ball(0, 0, bits, c), -3, c)
            }),
        ];
        for (name, enclose) in without_value {
            for bits in [COARSE_BITS, 1, 2, 3, 5, 24] {
                let found = enclose(bits, c);
                let is_fault = found.as_ref().is_err_and(is_final);
                let is_state = found.as_ref().is_ok_and(Settled::is_state);
                assert!(is_fault || is_state, "{name} at {bits} bits: {found:?}");
            }
        }
    }

    /// `text` with nothing assumed, and the inputs `x = 1/999` and the expressions
    /// `names`.
    fn function(text: &str, names: &[(&str, &str)]) -> (FunctionValue, Inputs) {
        let c = &mut ctx();
        let mut parse =
            |text: &str| FunctionValue::parse(text, Assumptions::new(), &mut *c).unwrap();
        let value = parse(text);
        let mut inputs: Inputs = names
            .iter()
            .map(|&(name, text)| {
                let input = ApproxInput::Expression(parse(text), BTreeMap::new());
                (String::from(name), input)
            })
            .collect();
        inputs.insert(String::from("x"), ApproxInput::Rational(rat(1, 999, c)));
        (value, inputs)
    }

    type Inputs = BTreeMap<String, ApproxInput>;

    // An error that is reported at few bits counts only if it holds at more bits as well,
    // or ends the request.
    #[test]
    fn only_faults_of_the_domain_and_the_end_of_the_request_are_final() {
        let limited = |limits| Context::new(limits, CancelFlag::new());
        let c = &mut limited(Limits::new().with_max_work(0));
        assert!(is_final(&c.charge(1).unwrap_err()));
        let c = &mut limited(Limits::new()).with_deadline(0);
        let error = c.charge(0).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
        assert!(is_final(&error));
        let cancel = CancelFlag::new();
        cancel.cancel();
        let error = Context::new(Limits::new(), cancel).charge(1).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled);
        assert!(is_final(&error));

        let c = &mut ctx();
        for field in [
            LimitField::Nodes,
            LimitField::StorageBytes,
            LimitField::IntegerBits,
            LimitField::Exponent,
            LimitField::Depth,
            LimitField::Frames,
        ] {
            let error = c.check(field, u64::MAX).unwrap_err();
            assert_eq!(error.exceeded().unwrap().id(), &LimitId::Field(field));
            assert!(!is_final(&error), "{field:?}");
        }
        assert!(!is_final(&c.check_parameter("degree", 1, 2).unwrap_err()));

        for (text, fault, expected) in [
            ("asin(exp(1))", FaultKind::OutsideDomain, true),
            (
                "1/piecewise(exp(1) > 2, 0, 1)",
                FaultKind::DivisionByZero,
                true,
            ),
            ("exp(y)", FaultKind::UnknownSymbol, false),
            ("derivative(exp(y), y, 1)", FaultKind::Unsupported, false),
        ] {
            let (value, inputs) = function(text, &[]);
            let precision = Precision::new(1, Rounding::NearestEven, c).unwrap();
            let mut evaluator =
                FunctionEvaluator::new(&inputs, &precision, COARSE_BITS, c).unwrap();
            let error = evaluator.eval_term_iterative(value.term(), c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(fault), "{text}");
            assert_eq!(is_final(&error), expected, "{text}");
        }
    }

    // Both precisions come to `t`: at few bits `x > 1/1000` is undecided. The ends are
    // those of `t` at few bits and at the bits of the attempt.
    #[test]
    fn a_name_is_evaluated_once_at_each_precision() {
        type End = core::result::Result<Option<MathState>, ErrorKind>;

        fn end_of(names: &Names) -> End {
            match names.ends.get("t").unwrap() {
                Ok(Settled::Value(_)) => Ok(None),
                Ok(Settled::State(state)) => Ok(Some(*state)),
                Err(error) => Err(error.kind()),
            }
        }
        const VALUE: End = Ok(None);
        const UNDECIDED: End = Ok(Some(MathState::Undecided));
        const OUTSIDE: End = Err(ErrorKind::Fault(FaultKind::OutsideDomain));
        const BY_ZERO: End = Err(ErrorKind::Fault(FaultKind::DivisionByZero));
        for (text, lookup, ends) in [
            ("exp(1)", 6, [VALUE, VALUE]),
            ("asin(exp(1))", 1, [OUTSIDE, OUTSIDE]),
            ("asin(1 + exp(-20))", 1, [UNDECIDED, OUTSIDE]),
            ("exp(1)/piecewise(exp(1) > 2, 0, 1)", 1, [BY_ZERO, BY_ZERO]),
            ("log(sin(1)^2 + cos(1)^2 - 1)", 1, [UNDECIDED, UNDECIDED]),
            (
                "exp(1) + derivative(exp(y), y, 1)",
                1,
                [UNDECIDED, UNDECIDED],
            ),
        ] {
            let work = |condition: &str| {
                let value = format!("piecewise(or({condition}, x > 1/1000), 1, 2)");
                let (value, inputs) = function(&value, &[("t", text)]);
                let c = &mut ctx();
                let precision = Precision::new(24, Rounding::NearestEven, c).unwrap();
                let mut evaluator = FunctionEvaluator::new(&inputs, &precision, 40, c).unwrap();
                evaluator.tries_coarse = true;
                let used = c.work_used();
                let found = evaluator.eval_function_value(&value, c).unwrap();
                assert!(found.is_value(), "{text}");
                let (_, coarse) = evaluator.coarse.as_ref().unwrap();
                let work = c.work_used() - used;
                assert_eq!([coarse, &evaluator.names].map(end_of), ends, "{text}");
                let used = c.work_used();
                let _ = evaluator.eval_symbol("t", c);
                assert_eq!(c.work_used() - used, lookup, "{text}");
                work
            };
            let (one, three) = (work("t > 7"), work("t > 7, t > 8, t > 9"));
            assert!(three < one + one / 10, "{text}: {one}, {three}");
        }
    }

    fn storage_of(names: &Names) -> Storage {
        let costs = names.ends.iter().map(|(name, end)| {
            let cost = match end {
                Ok(Settled::Value(ball)) => ball.storage(),
                _ => Storage::new(1, 1),
            };
            cost.saturating_add(Storage::new(0, name.len() as u64))
        });
        costs.fold(Storage::ZERO, Storage::saturating_add)
    }

    // What the coarse tries keep counts with the rest, and is given up before the
    // storage limits are exceeded.
    #[test]
    fn coarse_tries_take_no_answer_away_for_storage() {
        let names = [("t", "exp(1)"), ("u", "asin(exp(1))"), ("v", "exp(2)")];
        let (_, inputs) = function("1", &names);
        // The attempt keeps `t`, `u` and `x` already when the try of the last one adds `v`.
        let conditions = ["or(t > 9, u > 0, x > 1/1000)", "v > 1"]
            .map(|text| crate::syntax::parse_condition(text, &mut ctx()).unwrap());
        let mut ends = [0; 3];
        for nodes in 0..60 {
            let [without, with] = [false, true].map(|tries_coarse| {
                let limits = Limits::new().with_max_work(5_000_000).with_max_nodes(nodes);
                let c = &mut Context::new(limits, CancelFlag::new());
                let precision = Precision::new(24, Rounding::NearestEven, &mut ctx()).unwrap();
                let mut evaluator = FunctionEvaluator::new(&inputs, &precision, 40, c).unwrap();
                evaluator.tries_coarse = tries_coarse;
                let found = conditions
                    .iter()
                    .all(|condition| evaluator.eval_condition_iterative(condition, c).is_ok());
                let coarse = evaluator.coarse.as_ref();
                let coarse = coarse.map_or(Storage::ZERO, |(_, names)| storage_of(names));
                let kept = storage_of(&evaluator.names).saturating_add(coarse);
                assert!(kept.nodes <= nodes, "{nodes}: {kept:?}");
                (found, evaluator.tries_coarse)
            });
            assert_eq!(without.0, with.0, "{nodes}");
            ends[usize::from(with.0) + usize::from(with.0 && with.1)] += 1;
        }
        // No answer, one after the coarse tries were given up, and one with them.
        assert!(ends.iter().all(|&count| count > 0), "{ends:?}");
    }

    // A coarse try whose names do not fit beside those of the attempt ends there and is the
    // last one. The attempt goes on as one without these tries.
    #[test]
    fn a_coarse_try_without_room_is_the_last() {
        let names = [
            ("n", "asin(exp(1))"),
            ("y", "exp(1)"),
            ("z", "asin(exp(1))"),
        ];
        let (_, inputs) = function("1", &names);
        // The attempt keeps `x`, a value of 6 nodes, and `n`, one node. Few bits leave
        // `x > 1/1000` undecided, so the try keeps `x` and comes to `name`, which the
        // attempt does not need.
        for (name, nodes, fits) in [
            ("y", 19, true),
            ("y", 18, false),
            ("z", 14, true),
            ("z", 13, false),
        ] {
            let work_of_try = |places: &str| {
                let condition = format!("or(x > 1/1000, {places})");
                let label = format!("{condition}, {nodes}");
                let condition = crate::syntax::parse_condition(&condition, &mut ctx()).unwrap();
                let [without, with] = [false, true].map(|tries_coarse| {
                    let limits = Limits::new().with_max_nodes(nodes);
                    let c = &mut Context::new(limits, CancelFlag::new());
                    let precision = Precision::new(24, Rounding::NearestEven, &mut ctx()).unwrap();
                    let mut evaluator = FunctionEvaluator::new(&inputs, &precision, 40, c).unwrap();
                    evaluator.tries_coarse = tries_coarse;
                    assert!(evaluator.eval_symbol("x", c).unwrap().is_value());
                    assert!(evaluator.eval_symbol("n", c).is_err());
                    assert_eq!(evaluator.names.storage, storage_of(&evaluator.names));
                    let work = [(); 2].map(|()| {
                        let used = c.work_used();
                        let found = evaluator.eval_condition_iterative(&condition, c);
                        assert_eq!(found.unwrap(), Settled::Value(Truth::True), "{label}");
                        c.work_used() - used
                    });
                    if tries_coarse {
                        assert_eq!(evaluator.tries_coarse, fits, "{label}");
                        assert_eq!(evaluator.coarse.is_some(), fits, "{label}");
                        assert_eq!(evaluator.names.ends.contains_key("n"), fits, "{label}");
                        assert!(evaluator.names.ends.contains_key("x"), "{label}");
                    }
                    work
                });
                assert_eq!(without[1] == with[1], !fits, "{label}");
                with[0] - without[0]
            };
            let one = work_of_try(&format!("{name} > 9"));
            let three = work_of_try(&format!("{name} > 7, {name} > 8, {name} > 9"));
            assert!(three < one + one / 10, "{name}, {nodes}: {one}, {three}");
        }
    }
}
