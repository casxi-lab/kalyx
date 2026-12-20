//! Numerical evaluation result types, status mapping, method echo, and
//! convergence assessment.
//!
//! [`NumericStatus`] carries the five numerical outcomes (`Converged`,
//! `InsufficientPrecision`, `IndeterminateDomain`, `IterationLimit`, and
//! `NoBracket`) and maps every outcome to [`Settled`]: `Converged` yields
//! `Settled::Value`, while the four non-converged outcomes refine `MathState`
//! without ever turning a mathematical state into an [`Error`].
//!
//! [`NumericResult`] wraps a certified enclosure (or a non-converged status
//! with an optional best-available enclosure), always carrying
//! [`Guarantee::Certified`] and echoing the [`NumericMethod`] that produced
//! it. [`assess_real`] and [`assess_complex`] are the sole producers of
//! [`NumericStatus::InsufficientPrecision`].

use std::cmp::Ordering;
use std::fmt;

use crate::context::{Storage, StorageCost};
use crate::numerical::{ComplexBall, Precision, RealBall, check_precision_bits, compare};
use crate::{Context, Error, FaultKind, Guarantee, MathState, Result, Settled};

/// Outcome status of a numerical evaluation or bracketing method.
///
/// Every variant maps to [`Settled`]: [`Converged`](Self::Converged) settles
/// to `Settled::Value`, and the four non-converged variants refine a
/// [`MathState`] inside `Settled::State`. None of these variants is an
/// [`Error`].
///
/// ```compile_fail,E0004
/// use kalyx::numerical::NumericStatus;
///
/// fn converged(status: NumericStatus) -> bool {
///     match status {
///         NumericStatus::Converged => true,
///         NumericStatus::InsufficientPrecision
///         | NumericStatus::IndeterminateDomain
///         | NumericStatus::IterationLimit
///         | NumericStatus::NoBracket => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum NumericStatus {
    /// The computed enclosure satisfied the requested tolerances.
    Converged,
    /// Assessment determined that the enclosure did not reach the requested
    /// tolerances at the working precision used.
    InsufficientPrecision,
    /// Domain or branch membership could not be decided on the current
    /// enclosure.
    IndeterminateDomain,
    /// An explicit iteration bound was reached before the method stopped.
    IterationLimit,
    /// A bracketing precondition (such as a certified sign change) was not
    /// established.
    NoBracket,
}

impl NumericStatus {
    /// The lowercase ASCII keyword of this status.
    #[must_use]
    pub const fn keyword(self) -> &'static str {
        match self {
            Self::Converged => "converged",
            Self::InsufficientPrecision => "insufficient_precision",
            Self::IndeterminateDomain => "indeterminate_domain",
            Self::IterationLimit => "iteration_limit",
            Self::NoBracket => "no_bracket",
        }
    }

    /// Whether the status is [`NumericStatus::Converged`].
    #[must_use]
    pub const fn is_converged(self) -> bool {
        matches!(self, Self::Converged)
    }

    /// The [`MathState`] refined by this status, or `None` for
    /// [`NumericStatus::Converged`].
    #[must_use]
    pub const fn math_state(self) -> Option<MathState> {
        match self {
            Self::Converged => None,
            Self::InsufficientPrecision => Some(MathState::NotConverged),
            Self::IndeterminateDomain => Some(MathState::Undecided),
            Self::IterationLimit => Some(MathState::IterationLimit),
            Self::NoBracket => Some(MathState::NotApplicable),
        }
    }

    /// Maps this status together with `value` into [`Settled`]:
    /// `Converged` becomes `Settled::Value(value)`, and each non-converged
    /// status becomes `Settled::State` with the refined [`MathState`].
    pub fn settle<T>(self, value: T) -> Settled<T> {
        match self.math_state() {
            None => Settled::Value(value),
            Some(state) => Settled::State(state),
        }
    }
}

impl fmt::Display for NumericStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.keyword())
    }
}

/// Internal non-converged status tag used inside [`NumericPayload`] so a
/// converged payload always holds its enclosure without runtime unwrapping.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum NonConvergedStatus {
    InsufficientPrecision,
    IndeterminateDomain,
    IterationLimit,
    NoBracket,
}

impl NonConvergedStatus {
    const fn from_numeric_status(status: NumericStatus) -> Option<Self> {
        match status {
            NumericStatus::Converged => None,
            NumericStatus::InsufficientPrecision => Some(Self::InsufficientPrecision),
            NumericStatus::IndeterminateDomain => Some(Self::IndeterminateDomain),
            NumericStatus::IterationLimit => Some(Self::IterationLimit),
            NumericStatus::NoBracket => Some(Self::NoBracket),
        }
    }

    const fn as_numeric_status(self) -> NumericStatus {
        match self {
            Self::InsufficientPrecision => NumericStatus::InsufficientPrecision,
            Self::IndeterminateDomain => NumericStatus::IndeterminateDomain,
            Self::IterationLimit => NumericStatus::IterationLimit,
            Self::NoBracket => NumericStatus::NoBracket,
        }
    }

    const fn math_state(self) -> MathState {
        match self {
            Self::InsufficientPrecision => MathState::NotConverged,
            Self::IndeterminateDomain => MathState::Undecided,
            Self::IterationLimit => MathState::IterationLimit,
            Self::NoBracket => MathState::NotApplicable,
        }
    }
}

/// The numerical method echoed on a [`NumericResult`].
///
/// Every variant has a lowercase ASCII keyword of form `[a-z][a-z0-9-]*` and
/// length at most 16 bytes, matching the output-line metadata budget.
///
/// ```compile_fail,E0004
/// use kalyx::numerical::NumericMethod;
///
/// fn is_ball(method: NumericMethod) -> bool {
///     match method {
///         NumericMethod::Ball => true,
///         NumericMethod::Interval
///         | NumericMethod::Evaluation
///         | NumericMethod::IntegerRoot
///         | NumericMethod::MachinSeries
///         | NumericMethod::ExpSeries
///         | NumericMethod::LogSeries
///         | NumericMethod::AtanSeries
///         | NumericMethod::AsinAtan
///         | NumericMethod::AcosAtan
///         | NumericMethod::TrigSeries
///         | NumericMethod::TanQuotient
///         | NumericMethod::ComplexExp
///         | NumericMethod::ComplexArg
///         | NumericMethod::ComplexLog
///         | NumericMethod::ComplexRoot
///         | NumericMethod::ComplexTrig
///         | NumericMethod::ComplexTan
///         | NumericMethod::ComplexPower => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum NumericMethod {
    /// Direct rational-endpoint ball construction.
    Ball,
    /// Outward-rounded interval arithmetic (including `RealBall::abs`).
    Interval,
    /// Composite expression evaluation over an evaluation target.
    Evaluation,
    /// Exact integer-root endpoint enclosure (`RealBall::root`, `ComplexBall::abs`).
    IntegerRoot,
    /// Machin arctangent series for `pi`.
    MachinSeries,
    /// Range-reduced exponential Taylor series (`RealBall::enclose_exp`).
    ExpSeries,
    /// Range-reduced inverse-hyperbolic-tangent series (`RealBall::enclose_log`).
    LogSeries,
    /// Range-reduced arctangent series (`RealBall::enclose_atan`).
    AtanSeries,
    /// Arcsine via square-root and arctangent reduction (`RealBall::enclose_asin`).
    AsinAtan,
    /// Arccosine via `pi/2 - asin` reduction (`RealBall::enclose_acos`).
    AcosAtan,
    /// Range-reduced sine/cosine Taylor series (`RealBall::enclose_sin`, `enclose_cos`).
    TrigSeries,
    /// Real tangent via sine/cosine quotient (`RealBall::enclose_tan`).
    TanQuotient,
    /// Complex exponential via real exponential and trig split (`ComplexBall::enclose_exp`).
    ComplexExp,
    /// Complex principal argument via quadrant arctangent reduction (`ComplexBall::argument`).
    ComplexArg,
    /// Complex principal logarithm via argument and squared modulus (`ComplexBall::enclose_log`).
    ComplexLog,
    /// Complex principal root via real branch or `exp(log(z) / n)` (`ComplexBall::root`).
    ComplexRoot,
    /// Complex sine/cosine via circular/hyperbolic split (`ComplexBall::enclose_sin`, `enclose_cos`).
    ComplexTrig,
    /// Complex tangent via complex sine/cosine quotient (`ComplexBall::enclose_tan`).
    ComplexTan,
    /// Complex power via integer powering or `exp(w * log(z))` (`ComplexBall::power`).
    ComplexPower,
}

impl NumericMethod {
    /// The lowercase ASCII keyword of this method (at most 16 bytes).
    #[must_use]
    pub const fn keyword(self) -> &'static str {
        match self {
            Self::Ball => "ball",
            Self::Interval => "interval",
            Self::Evaluation => "evaluation",
            Self::IntegerRoot => "integer-root",
            Self::MachinSeries => "machin-series",
            Self::ExpSeries => "exp-series",
            Self::LogSeries => "log-series",
            Self::AtanSeries => "atan-series",
            Self::AsinAtan => "asin-atan",
            Self::AcosAtan => "acos-atan",
            Self::TrigSeries => "trig-series",
            Self::TanQuotient => "tan-quotient",
            Self::ComplexExp => "complex-exp",
            Self::ComplexArg => "complex-arg",
            Self::ComplexLog => "complex-log",
            Self::ComplexRoot => "complex-root",
            Self::ComplexTrig => "complex-trig",
            Self::ComplexTan => "complex-tan",
            Self::ComplexPower => "complex-power",
        }
    }
}

impl fmt::Display for NumericMethod {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.keyword())
    }
}

#[derive(Clone, Debug)]
enum NumericPayload<T> {
    Converged(T),
    NonConverged {
        status: NonConvergedStatus,
        enclosure: Option<T>,
    },
}

/// The result of a certified numerical evaluation: status, guarantee level,
/// echoed method, precision metadata, attempt count, and enclosure.
///
/// A converged result always holds an enclosure; a non-converged result may
/// retain the best available certified enclosure (for instance when
/// convergence assessment reports [`NumericStatus::InsufficientPrecision`]).
/// Every certified enclosure result carries [`Guarantee::Certified`].
///
/// This type does not derive `PartialEq` or `Eq` because enclosures do not
/// have a unique canonical representation.
#[derive(Clone, Debug)]
pub struct NumericResult<T> {
    payload: NumericPayload<T>,
    guarantee: Guarantee,
    method: NumericMethod,
    requested_bits: u32,
    working_bits: u32,
    attempts: usize,
}

/// Validates precision and attempt metadata at zero work before constructing a
/// [`NumericResult`].
pub(crate) fn check_result_metadata(
    requested_bits: u32,
    working_bits: u32,
    attempts: usize,
    context: &Context,
) -> Result<()> {
    check_precision_bits(requested_bits, context)?;
    check_precision_bits(working_bits, context)?;
    if working_bits < requested_bits {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "numeric working precision must be at least requested precision",
        ));
    }
    if attempts == 0 {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "numeric attempt count must be positive",
        ));
    }
    Ok(())
}

impl<T> NumericResult<T> {
    /// Constructs a converged result carrying [`Guarantee::Certified`] and
    /// echoing `method`.
    ///
    /// # Errors
    ///
    /// Fails at zero work with `Fault(OutsideDomain)` when `requested_bits` or
    /// `working_bits` is zero, `working_bits < requested_bits`, or
    /// `attempts == 0`; fails with `ResourceLimit` when either bit count
    /// exceeds `max_integer_bits` or charging one work unit fails.
    pub fn certified(
        enclosure: T,
        method: NumericMethod,
        requested_bits: u32,
        working_bits: u32,
        attempts: usize,
        context: &mut Context,
    ) -> Result<Self> {
        check_result_metadata(requested_bits, working_bits, attempts, context)?;
        context.charge(1)?;
        Ok(Self::from_validated_converged(
            enclosure,
            method,
            requested_bits,
            working_bits,
            attempts,
        ))
    }

    /// Constructs a non-converged result carrying [`Guarantee::Certified`],
    /// an optional best-available enclosure, and echoed `method`.
    ///
    /// # Errors
    ///
    /// Fails at zero work with `Fault(OutsideDomain)` when `status` is
    /// [`NumericStatus::Converged`], when `requested_bits` or `working_bits`
    /// is zero, when `working_bits < requested_bits`, or when `attempts == 0`;
    /// fails with `ResourceLimit` when either bit count exceeds
    /// `max_integer_bits` or charging one work unit fails.
    pub fn non_converged(
        status: NumericStatus,
        enclosure: Option<T>,
        method: NumericMethod,
        requested_bits: u32,
        working_bits: u32,
        attempts: usize,
        context: &mut Context,
    ) -> Result<Self> {
        let Some(non_converged) = NonConvergedStatus::from_numeric_status(status) else {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "converged numeric results must be built with NumericResult::certified",
            ));
        };
        check_result_metadata(requested_bits, working_bits, attempts, context)?;
        context.charge(1)?;
        Ok(Self::from_validated_non_converged(
            non_converged,
            enclosure,
            method,
            requested_bits,
            working_bits,
            attempts,
        ))
    }

    /// Constructs a [`NumericResult`] for any [`NumericStatus`]: a converged
    /// status requires `Some(enclosure)`, while non-converged statuses accept
    /// an optional enclosure.
    ///
    /// # Errors
    ///
    /// Fails at zero work with `Fault(OutsideDomain)` when `status` is
    /// [`NumericStatus::Converged`] with `None` enclosure, or when metadata
    /// validation fails; fails with `ResourceLimit` on limit exhaustion.
    pub fn from_status(
        status: NumericStatus,
        enclosure: Option<T>,
        method: NumericMethod,
        requested_bits: u32,
        working_bits: u32,
        attempts: usize,
        context: &mut Context,
    ) -> Result<Self> {
        match NonConvergedStatus::from_numeric_status(status) {
            None => {
                let Some(value) = enclosure else {
                    return Err(Error::new(
                        FaultKind::OutsideDomain,
                        None,
                        "converged numeric result requires an enclosure",
                    ));
                };
                Self::certified(
                    value,
                    method,
                    requested_bits,
                    working_bits,
                    attempts,
                    context,
                )
            }
            Some(non_converged) => {
                check_result_metadata(requested_bits, working_bits, attempts, context)?;
                context.charge(1)?;
                Ok(Self::from_validated_non_converged(
                    non_converged,
                    enclosure,
                    method,
                    requested_bits,
                    working_bits,
                    attempts,
                ))
            }
        }
    }

    pub(crate) fn from_validated_converged(
        enclosure: T,
        method: NumericMethod,
        requested_bits: u32,
        working_bits: u32,
        attempts: usize,
    ) -> Self {
        Self {
            payload: NumericPayload::Converged(enclosure),
            guarantee: Guarantee::Certified,
            method,
            requested_bits,
            working_bits,
            attempts,
        }
    }

    fn from_validated_non_converged(
        status: NonConvergedStatus,
        enclosure: Option<T>,
        method: NumericMethod,
        requested_bits: u32,
        working_bits: u32,
        attempts: usize,
    ) -> Self {
        Self {
            payload: NumericPayload::NonConverged { status, enclosure },
            guarantee: Guarantee::Certified,
            method,
            requested_bits,
            working_bits,
            attempts,
        }
    }

    pub(crate) fn from_validated_state(
        status: NumericStatus,
        enclosure: Option<T>,
        method: NumericMethod,
        requested_bits: u32,
        working_bits: u32,
        attempts: usize,
    ) -> Result<Self> {
        let Some(non_converged) = NonConvergedStatus::from_numeric_status(status) else {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "expected a non-converged numeric status",
            ));
        };
        Ok(Self::from_validated_non_converged(
            non_converged,
            enclosure,
            method,
            requested_bits,
            working_bits,
            attempts,
        ))
    }

    /// The outcome status.
    #[must_use]
    pub const fn status(&self) -> NumericStatus {
        match &self.payload {
            NumericPayload::Converged(_) => NumericStatus::Converged,
            NumericPayload::NonConverged { status, .. } => status.as_numeric_status(),
        }
    }

    /// Whether the result converged to its tolerance.
    #[must_use]
    pub const fn is_converged(&self) -> bool {
        matches!(self.payload, NumericPayload::Converged(_))
    }

    /// The guarantee level of the result (`Guarantee::Certified` for certified
    /// enclosures).
    #[must_use]
    pub const fn guarantee(&self) -> Guarantee {
        self.guarantee
    }

    /// The numerical method echoed by the producer.
    #[must_use]
    pub const fn method(&self) -> NumericMethod {
        self.method
    }

    /// The requested output precision in bits.
    #[must_use]
    pub const fn requested_bits(&self) -> u32 {
        self.requested_bits
    }

    /// The working precision in bits used to produce this result.
    #[must_use]
    pub const fn working_bits(&self) -> u32 {
        self.working_bits
    }

    /// The number of evaluation attempts executed.
    #[must_use]
    pub const fn attempts(&self) -> usize {
        self.attempts
    }

    /// The enclosure, when available (always `Some` when converged, and
    /// optionally `Some` for non-converged statuses such as
    /// [`NumericStatus::InsufficientPrecision`]).
    #[must_use]
    pub fn enclosure(&self) -> Option<&T> {
        match &self.payload {
            NumericPayload::Converged(value) => Some(value),
            NumericPayload::NonConverged { enclosure, .. } => enclosure.as_ref(),
        }
    }

    /// Settles this result into [`Settled<Self>`]: `Converged` yields
    /// `Settled::Value(self)`, and every non-converged status yields
    /// `Settled::State` with the refined [`MathState`].
    pub fn into_settled(self) -> Settled<Self> {
        match &self.payload {
            NumericPayload::Converged(_) => Settled::Value(self),
            NumericPayload::NonConverged { status, .. } => Settled::State(status.math_state()),
        }
    }

    /// Settles this result directly into [`Settled<T>`]: `Converged(value)`
    /// yields `Settled::Value(value)`, and every non-converged status yields
    /// `Settled::State` with the refined [`MathState`].
    pub fn into_settled_enclosure(self) -> Settled<T> {
        match self.payload {
            NumericPayload::Converged(value) => Settled::Value(value),
            NumericPayload::NonConverged { status, .. } => Settled::State(status.math_state()),
        }
    }
}

impl<T: StorageCost> StorageCost for NumericResult<T> {
    fn storage(&self) -> Storage {
        let base = Storage::new(1, 1);
        match self.enclosure() {
            Some(enclosure) => base.saturating_add(enclosure.storage()),
            None => base,
        }
    }
}

/// Checks whether `ball` meets the absolute and relative tolerances of
/// `precision`: `width <= absolute_tolerance + relative_tolerance * max(|lo|, |hi|)`.
fn real_ball_converged(
    ball: &RealBall,
    precision: &Precision,
    context: &mut Context,
) -> Result<bool> {
    let width = ball.width(context)?;
    if width.is_zero() {
        return Ok(true);
    }
    if !matches!(
        compare(&width, precision.absolute_tolerance(), context)?,
        Ordering::Greater
    ) {
        return Ok(true);
    }
    if precision.relative_tolerance().is_zero() {
        return Ok(false);
    }
    let abs_lo = ball.lower().abs_unchecked();
    let abs_hi = ball.upper().abs_unchecked();
    let scale = match compare(&abs_lo, &abs_hi, context)? {
        Ordering::Less => abs_hi,
        Ordering::Equal | Ordering::Greater => abs_lo,
    };
    let rel_part = precision.relative_tolerance().multiply(&scale, context)?;
    let threshold = precision.absolute_tolerance().add(&rel_part, context)?;
    Ok(!matches!(
        compare(&width, &threshold, context)?,
        Ordering::Greater
    ))
}

/// Assesses a certified [`RealBall`] enclosure against the tolerances of
/// `precision`, returning [`NumericStatus::Converged`] when within tolerance
/// and [`NumericStatus::InsufficientPrecision`] (retaining the enclosure)
/// otherwise.
///
/// This function and [`assess_complex`] are the sole producers of
/// [`NumericStatus::InsufficientPrecision`]; insufficient precision is always
/// returned as `Ok(NumericResult)`, never as `Err`.
///
/// # Errors
///
/// Fails at zero work with `Fault(OutsideDomain)` on invalid precision or
/// attempt metadata; propagates request failures from `context`.
pub fn assess_real(
    ball: RealBall,
    precision: &Precision,
    method: NumericMethod,
    working_bits: u32,
    attempts: usize,
    context: &mut Context,
) -> Result<NumericResult<RealBall>> {
    check_result_metadata(precision.bits(), working_bits, attempts, context)?;
    precision.storage_cost(context)?;
    ball.storage_cost(context)?;
    if real_ball_converged(&ball, precision, context)? {
        Ok(NumericResult::from_validated_converged(
            ball,
            method,
            precision.bits(),
            working_bits,
            attempts,
        ))
    } else {
        Ok(NumericResult::from_validated_non_converged(
            NonConvergedStatus::InsufficientPrecision,
            Some(ball),
            method,
            precision.bits(),
            working_bits,
            attempts,
        ))
    }
}

/// Assesses a certified [`ComplexBall`] enclosure component-wise against the
/// tolerances of `precision`: both real and imaginary components must satisfy
/// the tolerances to yield [`NumericStatus::Converged`]; otherwise returns
/// [`NumericStatus::InsufficientPrecision`] while retaining the enclosure.
///
/// # Errors
///
/// Fails at zero work with `Fault(OutsideDomain)` on invalid precision or
/// attempt metadata; propagates request failures from `context`.
pub fn assess_complex(
    ball: ComplexBall,
    precision: &Precision,
    method: NumericMethod,
    working_bits: u32,
    attempts: usize,
    context: &mut Context,
) -> Result<NumericResult<ComplexBall>> {
    check_result_metadata(precision.bits(), working_bits, attempts, context)?;
    precision.storage_cost(context)?;
    ball.storage_cost(context)?;
    let real_ok = real_ball_converged(ball.real(), precision, context)?;
    let imag_ok = if real_ok {
        real_ball_converged(ball.imaginary(), precision, context)?
    } else {
        false
    };
    if real_ok && imag_ok {
        Ok(NumericResult::from_validated_converged(
            ball,
            method,
            precision.bits(),
            working_bits,
            attempts,
        ))
    } else {
        Ok(NumericResult::from_validated_non_converged(
            NonConvergedStatus::InsufficientPrecision,
            Some(ball),
            method,
            precision.bits(),
            working_bits,
            attempts,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context::CancelFlag;
    use crate::number::{Integer, Rational};
    use crate::numerical::Rounding;
    use crate::{ErrorKind, Limits};

    fn ctx() -> Context {
        Context::new(Limits::new(), CancelFlag::new())
    }

    fn rat(n: i64, d: i64, context: &mut Context) -> Rational {
        Rational::new(Integer::from(n), Integer::from(d), context).unwrap()
    }

    // Mapping row 1: Converged -> Settled::Value.
    #[test]
    fn status_converged_maps_to_settled_value() {
        let mut c = ctx();
        let ball = RealBall::from_rational(&Rational::from(1_i64), 53, &mut c).unwrap();
        assert_eq!(NumericStatus::Converged.keyword(), "converged");
        assert_eq!(NumericStatus::Converged.to_string(), "converged");
        assert!(NumericStatus::Converged.is_converged());
        assert_eq!(NumericStatus::Converged.math_state(), None);
        assert_eq!(NumericStatus::Converged.settle(42_u32), Settled::Value(42));

        let result =
            NumericResult::certified(ball.clone(), NumericMethod::Ball, 53, 53, 1, &mut c).unwrap();
        assert_eq!(result.status(), NumericStatus::Converged);
        assert_eq!(result.guarantee(), Guarantee::Certified);
        assert_eq!(result.method(), NumericMethod::Ball);
        assert_eq!(result.enclosure(), Some(&ball));
        assert_eq!(
            result.clone().into_settled().value().unwrap().enclosure(),
            Some(&ball)
        );
        assert_eq!(result.into_settled_enclosure(), Settled::Value(ball));
    }

    // Mapping row 2: InsufficientPrecision -> Settled::State(MathState::NotConverged).
    #[test]
    fn status_insufficient_precision_maps_to_not_converged() {
        let mut c = ctx();
        let wide =
            RealBall::from_bounds(&Rational::from(0_i64), &Rational::from(1_i64), 53, &mut c)
                .unwrap();
        assert_eq!(
            NumericStatus::InsufficientPrecision.keyword(),
            "insufficient_precision"
        );
        assert!(!NumericStatus::InsufficientPrecision.is_converged());
        assert_eq!(
            NumericStatus::InsufficientPrecision.math_state(),
            Some(MathState::NotConverged)
        );
        assert_eq!(
            NumericStatus::InsufficientPrecision.settle(42_u32),
            Settled::State(MathState::NotConverged)
        );

        let result = NumericResult::non_converged(
            NumericStatus::InsufficientPrecision,
            Some(wide.clone()),
            NumericMethod::ExpSeries,
            53,
            69,
            2,
            &mut c,
        )
        .unwrap();
        assert_eq!(result.status(), NumericStatus::InsufficientPrecision);
        assert_eq!(result.guarantee(), Guarantee::Certified);
        assert_eq!(result.enclosure(), Some(&wide));
        assert_eq!(
            result.clone().into_settled().state(),
            Some(MathState::NotConverged)
        );
        assert_eq!(
            result.into_settled_enclosure(),
            Settled::State(MathState::NotConverged)
        );
    }

    // Mapping row 3: IndeterminateDomain -> Settled::State(MathState::Undecided).
    #[test]
    fn status_indeterminate_domain_maps_to_undecided() {
        let mut c = ctx();
        assert_eq!(
            NumericStatus::IndeterminateDomain.keyword(),
            "indeterminate_domain"
        );
        assert_eq!(
            NumericStatus::IndeterminateDomain.math_state(),
            Some(MathState::Undecided)
        );
        assert_eq!(
            NumericStatus::IndeterminateDomain.settle(42_u32),
            Settled::State(MathState::Undecided)
        );

        let result = NumericResult::<RealBall>::non_converged(
            NumericStatus::IndeterminateDomain,
            None,
            NumericMethod::LogSeries,
            53,
            53,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(result.status(), NumericStatus::IndeterminateDomain);
        assert_eq!(result.guarantee(), Guarantee::Certified);
        assert!(result.enclosure().is_none());
        assert_eq!(
            result.clone().into_settled().state(),
            Some(MathState::Undecided)
        );
        assert_eq!(
            result.into_settled_enclosure(),
            Settled::State(MathState::Undecided)
        );
    }

    // Mapping row 4: IterationLimit -> Settled::State(MathState::IterationLimit).
    #[test]
    fn status_iteration_limit_maps_to_iteration_limit() {
        let mut c = ctx();
        assert_eq!(NumericStatus::IterationLimit.keyword(), "iteration_limit");
        assert_eq!(
            NumericStatus::IterationLimit.math_state(),
            Some(MathState::IterationLimit)
        );
        assert_eq!(
            NumericStatus::IterationLimit.settle(42_u32),
            Settled::State(MathState::IterationLimit)
        );

        let result = NumericResult::<RealBall>::non_converged(
            NumericStatus::IterationLimit,
            None,
            NumericMethod::TrigSeries,
            53,
            69,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(result.status(), NumericStatus::IterationLimit);
        assert_eq!(result.guarantee(), Guarantee::Certified);
        assert_eq!(
            result.clone().into_settled().state(),
            Some(MathState::IterationLimit)
        );
        assert_eq!(
            result.into_settled_enclosure(),
            Settled::State(MathState::IterationLimit)
        );
    }

    // Mapping row 5: NoBracket -> Settled::State(MathState::NotApplicable).
    #[test]
    fn status_no_bracket_maps_to_not_applicable() {
        let mut c = ctx();
        assert_eq!(NumericStatus::NoBracket.keyword(), "no_bracket");
        assert_eq!(
            NumericStatus::NoBracket.math_state(),
            Some(MathState::NotApplicable)
        );
        assert_eq!(
            NumericStatus::NoBracket.settle(42_u32),
            Settled::State(MathState::NotApplicable)
        );

        let result = NumericResult::<RealBall>::from_status(
            NumericStatus::NoBracket,
            None,
            NumericMethod::Evaluation,
            53,
            53,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(result.status(), NumericStatus::NoBracket);
        assert_eq!(result.guarantee(), Guarantee::Certified);
        assert_eq!(
            result.clone().into_settled().state(),
            Some(MathState::NotApplicable)
        );
        assert_eq!(
            result.into_settled_enclosure(),
            Settled::State(MathState::NotApplicable)
        );
    }

    #[test]
    fn all_method_keywords_are_lowercase_ascii_within_16_bytes() {
        let methods = [
            NumericMethod::Ball,
            NumericMethod::Interval,
            NumericMethod::Evaluation,
            NumericMethod::IntegerRoot,
            NumericMethod::MachinSeries,
            NumericMethod::ExpSeries,
            NumericMethod::LogSeries,
            NumericMethod::AtanSeries,
            NumericMethod::AsinAtan,
            NumericMethod::AcosAtan,
            NumericMethod::TrigSeries,
            NumericMethod::TanQuotient,
            NumericMethod::ComplexExp,
            NumericMethod::ComplexArg,
            NumericMethod::ComplexLog,
            NumericMethod::ComplexRoot,
            NumericMethod::ComplexTrig,
            NumericMethod::ComplexTan,
            NumericMethod::ComplexPower,
        ];
        for (i, method) in methods.iter().enumerate() {
            let kw = method.keyword();
            assert!(!kw.is_empty());
            assert!(kw.len() <= 16, "{kw} exceeds 16 bytes");
            assert!(kw.starts_with(|c: char| c.is_ascii_lowercase()), "{kw}");
            assert!(
                kw.chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-'),
                "{kw}"
            );
            assert_eq!(method.to_string(), kw);
            for other in &methods[i + 1..] {
                assert_ne!(kw, other.keyword(), "duplicate method keyword {kw}");
            }
        }
    }

    #[test]
    fn result_constructors_reject_invalid_metadata_at_zero_work() {
        let mut c = ctx();
        let ball = RealBall::from_rational(&Rational::from(1_i64), 32, &mut c).unwrap();

        let mut c0 = ctx();
        let err = NumericResult::certified(ball.clone(), NumericMethod::Ball, 0, 32, 1, &mut c0)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c0.work_used(), 0);

        let mut c1 = ctx();
        let err = NumericResult::certified(ball.clone(), NumericMethod::Ball, 64, 32, 1, &mut c1)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c1.work_used(), 0);

        let mut c2 = ctx();
        let err = NumericResult::certified(ball.clone(), NumericMethod::Ball, 32, 32, 0, &mut c2)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c2.work_used(), 0);

        let mut c3 = ctx();
        let err = NumericResult::non_converged(
            NumericStatus::Converged,
            Some(ball),
            NumericMethod::Ball,
            32,
            32,
            1,
            &mut c3,
        )
        .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c3.work_used(), 0);

        let mut c4 = ctx();
        let err = NumericResult::<RealBall>::from_status(
            NumericStatus::Converged,
            None,
            NumericMethod::Ball,
            32,
            32,
            1,
            &mut c4,
        )
        .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c4.work_used(), 0);
    }

    #[test]
    fn assess_real_and_complex_distinguish_converged_from_insufficient_precision() {
        let mut c = ctx();
        let precision = Precision::new(32, Rounding::NearestEven, &mut c).unwrap();
        let tight = RealBall::from_bounds(
            &Rational::from(1_i64),
            &rat(1_000_000_000_001, 1_000_000_000_000, &mut c),
            64,
            &mut c,
        )
        .unwrap();
        let wide = RealBall::from_bounds(&Rational::from(1_i64), &rat(11, 10, &mut c), 64, &mut c)
            .unwrap();

        let ok_real = assess_real(
            tight.clone(),
            &precision,
            NumericMethod::ExpSeries,
            64,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(ok_real.status(), NumericStatus::Converged);
        assert_eq!(ok_real.guarantee(), Guarantee::Certified);
        assert_eq!(ok_real.method(), NumericMethod::ExpSeries);
        assert_eq!(ok_real.requested_bits(), 32);
        assert_eq!(ok_real.working_bits(), 64);
        assert_eq!(ok_real.attempts(), 1);
        assert_eq!(ok_real.enclosure(), Some(&tight));

        let bad_real = assess_real(
            wide.clone(),
            &precision,
            NumericMethod::ExpSeries,
            64,
            2,
            &mut c,
        )
        .unwrap();
        assert_eq!(bad_real.status(), NumericStatus::InsufficientPrecision);
        assert_eq!(bad_real.guarantee(), Guarantee::Certified);
        assert_eq!(bad_real.enclosure(), Some(&wide));
        assert_eq!(
            bad_real.into_settled().state(),
            Some(MathState::NotConverged)
        );

        // Two-component complex assessment: tight real + wide imaginary must
        // report InsufficientPrecision (not Converged) and keep the enclosure.
        let mixed = ComplexBall::new(&tight, &wide, &mut c).unwrap();
        let bad_complex = assess_complex(
            mixed.clone(),
            &precision,
            NumericMethod::ComplexExp,
            64,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(bad_complex.status(), NumericStatus::InsufficientPrecision);
        assert_eq!(bad_complex.guarantee(), Guarantee::Certified);
        assert_eq!(bad_complex.enclosure(), Some(&mixed));

        let both_tight = ComplexBall::new(&tight, &tight, &mut c).unwrap();
        let ok_complex = assess_complex(
            both_tight.clone(),
            &precision,
            NumericMethod::ComplexExp,
            64,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(ok_complex.status(), NumericStatus::Converged);
        assert_eq!(ok_complex.enclosure(), Some(&both_tight));
    }

    #[test]
    fn assess_handles_zero_relative_tolerance_and_large_magnitude_relative_scaling() {
        let mut c = ctx();
        let base = Precision::new(32, Rounding::NearestEven, &mut c).unwrap();
        let zero = Rational::from(0_i64);
        let one_thousandth = rat(1, 1_000, &mut c);

        // Zero relative tolerance: only absolute tolerance applies, even at large magnitude.
        let abs_only = base
            .with_tolerances(&one_thousandth, &zero, &mut c)
            .unwrap();
        let wide_large = RealBall::from_bounds(
            &Rational::from(1_000_i64),
            &rat(100_001, 100, &mut c),
            64,
            &mut c,
        )
        .unwrap();
        let tight_large = RealBall::from_bounds(
            &Rational::from(1_000_i64),
            &rat(2_000_001, 2_000, &mut c),
            64,
            &mut c,
        )
        .unwrap();

        let res_wide = assess_real(
            wide_large.clone(),
            &abs_only,
            NumericMethod::Evaluation,
            64,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(res_wide.status(), NumericStatus::InsufficientPrecision);

        let res_tight = assess_real(
            tight_large.clone(),
            &abs_only,
            NumericMethod::Evaluation,
            64,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(res_tight.status(), NumericStatus::Converged);

        let complex_mixed = ComplexBall::new(&tight_large, &wide_large, &mut c).unwrap();
        let res_cmplx = assess_complex(
            complex_mixed,
            &abs_only,
            NumericMethod::Evaluation,
            64,
            1,
            &mut c,
        )
        .unwrap();
        assert_eq!(res_cmplx.status(), NumericStatus::InsufficientPrecision);

        // Large-magnitude relative scaling (abs = 0, rel = 1/1000):
        // threshold = (1/1000) * max(|lo|, |hi|).
        let rel_only = base
            .with_tolerances(&zero, &one_thousandth, &mut c)
            .unwrap();
        let pos_ok = RealBall::from_bounds(
            &Rational::from(1_000_000_i64),
            &Rational::from(1_000_500_i64),
            64,
            &mut c,
        )
        .unwrap();
        let pos_too_wide = RealBall::from_bounds(
            &Rational::from(1_000_000_i64),
            &Rational::from(1_002_000_i64),
            64,
            &mut c,
        )
        .unwrap();
        let neg_ok = RealBall::from_bounds(
            &Rational::from(-1_000_500_i64),
            &Rational::from(-1_000_000_i64),
            64,
            &mut c,
        )
        .unwrap();
        let neg_too_wide = RealBall::from_bounds(
            &Rational::from(-1_002_000_i64),
            &Rational::from(-1_000_000_i64),
            64,
            &mut c,
        )
        .unwrap();

        assert_eq!(
            assess_real(
                pos_ok.clone(),
                &rel_only,
                NumericMethod::Evaluation,
                64,
                1,
                &mut c
            )
            .unwrap()
            .status(),
            NumericStatus::Converged
        );
        assert_eq!(
            assess_real(
                pos_too_wide,
                &rel_only,
                NumericMethod::Evaluation,
                64,
                1,
                &mut c
            )
            .unwrap()
            .status(),
            NumericStatus::InsufficientPrecision
        );
        assert_eq!(
            assess_real(
                neg_ok.clone(),
                &rel_only,
                NumericMethod::Evaluation,
                64,
                1,
                &mut c
            )
            .unwrap()
            .status(),
            NumericStatus::Converged
        );
        assert_eq!(
            assess_real(
                neg_too_wide,
                &rel_only,
                NumericMethod::Evaluation,
                64,
                1,
                &mut c
            )
            .unwrap()
            .status(),
            NumericStatus::InsufficientPrecision
        );

        let complex_large = ComplexBall::new(&pos_ok, &neg_ok, &mut c).unwrap();
        assert_eq!(
            assess_complex(
                complex_large,
                &rel_only,
                NumericMethod::Evaluation,
                64,
                1,
                &mut c
            )
            .unwrap()
            .status(),
            NumericStatus::Converged
        );
    }
}
