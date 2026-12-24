//! Binary64 enclosures with outward-rounded endpoints.
//!
//! Private fields preserve the constructor invariant: ordered, non-NaN bounds,
//! no positive infinity below or negative infinity above, and positive zero
//! endpoints. Infinities represent unbounded sides of an enclosure rather than
//! enclosed values.

use super::{Binary64, directed, equal, is_infinite, is_nan, is_zero, less, negate, sign_bit};
use crate::coefficient::ZeroTest;
use crate::{Error, FaultKind, Result};

const ZERO: Binary64 = Binary64 { bits: 0 };
const ONE: Binary64 = Binary64 {
    bits: 0x3ff0_0000_0000_0000,
};

/// A real enclosure whose endpoints are binary64 data or unbounded sides.
#[derive(Clone, Copy, Debug)]
pub struct Binary64Interval {
    lower: Binary64,
    upper: Binary64,
}

/// Outcome of a partial interval operation that either produces an enclosure
/// or cannot decide the domain from the enclosure; request-independent domain
/// errors use `Result`.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub enum IntervalOutcome {
    /// The operation succeeded on every point in the enclosure.
    Value(Binary64Interval),
    /// The enclosure straddles a domain boundary and cannot decide the result.
    Undecided,
}

/// An owned copy of `message`, the text of a fault. It is the only function of
/// this file that builds a string, so that a proof target can cut it and prove
/// everything else about a fault.
fn text(message: &str) -> String {
    String::from(message)
}

fn positive_zero(value: Binary64) -> Binary64 {
    if is_zero(value) { ZERO } else { value }
}

/// Chooses the smaller endpoint; neither operand may be NaN.
fn minimum(a: Binary64, b: Binary64) -> Binary64 {
    if less(a, b) { a } else { b }
}

/// Chooses the larger endpoint; neither operand may be NaN.
fn maximum(a: Binary64, b: Binary64) -> Binary64 {
    if less(a, b) { b } else { a }
}

/// The product of an endpoint zero and an unbounded side contributes zero.
/// It never reaches the primitive multiplication, where it would produce NaN.
fn product(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    if (is_zero(a) && is_infinite(b)) || (is_infinite(a) && is_zero(b)) {
        (ZERO, ZERO)
    } else {
        directed::mul(a, b)
    }
}

impl Binary64Interval {
    /// Checks NaNs first, reversed endpoints second, and infinities pointing
    /// into the interval last. Zero bounds are normalized to positive zero.
    pub fn new(lower: Binary64, upper: Binary64) -> Result<Self> {
        if is_nan(lower) || is_nan(upper) {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                text("binary64 interval endpoint is NaN"),
            ));
        }
        if less(upper, lower) {
            return Err(Error::new(
                FaultKind::InvalidInterval,
                None,
                text("binary64 lower endpoint exceeds upper endpoint"),
            ));
        }
        if (is_infinite(lower) && !sign_bit(lower)) || (is_infinite(upper) && sign_bit(upper)) {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                text("binary64 interval has no finite member"),
            ));
        }
        Ok(Self::endpoints(lower, upper))
    }

    /// Internal endpoint computations preserve the invariant by construction.
    fn endpoints(lower: Binary64, upper: Binary64) -> Self {
        Self {
            lower: positive_zero(lower),
            upper: positive_zero(upper),
        }
    }

    /// Returns the lower endpoint of the enclosure.
    pub fn lower(self) -> Binary64 {
        self.lower
    }

    /// Returns the upper endpoint of the enclosure.
    pub fn upper(self) -> Binary64 {
        self.upper
    }

    /// Decides whether the enclosure contains only zero, excludes zero, or
    /// straddles zero.
    pub fn is_zero(self) -> ZeroTest<()> {
        if less(ZERO, self.lower) || less(self.upper, ZERO) {
            ZeroTest::Nonzero
        } else if equal(self.lower, ZERO) && equal(self.upper, ZERO) {
            ZeroTest::Zero
        } else {
            ZeroTest::Undecided(())
        }
    }

    /// Negates the enclosure exactly.
    pub fn negate(self) -> Self {
        Self::endpoints(negate(self.upper), negate(self.lower))
    }

    /// Adds two enclosures with outward-rounded endpoints.
    #[allow(
        clippy::should_implement_trait,
        reason = "explicit named arithmetic method matches the binary64 contract without overloading +"
    )]
    pub fn add(self, other: Self) -> Self {
        Self::endpoints(
            directed::add(self.lower, other.lower).0,
            directed::add(self.upper, other.upper).1,
        )
    }

    /// Subtracts `other` from `self` with outward-rounded endpoints.
    pub fn subtract(self, other: Self) -> Self {
        Self::endpoints(
            directed::sub(self.lower, other.upper).0,
            directed::sub(self.upper, other.lower).1,
        )
    }

    /// Sign-partitioned endpoint products avoid invalid zero-times-infinity
    /// operations and need four candidates only when both operands cross zero.
    pub fn multiply(self, other: Self) -> Self {
        let (a, b, c, d) = (self.lower, self.upper, other.lower, other.upper);
        let (lower, upper) = if !less(a, ZERO) {
            if !less(c, ZERO) {
                (product(a, c).0, product(b, d).1)
            } else if !less(ZERO, d) {
                (product(b, c).0, product(a, d).1)
            } else {
                (product(b, c).0, product(b, d).1)
            }
        } else if !less(ZERO, b) {
            if !less(c, ZERO) {
                (product(a, d).0, product(b, c).1)
            } else if !less(ZERO, d) {
                (product(b, d).0, product(a, c).1)
            } else {
                (product(a, d).0, product(a, c).1)
            }
        } else if !less(c, ZERO) {
            (product(a, d).0, product(b, d).1)
        } else if !less(ZERO, d) {
            (product(b, c).0, product(a, c).1)
        } else {
            (
                minimum(product(a, d).0, product(b, c).0),
                maximum(product(a, c).1, product(b, d).1),
            )
        };
        Self::endpoints(lower, upper)
    }

    /// Computes the outward-rounded reciprocal enclosure.
    pub fn reciprocal(self) -> Result<IntervalOutcome> {
        match self.is_zero() {
            ZeroTest::Zero => Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                text("binary64 reciprocal of the zero point"),
            )),
            ZeroTest::Undecided(()) => Ok(IntervalOutcome::Undecided),
            ZeroTest::Nonzero => Ok(IntervalOutcome::Value(Self::endpoints(
                directed::div(ONE, self.upper).0,
                directed::div(ONE, self.lower).1,
            ))),
        }
    }

    /// Computes the outward-rounded quotient enclosure directly without
    /// rounding an intermediate reciprocal.
    pub fn divide(self, other: Self) -> Result<IntervalOutcome> {
        match other.is_zero() {
            ZeroTest::Zero => Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                text("binary64 division by the zero point"),
            )),
            ZeroTest::Undecided(()) => Ok(IntervalOutcome::Undecided),
            ZeroTest::Nonzero => {
                // Turn a negative divisor positive before applying the sign
                // table. The selected pairs never divide infinity by infinity.
                let (a, b) = if less(other.upper, ZERO) {
                    (self.negate(), other.negate())
                } else {
                    (self, other)
                };
                let lower = if !less(a.lower, ZERO) {
                    directed::div(a.lower, b.upper).0
                } else {
                    directed::div(a.lower, b.lower).0
                };
                let upper = if !less(ZERO, a.upper) {
                    directed::div(a.upper, b.upper).1
                } else {
                    directed::div(a.upper, b.lower).1
                };
                Ok(IntervalOutcome::Value(Self::endpoints(lower, upper)))
            }
        }
    }

    /// Computes the outward-rounded principal square root enclosure.
    pub fn sqrt(self) -> Result<IntervalOutcome> {
        if less(self.upper, ZERO) {
            Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                text("binary64 square root of a negative interval"),
            ))
        } else if less(self.lower, ZERO) {
            Ok(IntervalOutcome::Undecided)
        } else {
            Ok(IntervalOutcome::Value(Self::endpoints(
                directed::sqrt(self.lower).0,
                directed::sqrt(self.upper).1,
            )))
        }
    }
}
