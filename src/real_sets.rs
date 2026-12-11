//! Canonical real interval sets, univariate rational inequality solving, and
//! boolean real-relation combinations over $\mathbb{R}$.
//!
//! A [`RealSet`] represents a finite union of real intervals in canonical form:
//!
//! - intervals are nonempty, strictly sorted by ascending lower endpoint,
//!   pairwise disjoint, and maximally merged (adjacent intervals sharing a
//!   finite endpoint are merged whenever at least one side is closed);
//! - finite endpoints are canonical [`RealAlgebraic`] numbers and infinite
//!   endpoints (`NegativeInfinity`, `PositiveInfinity`) are always open;
//! - the empty set holds zero intervals and displays as `union()`, the whole
//!   real line holds $(-\infty, +\infty)$ and displays as `reals()`, a single
//!   interval displays with its head (`Icc`, `Ico`, `Ioc`, `Ioo`, `Ici`, `Iic`,
//!   `Ioi`, `Iio`), and two or more intervals display as `union(I1, I2, ...)`.
//!
//! A [`RealRelation`] pairs a variable name with its canonical solution set,
//! its canonical domain set (preserving removable denominator holes and poles),
//! its [`Completeness`] (`Complete`, `PartialWithResidual`, or `Unsolved`), and
//! any retained unsolved residual condition [`Term`].
//!
//! All algorithms are strictly iterative, use exact arithmetic without
//! floating-point operations or `unsafe` code, charge [`Context`] work and
//! storage deterministically, and preserve caller values and retained context
//! storage on failure or cancellation.
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/real-sets/contract.md`.

mod display;
mod interval;
mod relation;
mod solver;
#[cfg(test)]
mod tests;

use std::cmp::Ordering;

use crate::context::{Storage, StorageCost};
use crate::real_roots::RealAlgebraic;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

pub use interval::{RealInterval, RealSet};
pub use relation::RealRelation;
pub use solver::{solve_condition, solve_inequality};

/// An endpoint of a real interval: $-\infty$, an exact canonical
/// [`RealAlgebraic`] number, or $+\infty$.
///
/// `Endpoint` omits `PartialEq`, `Eq`, `Ord`, and `Hash` because finite
/// algebraic endpoints require a charged [`Context`] comparison, and is not
/// `Send`.
///
/// ```compile_fail,E0004
/// use kalyx::real_sets::Endpoint;
///
/// fn label(endpoint: &Endpoint) -> &'static str {
///     match endpoint {
///         Endpoint::NegativeInfinity => "-inf",
///         Endpoint::Finite(_) => "finite",
///         Endpoint::PositiveInfinity => "+inf",
///     }
/// }
/// ```
///
/// ```compile_fail,E0369
/// use kalyx::real_sets::Endpoint;
///
/// let a = Endpoint::NegativeInfinity;
/// let _same = a == a.clone();
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::real_sets::Endpoint;
///
/// let a = Endpoint::NegativeInfinity;
/// std::thread::spawn(move || drop(a));
/// ```
#[derive(Clone, Debug)]
#[non_exhaustive]
#[allow(
    clippy::large_enum_variant,
    reason = "finite algebraic endpoints are the common case and keep the public enum signature unboxed"
)]
pub enum Endpoint {
    /// Negative infinity ($-\infty$), always open.
    NegativeInfinity,
    /// An exact finite real algebraic endpoint.
    Finite(RealAlgebraic),
    /// Positive infinity ($+\infty$), always open.
    PositiveInfinity,
}

impl Endpoint {
    /// Returns `true` when this endpoint is finite.
    #[must_use]
    pub const fn is_finite(&self) -> bool {
        matches!(self, Self::Finite(_))
    }

    /// Returns the finite real algebraic value, or `None` for $\pm\infty$.
    #[must_use]
    pub const fn as_finite(&self) -> Option<&RealAlgebraic> {
        match self {
            Self::Finite(value) => Some(value),
            Self::NegativeInfinity | Self::PositiveInfinity => None,
        }
    }

    /// Logical storage cost of this endpoint.
    #[must_use]
    pub fn storage(&self) -> Storage {
        <Self as StorageCost>::storage(self)
    }

    /// Exact mathematical comparison of two endpoints with
    /// $-\infty < \mathrm{Finite}(a) < +\infty$.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` on a broken internal invariant.
    pub fn compare(&self, other: &Self, context: &mut Context) -> Result<Ordering> {
        let mark = context.mark();
        let result = self.compare_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn compare_inner(&self, other: &Self, context: &mut Context) -> Result<Ordering> {
        match (self, other) {
            (Self::NegativeInfinity, Self::NegativeInfinity)
            | (Self::PositiveInfinity, Self::PositiveInfinity) => {
                context.charge(1)?;
                Ok(Ordering::Equal)
            }
            (Self::NegativeInfinity, Self::Finite(v)) => {
                check_finite_endpoint(v, context)?;
                context.charge(1)?;
                Ok(Ordering::Less)
            }
            (Self::NegativeInfinity, Self::PositiveInfinity) => {
                context.charge(1)?;
                Ok(Ordering::Less)
            }
            (Self::Finite(v), Self::NegativeInfinity) => {
                check_finite_endpoint(v, context)?;
                context.charge(1)?;
                Ok(Ordering::Greater)
            }
            (Self::Finite(v), Self::PositiveInfinity) => {
                check_finite_endpoint(v, context)?;
                context.charge(1)?;
                Ok(Ordering::Less)
            }
            (Self::PositiveInfinity, Self::NegativeInfinity) => {
                context.charge(1)?;
                Ok(Ordering::Greater)
            }
            (Self::PositiveInfinity, Self::Finite(v)) => {
                check_finite_endpoint(v, context)?;
                context.charge(1)?;
                Ok(Ordering::Greater)
            }
            (Self::Finite(a), Self::Finite(b)) => a.compare(b, context),
        }
    }

    /// Charged canonical equality of two endpoints.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` on a broken internal invariant.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let mark = context.mark();
        let result = self.equals_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn equals_inner(&self, other: &Self, context: &mut Context) -> Result<bool> {
        match (self, other) {
            (Self::NegativeInfinity, Self::NegativeInfinity)
            | (Self::PositiveInfinity, Self::PositiveInfinity) => {
                context.charge(1)?;
                Ok(true)
            }
            (Self::Finite(a), Self::Finite(b)) => a.equals(b, context),
            (Self::Finite(v), _) | (_, Self::Finite(v)) => {
                check_finite_endpoint(v, context)?;
                context.charge(1)?;
                Ok(false)
            }
            (Self::NegativeInfinity, Self::PositiveInfinity)
            | (Self::PositiveInfinity, Self::NegativeInfinity) => {
                context.charge(1)?;
                Ok(false)
            }
        }
    }

    /// Validates this endpoint's invariants and storage limits against `context`.
    pub(crate) fn check(&self, context: &mut Context) -> Result<()> {
        if let Self::Finite(value) = self {
            check_finite_endpoint(value, context)?;
        }
        check_storage_parts(&[self.storage_checked()], context, LimitScope::Value)
    }

    pub(crate) fn storage_checked(&self) -> (Option<u64>, Option<u64>) {
        match self {
            Self::NegativeInfinity | Self::PositiveInfinity => (Some(1), Some(4)),
            Self::Finite(value) => {
                let s = value.storage();
                (1_u64.checked_add(s.nodes), 4_u64.checked_add(s.bytes))
            }
        }
    }
}

impl StorageCost for Endpoint {
    /// Logical storage cost of an endpoint:
    ///
    /// - `NegativeInfinity` / `PositiveInfinity`: `(1, 4)`;
    /// - `Finite(a)`: `(1, 4) + a.storage()`, saturating at `u64::MAX`.
    fn storage(&self) -> Storage {
        match self {
            Self::NegativeInfinity | Self::PositiveInfinity => Storage::new(1, 4),
            Self::Finite(value) => Storage::new(1, 4).saturating_add(value.storage()),
        }
    }
}

/// Validates a finite [`RealAlgebraic`] endpoint against `context` (bit bounds,
/// storage limits, and internal invariants) without mutating it.
pub(crate) fn check_finite_endpoint(value: &RealAlgebraic, context: &mut Context) -> Result<()> {
    let _ = value.equals(value, context)?;
    Ok(())
}

/// Exact overflow-checked storage check over summed `(nodes, bytes)` parts.
pub(crate) fn check_storage_parts(
    parts: &[(Option<u64>, Option<u64>)],
    context: &Context,
    scope: LimitScope,
) -> Result<()> {
    let mut nodes = Some(0_u64);
    let mut bytes = Some(0_u64);
    for &(n_part, b_part) in parts {
        nodes = match (nodes, n_part) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
        bytes = match (bytes, b_part) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
    }
    match (nodes, bytes) {
        (Some(n), Some(b)) => context.check_storage(Storage::new(n, b), scope),
        (None, _) => context.check_bound_at(LimitField::Nodes, None, None),
        (Some(n), None) => {
            context.check_storage(Storage::new(n, 0), scope)?;
            context.check_bound_at(LimitField::StorageBytes, None, None)
        }
    }
}

/// Constructs an `Fault(Internal)` error.
pub(crate) fn internal(message: &'static str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}

/// Constructs an `Fault(InvalidInterval)` error.
pub(crate) fn invalid_interval(message: &'static str) -> Error {
    Error::new(FaultKind::InvalidInterval, None, message)
}
