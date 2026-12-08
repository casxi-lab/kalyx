//! Exact algebra for multivariate polynomials over $\mathbb{Q}$.
//!
//! This module builds on [`multivariate`](crate::multivariate),
//! [`polynomial`](crate::polynomial), [`coefficient`](crate::coefficient), and
//! [`number`](crate::number) to provide:
//!
//! - [`multivariate_divide`] and [`MultivariateDivision`], computing ordered
//!   multivariate polynomial division with remainder in
//!   $\mathbb{Q}[x_1, \dots, x_n]$ with respect to the ring's
//!   [`MonomialOrder`](crate::multivariate::MonomialOrder);
//! - [`multivariate_gcd`], computing the monic greatest common divisor in
//!   $\mathbb{Q}[x_1, \dots, x_n]$ via a deterministic multimodular
//!   evaluation-and-interpolation algorithm over $\mathbb{F}_p$, Chinese
//!   remaindering, symmetric lifting, and exact integer trial division, bounded
//!   by [`MULTIVARIATE_GCD_MAX_PRIMES`] and
//!   [`MULTIVARIATE_GCD_MAX_PRIME_MODULUS`];
//! - [`factor_multivariate`], [`MultivariateFactorization`], and
//!   [`MultivariateFactor`], computing the complete factorization into monic
//!   irreducible factors in $\mathbb{Q}[x_1, \dots, x_n]$ via monomial content
//!   extraction, recursive square-free decomposition, univariate delegation,
//!   half-degree Kronecker substitution with full-base fallback, iterative
//!   subset recombination, and mandatory recomposition self-checking.
//!
//! ```
//! use kalyx::algebra::{factor_multivariate, multivariate_divide, multivariate_gcd};
//! use kalyx::coefficient::Rationals;
//! use kalyx::context::CancelFlag;
//! use kalyx::multivariate::{MonomialOrder, MultivariateRing};
//! use kalyx::{Context, Limits, parse};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let ring = MultivariateRing::new(
//!     Rationals,
//!     &["x", "y"],
//!     MonomialOrder::Lex,
//!     &mut context,
//! )?;
//!
//! let dividend = ring.expand(&parse("x^2*y + x*y^2 + y^2", &mut context)?, &mut context)?;
//! let d1 = ring.expand(&parse("x*y - 1", &mut context)?, &mut context)?;
//! let d2 = ring.expand(&parse("y^2 - 1", &mut context)?, &mut context)?;
//! let division = multivariate_divide(&ring, &dividend, &[d1, d2], &mut context)?;
//! assert_eq!(
//!     division.format_display(&mut context)?,
//!     "quotients: [x + y; 1]; remainder: x + y + 1"
//! );
//!
//! let left = ring.expand(&parse("x^2 - y^2", &mut context)?, &mut context)?;
//! let right = ring.expand(&parse("x^2 + 2*x*y + y^2", &mut context)?, &mut context)?;
//! let gcd = multivariate_gcd(&ring, &left, &right, &mut context)?;
//! assert_eq!(
//!     ring.to_term(&gcd, &mut context)?.display(&mut context)?,
//!     "x + y"
//! );
//!
//! let product = ring.expand(&parse("(x - y)*(x + y)^2", &mut context)?, &mut context)?;
//! let fac = factor_multivariate(&ring, &product, &mut context)?;
//! assert_eq!(
//!     fac.format_display(&mut context)?,
//!     "ring: Q[x,y]; order: lex; coefficient: 1; factors: (x - y)^1, (x + y)^2"
//! );
//! # Ok::<(), kalyx::Error>(())
//! ```

mod display;
mod division;
mod factor;
mod gcd;
#[cfg(test)]
mod tests;

pub(crate) use display::{format_multivariate_polynomial, format_multivariate_ring};
pub use division::{MultivariateDivision, multivariate_divide};
pub(crate) use division::{exact_divide, monic};
pub use factor::{MultivariateFactor, MultivariateFactorization, factor_multivariate};
pub use gcd::{MULTIVARIATE_GCD_MAX_PRIME_MODULUS, MULTIVARIATE_GCD_MAX_PRIMES, multivariate_gcd};

#[cfg(test)]
pub(crate) mod multivariate_counters {
    use std::cell::Cell;

    /// Thread-local call counters for multivariate algebra foundation hooks.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) struct MultivariateCounters {
        pub multivariate_ring: u64,
        pub monomial_order: u64,
        pub prime_field: u64,
        pub crt: u64,
        pub factor_multivariate: u64,
    }

    thread_local! {
        static MULTIVARIATE_RING_CALLS: Cell<u64> = const { Cell::new(0) };
        static MONOMIAL_ORDER_CALLS: Cell<u64> = const { Cell::new(0) };
        static PRIME_FIELD_CALLS: Cell<u64> = const { Cell::new(0) };
        static CRT_CALLS: Cell<u64> = const { Cell::new(0) };
        static FACTOR_MULTIVARIATE_CALLS: Cell<u64> = const { Cell::new(0) };
    }

    pub(crate) fn record_multivariate_ring() {
        MULTIVARIATE_RING_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(crate) fn record_monomial_order() {
        MONOMIAL_ORDER_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(crate) fn record_prime_field() {
        PRIME_FIELD_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(crate) fn record_crt() {
        CRT_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(crate) fn record_factor_multivariate() {
        FACTOR_MULTIVARIATE_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(crate) fn reset() {
        MULTIVARIATE_RING_CALLS.with(|c| c.set(0));
        MONOMIAL_ORDER_CALLS.with(|c| c.set(0));
        PRIME_FIELD_CALLS.with(|c| c.set(0));
        CRT_CALLS.with(|c| c.set(0));
        FACTOR_MULTIVARIATE_CALLS.with(|c| c.set(0));
    }

    pub(crate) fn snapshot() -> MultivariateCounters {
        MultivariateCounters {
            multivariate_ring: MULTIVARIATE_RING_CALLS.with(Cell::get),
            monomial_order: MONOMIAL_ORDER_CALLS.with(Cell::get),
            prime_field: PRIME_FIELD_CALLS.with(Cell::get),
            crt: CRT_CALLS.with(Cell::get),
            factor_multivariate: FACTOR_MULTIVARIATE_CALLS.with(Cell::get),
        }
    }
}
