//! Exact algebra for univariate and multivariate polynomials over $\mathbb{Q}$.
//!
//! This module builds on [`polynomial`](crate::polynomial),
//! [`multivariate`](crate::multivariate), [`coefficient`](crate::coefficient),
//! and [`number`](crate::number) to provide:
//!
//! - [`multimodular_gcd`], computing the monic GCD in $\mathbb{Q}[x]$ via a
//!   deterministic ascending prime sequence bounded by
//!   [`MULTIMODULAR_GCD_MAX_PRIMES`], Chinese remaindering, symmetric lifting,
//!   and exact integer trial division;
//! - [`subresultant_resultant`] and [`discriminant`], computing exact
//!   resultants and discriminants via the Collins / Brown–Traub subresultant
//!   PRS over $\mathbb{Z}[x]$;
//! - [`compose`], evaluating polynomial composition $f(g(x))$ by sparse Horner
//!   evaluation;
//! - [`yun_squarefree`], computing the square-free decomposition
//!   [`SquarefreeDecomposition`] of [`SquarefreeFactor`]s and formatting it
//!   without altering canonical `Term` sums;
//! - [`factor_univariate`], computing the complete factorization
//!   [`Factorization`] into monic [`IrreducibleFactor`]s over $\mathbb{Q}[x]$
//!   using deterministic good-prime selection bounded by [`FACTOR_MAX_PRIMES`]
//!   and [`FACTOR_MAX_PRIME_MODULUS`], Berlekamp factorization over
//!   $\mathbb{F}_p[x]$, linear Hensel lifting over $\mathbb{Z}/p^k$,
//!   deterministic subset recombination, recomposition self-checking, and
//!   independent irreducibility verification up to degree
//!   [`INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE`];
//! - [`RationalFunction`] and [`partial_fractions`], representing reduced
//!   univariate rational functions over $\mathbb{Q}$ with preserved monic
//!   denominator conditions (without a $K(t)$ field type) and decomposing them
//!   into canonical [`PartialFractions`] of [`PartialFractionTerm`]s with
//!   recomposition self-checking;
//! - [`multivariate_divide`] and [`MultivariateDivision`], computing ordered
//!   multivariate polynomial division with remainder in
//!   $\mathbb{Q}[x_1, \dots, x_n]$ under a ring's
//!   [`MonomialOrder`](crate::multivariate::MonomialOrder);
//! - [`multivariate_gcd`], computing the monic multivariate GCD in
//!   $\mathbb{Q}[x_1, \dots, x_n]$ via deterministic ascending primes bounded
//!   by [`MULTIVARIATE_GCD_MAX_PRIMES`] and
//!   [`MULTIVARIATE_GCD_MAX_PRIME_MODULUS`], recursive evaluation and Newton
//!   interpolation over $\mathbb{F}_p$, Chinese remaindering, symmetric
//!   lifting, and exact integer trial division;
//! - [`factor_multivariate`], [`MultivariateFactorization`], and
//!   [`MultivariateFactor`], computing the complete factorization into monic
//!   irreducible factors in $\mathbb{Q}[x_1, \dots, x_n]$ via monomial content
//!   extraction, recursive square-free decomposition, univariate delegation,
//!   half-degree Kronecker substitution with full-base fallback, iterative
//!   subset recombination, and mandatory recomposition self-checking.
//!
//! ```
//! use kalyx::algebra::{
//!     compose, discriminant, multimodular_gcd, subresultant_resultant, yun_squarefree,
//! };
//! use kalyx::coefficient::Rationals;
//! use kalyx::context::CancelFlag;
//! use kalyx::number::Rational;
//! use kalyx::polynomial::PolynomialRing;
//! use kalyx::{Context, Limits, parse};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
//!
//! let f = ring.expand(&parse("(2*x + 1)*(x^2 - 1)", &mut context)?, &mut context)?;
//! let g = ring.expand(&parse("(3*x - 3)*(2*x + 1)", &mut context)?, &mut context)?;
//! let gcd = multimodular_gcd(&ring, &f, &g, &mut context)?;
//! assert_eq!(
//!     ring.to_term(&gcd, &mut context)?.display(&mut context)?,
//!     "-1/2 - 1/2*x + x^2"
//! );
//!
//! let res = subresultant_resultant(&ring, &f, &g, &mut context)?;
//! assert_eq!(res, Rational::from(0_i64));
//!
//! let quad = ring.expand(&parse("3*x^2 + x + 1", &mut context)?, &mut context)?;
//! assert_eq!(discriminant(&ring, &quad, &mut context)?, Rational::from(-11_i64));
//!
//! let inner = ring.expand(&parse("x + 2", &mut context)?, &mut context)?;
//! let composed = compose(&ring, &quad, &ring, &inner, &mut context)?;
//! assert_eq!(
//!     ring.to_term(&composed, &mut context)?.display(&mut context)?,
//!     "15 + 13*x + 3*x^2"
//! );
//!
//! let sq = ring.expand(&parse("(2*x + 1)^2*(3*x - 2)^3", &mut context)?, &mut context)?;
//! let decomp = yun_squarefree(&ring, &sq, &mut context)?;
//! assert_eq!(
//!     decomp.format_display(&mut context)?,
//!     "108*(1/2 + x)^2*(-2/3 + x)^3"
//! );
//! # Ok::<(), kalyx::Error>(())
//! ```

mod compose;
mod factorization;
mod gcd;
mod multivariate;
mod primes;
mod primitive;
mod rational;
mod resultant;
mod squarefree;
#[cfg(test)]
mod tests;

pub use compose::compose;
pub(crate) use factorization::VerifiedIrreducible;
#[cfg(test)]
pub(crate) use factorization::foundation_counters as factorization_foundation_counters;
pub use factorization::{
    FACTOR_MAX_PRIME_MODULUS, FACTOR_MAX_PRIMES, Factorization,
    INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE, IrreducibleFactor, factor_univariate,
};
pub(crate) use factorization::{compare_canonical_polynomial, irreducible_factorization};
pub use gcd::{MULTIMODULAR_GCD_MAX_PRIMES, multimodular_gcd};
#[cfg(test)]
pub(crate) use multivariate::multivariate_counters as multivariate_foundation_counters;
pub use multivariate::{
    MULTIVARIATE_GCD_MAX_PRIME_MODULUS, MULTIVARIATE_GCD_MAX_PRIMES, MultivariateDivision,
    MultivariateFactor, MultivariateFactorization, factor_multivariate, multivariate_divide,
    multivariate_gcd,
};
pub(crate) use multivariate::{format_multivariate_polynomial, format_multivariate_ring};
pub use rational::{PartialFractionTerm, PartialFractions, RationalFunction, partial_fractions};
pub use resultant::{discriminant, subresultant_resultant};
pub use squarefree::{SquarefreeDecomposition, SquarefreeFactor, yun_squarefree};
#[cfg(test)]
pub(crate) use squarefree::{reset_yun_squarefree_call_count, yun_squarefree_call_count};
