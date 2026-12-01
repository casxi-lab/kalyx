//! The results of the shared algorithms over a coefficient field that hold
//! more than one polynomial: the quotient and the remainder of a division
//! with remainder, and the cofactors and the GCD of an extended GCD.
//!
//! Like a polynomial, each result is opaque: its fields are private, only
//! the methods of a ring build one, and it implements `Clone` and a shallow
//! `Debug` and no comparison. They are kept in a file of their own, apart
//! from the operations of `src/polynomial.rs` and the algorithms of
//! `division`, so that their accessors, which share names with operations,
//! have keys of their own in the inventory of the proof tooling.

use std::fmt;

use crate::coefficient::{CoefficientRing, Rationals};

use super::Polynomial;

/// The quotient $q$ and the remainder $r$ of the division of $a$ by $b$,
/// with $a = q b + r$ and $\deg r \lt \deg b$, returned by
/// [`PolynomialRing::divide_with_remainder`](super::PolynomialRing::divide_with_remainder).
///
/// Its `Debug` shows the shallow views of the two polynomials.
pub struct PolynomialDivision<K: CoefficientRing = Rationals> {
    pub(super) quotient: Polynomial<K>,
    pub(super) remainder: Polynomial<K>,
}

impl<K: CoefficientRing> PolynomialDivision<K> {
    /// The quotient $q$.
    #[must_use]
    pub const fn quotient(&self) -> &Polynomial<K> {
        &self.quotient
    }

    /// The remainder $r$, of degree below that of the divisor.
    #[must_use]
    pub const fn remainder(&self) -> &Polynomial<K> {
        &self.remainder
    }
}

impl<K: CoefficientRing> Clone for PolynomialDivision<K> {
    /// A copy of the quotient and the remainder.
    fn clone(&self) -> Self {
        Self {
            quotient: self.quotient.clone(),
            remainder: self.remainder.clone(),
        }
    }
}

impl<K: CoefficientRing> fmt::Debug for PolynomialDivision<K> {
    /// The shallow views of the quotient and the remainder.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PolynomialDivision")
            .field("quotient", &self.quotient)
            .field("remainder", &self.remainder)
            .finish()
    }
}

/// The cofactors $s$ and $t$ and the monic GCD $g$ of the extended GCD of
/// $a$ and $b$, with $s a + t b = g$ and the cofactors of lowest degree,
/// returned by
/// [`PolynomialRing::extended_gcd`](super::PolynomialRing::extended_gcd).
///
/// Its `Debug` shows the shallow views of the three polynomials.
pub struct PolynomialBezout<K: CoefficientRing = Rationals> {
    pub(super) left: Polynomial<K>,
    pub(super) right: Polynomial<K>,
    pub(super) gcd: Polynomial<K>,
}

impl<K: CoefficientRing> PolynomialBezout<K> {
    /// The cofactor $s$ of $a$.
    #[must_use]
    pub const fn left(&self) -> &Polynomial<K> {
        &self.left
    }

    /// The cofactor $t$ of $b$.
    #[must_use]
    pub const fn right(&self) -> &Polynomial<K> {
        &self.right
    }

    /// The monic GCD $g$, the zero polynomial when $a$ and $b$ are both
    /// zero.
    #[must_use]
    pub const fn gcd(&self) -> &Polynomial<K> {
        &self.gcd
    }
}

impl<K: CoefficientRing> Clone for PolynomialBezout<K> {
    /// A copy of the three polynomials.
    fn clone(&self) -> Self {
        Self {
            left: self.left.clone(),
            right: self.right.clone(),
            gcd: self.gcd.clone(),
        }
    }
}

impl<K: CoefficientRing> fmt::Debug for PolynomialBezout<K> {
    /// The shallow views of the cofactors and the GCD.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PolynomialBezout")
            .field("left", &self.left)
            .field("right", &self.right)
            .field("gcd", &self.gcd)
            .finish()
    }
}
