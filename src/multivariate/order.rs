//! Monomial orders and exponent comparison.
//!
//! `MonomialOrder` selects how monomials in $n$ variables are ordered:
//! lexicographic (`lex`), graded lexicographic (`grlex`), graded reverse
//! lexicographic (`grevlex`), or a two-block elimination order (`block(k)`),
//! whose first block of $k$ variables and second block of $n - k$ variables are
//! each ordered by `grevlex`.

use std::cmp::Ordering;
use std::fmt;

/// A monomial order on $n$ variables.
///
/// Variables are ordered from most significant (index `0`) to least
/// significant (index `n - 1`).
///
/// Both `MonomialOrder` and [`MonomialOrder::Block`] are `#[non_exhaustive]`:
/// an exhaustive match outside this crate requires a wildcard arm, and `Block`
/// cannot be constructed directly outside the crate (use
/// [`MonomialOrder::block`]):
///
/// ```compile_fail,E0004
/// use kalyx::multivariate::MonomialOrder;
///
/// fn tag(order: MonomialOrder) -> usize {
///     match order {
///         MonomialOrder::Lex => 0,
///         MonomialOrder::GradedLex => 1,
///         MonomialOrder::GradedReverseLex => 2,
///         MonomialOrder::Block { first, .. } => 3 + first,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
#[non_exhaustive]
pub enum MonomialOrder {
    /// Lexicographic order from the first variable.
    Lex,
    /// Graded lexicographic order: total degree first, then lexicographic.
    GradedLex,
    /// Graded reverse lexicographic order: total degree first, then the
    /// smaller exponent at the last variable where two monomials differ belongs
    /// to the greater monomial.
    GradedReverseLex,
    /// Two-block elimination order, built with [`MonomialOrder::block`]: graded
    /// reverse lexicographic order on the first `first` variables decides, and
    /// graded reverse lexicographic order on the remaining variables breaks
    /// its ties.
    ///
    /// ```compile_fail,E0639
    /// use kalyx::multivariate::MonomialOrder;
    ///
    /// let _order = MonomialOrder::Block { first: 1 };
    /// ```
    ///
    /// ```compile_fail,E0638
    /// use kalyx::multivariate::MonomialOrder;
    ///
    /// fn split(order: MonomialOrder) -> usize {
    ///     match order {
    ///         MonomialOrder::Block { first } => first,
    ///         _ => 0,
    ///     }
    /// }
    /// ```
    #[non_exhaustive]
    Block {
        /// The number of variables in the first block.
        first: usize,
    },
}

impl MonomialOrder {
    /// The block elimination order whose first block holds the first `first`
    /// variables of the ring. [`MultivariateRing::new`](super::MultivariateRing::new)
    /// rejects a `first` above the number of variables.
    #[must_use]
    pub const fn block(first: usize) -> Self {
        Self::Block { first }
    }

    /// Compares two exponent vectors `a` and `b` under this monomial order.
    ///
    /// For `GradedLex` and `GradedReverseLex`, total degrees are summed in
    /// `u64` so arbitrary `u32` exponent slices whose sums exceed `u32::MAX`
    /// compare without overflowing.
    #[must_use]
    pub fn compare_exponents(&self, a: &[u32], b: &[u32]) -> Ordering {
        match *self {
            Self::Lex => compare_lex(a, b),
            Self::GradedLex => {
                match partial_degree(a, 0, a.len()).cmp(&partial_degree(b, 0, b.len())) {
                    Ordering::Equal => compare_lex(a, b),
                    degrees => degrees,
                }
            }
            Self::GradedReverseLex => {
                match partial_degree(a, 0, a.len()).cmp(&partial_degree(b, 0, b.len())) {
                    Ordering::Equal => compare_reverse(a, b),
                    degrees => degrees,
                }
            }
            Self::Block { first } => compare_blocks(a, b, first),
        }
    }
}

impl fmt::Display for MonomialOrder {
    /// The name of the order: `lex`, `grlex`, `grevlex` or `block(first)`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lex => f.write_str("lex"),
            Self::GradedLex => f.write_str("grlex"),
            Self::GradedReverseLex => f.write_str("grevlex"),
            Self::Block { first } => write!(f, "block({first})"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Monomial {
    powers: Vec<u32>,
    degree: u32,
    order: MonomialOrder,
}

impl Monomial {
    /// Builds a monomial from its exponent vector, cached total degree and order.
    pub(super) const fn new(powers: Vec<u32>, degree: u32, order: MonomialOrder) -> Self {
        Self {
            powers,
            degree,
            order,
        }
    }

    /// The exponent vector.
    pub(super) fn powers(&self) -> &[u32] {
        &self.powers
    }

    /// The cached total degree.
    pub(super) const fn degree(&self) -> u32 {
        self.degree
    }
}

impl Ord for Monomial {
    fn cmp(&self, other: &Self) -> Ordering {
        // The keys of one map share their ring's order and exponent count, so
        // the tags and the lengths decide only between different rings.
        match self.order.cmp(&other.order) {
            Ordering::Equal => {}
            tags => return tags,
        }
        match self.order {
            MonomialOrder::Lex => compare_lex(&self.powers, &other.powers),
            MonomialOrder::GradedLex => match self.degree.cmp(&other.degree) {
                Ordering::Equal => compare_lex(&self.powers, &other.powers),
                degrees => degrees,
            },
            MonomialOrder::GradedReverseLex => match self.degree.cmp(&other.degree) {
                Ordering::Equal => compare_reverse(&self.powers, &other.powers),
                degrees => degrees,
            },
            MonomialOrder::Block { first } => compare_blocks(&self.powers, &other.powers, first),
        }
    }
}

/// Lexicographic comparison from the first exponent; on a common prefix the
/// shorter vector is less. This is the order of `[u32]`.
pub(super) fn compare_lex(a: &[u32], b: &[u32]) -> Ordering {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
        i += 1;
    }
    a.len().cmp(&b.len())
}

/// Reverse lexicographic comparison with the vectors aligned at their last
/// exponents: at the last position where they differ, the vector with the
/// smaller exponent is greater; on a common suffix the shorter vector is
/// greater.
pub(super) fn compare_reverse(a: &[u32], b: &[u32]) -> Ordering {
    let mut i = a.len();
    let mut j = b.len();
    while i > 0 && j > 0 {
        i -= 1;
        j -= 1;
        if a[i] != b[j] {
            return b[j].cmp(&a[i]);
        }
    }
    b.len().cmp(&a.len())
}

/// The block order with the first `first` exponents in the first block: graded
/// reverse lexicographic comparison of the first block, then of the second.
/// Monomials of one ring have equal lengths of at least `first`. Otherwise
/// the shorter vector is less, and a split beyond the end leaves the second
/// block empty, so the comparison is a total order on all vectors.
pub(super) fn compare_blocks(a: &[u32], b: &[u32], first: usize) -> Ordering {
    match a.len().cmp(&b.len()) {
        Ordering::Equal => {}
        lengths => return lengths,
    }
    let end = a.len();
    let split = if first < end { first } else { end };
    match compare_graded_reverse(a, b, 0, split) {
        Ordering::Equal => compare_graded_reverse(a, b, split, end),
        leading => leading,
    }
}

/// Graded reverse lexicographic comparison of the exponents `start..end`.
pub(super) fn compare_graded_reverse(a: &[u32], b: &[u32], start: usize, end: usize) -> Ordering {
    match partial_degree(a, start, end).cmp(&partial_degree(b, start, end)) {
        Ordering::Equal => compare_reverse_range(a, b, start, end),
        degrees => degrees,
    }
}

/// The sum of the exponents `start..end`.
pub(super) fn partial_degree(a: &[u32], start: usize, end: usize) -> u64 {
    let mut total = 0u64;
    let mut i = start;
    while i < end {
        total += a[i] as u64;
        i += 1;
    }
    total
}

/// Reverse lexicographic comparison of the exponents `start..end`: at the last
/// position where they differ, the smaller exponent belongs to the greater
/// vector.
pub(super) fn compare_reverse_range(a: &[u32], b: &[u32], start: usize, end: usize) -> Ordering {
    let mut i = end;
    while i > start {
        i -= 1;
        if a[i] != b[i] {
            return b[i].cmp(&a[i]);
        }
    }
    Ordering::Equal
}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
mod test_access {
    use super::{Monomial, MonomialOrder};

    impl Monomial {
        /// The order tag, for unit tests.
        pub(in crate::multivariate) const fn order(&self) -> MonomialOrder {
            self.order
        }
    }
}
