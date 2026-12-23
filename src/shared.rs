//! The shared result types: the evidence of a decision, [`Evidence`], a
//! three-valued truth value, [`Truth`], the completeness of a result,
//! [`Completeness`], and the guarantee level of a result, [`Guarantee`].
//!
//! Each type is defined once for the whole crate, here, and reaches callers
//! only through the crate root, since this module is private. All four are
//! values of an answer, never request failures. Building and combining them
//! takes no context and charges nothing. The rules are stated in the
//! component contract, `docs/components/shared-results/contract.md`.

use std::cmp::Ordering;

use crate::context::{Storage, StorageCost};

/// The evidence of a decision: whether a proposition is proved or refuted,
/// holds numerically without a proof, or is undecided.
///
/// `Proved` and `Refuted` decide the proposition. `NumericEvidence` is
/// evidence that it holds numerically, which is not a proof, and `Unknown`
/// means that there is no evidence either way. An `Evidence` is a value of
/// an answer, never a request failure. Combining evidence never raises it:
/// see [`and`](Evidence::and), and [`truth`](Evidence::truth) gives `True`
/// only for `Proved`.
///
/// ```
/// use kalyx::{Evidence, Truth};
///
/// let both = Evidence::Proved.and(Evidence::NumericEvidence);
/// assert_eq!(both, Evidence::NumericEvidence);
/// assert_eq!(both.truth(), Truth::Unknown);
/// ```
///
/// The enum is `#[non_exhaustive]`, so code outside the library matches it
/// with a wildcard arm; a `match` that lists the four variants and nothing
/// else does not compile:
///
/// ```compile_fail,E0004
/// use kalyx::Evidence;
///
/// fn decided(evidence: Evidence) -> bool {
///     match evidence {
///         Evidence::Proved | Evidence::Refuted => true,
///         Evidence::NumericEvidence | Evidence::Unknown => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Evidence {
    /// The proposition is proved.
    Proved,
    /// The proposition is refuted: its negation is proved.
    Refuted,
    /// The proposition holds numerically; this is evidence, not a proof.
    NumericEvidence,
    /// There is no evidence either way.
    Unknown,
}

impl Evidence {
    /// The evidence of the conjunction of two propositions with the evidence
    /// `self` and `other`.
    ///
    /// One `Refuted` refutes the conjunction; otherwise one `Unknown` makes
    /// it `Unknown`; otherwise one `NumericEvidence` makes it
    /// `NumericEvidence`; and only two `Proved` prove it. So the result is
    /// never stronger than the weakest evidence that it needs: a conjunction
    /// is `Proved` exactly when both operands are. Takes no context and
    /// charges nothing.
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Refuted, _) | (_, Self::Refuted) => Self::Refuted,
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::NumericEvidence, _) | (_, Self::NumericEvidence) => Self::NumericEvidence,
            (Self::Proved, Self::Proved) => Self::Proved,
        }
    }

    /// The truth value that the evidence establishes: `True` for `Proved`,
    /// `False` for `Refuted`, and `Unknown` for `NumericEvidence` and
    /// `Unknown`, since numerical evidence is not a proof. Takes no context
    /// and charges nothing.
    #[must_use]
    pub const fn truth(self) -> Truth {
        match self {
            Self::Proved => Truth::True,
            Self::Refuted => Truth::False,
            Self::NumericEvidence | Self::Unknown => Truth::Unknown,
        }
    }
}

impl StorageCost for Evidence {
    /// One node and one byte, as a [`Truth`] stored as a value.
    fn storage(&self) -> Storage {
        Storage::new(1, 1)
    }
}

/// A three-valued truth value: true, false or unknown.
///
/// `Unknown` means that the truth value was not decided; it carries no
/// information about which of the other two holds. A `Truth` is a value of
/// an answer, never a request failure, and [`and`](Truth::and) never turns
/// an `Unknown` into `True`.
///
/// ```
/// use kalyx::Truth;
///
/// assert_eq!(Truth::True.and(Truth::Unknown), Truth::Unknown);
/// assert_eq!(Truth::Unknown.and(Truth::False), Truth::False);
/// ```
///
/// The enum is `#[non_exhaustive]`, so code outside the library matches it
/// with a wildcard arm; a `match` that lists the three variants and nothing
/// else does not compile:
///
/// ```compile_fail,E0004
/// use kalyx::Truth;
///
/// fn known(truth: Truth) -> bool {
///     match truth {
///         Truth::True | Truth::False => true,
///         Truth::Unknown => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Truth {
    /// The proposition holds.
    True,
    /// The proposition does not hold.
    False,
    /// The truth value was not decided.
    Unknown,
}

impl Truth {
    /// The strong Kleene conjunction of `self` and `other`: `False` when
    /// either is `False`, otherwise `Unknown` when either is `Unknown`, and
    /// `True` when both are `True`. Takes no context and charges nothing.
    ///
    /// A truth value that is decided component by component, such as a
    /// three-valued equality, is the conjunction of the components folded
    /// with this method, so one `Unknown` component without a `False` one
    /// keeps the whole `Unknown`.
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::True, Self::True) => Self::True,
        }
    }
}

/// The completeness of a result: whether a method found everything that it
/// looks for, found a part of it and left a residual, or left only a
/// residual.
///
/// `Complete` is given only when the method guarantees that it found
/// everything, such as every root of a polynomial or every case of a
/// condition. `PartialWithResidual` is a result that holds what was found
/// together with a residual that was not solved, and `Unsolved` is a result
/// that is only a residual: unsolved does not mean that there is nothing to
/// find. There is no variant for "everything": a request whose answer would
/// be every point, such as the roots of the zero polynomial, is a request
/// failure of its own entry. A `Completeness` is a value of an answer, never
/// a request failure, and [`and`](Completeness::and) never turns a part that
/// is partial or unsolved into a complete whole.
///
/// ```
/// use kalyx::Completeness;
///
/// let both = Completeness::Complete.and(Completeness::Unsolved);
/// assert_eq!(both, Completeness::PartialWithResidual);
/// assert_ne!(both, Completeness::Complete);
/// ```
///
/// The enum is `#[non_exhaustive]`, so code outside the library matches it
/// with a wildcard arm; a `match` that lists the three variants and nothing
/// else does not compile:
///
/// ```compile_fail,E0004
/// use kalyx::Completeness;
///
/// fn found_everything(completeness: Completeness) -> bool {
///     match completeness {
///         Completeness::Complete => true,
///         Completeness::PartialWithResidual | Completeness::Unsolved => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Completeness {
    /// The method guarantees that the result holds everything it looks for.
    Complete,
    /// The result holds what was found and a residual that was not solved.
    PartialWithResidual,
    /// The result is only a residual that was not solved.
    Unsolved,
}

impl Completeness {
    /// The completeness of a result made of two parts, one with the
    /// completeness `self` and one with `other`, such as the roots of a
    /// product gathered from the roots of its factors.
    ///
    /// The whole is `Complete` exactly when both parts are, and `Unsolved`
    /// exactly when both parts are; otherwise a part was solved, or solved in
    /// part, and a residual remains, so the whole is `PartialWithResidual`,
    /// also when the solved part has no members. A part that is partial or
    /// unsolved never makes the whole complete, so no residual is dropped. The
    /// combination is commutative and associative and has no neutral element: a
    /// fold over several parts starts from the first part. Takes no context and
    /// charges nothing.
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Complete, Self::Complete) => Self::Complete,
            (Self::Unsolved, Self::Unsolved) => Self::Unsolved,
            (
                Self::Complete | Self::PartialWithResidual | Self::Unsolved,
                Self::Complete | Self::PartialWithResidual | Self::Unsolved,
            ) => Self::PartialWithResidual,
        }
    }
}

/// The guarantee level of a result: whether a value is exact, backed by a
/// certified error bound, accompanied by an estimated error bound, or produced
/// by a heuristic.
///
/// The four levels are totally ordered as
/// `Heuristic < Estimated < Certified < Exact`. Approximate entries return
/// `Guarantee` rather than [`Evidence`]. A `Guarantee` is a value of an
/// answer, never a request failure, and [`and`](Guarantee::and) takes the
/// lower of two levels, so combining results never raises the guarantee.
///
/// ```
/// use kalyx::Guarantee;
///
/// assert!(Guarantee::Heuristic < Guarantee::Estimated);
/// assert!(Guarantee::Estimated < Guarantee::Certified);
/// assert!(Guarantee::Certified < Guarantee::Exact);
/// assert_eq!(Guarantee::Exact.and(Guarantee::Certified), Guarantee::Certified);
/// ```
///
/// The enum is `#[non_exhaustive]`, so code outside the library matches it
/// with a wildcard arm; a `match` that lists the four variants and nothing
/// else does not compile:
///
/// ```compile_fail,E0004
/// use kalyx::Guarantee;
///
/// fn is_exact(guarantee: Guarantee) -> bool {
///     match guarantee {
///         Guarantee::Exact => true,
///         Guarantee::Certified | Guarantee::Estimated | Guarantee::Heuristic => false,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Guarantee {
    /// An exact mathematical value with no approximation error.
    Exact,
    /// A numerical value backed by a verified error bound or enclosure.
    Certified,
    /// A numerical value with an estimated error bound that is not certified.
    Estimated,
    /// A numerical value produced by a heuristic without an error guarantee.
    Heuristic,
}

impl Guarantee {
    /// The rank of this guarantee level in the total order
    /// `Heuristic < Estimated < Certified < Exact`.
    const fn rank(self) -> u8 {
        match self {
            Self::Heuristic => 0,
            Self::Estimated => 1,
            Self::Certified => 2,
            Self::Exact => 3,
        }
    }

    /// The guarantee level of a result combined from two parts with the
    /// guarantee levels `self` and `other`: the lower of the two levels under
    /// `Heuristic < Estimated < Certified < Exact`.
    ///
    /// Combining results never raises the guarantee level: the combination is
    /// `Exact` only when both operands are `Exact`, and `Heuristic` whenever
    /// either operand is `Heuristic`. Takes no context and charges nothing.
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        if self.rank() <= other.rank() {
            self
        } else {
            other
        }
    }
}

impl Ord for Guarantee {
    fn cmp(&self, other: &Self) -> Ordering {
        self.rank().cmp(&other.rank())
    }
}

impl PartialOrd for Guarantee {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Evidence, positive: each of the four kinds of evidence comes out of a
    // conjunction. No public entry of the library produces numerical
    // evidence yet except by combining evidence that is already numerical,
    // so this test gives it to the conjunction as an operand.
    #[test]
    fn each_evidence_comes_out_of_a_conjunction() {
        assert_eq!(Evidence::Proved.and(Evidence::Proved), Evidence::Proved);
        assert_eq!(Evidence::Refuted.and(Evidence::Proved), Evidence::Refuted);
        assert_eq!(Evidence::Proved.and(Evidence::Unknown), Evidence::Unknown);
        assert_eq!(
            Evidence::Proved.and(Evidence::NumericEvidence),
            Evidence::NumericEvidence
        );
    }

    // Truth, positive: each of the three truth values comes out of evidence.
    #[test]
    fn each_truth_comes_out_of_evidence() {
        assert_eq!(Evidence::Proved.truth(), Truth::True);
        assert_eq!(Evidence::Refuted.truth(), Truth::False);
        assert_eq!(Evidence::NumericEvidence.truth(), Truth::Unknown);
        assert_eq!(Evidence::Unknown.truth(), Truth::Unknown);
    }

    // Completeness, positive: each of the three variants comes out of a
    // combination. No public entry of the library produces a completeness
    // yet, so this test combines the variants themselves, as the tests of
    // `Evidence` do. The `match` of `code` lists exactly the three variants
    // without a wildcard arm, so a fourth variant would fail to compile here.
    #[test]
    fn each_completeness_comes_out_of_a_combination() {
        fn code(completeness: Completeness) -> u8 {
            match completeness {
                Completeness::Complete => 0,
                Completeness::PartialWithResidual => 1,
                Completeness::Unsolved => 2,
            }
        }
        let produced = [
            Completeness::Complete.and(Completeness::Complete),
            Completeness::Complete.and(Completeness::Unsolved),
            Completeness::Unsolved.and(Completeness::Unsolved),
        ];
        assert_eq!(produced.map(code), [0, 1, 2]);
    }

    // Guarantee, positive: each of the four variants comes out of a
    // combination. The `match` of `code` lists all four variants without a
    // wildcard arm, fixing the exact variant set.
    #[test]
    fn each_guarantee_comes_out_of_a_combination() {
        fn code(guarantee: Guarantee) -> u8 {
            match guarantee {
                Guarantee::Exact => 0,
                Guarantee::Certified => 1,
                Guarantee::Estimated => 2,
                Guarantee::Heuristic => 3,
            }
        }
        let produced = [
            Guarantee::Exact.and(Guarantee::Exact),
            Guarantee::Exact.and(Guarantee::Certified),
            Guarantee::Certified.and(Guarantee::Estimated),
            Guarantee::Estimated.and(Guarantee::Heuristic),
        ];
        assert_eq!(produced.map(code), [0, 1, 2, 3]);
    }

    // Guarantee, total order: `Heuristic < Estimated < Certified < Exact`
    // holds consistently under both `Ord` and `PartialOrd`.
    #[test]
    fn guarantee_total_order_ranks_heuristic_below_exact() {
        let ascending = [
            Guarantee::Heuristic,
            Guarantee::Estimated,
            Guarantee::Certified,
            Guarantee::Exact,
        ];
        for (i, left) in ascending.iter().enumerate() {
            for (j, right) in ascending.iter().enumerate() {
                let expected = i.cmp(&j);
                assert_eq!(left.cmp(right), expected, "{left:?} vs {right:?}");
                assert_eq!(
                    left.partial_cmp(right),
                    Some(expected),
                    "{left:?} vs {right:?}"
                );
            }
        }
    }
}
