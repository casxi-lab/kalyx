//! The shared result types: the evidence of a decision, [`Evidence`], a
//! three-valued truth value, [`Truth`], and the completeness of a result,
//! [`Completeness`].
//!
//! Each type is defined once for the whole crate, here, and reaches callers
//! only through the crate root, since this module is private. All three are
//! values of an answer, never request failures. Building and combining them
//! takes no context and charges nothing. The rules are stated in the
//! component contract, `docs/components/shared-results/contract.md`.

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
}
