//! The shared result types, `Evidence`, `Truth`, `Completeness` and
//! `Guarantee`, as code outside the library sees them: the negative cases of
//! their combinations and the total order of `Guarantee`. No public entry of
//! the library produces numerical evidence yet except by combining evidence
//! that is already numerical, so these tests build every variant themselves
//! and give it to the combinations.

use std::cmp::Ordering;

use kalyx::{Completeness, Evidence, Guarantee, Truth};

const EVIDENCE: [Evidence; 4] = [
    Evidence::Proved,
    Evidence::Refuted,
    Evidence::NumericEvidence,
    Evidence::Unknown,
];

// The conjunction of `left` and `right` by the rule of the contract, written
// apart from `Evidence::and`: one `Refuted` refutes it; otherwise one
// `Unknown` makes it `Unknown`; otherwise one `NumericEvidence` makes it
// `NumericEvidence`; otherwise both are `Proved`, and so is the conjunction.
fn conjunction_by_the_rule(left: Evidence, right: Evidence) -> Evidence {
    let either = |evidence| left == evidence || right == evidence;
    if either(Evidence::Refuted) {
        Evidence::Refuted
    } else if either(Evidence::Unknown) {
        Evidence::Unknown
    } else if either(Evidence::NumericEvidence) {
        Evidence::NumericEvidence
    } else {
        Evidence::Proved
    }
}

// Negative: over all 16 pairs, a conjunction of evidence is proved only when
// both operands are proved and refuted exactly when one of them is refuted,
// and the truth value of a conjunction of evidence is the conjunction of
// the truth values of its operands. Each pair, in either order, also gives
// the conjunction of the rule, so neither `Unknown` nor `NumericEvidence`
// turns into the other.
#[test]
fn combining_evidence_never_raises_its_level() {
    let mut pairs = 0;
    for left in EVIDENCE {
        for right in EVIDENCE {
            let both = left.and(right);
            let proved = left == Evidence::Proved && right == Evidence::Proved;
            let refuted = left == Evidence::Refuted || right == Evidence::Refuted;
            assert_eq!(both == Evidence::Proved, proved, "{left:?} and {right:?}");
            assert_eq!(both == Evidence::Refuted, refuted, "{left:?} and {right:?}");
            assert_eq!(
                both.truth(),
                left.truth().and(right.truth()),
                "{left:?} and {right:?}"
            );
            assert_eq!(
                both,
                conjunction_by_the_rule(left, right),
                "{left:?} and {right:?}"
            );
            assert_eq!(both, right.and(left), "{left:?} and {right:?}");
            pairs += 1;
        }
    }
    assert_eq!(pairs, 16);
}

// Negative: numerical evidence is never a proof. Its truth value is
// unknown, and its conjunction with any evidence, on either side, is
// neither proved nor true.
#[test]
fn numerical_evidence_never_becomes_proved_or_true() {
    assert_eq!(Evidence::NumericEvidence.truth(), Truth::Unknown);
    for other in EVIDENCE {
        for both in [
            Evidence::NumericEvidence.and(other),
            other.and(Evidence::NumericEvidence),
        ] {
            assert_ne!(both, Evidence::Proved, "{other:?}");
            assert_ne!(both.truth(), Truth::True, "{other:?}");
        }
    }
}

// Negative: a three-valued equality folds the truth values of its
// components by the conjunction of `Truth`, so one unknown component among
// true ones keeps the equality unknown, and an unknown stays unknown in a
// conjunction with a true or an unknown value.
#[test]
fn an_unknown_from_three_valued_equality_is_never_promoted() {
    let components = [Truth::True, Truth::Unknown, Truth::True];
    let mut equal = Truth::True;
    for component in components {
        equal = equal.and(component);
    }
    assert_eq!(equal, Truth::Unknown);
    for other in [Truth::True, Truth::Unknown] {
        assert_eq!(Truth::Unknown.and(other), Truth::Unknown, "{other:?}");
        assert_eq!(other.and(Truth::Unknown), Truth::Unknown, "{other:?}");
    }
}

const COMPLETENESS: [Completeness; 3] = [
    Completeness::Complete,
    Completeness::PartialWithResidual,
    Completeness::Unsolved,
];

// The completeness of two parts by the rule of the contract, written apart
// from `Completeness::and`: complete when both parts are, unsolved when both
// are, and otherwise partial with a residual.
fn combination_by_the_rule(left: Completeness, right: Completeness) -> Completeness {
    let both = |completeness| left == completeness && right == completeness;
    if both(Completeness::Complete) {
        Completeness::Complete
    } else if both(Completeness::Unsolved) {
        Completeness::Unsolved
    } else {
        Completeness::PartialWithResidual
    }
}

// Negative: over all 9 pairs, a combination of completeness is complete
// only when both parts are complete, so no part that is partial or unsolved
// is raised to a complete whole. Each pair, in either order, also gives the
// combination of the rule.
#[test]
fn combining_completeness_never_raises_it() {
    let mut pairs = 0;
    for left in COMPLETENESS {
        for right in COMPLETENESS {
            let both = left.and(right);
            let complete = left == Completeness::Complete && right == Completeness::Complete;
            assert_eq!(
                both == Completeness::Complete,
                complete,
                "{left:?} and {right:?}"
            );
            assert_eq!(
                both,
                combination_by_the_rule(left, right),
                "{left:?} and {right:?}"
            );
            assert_eq!(both, right.and(left), "{left:?} and {right:?}");
            pairs += 1;
        }
    }
    assert_eq!(pairs, 9);
}

const GUARANTEES: [Guarantee; 4] = [
    Guarantee::Heuristic,
    Guarantee::Estimated,
    Guarantee::Certified,
    Guarantee::Exact,
];

// The lower of `left` and `right` by the rule of the contract, written apart
// from `Guarantee::and`: Heuristic < Estimated < Certified < Exact.
fn guarantee_by_the_rule(left: Guarantee, right: Guarantee) -> Guarantee {
    let either = |level| left == level || right == level;
    if either(Guarantee::Heuristic) {
        Guarantee::Heuristic
    } else if either(Guarantee::Estimated) {
        Guarantee::Estimated
    } else if either(Guarantee::Certified) {
        Guarantee::Certified
    } else {
        Guarantee::Exact
    }
}

// Total order: `Heuristic < Estimated < Certified < Exact` under `Ord` and
// `PartialOrd`, reflexive, antisymmetric and transitive over all 16 pairs.
#[test]
fn guarantee_total_order_is_heuristic_estimated_certified_exact() {
    assert!(Guarantee::Heuristic < Guarantee::Estimated);
    assert!(Guarantee::Estimated < Guarantee::Certified);
    assert!(Guarantee::Certified < Guarantee::Exact);

    let mut pairs = 0;
    for (i, left) in GUARANTEES.iter().enumerate() {
        assert_eq!(left.cmp(left), Ordering::Equal);
        for (j, right) in GUARANTEES.iter().enumerate() {
            let expected = i.cmp(&j);
            assert_eq!(left.cmp(right), expected, "{left:?} vs {right:?}");
            assert_eq!(
                left.partial_cmp(right),
                Some(expected),
                "{left:?} vs {right:?}"
            );
            assert_eq!(
                right.cmp(left),
                expected.reverse(),
                "antisymmetry for {left:?} vs {right:?}"
            );
            for (k, third) in GUARANTEES.iter().enumerate() {
                if i <= j && j <= k {
                    assert!(left <= third, "transitivity for {left:?} <= {third:?}");
                }
            }
            pairs += 1;
        }
    }
    assert_eq!(pairs, 16);
}

// Negative: over all 16 pairs, combining guarantees never raises the level
// above either operand; it equals the minimum under `Ord`, is commutative and
// associative, has `Exact` as neutral element and `Heuristic` as absorbing
// element, and agrees with the rule of the contract.
#[test]
fn combining_guarantee_never_raises_its_level() {
    let mut pairs = 0;
    for left in GUARANTEES {
        assert_eq!(left.and(Guarantee::Exact), left);
        assert_eq!(Guarantee::Exact.and(left), left);
        assert_eq!(left.and(Guarantee::Heuristic), Guarantee::Heuristic);
        assert_eq!(Guarantee::Heuristic.and(left), Guarantee::Heuristic);
        for right in GUARANTEES {
            let both = left.and(right);
            assert!(both <= left, "{left:?} and {right:?} -> {both:?}");
            assert!(both <= right, "{left:?} and {right:?} -> {both:?}");
            assert_eq!(both, left.min(right), "{left:?} and {right:?}");
            assert_eq!(
                both,
                guarantee_by_the_rule(left, right),
                "{left:?} and {right:?}"
            );
            assert_eq!(both, right.and(left), "{left:?} and {right:?}");
            assert_eq!(
                both == Guarantee::Exact,
                left == Guarantee::Exact && right == Guarantee::Exact,
                "{left:?} and {right:?}"
            );
            for third in GUARANTEES {
                assert_eq!(
                    left.and(right).and(third),
                    left.and(right.and(third)),
                    "associativity for ({left:?}, {right:?}, {third:?})"
                );
            }
            pairs += 1;
        }
    }
    assert_eq!(pairs, 16);
}
