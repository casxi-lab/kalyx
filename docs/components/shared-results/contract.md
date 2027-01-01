# Shared result types

This contract states the shared result types of kalyx: `Evidence`, the
evidence of a decision, `Truth`, a three-valued truth value, `Completeness`,
the completeness of a result, and `Guarantee`, the guarantee level of a
result. It states their values, their ordering, their operations, their
display keywords and their tests, and applies to the types in `src/shared.rs`
and to every function of the library that returns them. The
[architecture](../../architecture.md#shared-result-types) places the component
among the foundations, and the [public API
conventions](../../conventions/public-api.md) state the rules that every
public interface follows; conventions
[2](../../conventions/public-api.md#2-errors-separate-from-result-states),
[3](../../conventions/public-api.md#3-extensible-enums-and-records) and
[14](../../conventions/public-api.md#14-canonical-representation-and-equality)
concern these types and are not restated here. The mathematical states of
`MathState` belong to the [errors and result states](../errors/contract.md).

**Status.** Implemented in `src/shared.rs`, at tier A1 (tested with a written
contract) and excluded from the proof targets of the
[result-state core](../errors/contract.md#extractability). The types are
written anew for kalyx; the earlier implementation served only as a reference,
so [PORTING](../../../PORTING.md) has no row for them. `Evidence`, `Truth` and
`Completeness` have production callers in release 0.2 (assumption queries,
algebraic zero tests, complex equality, root lists, `RealSet` and
`RealRelation`). No public entry of the library computes
`Evidence::NumericEvidence` in releases 0.2 or 0.3, because approximate
entries return `Guarantee` rather than `Evidence`; the first public producer
of numerical evidence is planned for release 0.6 (numerical evidence sources).
Until then `Evidence::NumericEvidence` comes only from combining existing
numerical evidence, from [decoding](../encoding/contract.md#public-entries)
bytes that state it, and from unit tests. `Guarantee`, at tier A1 as well,
landed ahead of its first production callers (see
[Components](../../architecture.md#components)), which are implemented: the
results of the [numerical kernel](../numerical/contract.md) and the answers of
`ball` and `approx` carry it. The unit tests of `src/shared.rs` and
`src/command/tests.rs` and the tests in `tests/shared_results.rs` exercise
every variant, ordering, combination and display keyword.

## Interface

The crate root re-exports all four types. They are defined once, in the
private module `src/shared.rs`, so they have no other path:

- `Evidence`, with the variants `Proved`, `Refuted`, `NumericEvidence` and
  `Unknown`, and the methods `and(self, other: Evidence) -> Evidence` and
  `truth(self) -> Truth`;
- `Truth`, with the variants `True`, `False` and `Unknown`, and the method
  `and(self, other: Truth) -> Truth`;
- `Completeness`, with the variants `Complete`, `PartialWithResidual` and
  `Unsolved`, and the method `and(self, other: Completeness) -> Completeness`;
- `Guarantee`, with the variants `Exact`, `Certified`, `Estimated` and
  `Heuristic`, manual `PartialOrd` and `Ord` with
  `Heuristic < Estimated < Certified < Exact`, and the method
  `and(self, other: Guarantee) -> Guarantee`.

All four types are `#[non_exhaustive]` and derive `Clone`, `Copy`, `Debug`,
`PartialEq`, `Eq` and `Hash`, as `MathState` does. None implements `Default`,
`std::fmt::Display`, any operator such as `!` or `&`, or any conversion trait
such as `From`. `Evidence`, `Truth` and `Completeness` implement no order;
only `Guarantee` implements `PartialOrd` and `Ord` (manually, by rank, so the
order does not depend on declaration order). The five methods are `const fn`s
that take their operands by value and return the result itself, not a
`Result`.

## Rules

### Values

- **Evidence.** `Proved`: the proposition is proved. `Refuted`: its negation
  is proved. `NumericEvidence`: the proposition holds numerically, which is
  evidence, not a proof. `Unknown`: there is no evidence either way. `Proved`
  and `Refuted` decide the proposition; the other two do not.
- **Truth.** `True` and `False` are reliable. `Unknown` says that the truth
  value was not decided and carries no information about which of the other
  two holds.
- **Completeness.** `Complete`: the method guarantees that the result holds
  everything that it looks for, such as every root of a polynomial or every
  case of a condition; a method gives `Complete` only with that guarantee.
  `PartialWithResidual`: the result holds what was found together with a
  residual that was not solved. `Unsolved`: the result is only a residual,
  which does not mean that there is nothing to find. There is no variant for
  "everything": a request whose answer would be every point, such as the
  roots of the zero polynomial, is a request failure of its own entry; the
  root lists, planned for release 0.2, are to fail it with `OutsideDomain`.
- **Guarantee.** `Exact`: an exact mathematical value with no approximation
  error. `Certified`: a numerical value backed by a verified error bound or
  enclosure (such as a rigorous interval or complex ball). `Estimated`: a
  numerical value with an estimated error bound that is not certified.
  `Heuristic`: a numerical value produced by a heuristic without an error
  guarantee. Approximate entries return `Guarantee` rather than `Evidence`:
  `Evidence` describes whether a proposition is proved or refuted, whereas
  `Guarantee` classifies the rigor of a computed value.
- **States are values.** An `Evidence`, a `Truth`, a `Completeness` or a
  `Guarantee` is part of an answer, inside `Ok`, and never stands for a
  request failure: no `ErrorKind` stands for one of them, none converts into
  an `Error`, and none is a `MathState`. A question that the library cannot
  decide is answered with `Unknown`; a request that has no answer fails with
  an `Error`, as every request does.
- **Storage cost of evidence.** An `Evidence` stored as a value (`evidence`, wire
  tag `0x24`) costs $(1, 1)$, as a `Truth` does; `Evidence` implements
  `StorageCost` with this formula.
- **One definition.** No component defines a synonym of any of the four
  types: a component that needs evidence, a three-valued truth value, the
  completeness of a result or the guarantee level of a result uses these
  types, and a later release extends them with variants or methods. Variant
  names are never renamed or reused.

### Combinations

The types have these five operations:

| Operation | Result |
| --- | --- |
| `Evidence::and` | `Refuted` if either operand is `Refuted`; otherwise `Unknown` if either is `Unknown`; otherwise `NumericEvidence` if either is `NumericEvidence`; otherwise, both operands being `Proved`, `Proved` |
| `Evidence::truth` | `True` for `Proved`, `False` for `Refuted`, and `Unknown` for `NumericEvidence` and for `Unknown` |
| `Truth::and` | the strong Kleene conjunction: `False` if either operand is `False`; otherwise `Unknown` if either is `Unknown`; otherwise `True` |
| `Completeness::and` | the completeness of a result made of two parts: `Complete` if both operands are `Complete`; `Unsolved` if both are `Unsolved`; otherwise `PartialWithResidual` |
| `Guarantee::and` | the lower of the two guarantee levels under the total order `Heuristic < Estimated < Certified < Exact` |

- **Combining never raises the evidence.** A conjunction is never stronger
  than the weakest evidence that it needs. It is `Proved` exactly when both
  operands are `Proved`. One `Refuted` operand decides the conjunction on its
  own, as `False` decides a strong Kleene conjunction, so the conjunction is
  `Refuted` exactly when an operand is `Refuted`. The truth value of a
  conjunction of evidence is therefore the conjunction of the truth values
  of its operands: `a.and(b).truth()` equals `a.truth().and(b.truth())` for
  every `a` and `b`. `Truth::and` and `Evidence::and` do not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  they state the strong Kleene conjunction, and the conjunction of evidence
  that agrees with it, only in their documentation, and their results do not
  name it.
- **Numerical evidence is never a proof.** `NumericEvidence` never becomes
  `Proved` or `True`: its truth value is `Unknown`, and its conjunction with
  any evidence is `NumericEvidence`, `Unknown` or `Refuted`.
- **Three-valued equality.** A truth value that is decided component by
  component, such as the equality of two collections compared element by
  element, is the conjunction of the truth values of its components, folded
  with `Truth::and` from `True`, as the collections of the earlier
  implementation fold it
  (`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection/tree.rs:345-380`).
  The component that brings a three-valued equality follows this rule and
  refers to it here; no three-valued equality exists yet. So an `Unknown`
  from a three-valued equality is never promoted: one `Unknown` component
  without a `False` one keeps the equality `Unknown`.
- **Combining never raises the completeness.** A result made of parts, such as
  the union or the intersection of solution sets or the roots gathered from
  the factors of a product, is `Complete` exactly when every part is, so a
  part that is `PartialWithResidual` or `Unsolved` never makes the whole
  `Complete`: no residual is dropped. It is `Unsolved` only when every part
  is: when some part was solved, even in part, the whole holds what was found
  together with every residual that remains, also when the solved part has no
  members. `Completeness::and` is commutative and associative and has no
  neutral element, so a fold over several parts starts from the first part,
  and the producer states the completeness of a result with no parts.
  `Completeness::and` does not follow [convention
  17](../../conventions/public-api.md#17-no-implicit-conventions): it states
  this rule only in its documentation, and its result does not name it.
- **Guarantee order and combination never raise the guarantee.** The four
  levels of `Guarantee` form the strict total order
  `Heuristic < Estimated < Certified < Exact`, implemented manually via
  `PartialOrd` and `Ord`. Combining two results with `Guarantee::and` returns
  the lower of the two levels (their minimum under `Ord`), so combining
  results never raises the guarantee: the combination is `Exact` only when
  both operands are `Exact`, `Certified` only when both are at least
  `Certified`, `Estimated` only when both are at least `Estimated`, and
  `Heuristic` whenever either operand is `Heuristic`. `Guarantee::and` is
  commutative, associative and idempotent, with neutral element `Exact` and
  absorbing element `Heuristic`. `Guarantee::and` and the order of `Guarantee`
  do not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  they state the order and the combination only in their documentation, and
  the result does not name them.
- **Not charged.** Building a value, comparing `Guarantee` values and the
  five operations take no context, allocate nothing and charge nothing. They
  have no charge point, so the limits, the deadline and cancellation of a
  request do not apply to them.

### The reason of an undecided zero test

A coefficient field whose zero test cannot always decide names its reason
as the associated type `Undecided` of the
[coefficient-field trait](../../architecture.md#coefficient-field-trait).
For a field that is not exact, such as a field of numerical
approximations, the reason is `Evidence`, and its zero test gives
`ZeroTest::Undecided` only with `NumericEvidence` or `Unknown`: a `Proved`
or a `Refuted` decides the test, which then gives `Zero` or `Nonzero`. Every
coefficient field of the library is exact so far and always decides, with
the reason `std::convert::Infallible`.

## Display

`Truth`, `Evidence`, `Completeness` and `Guarantee` do not implement
`std::fmt::Display`. When formatted in command output lines through
`kalyx::command` (`QueryAnswer::format_display` for `Truth` and `Evidence`,
`RealRelation::format_display` for `Completeness`, and the crate-internal
`guarantee_keyword` mapping in `src/command.rs` for `Guarantee`), or through
`kalyx::value` (`Value::display` for a `Truth` or an `Evidence` stored as a
value), each variant maps to a fixed lowercase ASCII keyword:

- `Truth`: `true` (`Truth::True`), `false` (`Truth::False`), and `unknown`
  (`Truth::Unknown`).
- `Evidence`: `proved` (`Evidence::Proved`), `refuted` (`Evidence::Refuted`),
  `numeric-evidence` (`Evidence::NumericEvidence`), and `unknown`
  (`Evidence::Unknown`).
- `Completeness`: `complete` (`Completeness::Complete`), `partial`
  (`Completeness::PartialWithResidual`), and `unsolved`
  (`Completeness::Unsolved`), in the `completeness=` field of a real relation
  ([real sets](../real-sets/contract.md#rst-r05)).
- `Guarantee`: `exact` (`Guarantee::Exact`), `certified`
  (`Guarantee::Certified`), `estimated` (`Guarantee::Estimated`), and
  `heuristic` (`Guarantee::Heuristic`).

`QueryAnswer::format_display` formats a query pair as
`<truth>; evidence: <evidence>` and charges every output byte through
`Context::charge_output` before allocating. Approximate entries that emit
`Guarantee` in output lines format the keyword through `guarantee_keyword` and
charge every output byte before writing it. None of these sub-values has an
independent input syntax in this release. Their fixed codes in the
[stable value encoding](../encoding/contract.md#shared-result-enum-code-ranges)
are implemented; `kalyx::encoding::encode_value` writes them in the values that
hold these results.

## Requirements

The shared result types had no requirement identifiers in the earlier
implementation, which had no shared evidence or completeness type, so the
requirements of this component are named after what they state. Tests are in
`tests/shared_results.rs` unless the entry names `src/shared.rs`,
`tests/root_names.rs` or a documentation test.

### Defined once, extensible

`Evidence`, `Truth`, `Completeness` and `Guarantee` are each defined once, at
the crate root, and are `#[non_exhaustive]`.

- **Implemented here.** The private module `src/shared.rs`, the re-export in
  `src/lib.rs`, the four names in `api/root-names.txt` and the four enums in
  `api/public-enums.txt`.
- **Tests.** The `compile_fail,E0004` documentation tests of `Evidence`,
  `Truth`, `Completeness` and `Guarantee`, in which code outside the library
  matches the variants without a wildcard arm and fails to compile, and, in
  `tests/root_names.rs`, `the_crate_root_has_exactly_the_listed_public_names`
  and `every_public_enum_is_listed_and_non_exhaustive_but_the_exceptions`.

### Every variant is produced

Each of the fourteen variants has a test that produces it through an
operation, and each `Guarantee` variant has a construction and display-keyword
test.

- **Implemented here.** The five operations in `src/shared.rs` and
  `guarantee_keyword` in `src/command.rs`.
- **Tests.** `each_evidence_comes_out_of_a_conjunction` gives all four kinds
  of evidence from `Evidence::and`, `each_truth_comes_out_of_evidence` all
  three truth values from `Evidence::truth`,
  `each_completeness_comes_out_of_a_combination` all three kinds of
  completeness from `Completeness::and`, and
  `each_guarantee_comes_out_of_a_combination` all four guarantee levels from
  `Guarantee::and`, all in `src/shared.rs`. In `src/command/tests.rs`,
  `guarantee_exact_displays_as_exact`,
  `guarantee_certified_displays_as_certified`,
  `guarantee_estimated_displays_as_estimated` and
  `guarantee_heuristic_displays_as_heuristic` construct each variant and check
  its fixed lowercase ASCII keyword. No public entry computes
  `Evidence::NumericEvidence` in releases 0.2 or 0.3 (approximate entries
  return `Guarantee` rather than `Evidence`; the first public producer of
  numerical evidence is planned for release 0.6), so until then
  `NumericEvidence` comes only from combining existing numerical evidence,
  from decoding bytes that state it, and from the unit tests, which give
  `NumericEvidence` to the combinations as an operand, as the unit tests of
  the errors produce each `MathState`. The tests of `Completeness` and
  `Guarantee` match their variants without a wildcard arm, fixing their exact
  variant sets.

### Combining never raises the evidence

- **Implemented here.** `Evidence::and` and `Evidence::truth`.
- **Tests.** Negative: `combining_evidence_never_raises_its_level`, over all
  16 pairs of evidence: the conjunction is `Proved` exactly when both operands
  are, `Refuted` exactly when one is, and its truth value is the conjunction
  of the truth values of its operands. Each pair, in either order, also gives
  the conjunction that the rule of the [combinations](#combinations) table
  gives, computed in the test apart from `Evidence::and`, so the test fixes
  all 16 results and neither `Unknown` nor `NumericEvidence` turns into the
  other.

### Combining never raises the completeness

- **Implemented here.** `Completeness::and`.
- **Tests.** Negative: `combining_completeness_never_raises_it`, over all 9
  pairs of completeness: the combination is `Complete` exactly when both
  operands are, so `PartialWithResidual` and `Unsolved` never become
  `Complete`. Each pair, in either order, also gives the combination that
  the rule of the [combinations](#combinations) table gives, computed in
  the test apart from `Completeness::and`, so the test fixes all 9 results.

### Numerical evidence is never a proof

- **Implemented here.** `Evidence::truth` and `Evidence::and`.
- **Tests.** Negative: `numerical_evidence_never_becomes_proved_or_true`:
  the truth value of `NumericEvidence` is `Unknown`, and its conjunction with
  each of the four kinds of evidence, on either side, is neither `Proved` nor
  `True`.

### An unknown from a three-valued equality is never promoted

- **Implemented here.** `Truth::and`, with the rule for three-valued
  equality above.
- **Tests.** Negative: `an_unknown_from_three_valued_equality_is_never_promoted`:
  the components `True`, `Unknown` and `True` fold into `Unknown`, and the
  conjunction of `Unknown` with `True` or with `Unknown` is `Unknown`.

### Total order of guarantee levels

- **Implemented here.** Manual `Ord` and `PartialOrd` on `Guarantee` in
  `src/shared.rs`.
- **Tests.** `guarantee_total_order_ranks_heuristic_below_exact` in
  `src/shared.rs` and
  `guarantee_total_order_is_heuristic_estimated_certified_exact` in
  `tests/shared_results.rs`, checking
  `Heuristic < Estimated < Certified < Exact`, reflexivity, antisymmetry,
  transitivity and `PartialOrd`/`Ord` agreement across all 16 pairs.

### Combining never raises the guarantee

- **Implemented here.** `Guarantee::and` in `src/shared.rs`.
- **Tests.** Negative: `combining_guarantee_never_raises_its_level` in
  `tests/shared_results.rs`, over all 16 pairs of `Guarantee`: the result is
  at most each operand, equals the minimum under `Ord`, agrees with an
  independent rule function, is commutative and associative (checked across
  all 64 triples), has `Exact` as neutral element and `Heuristic` as absorbing
  element, and is `Exact` only when both operands are `Exact`.

## Testing obligations

1. **Variants and display keywords.** For each type, one test that produces
   each of its variants, and for each of the four `Guarantee` values, one
   construction and `guarantee_keyword` display test.
2. **Extensible enums.** For each type, one `compile_fail,E0004`
   documentation test.
3. **Order and combinations.** The total-order test for `Guarantee`, and the
   five negative combination tests of the requirements above: all 16 pairs of
   `Evidence`, all 9 pairs of `Completeness`, all 16 pairs of `Guarantee`,
   numerical evidence non-promotion, and three-valued equality `Unknown`
   non-promotion.
4. **Names of the crate root and public enums.** All four names are in
   `api/root-names.txt` and all four enums in `api/public-enums.txt`, which
   `tests/root_names.rs` compares with the crate root and the sources.

## Extractability

The component, including `Guarantee`, is at tier A1 with no upgrade to A3
planned and is excluded from the proof targets of the
[result-state core](../errors/contract.md#extractability). It has no entry in
a module list and the provable subset of Rust is not required of it. Its code
is written in that style nonetheless: the value methods take their operands by
value and `Ord` and `PartialOrd` on `Guarantee` compare ranks of borrowed
operands (`&self`, `&Self`), each via a `match` or rank comparison with no
loop, closure, function value, allocation or `?`. None of it has been
extracted.

## Current deviations

None: the code and the tests follow every rule above.
