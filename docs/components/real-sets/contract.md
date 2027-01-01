# Real sets and univariate rational inequalities

This contract states canonical real interval sets, univariate rational
inequality solving, and boolean real-relation combinations over $\mathbb{R}$ in
kalyx. It applies to the module `src/real_sets.rs` and its submodules in
`src/real_sets/`.

The [architecture](../../architecture.md#later-foundations) places this
component among the later foundations of release 0.2, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. The limits and charges belong to the
[context](../context/contract.md), errors and result states to
[errors and result states](../errors/contract.md), shared completeness to
[shared result types](../shared-results/contract.md), exact integers and
rationals to [exact numbers](../numbers/contract.md), univariate polynomials to
[polynomials](../polynomials/contract.md), reduced univariate rational
functions to [rational univariate algebra](../algebra/contract.md), exact real
root isolation and real algebraic endpoints to
[real root isolation and real algebraic numbers](../real-roots/contract.md),
and condition terms to [the term core](../terms/contract.md).

**Status.** Implemented in `src/real_sets.rs` and `src/real_sets/` at tier A1
(tested with a written contract), covering the canonical `Endpoint`,
`RealInterval`, `RealSet`, and `RealRelation` library types, exact set algebra,
deterministic single-line ASCII display, univariate rational inequality solving
with removable-hole preservation, boolean relation combinations, conservative
`Completeness` propagation, additive `set_input` parsing
(`kalyx::syntax::parse_real_set`) in the [parser component](../syntax/contract.md),
and all eleven command-entry operations (`ineq`, `interval`, `set`,
`set-union`, `set-intersect`, `set-difference`, `set-complement`, `contains`,
`rel-and`, `rel-or`, `rel-not`) in `kalyx::command`.

## Scope

- **Included.**
  - Library types `Endpoint` (`#[non_exhaustive]`), `RealInterval`, `RealSet`,
    and `RealRelation` in `kalyx::real_sets`.
  - Library operations `Endpoint::{is_finite, as_finite, storage, compare, equals}`,
    `RealInterval::{lower, upper, lower_closed, upper_closed, is_reals, storage, is_point, contains, equals, format_display}`,
    `RealSet::{empty, reals, point, interval, intervals, is_empty, is_reals, storage, union, intersection, difference, complement, contains, equals, format_display}`,
    `RealRelation::{variable, solutions, domain, completeness, residual, storage, equals, and, or, not, format_display}`,
    `solve_inequality`, and `solve_condition`.
  - Exact canonical disjoint ascending interval representation over
    `RealAlgebraic` endpoints and $\pm\infty$.
  - Exact univariate rational inequality sign-table analysis via
    `kalyx::algebra::RationalFunction` (preserving removable denominator holes
    in `domain`), `kalyx::real_roots::isolate_real_roots`, and
    `kalyx::real_roots::RealAlgebraic`.
  - Iterative explicit-stack boolean combination over condition terms
    (`true`, `false`, comparisons, `and`, `or`, `not`, predicates, and
    definedness) with conservative `Completeness` (`Complete`,
    `PartialWithResidual`, `Unsolved`) and residual retention.
  - Command-entry operations `ineq`, `interval`, `set`, `set-union`,
    `set-intersect`, `set-difference`, `set-complement`, `contains`,
    `rel-and`, `rel-or`, and `rel-not`, returning `Answer::RealSet`,
    `Answer::RealRelation`, and `Answer::Query` (for `contains`), together with
    `real-set` and `relation` answer-line serialization in `kalyx::command`.
- **Excluded, with their owners.**
  - Additive `set_input` grammar and `parse_real_set`: implemented in the
    [parser component](../syntax/contract.md).
  - Transcendental inequality solving beyond residual retention, multivariate
    cylindrical algebraic decomposition, and quantifier elimination: later
    releases.

## Interface

The module `kalyx::real_sets` exports:

- `Endpoint`, a `#[non_exhaustive]` enum deriving `Clone` and `Debug` (omitting
  `PartialEq`, `Eq`, `Ord`, and `Hash` per
  [convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality),
  not `Send`, implementing `StorageCost`), with variants `NegativeInfinity`,
  `Finite(RealAlgebraic)`, and `PositiveInfinity`, and methods:
  - `is_finite(&self) -> bool`
  - `as_finite(&self) -> Option<&RealAlgebraic>`
  - `storage(&self) -> Storage`
  - `compare(&self, other: &Self, context: &mut Context) -> Result<Ordering>`
  - `equals(&self, other: &Self, context: &mut Context) -> Result<bool>`
- `RealInterval`, an opaque struct deriving `Clone` and `Debug` (without
  `PartialEq`, `Eq`, `Ord`, or `Hash`, not `Send`, implementing `StorageCost`),
  with:
  - `lower(&self) -> &Endpoint`
  - `upper(&self) -> &Endpoint`
  - `lower_closed(&self) -> bool`
  - `upper_closed(&self) -> bool`
  - `is_reals(&self) -> bool`
  - `storage(&self) -> Storage`
  - `is_point(&self, context: &mut Context) -> Result<bool>`
  - `contains(&self, point: &RealAlgebraic, context: &mut Context) -> Result<bool>`
  - `equals(&self, other: &Self, context: &mut Context) -> Result<bool>`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `RealSet`, an opaque struct deriving `Clone` and `Debug` (without
  `PartialEq`, `Eq`, `Ord`, or `Hash`, not `Send`, implementing `StorageCost`),
  with:
  - `empty(context: &mut Context) -> Result<Self>`
  - `reals(context: &mut Context) -> Result<Self>`
  - `point(value: RealAlgebraic, context: &mut Context) -> Result<Self>`
  - `interval(lower: Endpoint, upper: Endpoint, lower_closed: bool, upper_closed: bool, context: &mut Context) -> Result<Self>`
  - `intervals(&self) -> &[RealInterval]`
  - `is_empty(&self) -> bool`
  - `is_reals(&self) -> bool`
  - `storage(&self) -> Storage`
  - `union(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `intersection(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `difference(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `complement(&self, context: &mut Context) -> Result<Self>`
  - `contains(&self, point: &RealAlgebraic, context: &mut Context) -> Result<bool>`
  - `equals(&self, other: &Self, context: &mut Context) -> Result<bool>`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `RealRelation`, an opaque struct deriving `Clone` and `Debug` (without
  `PartialEq`, `Eq`, `Ord`, or `Hash`, not `Send`, implementing `StorageCost`),
  with:
  - `variable(&self) -> &str`
  - `solutions(&self) -> &RealSet`
  - `domain(&self) -> &RealSet`
  - `completeness(&self) -> Completeness`
  - `residual(&self) -> Option<&Term>`
  - `storage(&self) -> Storage`
  - `equals(&self, other: &Self, context: &mut Context) -> Result<bool>`
  - `and(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `or(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `not(&self, context: &mut Context) -> Result<Self>`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `solve_inequality(condition: &Term, variable: &str, context: &mut Context) -> Result<RealRelation>`
- `solve_condition(condition: &Term, variable: &str, context: &mut Context) -> Result<RealRelation>`

Every public function and fallible method takes `context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last)). All
struct fields remain private
([convention 11](../../conventions/public-api.md#11-no-unchecked-constructors)).
No item of `kalyx::real_sets` is re-exported at the crate root.

## Operations

### RST-R01

**Canonical interval representation and validation.** Every `RealInterval` is
nonempty with `lower != PositiveInfinity`, `upper != NegativeInfinity`, open
infinite endpoints (`!lower_closed` for $-\infty$ and `!upper_closed` for
$+\infty$), and finite endpoints satisfying either `lower < upper` or
`lower == upper && lower_closed && upper_closed`. `RealSet::interval` rejects
reversed finite endpoints (`lower > upper`), closed infinite endpoints,
`lower == PositiveInfinity`, and `upper == NegativeInfinity` with
`FaultKind::InvalidInterval`. Equal finite endpoints with both sides closed
yield the singleton `[a, a]`; the other three degenerate combinations
(`[a, a)`, `(a, a]`, `(a, a)`) normalize to the empty set `union()`. Every
`RealSet` holds a strictly ascending list of pairwise disjoint intervals where
adjacent intervals sharing a finite endpoint remain separate only when both
sides are open (touching intervals with at least one closed side are merged).
`RealSet` and `RealInterval` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
these canonicalization and degenerate-endpoint conventions: they are stated
only in documentation and are not named in the result.

### RST-R02

**Exact set algebra, membership, equality, and canonical display.** `union`,
`intersection`, `difference`, and `complement` preserve the canonical `RealSet`
invariant and obey Boolean algebra identities (commutativity, associativity,
idempotence, involution `~~A == A`, and De Morgan's laws). `contains` decides
membership of a `RealAlgebraic` point via exact charged endpoint comparisons
(closed endpoints include equality; open endpoints require strict inequality).
`equals` decides mathematical equality by comparing canonical interval
sequences with charged endpoint comparisons. `RealSet::format_display` writes a
deterministic single-line printable ASCII string (`union()` for empty,
`reals()` for $(-\infty, +\infty)$, the single interval head `Icc`/`Ico`/`Ioc`/
`Ioo`/`Ici`/`Iic`/`Ioi`/`Iio` for one interval, and `union(I1, I2, ...)` in
ascending order for two or more intervals), charging every byte via
`Context::charge_output` before writing it so failures produce no partial
output. `RealSet::format_display` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
this head naming: it is stated only in documentation and is not named in the
result.

### RST-R03

**Univariate rational inequality solving.** `solve_condition` and
`solve_inequality` validate `variable` through `PolynomialRing::new`, reject
non-condition terms with `FaultKind::Syntax`, reject expressions containing any
free symbol other than `variable` with `FaultKind::UnknownSymbol`, and
propagate `FaultKind::DivisionByZero` from identically zero denominators. For a
comparison `u REL v` where both sides convert to reduced univariate rational
functions in $\mathbb{Q}(\mathrm{variable})$ via
`RationalFunction::from_term`, the solver forms `u - v`, collects all real
roots of every preserved denominator condition (including cancelled removable
holes) into the excluded set defining `domain`, isolates all real roots of the
reduced numerator, orders all critical points with excluded points taking
precedence over numerator roots, evaluates exact signs on rational sample
points between consecutive critical points, and returns a canonical
`RealRelation` with `Completeness::Complete`, `residual() == None`, and
`solutions ⊆ domain`. The input is a canonical term already, in which a function
call that has cancelled leaves no domain of its own, and neither does a
`derivative` of order 1 or more that is not a scoped call
([limits](../terms/contract.md#negative-exponents-and-witnesses)). So `domain`
can hold points where such a part has no value: `ineq` of
`0*log(x) > -1` and of `0*derivative(abs(x), x, 1) > -1` has `reals()` as
`solutions` and as `domain`, although `log(x)` and the derivative have no value
at $x = 0$. The same holds for the conditions that `rel-and`, `rel-or` and
`rel-not` read.

### RST-R04

**Transcendental residuals and conservative completeness.** A comparison
containing transcendental or other non-rational atoms (where
`RationalFunction::from_term` reports `FaultKind::NotPolynomial`, such as
`sin(x) > 0`), as well as `is_<prop>(u)` and `defined(u)` conditions, returns
`RealRelation` with `solutions = union()`, `domain = reals()`,
`completeness = Completeness::Unsolved`, and `residual = Some(condition)`. A
call that a [witness](../terms/contract.md#negative-exponents-and-witnesses)
keeps is such an atom, as in `x + 0*piecewise(x > 1, 1, 1/x) > 0`, and its free
symbols count as those of the comparison.
Boolean combinations (`and`, `or`, `not`) over `RealRelation` and condition
terms follow these rules:

- `and` and `or` require equal variables (else `FaultKind::VariableMismatch`),
  intersect domains (`self.domain ∩ other.domain`), restrict the intersected or
  unioned solutions to the intersected domain, combine completeness via the
  conservative [`Completeness::and`](../shared-results/contract.md#combinations)
  (so intersecting a complete empty set with an unsolved relation yields
  `Completeness::PartialWithResidual` and retains the residual rather than
  dropping it), and combine residuals when both operands carry one;
- `not` keeps `domain` unchanged; for `Completeness::Complete`, it computes the
  exact relative complement `domain \ solutions` with `residual = None`; for
  `PartialWithResidual` and `Unsolved`, it conservatively returns empty
  `solutions` and retains `not(residual)` so no unproven point is claimed as a
  solution.

`RealRelation` and its boolean operations do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
domain-intersection semantics, relative-complement negation, and conservative
completeness propagation: they are stated only in documentation and are not
named in the result.

### RST-R05

**Relation display grammar.** `RealRelation::format_display` writes a single
printable ASCII line:

- when complete: `completeness=complete; solutions=<set>; domain=<set>`;
- when partial: `completeness=partial; solutions=<set>; domain=<set>; residual=<cond>`;
- when unsolved: `completeness=unsolved; solutions=<set>; domain=<set>; residual=<cond>`.

Every byte is charged via `Context::charge_output` before writing; exceeding
`max_output_bytes` or `max_work`, or hitting cancellation or a deadline, fails
with no partial output. `RealRelation::format_display` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
this display format: it is stated only in documentation and is not named in the
result.

## Command interface

The [command entry](../command/contract.md#the-dispatch-table) registers eleven
operations for real sets and univariate rational inequalities. In a session an
operand may also be the
[name of a stored value](../session/contract.md#bound-names-in-operands) or hold
such names; the steps below are those of a text without them:

| Operation | `input` grammar | Table roles | Reads `variable` | Result variant | Nested frame |
| --- | --- | --- | --- | --- | --- |
| `ineq` | `condition_input` | none | yes | `Answer::RealRelation` | none |
| `interval` | `set_input` | none | no | `Answer::RealSet` | none |
| `set` | `set_input` | none | no | `Answer::RealSet` | none |
| `set-union` | `set_input` | `right` (required, `set_input`) | no | `Answer::RealSet` | none |
| `set-intersect` | `set_input` | `right` (required, `set_input`) | no | `Answer::RealSet` | none |
| `set-difference` | `set_input` | `right` (required, `set_input`) | no | `Answer::RealSet` | none |
| `set-complement` | `set_input` | none | no | `Answer::RealSet` | none |
| `contains` | `set_input` | `point` (required, `input`) | no | `Answer::Query` | `membership` |
| `rel-and` | `condition_input` | `right` (required, `condition_input`) | yes | `Answer::RealRelation` | `ineq` |
| `rel-or` | `condition_input` | `right` (required, `condition_input`) | yes | `Answer::RealRelation` | `ineq` |
| `rel-not` | `condition_input` | none | yes | `Answer::RealRelation` | `ineq` |

- **`interval` single-interval check.** `interval` reads `input` with
  `parse_real_set`, accepts `reals()`, any single interval (including
  degenerate empty intervals such as `Ioo(a, a)`), and any touching union that
  merges to one interval, and rejects disconnected unions of two or more
  intervals with `FaultKind::InvalidInterval` (at entry frame `("interval", 0)`).
  Reversed finite endpoints fail with `FaultKind::InvalidInterval`.
- **`contains` membership query and nested frame.** `contains` parses `input`
  with `parse_real_set` (entry frame `("contains", 0)`), parses and evaluates
  `point` via `parse` and `evaluate_algebraic_term` (entry frame at `point`'s
  operand index), and runs `RealSet::contains`. Any failure during membership
  evaluation carries `[("contains", 0), ("membership", 0)]` (`LOCATION`
  `0>membership#0`). On success, `contains` returns `Answer::Query` carrying
  `(Truth::True, Evidence::Proved)` or `(Truth::False, Evidence::Refuted)` with
  no condition and an empty scope.
- **`rel-and`, `rel-or`, `rel-not` nested `ineq` frames.** After validating
  `variable` and checking `max_input_bytes`, each relation operand is parsed and
  solved as an `ineq` sub-step; any failure in operand 0 carries
  `[(op, 0), ("ineq", 0)]` (`LOCATION` `0>ineq#0`), and any failure in `right`
  carries `[(op, right_index), ("ineq", 0)]` (`LOCATION` `1>ineq#0`), also when
  the operand names a stored relation, which is not solved again. The combined
  `RealRelation::and` / `or` / `not` step uses the entry frame `(op, 0)`.

## Display

- **`real-set` (`Answer::RealSet`).** Serialized as an eight-field `answer`
  line with kind `real-set`, text from `RealSet::format_display` (`union()`,
  `reals()`, single interval head `Icc`/`Ico`/`Ioc`/`Ioo`/`Ici`/`Iic`/`Ioi`/
  `Iio`, or ascending `union(I1, I2, ...)`), condition `-`, and scope `-`.
  Every displayed `real-set` value reads back structurally equal under the
  `set_input` input grammar (`kalyx::syntax::parse_real_set`).
- **`relation` (`Answer::RealRelation`).** Serialized as an eight-field
  `answer` line with kind `relation`, text from `RealRelation::format_display`
  (`completeness=<complete|partial|unsolved>; solutions=<set>; domain=<set>`
  with `; residual=<cond>` appended when `completeness` is `partial` or
  `unsolved`), condition `-`, and scope `-`. Each embedded `<set>` reads back
  under `set_input` and `<cond>` reads back under `condition_input`.

Both display formatters are deterministic across runs and construction orders
and pre-charge every emitted byte to `Context::charge_output` before writing so
any `ResourceLimit(OutputBytes)`, `ResourceLimit(Work)`, `Cancelled`, or
`DeadlineExceeded` error yields no partial output.

## Resource bounds

- **Depth bounds (`LimitField::Depth`).** `solve_condition` and
  `solve_inequality` check `condition.depth()` against `max_depth` and traverse
  boolean condition trees using an explicit heap stack with zero native
  recursion ([convention 15](../../conventions/public-api.md#15-depth)).
- **Storage bounds (`LimitField::Nodes`, `LimitField::StorageBytes`).**
  Constructed values are admitted at `LimitScope::Value` with overflow-checked
  sums matching `StorageCost::storage`:
  - `Endpoint`: `(1, 4)` for $\pm\infty$, and `(1, 4) + a.storage()` for
    `Finite(a)`;
  - `RealInterval`: `(1, 4) + lower.storage() + upper.storage()`;
  - `RealSet`: `(1, 4)` plus the sum of `interval.storage()` across its
    canonical intervals;
  - `RealRelation`: `(1, variable.len() + 8) + solutions.storage() +
    domain.storage() + residual.storage()` (with `(0, 0)` when `residual` is
    `None`).
  Intermediate interval lists, sort scratch buffers, critical-point tables,
  bisection endpoints, and condition traversal stacks check accumulated storage
  at `LimitScope::Temporary`. Every public entry guards its work with
  `Context::mark` and `Context::restore`, preserving any caller-held retained
  storage on both success and error.
- **Work, output, cancellation, and deadlines.** Every comparison, merge step,
  bisection step, traversal step, and output byte charges `context`
  deterministically ([convention 8](../../conventions/public-api.md#8-determinism)
  and [convention 10](../../conventions/public-api.md#10-bounded-output)) and
  observes cancellation and deadlines without mutating caller inputs.

## Current deviations

None: the code and the tests follow every rule above.

## Evidence

The crate-internal unit tests in `src/real_sets/tests.rs` exercise:

- `endpoint_and_interval_storage_formulas_are_exact` and
  `relation_storage_formula_matches_parts`: exact storage formulas for
  `Endpoint`, `RealInterval`, `RealSet`, and `RealRelation`;
- `rational_between_separates_close_irrationals_and_rationals`: exact rational
  sample-point separation between overlapping irrational hulls and adjacent
  rational/irrational endpoints;
- `non_condition_term_rejected_with_syntax_fault`: rejection of non-condition
  terms with `FaultKind::Syntax`;
- `malformed_internal_interval_reports_internal_fault_not_panic`: invariant
  violations mapping to `FaultKind::Internal` without panicking.

The integration, property, fixture, and resource-bound tests in
`tests/real_sets.rs` exercise:

- `real_set_canonical_merge_and_boolean_operations`: construction, merging of
  adjacent closed/half-closed intervals, separation of open-open touching
  intervals, singleton `[a, a]` and degenerate empty intervals, order-invariant
  canonical forms, set union/intersection/difference/complement, membership,
  and deterministic display;
- `seeded_1000_real_set_de_morgan_and_idempotence`: 1,000 fixed-seed random
  `RealSet` pairs (including rational and irrational algebraic endpoints)
  verifying De Morgan's laws, idempotence, involution, and pointwise membership;
- `algebraic_endpoint_comparison_charges_work`: positive work growth and tight
  `max_work` rejection when comparing and combining sets with irrational
  algebraic endpoints;
- `seeded_1000_rational_inequalities_match_pointwise_oracle`: 1,000 fixed-seed
  random univariate rational inequalities across `<`, `<=`, `>`, `>=`, `==`,
  `!=` with repeated roots, removable holes, poles, and irrational critical
  points checked against an exact pointwise oracle;
- `relation_boolean_combinations_and_domain_intersection`: `RealRelation::and`,
  `or`, `not`, domain intersection, relative complement, removable-hole
  preservation, `VariableMismatch`, `UnknownSymbol`, and `DivisionByZero`;
- `transcendental_relations_return_unsolved_and_partial_with_residual`:
  `Completeness::Unsolved` for transcendental atoms,
  `Completeness::PartialWithResidual` for mixed boolean combinations,
  conservative empty-intersection residual retention, and `RealRelation`
  display output bounds;
- `invalid_interval_rejected_with_existing_fault_kind`: reversed finite
  endpoints (rational and irrational) and closed/reversed infinite endpoints
  failing with `FaultKind::InvalidInterval`;
- `real_relations_fixture_288_rows_match_expected`: full 288-row replay of
  `tests/fixtures/real_relations.tsv` verifying exact SHA-256, header line,
  `solutions`, `domain`, and `Completeness::Complete`;
- `real_sets_representative_inputs_exact_limits_and_one_below`,
  `real_sets_representative_inputs_cancelled_at_every_charge_point`, and
  `real_sets_deep_input_passes_on_2mib_stack`: exact/`-1` `max_work`,
  `max_nodes`, `max_storage_bytes`, and `max_output_bytes` bounds with non-zero
  retained storage sentinels, exhaustive `1..=K` cancellation rollback, and
  deeply nested boolean conditions and multi-interval sets on an explicit 2 MiB
  test thread stack;
- `ineq_and_real_relation_witness_completeness`: public `execute("ineq", ...)`
  and `solve_condition` witness tests covering `Completeness::Complete`,
  `Completeness::PartialWithResidual`, and `Completeness::Unsolved`.

The parser, command-entry, slice-replay, and random-request tests in
`tests/syntax.rs`, `tests/syntax_properties.rs`, `tests/command.rs`,
`tests/slices.rs`, `tests/random_requests.rs`, and `src/command/tests.rs`
exercise:

- `real_set_grammar_is_additive_and_accepts_all_constructors`,
  `real_set_grammar_rejects_invalid_syntax_and_endpoints`, and
  `real_set_parser_enforces_limits_cancellation_and_2mib_stack` in
  `tests/syntax.rs`, plus `seeded_1000_real_set_display_parse_roundtrip` and
  `seeded_2000_random_real_set_inputs_never_panic` in
  `tests/syntax_properties.rs`;
- `all_eleven_real_set_commands_positive_and_negative_cases`,
  `real_set_and_relation_value_kinds_display_and_roundtrip`,
  `rel_and_ineq_nested_frame_location`,
  `contains_membership_nested_frame_location`, and
  `real_sets_commands_representative_inputs_exact_limits_and_cancellation` in
  `tests/command.rs`;
- `real_sets_and_inequalities_slice_replays_19_rows_without_pending` in
  `tests/slices.rs` (19 CLI cases: 18 exact matches under the literal interval
  mapping table and 1 accounted unmappable closed-infinite-endpoint case);
- `random_requests_cover_rel_ops_and_contains_nested_frames` and
  `seeded_1000_random_real_set_requests_never_panic` in
  `tests/random_requests.rs`;
- `dispatch_table_value_kinds_fallback_and_api_lists_updated` and
  `the_dispatch_table_holds_all_ninety_eight_operations` in
  `src/command/tests.rs`.
