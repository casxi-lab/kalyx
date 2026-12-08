# Real root isolation

This contract states exact real root isolation, closed-interval root counting,
interval refinement, and mathematical root comparison for univariate polynomials
over $\mathbb{Q}$ in kalyx. It applies to the module `src/real_roots.rs` and
its submodules in `src/real_roots/`.

The [architecture](../../architecture.md#later-foundations) places this
component among the later foundations of release 0.2, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. The limits and charges belong to the
[context](../context/contract.md), errors and result states to
[errors and result states](../errors/contract.md), shared completeness to
[shared result types](../shared-results/contract.md), exact integers and
rationals to [exact numbers](../numbers/contract.md), univariate polynomials to
[polynomials](../polynomials/contract.md), and square-free decomposition and
multimodular GCD to [rational univariate algebra](../algebra/contract.md).

**Status.** Implemented in `src/real_roots.rs` and `src/real_roots/` at tier
A1 (tested with a written contract), with command-entry integration and
single-line `answer` serialization in `kalyx::command` for `roots`,
`count-roots`, and `refine`.

## Scope

- **Included.**
  - Library types `RootCount`, `RealRoot`, and `RealRoots` in `kalyx::real_roots`.
  - Library operations `isolate_real_roots`, `count_real_roots`,
    `RealRoot::from_rational`, `RealRoot::compare`, `RealRoot::refine`,
    `RealRoots::refine`, `RealRoots::format_display`, and
    `RootCount::format_display`.
  - Primitive integer Sturm remainder sequences, homogeneous integer Horner
    sign evaluation, iterative Cauchy-bound bisection with exact dyadic midpoint
    deflation, and strict pairwise hull separation.
  - Command-entry `Answer::Roots` and `Answer::RootCount` variants,
    single-line `answer` display grammars (`roots`, `root-count`), and
    command dispatch for `roots`, `count-roots`, and `refine` in
    [the command entry](../command/contract.md).
- **Excluded, with their owners.**
  - Real algebraic number field arithmetic ($\mathbb{Q}(\alpha)$) and canonical
    radical/algebraic literal embeddings: the real algebraic numbers component
    of release 0.2.
  - Real sets and interval arithmetic (`RealSet`, `Icc`, `Ioo`, `ineq`): the
    real sets and inequalities component of release 0.2.

## Interface

The module `kalyx::real_roots` exports:

- `RootCount`, deriving `Clone`, `Copy`, `Debug`, `PartialEq`, and `Eq`, with:
  - `distinct(&self) -> usize`
  - `with_multiplicity(&self) -> usize`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `RealRoot`, deriving `Clone` and `Debug` (without `PartialEq` or `Eq`, per
  [convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)),
  with:
  - `rational(&self) -> Option<&Rational>`
  - `defining_polynomial(&self) -> Option<&Polynomial<Rationals>>`
  - `interval(&self) -> (&Rational, &Rational)`
  - `multiplicity(&self) -> u64`
  - `refine(&self, max_width: &Rational, context: &mut Context) -> Result<Self>`
  - `from_rational(value: &Rational, context: &mut Context) -> Result<Self>`
  - `compare(&self, other: &Self, context: &mut Context) -> Result<Ordering>`
- `RealRoots`, deriving `Clone` and `Debug` (without `PartialEq` or `Eq`),
  with:
  - `variable(&self) -> &str`
  - `roots(&self) -> &[RealRoot]`
  - `count(&self) -> RootCount`
  - `completeness(&self) -> Completeness`
  - `storage(&self) -> Storage`
  - `refine(&self, max_width: &Rational, context: &mut Context) -> Result<Self>`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `isolate_real_roots(ring: &PolynomialRing<Rationals>, polynomial: &Polynomial<Rationals>, context: &mut Context) -> Result<RealRoots>`
- `count_real_roots(polynomial: &Polynomial<Rationals>, lower: Option<&Rational>, upper: Option<&Rational>, context: &mut Context) -> Result<RootCount>`

Every public function and fallible method takes `context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last)). All
record fields remain private
([convention 11](../../conventions/public-api.md#11-no-unchecked-constructors)).
No item of `kalyx::real_roots` is re-exported at the crate root.

## Operations

### RLR-R01

**Domain, square-free decomposition, and failure mapping.** Both
`isolate_real_roots` and `count_real_roots` reject the identically zero
polynomial with `FaultKind::OutsideDomain` (including point intervals
`[a, a]`). Nonzero constant polynomials produce an empty `RealRoots` with
`Completeness::Complete` or `RootCount { distinct: 0, with_multiplicity: 0 }`.
Positive-degree polynomials decompose into monic square-free components via
`kalyx::algebra::yun_squarefree`, preserving the positive multiplicity of each
component. Broken internal invariants map to `FaultKind::Internal` rather than
panicking ([convention 12](../../conventions/public-api.md#12-no-panic)), while
any legitimate algorithmic give-up maps to `Settled::State(MathState::NotApplicable)`
([convention 2](../../conventions/public-api.md#2-errors-separate-from-result-states)).

### RLR-R02

**Ordering and root representation (`isolate_real_roots`).** `isolate_real_roots`
returns all distinct real roots in strictly increasing mathematical order with
pairwise strictly disjoint hulls (`upper_i < lower_{i+1}`) and
`Completeness::Complete`. Roots from degree-1 square-free components and exact
dyadic midpoints hit during bisection (which deflate the component by `(x - mid)`
before continuing) are represented as exact rational point intervals `[r, r]`
with `defining_polynomial() == None`. Remaining roots are represented as strict
open intervals `(lower, upper)` (`lower < upper`, neither endpoint a root) with
a monic square-free defining polynomial of degree at least `2`.
`isolate_real_roots` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
this ordering and representation choice: it is stated only in documentation and
is not named in the result.

### RLR-R03

**Closed-interval root counting (`count_real_roots`).** `count_real_roots`
counts distinct and multiplicity-weighted roots in the closed interval
`[lower, upper]`, where equal endpoints `[a, a]` count the root at `a` when
`polynomial(a) == 0`, `lower == None` denotes $-\infty$, and `upper == None`
denotes $+\infty$. When both bounds are present and `lower > upper`,
`count_real_roots` fails with `FaultKind::InvalidInterval`. `count_real_roots`
does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
closed-endpoint inclusion and bound omission.

### RLR-R04

**Interval refinement (`RealRoot::refine` and `RealRoots::refine`).**
Refinement requires `max_width > 0` and fails with `FaultKind::InvalidInterval`
when `max_width <= 0`. Receivers and `max_width` are re-validated against
`context` before work. Rational point roots `[r, r]` remain unchanged.
Open-interval roots whose width already satisfies `upper - lower <= max_width`
pass without shrinking; otherwise iterative bisection narrows `(lower, upper)`
until `upper - lower <= max_width`, caching the left-endpoint sign locally and
promoting any exact midpoint hit to `[mid, mid]`. Failure or cancellation
leaves `&self` and `context.retained()` unchanged. Refinement does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
the inclusive width bound `<= max_width` and preservation of point roots.

### RLR-R05

**Embedding and mathematical comparison (`RealRoot::from_rational` and
`RealRoot::compare`).** `RealRoot::from_rational` validates `value` against
`max_integer_bits` and `Value` storage and embeds `[value, value]` with
multiplicity `1`. `RealRoot::compare` defines a mathematical total order over
roots that is independent of multiplicity, defining-polynomial variable name,
and interval width: disjoint intervals decide immediately by endpoint comparison,
rational points inside an open interval decide by sign evaluation, and
overlapping open intervals test equivalence via shared polynomial Sturm counting
or `multimodular_gcd` Sturm counting before iteratively bisecting until
separated.

### RLR-R06

**Primitive integer Sturm sequences and iterative execution.** For every
component of degree at least `2`, `Sturm` converts the polynomial to primitive
integer form using a strictly positive scale factor (`lcm_den / content > 0`) so
all signs are preserved, computes each remainder using strictly positive leading
multipliers `|lc(b)| > 0`, and normalizes remainders by `-rem / content` with
strictly positive `content = gcd > 0`. Point signs are evaluated by homogeneous
exact integer Horner evaluation. All algorithms are strictly iterative without
native call-stack recursion ([convention 15](../../conventions/public-api.md#15-depth)).

## Display

Two answer value kinds (`roots` and `root-count`) are serialized as 8-field
`answer` lines by `kalyx::command::serialize`, with condition `-` and
assumptions `-`, as [the output lines](../../semantics.md#output-lines) state:

- **`roots`** (`RealRoots::format_display`): single-line printable ASCII
  ```text
  roots-text   = "[]"
               | root-entry , { "; " , root-entry } ;
  root-entry   = rational-text , "; multiplicity: " , multiplicity
               | "root(" , poly-text , ", (" , rational-text , ", " , rational-text , ")); multiplicity: " , multiplicity ;
  ```
  where empty `roots` produces `"[]"`, an exact rational root `[r, r]`
  (`defining_polynomial() == None`) writes `<rational>; multiplicity: <N>`,
  and an open-interval root `(l, u)` with defining polynomial `p` writes
  `root(<poly>, (<lower>, <upper>)); multiplicity: <N>`, formatting `<poly>` via
  `PolynomialRing::new(Rationals, self.variable(), context)?.to_term(p, context)?.display(context)?`
  and each rational via `Term::number(..., context)?.display(context)?`.
- **`root-count`** (`RootCount::format_display`): single-line printable ASCII
  ```text
  root-count-text = "distinct: " , count , "; with multiplicity: " , count ;
  ```

Every delimiter, label, parenthesis, and decimal count or multiplicity is
charged to `context` via `Context::charge_output` before being appended, and
each polynomial or rational segment charges its own bytes through
`Term::display`, so `Context::output_used()` equals the exact byte count
written. Exceeding `max_output_bytes` or `max_work`, or hitting cancellation or
a deadline, fails and returns no partial output
([convention 10](../../conventions/public-api.md#10-bounded-output)).

## Command interface

Each operation is registered in the single dispatch table of
[the dispatch table](../command/contract.md#the-dispatch-table) and follows
[the request and its order](../command/contract.md#the-request-and-its-order):

| Operation | Signature | Result |
| --- | --- | --- |
| `roots` | `input`; no table roles; `variable` | `Answer::Roots` (`answer` line, kind `roots`) |
| `count-roots` | `input`; optional roles `lower` and `upper` (start symbol `input`, defaulting to $-\infty$ and $+\infty$); `variable` | `Answer::RootCount` (`answer` line, kind `root-count`) |
| `refine` | `input`; required role `width` (start symbol `input`); `variable` | `Answer::Roots` (`answer` line, kind `roots`) |

- **Step order and errors.** After checking settings, operation name, operand
  table entries, and required roles (`width` for `refine`), `execute` validates
  `variable` via `PolynomialRing::new(Rationals, &request.variable, context)`
  (reporting `Syntax`, `Unsupported`, or variable-charge resource/interrupt
  failures without a span or cause frame), checks `max_input_bytes` across all
  operands when the table is nonempty, parses `input` (operand `0`, attaching
  `CauseFrame::new(operation, 0)`) and any present role operands in signature
  order (`lower` then `upper` for `count-roots`; `width` for `refine`, attaching
  `CauseFrame::new(operation, k)` on parse failure), expands `input` in the ring
  (attaching `CauseFrame::new(operation, 0)` on `UnknownSymbol`, `NotPolynomial`,
  or resource/interrupt failures), extracts rational values from role operands
  (`lower`/`upper`/`width`, failing with `FaultKind::UnknownSymbol` and
  `CauseFrame::new(operation, k)` when a role term holds a symbol), and runs
  `isolate_real_roots`, `count_real_roots`, or `isolate_real_roots` followed by
  `RealRoots::refine` (attaching `CauseFrame::new(operation, 0)` on failure,
  including `OutsideDomain` for zero polynomials and `InvalidInterval` for
  `lower > upper` or `width <= 0`).
- **Omitted bounds in `count-roots`.** Omitting `lower` defaults the lower
  endpoint to $-\infty$, and omitting `upper` defaults the upper endpoint to
  $+\infty$. Command-entry inputs accept only finite rational expressions in
  `lower` and `upper`.

## Semantics

- **Non-uniqueness of open defining polynomials.** Because isolation decomposes
  only to square-free factors via `yun_squarefree`, an open-interval root's
  `defining_polynomial()` is guaranteed to be monic, square-free, and of degree
  at least `2`, and to have a unique root inside `(lower, upper)`; it is not
  required to be irreducible over $\mathbb{Q}$.
- **Cauchy enclosure.** Every component of degree at least `2` starts from a
  power-of-two Cauchy enclosure `(-B, B)` where every real root lies strictly
  inside `(-B, B)`, so initial endpoints are never roots.
- **Pairwise hull separation.** After isolating all square-free components,
  roots are ordered by mathematical comparison and overlapping or touching hulls
  (`upper_i >= lower_{i+1}`) are narrowed iteratively until every adjacent pair
  satisfies `upper_i < lower_{i+1}`.

## Resource bounds

- **Integer bit bounds (`LimitField::IntegerBits`).** Input coefficients,
  interval bounds, refinement widths, Cauchy power-of-two bounds, Sturm
  products, additions, divisions, GCD reductions, and homogeneous Horner powers
  and sums pre-check `max_integer_bits` before growing integers.
- **Degree and multiplicity bounds (`LimitField::Exponent`).** Polynomial degrees
  are checked against `max_exponent` (capped by `i64::MAX`).
- **Storage bounds (`LimitField::Nodes`, `LimitField::StorageBytes`).**
  Constructed values (`RealRoot`, `RealRoots`, `RootCount`) and checked inputs
  (including interval bounds and `max_width`) are admitted at
  `LimitScope::Value`: `RealRoots::storage()` is `1` node plus `variable.len()`
  bytes plus the sum of `RealRoot::storage()` (`1` header node, endpoint
  storage, multiplicity byte cost, and any defining-polynomial storage) over its
  roots. Temporary Sturm remainder sequences and isolation worklists check
  accumulated storage at `LimitScope::Temporary`.
- **Work, cancellation, and deadlines.** Every Sturm construction, variation,
  Horner step, bisection step, and comparison step charges `context` and polls
  cancellation and deadlines deterministically
  ([convention 8](../../conventions/public-api.md#8-determinism)).

## Current deviations

None: the code and the tests follow every rule above.

## Evidence

The crate-internal unit tests in `src/real_roots/tests.rs` exercise:

- `internal_self_check_failure_maps_to_fault_internal`: invariant violations map
  to `FaultKind::Internal` without panicking.
- `legitimate_method_giveup_maps_to_settled_not_applicable`: legitimate method
  give-up maps through `settle` to `Settled::State(MathState::NotApplicable)`.
- `roots_passes_through_completeness_and_yun_squarefree`: calls through
  `isolate_real_roots` and `count_real_roots` increment the `yun_squarefree`
  test counter and return `Completeness::Complete`.
- `infinity_signs_and_homogeneous_horner_match_exact_values` and
  `integer_power_prechecks_max_integer_bits_before_growth`: sign evaluation at
  $\pm\infty$, zero, fractional points, and bit-limit pre-checks.
- `sturm_preserves_negative_leading_sign_and_counts_closed_endpoints`,
  `isolate_handles_midpoint_deflation_and_separates_touching_hulls`,
  `compare_handles_shared_roots_across_different_squarefree_polynomials`,
  `refine_promotes_dyadic_midpoint_and_leaves_already_satisfied_unchanged`, and
  `sturm_rejects_coefficient_growth_before_panicking`: core algorithm invariants
  and resource pre-checks.

The integration and property tests in `tests/real_roots.rs` exercise:

- `isolated_roots_are_disjoint_unique_and_bracket_exact_roots`: 1,000
  fixed-seed random polynomials over $\mathbb{Q}[x]$ verified for strictly
  increasing order, pairwise disjoint hulls, zero evaluation of rational roots,
  open-interval defining-polynomial invariants, and agreement with an
  independent dense rational Sturm oracle.
- `root_multiplicities_match_yun_squarefree_decomposition`: multiplicity
  agreement with `kalyx::algebra::yun_squarefree` and exact `[r, r]`
  normalization for degree-1 factors and exact dyadic midpoint hits.
- `count_real_roots_matches_independent_sign_variation_count`: `distinct` and
  `with_multiplicity` counts across unbounded, half-unbounded, closed, and point
  intervals against an independent sign-variation oracle.
- `refine_shrinks_intervals_within_requested_width_bound`: `RealRoots::refine`,
  `RealRoot::refine`, `RealRoot::from_rational`, and `RealRoot::compare` across
  multiple widths, rational point preservation, and cross-multiplicity
  comparison.
- `endpoint_comparisons_use_corrected_rational_compare`: large-bit rational
  endpoint and root comparisons near `max_integer_bits` without spurious
  subtraction overflow.
- `zero_polynomial_reports_outside_domain_for_roots_and_counts`: zero
  polynomial rejection with `FaultKind::OutsideDomain` for
  `isolate_real_roots` and `count_real_roots` (including `[1, 1]`).
- `invalid_interval_reports_for_reversed_bounds_and_nonpositive_width`:
  reversed count bounds and non-positive refinement widths returning
  `FaultKind::InvalidInterval`.
- `real_roots_fixture_192_rows_match_expected`: full 192-row replay of
  `tests/fixtures/real-roots.tsv` verifying root counts, multiplicities, exact
  radical/rational containment, refinement, and closed-interval counts.
- `root_count_work_fixture_2_rows_match_expected`: 2-row replay of
  `tests/fixtures/root-count-work.tsv` (`legendre-128` on `[-1, 1]` and
  `chebyshev-u-128` on `[0, 0]`) under explicit work and bit limits, together
  with tight `max_integer_bits` pre-check rejection before growth.
- `representative_real_roots_inputs_succeed_at_exact_limits_and_fail_one_below`:
  exact-limit success and one-below `ResourceLimit` verification across
  representative `roots`, `count-roots` (including `legendre-128` and
  `chebyshev-u-128`), and `refine` requests, together with tight
  `max_integer_bits = 64` Sturm coefficient-growth pre-checks through
  `execute`.
- `cancellation_at_every_charge_point_of_real_roots_commands`: immediate and
  step-by-step cancellation injection across execution and serialization
  (exhaustive at every charge point for representative `roots`, `count-roots`,
  and `refine` inputs, and deterministic head/strided/tail execution plus
  exhaustive serialization points for `legendre-128` and `chebyshev-u-128`).

The command-entry, display, round-trip, slice, random-request, and invariant
tests in `tests/command.rs`, `tests/slices.rs`, `tests/random_requests.rs`,
`tests/root_names.rs`, and `src/command/tests.rs` exercise:

- `command_entry_positive_examples_for_roots_count_roots_and_refine` and
  `command_entry_negative_examples_for_roots_count_roots_and_refine` in
  `tests/command.rs`: `roots`, `count-roots` (with bounded, point, omitted
  `lower`/`upper`, and unbounded roles), and `refine` through `execute` and
  `serialize` for positive results and error attribution (`Syntax`,
  `Unsupported`, `UnknownSymbol`, `NotPolynomial`, `NonIntegerExponent`,
  `OutsideDomain`, and `InvalidInterval`);
- `roots_and_root_count_display_deterministically_and_charge_output_bytes` and
  `roots_and_root_count_display_grammar_parses_back`: deterministic display,
  cumulative `charge_output` accounting, exact `max_output_bytes` limits,
  cancellation with no partial output, and display-grammar round-trip parsing;
- `real_roots_slice_replays_12_cli_cases_without_pending` in `tests/slices.rs`:
  full `real_roots` slice replay over `vectors/cli_cases.tsv` (11 compared
  cases with zero differences plus 1 CLI usage error);
- `seeded_random_real_roots_requests_never_panic` in `tests/random_requests.rs`:
  1,000 fixed-seed random requests across `roots`, `count-roots`, and `refine`
  verifying zero panics, listed outcomes, deterministic execution and
  serialization, nested-frame bounds, and bounded fallback lines;
- `value_kinds_public_enums_root_names_and_completeness_checks_pass` and
  `the_dispatch_table_holds_all_twenty_eight_operations` in `src/command/tests.rs`,
  along with `the_crate_root_has_exactly_the_listed_public_names` and
  `every_public_enum_is_listed_and_non_exhaustive_but_the_exceptions` in
  `tests/root_names.rs`.
