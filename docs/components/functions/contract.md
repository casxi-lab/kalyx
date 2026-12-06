# Function values

This contract states the function-value representation, registry-driven domain
accumulation, `piecewise` and formal-call domain scoping, and negative-exponent
witness removal under conditions in kalyx. It applies to `src/functions.rs` and
its submodules under `src/functions/`.

The [architecture](../../architecture.md#function-values) defines the
mathematical meaning of a function value $(t, C, S)$, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Limits and charges belong to the
[context](../context/contract.md), errors to
[errors and result states](../errors/contract.md), exact numbers to
[exact numbers](../numbers/contract.md), canonical terms and rank-7 conditions
to [the term core](../terms/contract.md), the input grammar to
[the parser](../syntax/contract.md), function domain slots to the
[function registry](../registry/contract.md), and explicit scopes to the
[assumption system](../assumptions/contract.md).

**Status.** Implemented in `src/functions.rs` and `src/functions/`, at tier A1
(tested with a written contract).

## Scope

- **Included.**
  - `FunctionValue` in `kalyx::functions` with constructors
    `FunctionValue::new`, `FunctionValue::parse`, and
    `FunctionValue::from_term`, zero-charge accessors `term`, `condition`, and
    `assumptions`, charged bounded `display`, charged structural `equals`, and
    `StorageCost`.
  - `remove_negative_exponents` in `kalyx::functions`.
  - Registry-driven call-domain accumulation across all eleven registered
    functions, bottom-up domain preservation across annihilated subexpressions,
    lazy/strict/`undefined`/equal-branch handling for `piecewise`, strong
    Kleene definedness for `and`/`or`, and formal `derivative`/`substitute`
    condition scoping.
  - Command entries `fexpr` and `simplify` in the command dispatch table
    (`src/command/dispatch.rs`), `Answer::FunctionValue`, and single-line
    `answer` serialization (`src/command/line.rs`, `Assumptions::format_scope`
    in `src/assumptions.rs`).
- **Excluded, with their owners.**
  - Scoped rewriting (`f-refine`) and assumption queries (`ask`, `f-ask`): the
    scoped rewriting and assumption-query components of release 0.2.
  - Simultaneous substitution and evaluation (`at`): the substitution and
    evaluation component of release 0.2.
  - Symbolic differentiation rules: the symbolic differentiation component of
    release 0.2.
  - Truncated power series and Laurent expansions: the Taylor series component
    of release 0.2.

## Interface

The module `kalyx::functions` exports:

- `FunctionValue`, deriving `Clone` and `Debug` with private fields
  ([convention 11](../../conventions/public-api.md#11-no-unchecked-constructors)),
  not `Send` (holding reference-counted `Term` handles), and implementing
  neither `PartialEq`, `Eq`, `PartialOrd`, `Ord`, nor `Hash`
  ([convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)):
  - `FunctionValue::new(term: Term, condition: Term, assumptions: Assumptions, context: &mut Context) -> Result<Self>`
  - `FunctionValue::parse(source: &str, assumptions: Assumptions, context: &mut Context) -> Result<Self>`
    ([convention 5](../../conventions/public-api.md#5-uniform-parse-signature))
  - `FunctionValue::from_term(term: &Term, assumptions: Assumptions, context: &mut Context) -> Result<Self>`
  - `term(&self) -> &Term` (zero charge)
  - `condition(&self) -> &Term` (zero charge)
  - `assumptions(&self) -> &Assumptions` (zero charge)
  - `display(&self, context: &mut Context) -> Result<String>`
    ([convention 10](../../conventions/public-api.md#10-bounded-output))
  - `equals(&self, other: &Self, context: &mut Context) -> Result<bool>`
  - `impl StorageCost for FunctionValue`
- `remove_negative_exponents(term: &Term, context: &mut Context) -> Result<(Term, Term)>`

Every fallible entry takes `context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last)). No
item of `kalyx::functions` is re-exported at the crate root, and the module
declares no public enums
([convention 3](../../conventions/public-api.md#3-extensible-enums-and-records)).
All operations are deterministic
([convention 8](../../conventions/public-api.md#8-determinism)) and hold no
global or thread-local state
([convention 9](../../conventions/public-api.md#9-no-global-state)).

## Requirements

### FEX-R01

**Representation, validation, premise scope, and storage cost.**
`FunctionValue::new(term, condition, assumptions, context)` validates that
`term` is a value term (`!term.is_condition()`) and `condition` is a condition
term (`condition.is_condition()`), rejecting mismatches with
`FaultKind::Syntax`. It charges one work unit, rejects a literal `false`
condition with `FaultKind::OutsideDomain`, and checks the three-part combined
storage against `LimitScope::Value`:

```math
\mathrm{storage}(t, C, S) = \mathrm{storage}(t) +_{\mathrm{sat}} \mathrm{storage}(C) +_{\mathrm{sat}} \mathrm{storage}(S)
```

`StorageCost::storage` on `FunctionValue` returns this same saturating sum.
The assumption scope $S$ is strictly the premise of the function value: none of
`new`, `parse`, `from_term`, or `remove_negative_exponents` reads `assumptions`.

### FEX-R02

**Registry-driven call domains and exact literal bounds.**
Domain accumulation dispatches exclusively through `registry::record(id)`
(locating `Operand` and `Degree` arguments by scanning
`record.roles[..record.arity]`) and `registry::items(id).domain` with an
exhaustive `match`. An empty registry domain slot fails with
`FaultKind::Internal`.

| Function | Registry `FunctionDomain` | Exact in-domain (`true`) | Exact out-of-domain (`false` -> `OutsideDomain`) | Symbolic condition |
| --- | --- | --- | --- | --- |
| `sin`, `cos`, `exp`, `sqrt`, `abs` | `Total` | all arguments | none | `true` |
| `log` | `Nonzero` | $q \ne 0$, $\pi$, $i$, $q\pi$, $qi$ ($q \ne 0$) | $0$, zero witness $0 \cdot \dots$ | `u != 0` |
| `tan` | `CosineNonzero` | $\cos u$ exact nonzero (e.g. $0$, $\pi$) | $\cos u$ exact zero (e.g. odd multiples of $\pi/2$) | `cos(u) != 0` |
| `atan` | `Real` | $q$, $\pi$, $q\pi$ | $i$, $qi$ ($q \ne 0$) | `is_real(u)` |
| `asin`, `acos` | `RealUnitInterval` | rational $-1 \le q \le 1$; $q\pi$ with $\lvert q \rvert \le 1/4$ | rational $\lvert q \rvert \gt 1$; $i$, $qi$ ($q \ne 0$); $q\pi$ with $\lvert q \rvert \ge 1/3$ | `and(u <= 1, u >= -1)` for $q\pi$ with $1/4 \lt \lvert q \rvert \lt 1/3$; `and(u <= 1, u >= -1, is_real(u))` otherwise |
| `rootn` | `PositiveDegree` | positive integer degree $n$ (e.g. `1`, `2`, `3`, `1 + 2`) | non-positive or non-integer rational, $\pi$, $i$, zero witness | `and(n >= 1, is_integer(n))` |

The `asin`/`acos` bounds on rational multiples $q\pi$ follow from the exact
inequality $3 \lt \pi \lt 4$: $\lvert q \rvert \ge 1/3$ implies
$\lvert q\pi \rvert \gt 1$, and $\lvert q \rvert \le 1/4$ implies
$\lvert q\pi \rvert \lt 1$.

In `FunctionValue::parse`, each call's domain condition is conjoined with its
argument conditions before the call term is passed to an enclosing sum,
product, or power, so annihilated subexpressions such as `0 * log(x)` and
`log(x) - log(x)` preserve `x != 0`. `FunctionValue::from_term` accumulates
call domains from an already-built `Term`; calls already collapsed away by bare
`Term` constructors are not recoverable from a bare `Term`.

### FEX-R03

**Branches of `piecewise` and strong Kleene connectives.**
In `FunctionValue::parse` and `FunctionValue::from_term`, `piecewise(c, a, b)`
evaluates `c` first:

- When `c` reduces to `true`, only `a` is evaluated (the unselected branch `b`
  is neither built nor charged), and the condition is $C_c \land C_a$. When `c`
  reduces to `false`, symmetrically only `b` is evaluated with condition
  $C_c \land C_b$.
- When `c` is undecided in `FunctionValue::parse`, bare or parenthesized
  `undefined` branches are handled directly:
  - `piecewise(c, undefined, undefined)` fails with `FaultKind::OutsideDomain`
    at the `piecewise` span.
  - `piecewise(c, a, undefined)` builds `a` strictly and yields `a` with
    condition $C_c \land c \land C_a$.
  - `piecewise(c, undefined, b)` builds `b` strictly and yields `b` with
    condition $C_c \land \lnot c \land C_b$.
  - Evaluating `undefined` in any other position fails with
    `FaultKind::OutsideDomain` at the `undefined` span.
- When `c` is undecided and neither branch is `undefined`, both branches are
  built strictly left to right (any error in either branch fails the whole
  build with its span), and the branch condition is
  $C_c \land ((c \land C_a) \lor (\lnot c \land C_b))$.
- When the two built branch terms are structurally equal (`a.equals(b)`), the
  `piecewise` collapses to `a` while conjoining the branch condition and `b != 0`
  for every strict negative-exponent base occurring in `c` when `c` is a
  comparison or property predicate optionally wrapped in leading `not`s (so
  `piecewise(1/x > 0, 1, 1)` collapses to `1` while retaining `x != 0`).
- For `and(c_1, ..., c_k)`, exact strong Kleene absorption to `false` yields
  definedness `true`; otherwise, when any child has a non-`true` condition, the
  condition is
  $\bigvee_i (\lnot c_i \land C_i) \lor \bigwedge_i C_i$. For `or`, absorption
  to `true` yields `true`, and otherwise
  $\bigvee_i (c_i \land C_i) \lor \bigwedge_i C_i$.

### FEX-R04

**Formal `derivative`, `substitute`, and `defined` scoping.**
- For `derivative(u, x, n)`: when `n == 0` reduces the derivative to `u`, the
  condition is $C_u \land C_n$. When $n \ge 1$ builds a formal `derivative`
  node, the condition is `defined(derivative(u, x, n))` conjoined with $C_n$
  (without conjoining $C_u$).
- For `substitute(u, x_1 = v_1, ..., x_k = v_k)`: the condition is
  `defined(substitute(u, ...))` conjoined with the RHS binding conditions
  $C_{v_1}, \dots, C_{v_k}$ (without leaking $C_u$ for bound variables).
- For `defined(u)`: the condition is `true`.
- If an erased `undefined` branch occurred inside the operand of a formal
  `derivative` ($n \ge 1$), the target of `substitute`, or the operand of
  `defined`, building fails with `FaultKind::OutsideDomain` rather than
  silently discarding the branch guard.
- Equal-branch `piecewise` collapse is deferred inside opaque formal operands
  (the operand of `derivative`, the target of `substitute`, and the operand of
  `defined`) so $D_c$ is not silently erased when the enclosing node keeps only
  its own `defined(...)` atom; when `derivative` has order `0`, the exposed
  `piecewise` still collapses in the final strict `remove_negative_exponents`
  pass while preserving its condition.

### FEX-R05

**Negative-exponent witness removal (`remove_negative_exponents`).**
`remove_negative_exponents(term, context)` rejects conditions with
`FaultKind::Syntax` and operates strictly through public `Term` accessors and
constructors:

- Strict positions are the root and operands of sums, products, powers,
  registered calls, and the condition of a strict `piecewise` when that
  condition is a comparison or property predicate under zero or more leading
  `not`s. Formal `derivative` and `substitute` calls are opaque atoms.
- Each region (the root and each branch of a strict `piecewise`) tracks
  cancelled candidate bases independently. At region completion, only
  non-constant bases in $\text{candidates} \setminus N_s(t^*)$ emit `b != 0`;
  uncancelled negative powers remain as written without redundant conditions,
  so `1/x` returns `(x^(-1), true)`.
- The three term-core witnesses are stripped in strict positions while
  recording their strict negative bases: zero products `0 * x^(-1) -> (0, x != 0)`,
  zero sum monomials, and power-zero one witnesses `(x^(-1))^0 -> (1, x != 0)`.
- Opposite-sign powers of equal bases in products merge by summing exponents
  (including sum content extraction so `(2*x + 2*y) / (x + y)` yields
  `(2, x + y != 0)`, and bounded multi-round re-merging when root lowering such
  as `sqrt(x)^3 * sqrt(x)^(-1) * x^(-1)` exposes new opposite-sign pairs).
- Double-negative powers `(b^(-j))^(-k)` peel to $b^{jk}$ with candidate bases
  recorded when $jk \le \min(\text{max\_exponent}, 2^{63} - 1)$, and remain
  unmerged when $jk$ exceeds that bound.
- At a `piecewise(c, a, e)` in a strict position, each branch is rewritten in
  its own region; equal rewritten branches collapse to `a*` with branch guard
  and strict condition negative-base guards, and distinct branches emit the
  branch guard only when at least one branch emitted a non-`true` condition.
- The operation is idempotent: running `remove_negative_exponents` on its own
  output term returns the same term with condition `true`.

`remove_negative_exponents`, `FunctionValue::parse`, and
`FunctionValue::from_term` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
leaving uncancelled negative powers in the term rather than duplicating their
nonzero conditions in $C$, for the $3 \lt \pi \lt 4$ cutoff on rational
multiples of $\pi$ in `asin`/`acos`, and for retaining the syntactic ordering
of canonical terms; these choices are fixed in this contract rather than chosen
by an explicit parameter.

### FEX-R06

**Iterative traversal and charged collection operations.**
Every traversal in `build_from_syntax`, `build_from_term`,
`strict_negative_bases`, and `remove_negative_exponents` runs iteratively over
an explicit heap stack with zero native recursion
([convention 15](../../conventions/public-api.md#15-depth)). Sorting,
deduplication, and set difference over `Term` lists use iterative bottom-up
merge sort and two-pointer scans charging `context` at every step and comparing
terms solely via `Term::compare`.

### FEX-R07

**Structural equality and bounded display.**
`FunctionValue::equals` charges one work unit up front, compares `term` and
`condition` via `Term::equals` (a structural check, like `Term::equals`, that
does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)),
checks equal assumption scope lengths, and charges `assumptions.len()` work
units (when non-zero) before comparing the canonical `Assumptions` maps.
`FunctionValue::display` delegates to `Term::display` (see [Display](#display)).

### FEX-R08

**Resource bounds, cancellation, error taxonomy, and panic-freedom.**
All operations honor `max_work`, `max_nodes`, `max_storage_bytes`, `max_depth`,
`max_exponent`, `max_integer_bits`, `max_input_bytes`, `max_output_bytes`,
cancellation, and deadlines. Errors from syntax building carry node byte spans
via `Error::with_default_span`. No production path panics; broken internal
invariants return `FaultKind::Internal`
([convention 12](../../conventions/public-api.md#12-no-panic)).

## Command interface

Two operations of the [command entry](../command/contract.md#the-dispatch-table)
belong to this component. Neither reads `Request::variable`, and a missing or
whitespace-only `input` fails with `Fault(Syntax)` at the end of `input` with
no fallback.

### `fexpr`

- **Signature.** `input` (required, read with `input`); optional non-repeatable
  table role `scope` (read with `scope_input`, defaulting to the empty
  `Assumptions` scope). Does not read `variable`.
- **Steps.** After command-entry steps 1–4:
  1. When the operand table is non-empty, step 6 checks the total bytes of
     `input` and `scope` against `max_input_bytes` (no span, no frame).
  2. Step 7 reads `input` (operand 0) into a syntax tree with `read_tree`
     (validating grammar, depth, nodes, unknown heads, arity, and duplicate
     bindings before reading `scope`), and then reads optional `scope` (operand
     `entry.index`) with `parse_scope`.
  3. Step 8 builds `FunctionValue` from the parsed syntax tree and `scope`
     (accumulating call and branch domains, handling `piecewise` and formal
     calls, and finishing with `remove_negative_exponents`) without consulting
     `scope`.
- **Result.** `Settled::Value(Answer::FunctionValue(FunctionValue))`, written
  as an eight-field `answer` line with `KIND = function-value`.
- **Errors.** `Syntax`, `DivisionByZero`, `NonIntegerExponent`, `Unsupported`,
  `OutsideDomain`, `ContradictoryAssumptions`, `ResourceLimit`, `Cancelled`,
  `DeadlineExceeded`, and `Internal`. Errors in `input` carry the entry frame
  `("fexpr", 0)`; errors in `scope` carry `("fexpr", entry.index)` with a byte
  span into the `scope` operand.

### `simplify`

- **Signature.** `input` (required, read with `input`); no table roles
  (`Signature::INPUT_ONLY`). Does not read `variable`.
- **Steps.** After command-entry steps 1–4, reads `input` (operand 0) with
  `parse`, performing term-core canonicalization only: negative-exponent
  witnesses are kept intact (`remove_negative_exponents` is not called) and no
  assumption scope is read.
- **Result.** `Settled::Value(Answer::Term(Term))`, written as a five-field
  `value` line.
- **Errors.** `Syntax`, `DivisionByZero`, `NonIntegerExponent`, `Unsupported`,
  `OutsideDomain`, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and
  `Internal`.

## Display

`FunctionValue::display(&self, context: &mut Context) -> Result<String>`
formats `self.term()` through `Term::display(context)`
([terms display](../terms/contract.md#display)), charging every output byte
against `max_output_bytes` and `max_work` before emitting any text so a limit
failure or cancellation returns no partial output
([convention 10](../../conventions/public-api.md#10-bounded-output)). The
output text is deterministic across runs and independent of sharing or
assumptions.

Through [`kalyx::command::serialize`](../command/contract.md#output-lines), an
`Answer::FunctionValue` writes an eight-field `answer` line:

```text
answer	INPUT_VERSION	CONTEXT_VERSION	SETTINGS_VERSION	function-value	TEXT	CONDITION	ASSUMPTIONS
```

- `KIND` is `function-value`.
- `TEXT` is `term().display(context)`.
- `CONDITION` is `condition().display(context)` (`true` when the condition is
  the truth literal `true`).
- `ASSUMPTIONS` is `-` when `assumptions().is_empty()`; otherwise
  `Assumptions::format_scope(context)` writes symbols in deterministic UTF-8
  byte order, mapping each symbol's six-class mask to its shortest canonical
  `Property::ALL`-ordered positive property list `<name>: <prop>` separated by
  `", "` (`scope_input` syntax).
- Every byte of every field, tab separator, and trailing line feed is charged
  through `Context::charge_output` before writing, so
  `context.output_used() == line.len() as u64` and any limit failure or
  cancellation yields no partial output.

## Evidence

| Requirement / section | Unit tests (`src/functions/tests.rs`) | Integration tests (`tests/functions.rs`, `tests/command.rs`, `tests/terms.rs`, `tests/slices.rs`, `tests/random_requests.rs`) |
| --- | --- | --- |
| `FEX-R01` | `asin_pi_rejected_in_both_parse_and_from_term` | `function_value_constructor_from_term_equals_display_and_storage`, `function_value_accumulates_call_and_formal_domain_conditions`, `eleven_functions_construct_via_library_and_fexpr` |
| `FEX-R02` | `call_domain_covers_all_eleven_registry_functions`, `asin_pi_rejected_in_both_parse_and_from_term`, `fexpr_calls_pass_through_term_call_constructor_and_registry` | `function_value_accumulates_call_and_formal_domain_conditions`, `function_value_library_domains_arity_and_syntax_ordering`, `function_value_representative_compound_expressions`, `eleven_functions_construct_via_library_and_fexpr`, `six_restricted_domain_functions_and_rootn_degree_negatives`, `five_total_domain_functions_have_negative_examples`, `fexpr_calls_pass_through_term_call_constructor_and_registry`, `parsed_sin_minus_i_equals_constructed_sin_neg_one_times_i` |
| `FEX-R03` | `strict_neg_base_conds_respects_connective_boundaries` | `strict_evaluation_and_lazy_piecewise_branches`, `function_value_representative_compound_expressions`, `deep_1000_level_condition_has_at_most_d_nested_frames` |
| `FEX-R04` | — | `function_value_accumulates_call_and_formal_domain_conditions`, `function_value_representative_compound_expressions`, `eval_handles_constants_calls_and_closed_formal_nodes_per_od_c19` |
| `FEX-R05` | `witness_helpers_handle_strict_positions_content_and_roots` | `explicit_negative_exponent_removal_preserves_term_constructor_canonical_form`, `simplify_normalizes_only_and_matches_release_0_1_canonical_form` |
| `FEX-R06` | `witness_helpers_handle_strict_positions_content_and_roots` | `deep_function_values_and_witness_removal_on_a_2_mib_stack`, `deep_1000_level_condition_has_at_most_d_nested_frames`, `deep_2mib_stack_and_seeded_10000_random_requests_never_panic` |
| `FEX-R07` / Display | — | `function_value_constructor_from_term_equals_display_and_storage`, `new_function_expression_value_kinds_display_and_roundtrip` (plus `compile_fail` doctests in `src/functions.rs`) |
| `FEX-R08` | — | `function_value_limits_cancellation_and_rollback`, `representative_fexpr_and_simplify_inputs_limits_and_cancellation`, `seeded_random_function_values_and_witness_removal_never_panic`, `deep_2mib_stack_and_seeded_10000_random_requests_never_panic` |
| Command interface & slice replay | `cr_counters_track_fexpr_calls_constants_and_registry_records`, `fexpr_calls_pass_through_term_call_constructor_and_registry` | `eleven_functions_construct_via_library_and_fexpr`, `six_restricted_domain_functions_and_rootn_degree_negatives`, `five_total_domain_functions_have_negative_examples`, `simplify_normalizes_only_and_matches_release_0_1_canonical_form`, `eval_handles_constants_calls_and_closed_formal_nodes_per_od_c19`, `new_commands_missing_or_bad_operands_do_not_fall_back`, `function_expressions_slice_replays_3814_rows_without_pending` |

## Current deviations

None: the code and the tests follow every rule above.
