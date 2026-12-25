# Assumption system

This contract states explicit assumption scopes, symbol properties, and
iterative property inference over canonical terms in kalyx. It applies to
`src/assumptions.rs` and its submodules under `src/assumptions/`.

The [architecture](../../architecture.md#later-foundations) places this
component among the later foundations of release 0.2, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Limits and charges belong to the
[context](../context/contract.md), errors and `ContradictoryAssumptions` to
[errors and result states](../errors/contract.md), decision truth and evidence
to [shared result types](../shared-results/contract.md), symbol validation and
term structure to [the term core](../terms/contract.md), and registered
function inference slots to the [function registry](../registry/contract.md).

**Status.** Implemented in `src/assumptions.rs` and `src/assumptions/`, at tier
A1 (tested with a written contract; no A3 upgrade). Its first production caller
is the local normalization and assumption queries of function expressions in
release 0.2. Current deviations: None.

## Interface

The module `kalyx::assumptions` exports:

- `Property`, a `#[non_exhaustive]` enum deriving `Clone`, `Copy`, `Debug`,
  `PartialEq`, `Eq`, and `Hash`, with:
  - variants `Complex`, `Real`, `Integer`, `Positive`, `Negative`,
    `Nonnegative`, `Nonpositive`, `Zero`, and `Nonzero`;
  - `pub const ALL: [Property; 9]` listing all nine variants in that order;
  - `Display` formatting each variant to its exact lowercase ASCII keyword;
  - `FromStr` (with `type Err = Error`) accepting only those exact nine
    lowercase ASCII keywords and rejecting any other input with
    `FaultKind::Syntax` and no span;
- `Assumptions`, deriving `Clone`, `Debug`, `Default`, `PartialEq`, and `Eq`,
  with private fields
  ([convention 11](../../conventions/public-api.md#11-no-unchecked-constructors))
  and:
  - `Assumptions::new() -> Self`
  - `is_empty(&self) -> bool`
  - `len(&self) -> usize`
  - `contains_symbol(&self, name: &str) -> bool`
  - `StorageCost` implementation (`storage(&self) -> Storage`)
  - `with(&self, name: &str, property: Property, holds: bool, context: &mut Context) -> Result<Self>`
  - `merge(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `ask_symbol(&self, name: &str, property: Property, context: &mut Context) -> Result<(Truth, Evidence)>`
  - `query(&self, term: &Term, property: Property, context: &mut Context) -> Result<(Truth, Evidence)>`

Every fallible method takes `context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last)).
No item of `kalyx::assumptions` is re-exported at the crate root
([convention 3](../../conventions/public-api.md#3-extensible-enums-and-records)).

## Rules

### Six-class partition and properties

The domain $\mathbb{C}$ is partitioned into six disjoint witness classes,
represented as bit positions of a `u8` mask with `ALL = 63` (`0b111111`):

| Witness class | Bit | Mask | Meaning |
| --- | --- | --- | --- |
| `zero` | 0 | `1` | $\{0\}$ |
| `pos_int` | 1 | `2` | $\mathbb{Z}_{>0}$ |
| `neg_int` | 2 | `4` | $\mathbb{Z}_{<0}$ |
| `pos_nonint_real` | 3 | `8` | $\mathbb{R}_{>0} \setminus \mathbb{Z}$ |
| `neg_nonint_real` | 4 | `16` | $\mathbb{R}_{<0} \setminus \mathbb{Z}$ |
| `nonreal_complex` | 5 | `32` | $\mathbb{C} \setminus \mathbb{R}$ |

Each `Property` variant denotes an exact union of these six witness classes:

| Variant | Keyword | Decimal mask | Binary mask | Witness classes |
| --- | --- | --- | --- | --- |
| `Complex` | `complex` | `63` | `0b111111` | `zero`, `pos_int`, `neg_int`, `pos_nonint_real`, `neg_nonint_real`, `nonreal_complex` |
| `Real` | `real` | `31` | `0b011111` | `zero`, `pos_int`, `neg_int`, `pos_nonint_real`, `neg_nonint_real` |
| `Integer` | `integer` | `7` | `0b000111` | `zero`, `pos_int`, `neg_int` |
| `Positive` | `positive` | `10` | `0b001010` | `pos_int`, `pos_nonint_real` |
| `Negative` | `negative` | `20` | `0b010100` | `neg_int`, `neg_nonint_real` |
| `Nonnegative` | `nonnegative` | `11` | `0b001011` | `zero`, `pos_int`, `pos_nonint_real` |
| `Nonpositive` | `nonpositive` | `21` | `0b010101` | `zero`, `neg_int`, `neg_nonint_real` |
| `Zero` | `zero` | `1` | `0b000001` | `zero` |
| `Nonzero` | `nonzero` | `62` | `0b111110` | `pos_int`, `neg_int`, `pos_nonint_real`, `neg_nonint_real`, `nonreal_complex` |

### Explicit scopes, determinism, and canonical representation

- **No global state.** `Assumptions` is an explicit immutable value; there is
  no global or thread-local assumption store
  ([convention 9](../../conventions/public-api.md#9-no-global-state)).
- **Deterministic ordered storage.** Constraints are stored in a
  `BTreeMap<String, u8>` ordered by symbol name
  ([convention 8](../../conventions/public-api.md#8-determinism)).
- **Canonical representation.** Unconstrained symbols (`mask == 63`) are
  omitted from the map, and every stored entry satisfies $1 \le \text{mask} < 63$;
  only 26 of these masks are constructible, the non-empty intersections of the
  nine property masks and of their complements other than 63.
  Therefore structural equality agrees with logical equivalence over the
  six-class model
  ([convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)).
- **Name validation.** `Assumptions::with` and `Assumptions::ask_symbol`
  validate `name` via `term::check_name`:
  - reserved constant/sentinel names (`pi`, `i`, and `undefined`) fail with
    `FaultKind::Unsupported` and span `0..name.len()`;
  - invalid symbol syntax fails with `FaultKind::Syntax` and the span of the
    first offending character (or `0..0` for an empty string).
- **Narrowing and contradictions.**
  - `Assumptions::with` intersects the current mask for `name` with
    `property.mask()` when `holds == true`, or `63 ^ property.mask()` when
    `holds == false`.
  - `Assumptions::merge` performs a deterministic sorted two-pointer merge of
    two scopes, intersecting masks per symbol; `merge` is commutative and
    associative.
  - Whenever an intersection produces `0`, the operation fails with
    `FaultKind::ContradictoryAssumptions` (`ErrorClass::Input`, no span).

### Text of a scope

`Assumptions::format_scope`, crate-internal, writes a scope in the
[grammar of scopes](../syntax/contract.md#grammar-of-scopes). The assumptions
column of an [output line](../../semantics.md#output-lines) is this text for a
scope with facts, and `parse_scope` reads it back as an equal scope, under
limits that admit it. A scope without facts, such as that of `x: complex`, has
the empty text, which `parse_scope` does not read, and its column is `-`. The
display of a value of the kind `assumption-scope` is the same text, and `-` for
a scope without facts, which the input of `assume` and the role `scope` of
`assumptions` and of `approx`
[read back](../session/contract.md#bound-names-in-operands) as the empty scope.

- **Literals of a mask.** `Assumptions::mask_basis`, crate-internal, gives each
  of the 26 constructible masks one or two literals, properties that hold or do
  not hold, whose intersection is exactly the mask. 14 masks need only
  properties that hold, and 12 need one or two that do not:

  | Mask | Text for `x` | Mask | Text for `x` |
  | --- | --- | --- | --- |
  | `1` | `x: zero` | `2` | `x: integer, x: positive` |
  | `3` | `x: integer, x: nonnegative` | `4` | `x: integer, x: negative` |
  | `5` | `x: integer, x: nonpositive` | `6` | `x: integer, x: nonzero` |
  | `7` | `x: integer` | `8` | `x: positive, x: !integer` |
  | `10` | `x: positive` | `11` | `x: nonnegative` |
  | `16` | `x: negative, x: !integer` | `20` | `x: negative` |
  | `21` | `x: nonpositive` | `24` | `x: real, x: !integer` |
  | `30` | `x: real, x: nonzero` | `31` | `x: real` |
  | `32` | `x: !real` | `33` | `x: !positive, x: !negative` |
  | `40` | `x: !integer, x: !negative` | `42` | `x: !nonpositive` |
  | `43` | `x: !negative` | `48` | `x: !integer, x: !positive` |
  | `52` | `x: !nonnegative` | `53` | `x: !positive` |
  | `56` | `x: !integer` | `62` | `x: nonzero` |

- **Order.** The symbols come in the order of storage, the bytes of their names.
  Each literal is a fact of its own, `name: property` or `name: !property`,
  never joined with `&`. The literals of a symbol without a `!` come before
  those with one, and each of the two sorts in the order of `Property::ALL`.
  `, ` separates the facts.
- **Charges and errors.** Every byte is charged through `Context::charge_output`
  before it is written, so a failure of `max_output_bytes` or `max_work`,
  cancellation and the deadline leave no partial text. `Fault(Internal)` is
  possible only for a mask that no scope holds, which breaks an invariant.

### Storage cost and work charging

- **Storage formula.** For an `Assumptions` value with `len` constrained
  symbols, `StorageCost::storage` reports:
  - `nodes = len + 1` (saturating at `u64::MAX`)
  - `bytes = 8 + sum(name.len() + 1)` over stored symbol names (saturating at
    `u64::MAX`)
- **Storage formula of a query answer.** The answer of a query stored as a value
  (`query`, `0x0A`) costs $(1, 1)$, which covers its truth value and evidence, plus
  the cost of its condition when it has one, plus that of its scope; `QueryAnswer`
  implements `StorageCost` with this formula.
- **Work and storage checks.**
  - `Assumptions::with` charges `1 + name.len()` work units before name
    validation, checks consistency, and validates the candidate `Storage`
    against `LimitScope::Value` via `Context::check_storage` before allocating
    or cloning the updated map.
  - `Assumptions::merge` charges `1` work unit for header work and `1` work
    unit per distinct symbol visited in sorted order, checks consistency, and
    validates the resulting `Storage` against `LimitScope::Value` via
    `Context::check_storage`.
  - `Assumptions::ask_symbol` charges `1 + name.len()` work units before name
    validation.
  - `Assumptions::query` charges `1` work unit per visited `Term` node during
    traversal.
- **Atomicity on failure or cancellation.** Any error, resource-limit failure,
  deadline expiry, or cancellation leaves all input values and
  `Context::retained()` unchanged.

### Queries and term inference

- **Decision rule.** Given a six-class possibility mask $m$ and target
  property mask $t$:
  - if $m \mathbin{\&} t = 0$, the answer is `(Truth::False, Evidence::Refuted)`;
  - else if $m \mathbin{\&} \lnot t = 0$, the answer is
    `(Truth::True, Evidence::Proved)`;
  - otherwise, the answer is `(Truth::Unknown, Evidence::Unknown)`.
- **No numerical evidence.** Assumption queries never produce or upgrade
  `Evidence::NumericEvidence`, and `evidence.truth() == truth` holds for every
  returned pair.
- **Iterative traversal.** `Assumptions::query` evaluates `Term` trees
  post-order using an explicit heap-allocated stack without native recursion
  ([convention 15](../../conventions/public-api.md#15-depth)).
- **Node evaluation rules.**
  - `TermKind::Number`: singleton mask among `{1, 2, 4, 8, 16}` matching sign
    and integrality.
  - `TermKind::Constant`: `8` (`pos_nonint_real`) for `pi`, `32`
    (`nonreal_complex`) for `i` and for any rank-1 complex algebraic constant
    (every canonical complex algebraic constant is strictly non-real,
    $\mathrm{Im} \ne 0$), and `24` (`8 | 16`,
    `pos_nonint_real | neg_nonint_real`) for any rank-1 real algebraic constant
    (every canonical real algebraic constant has degree $\ge 3$, so it is
    nonzero, real and non-integer).
  - `TermKind::Symbol`: the symbol's mask in `self` (`63` if unconstrained).
  - `TermKind::Power`: exact integer-exponent rules preserving zero (for
    positive exponents), unit `1` (for exponent `0`), realness, integrality,
    non-zero status, and parity/sign constraints.
  - `TermKind::Product` and `TermKind::Sum`: group combination preserving
    integrality, realness, non-zero status, real sign rules, and single-imaginary
    non-real detection ($a + b i$ with real $a$ and nonzero real $b$).
  - `TermKind::Call`: registered calls dispatch exclusively through
    `registry::items(id).inference` (without any duplicate function table);
    `Formal` calls (such as `piecewise`, `derivative`, and `substitute`) and
    unregistered call heads yield `63` (`ALL_CLASSES`) immediately without
    traversing their children (so conditions or bound variables inside formal
    calls are not entered as value expressions);
  - `TermKind::Condition`: rejected with `FaultKind::Syntax` (a condition has
    no value property);

| Function | Registry slot | Domain label | Inference rule |
| --- | --- | --- | --- |
| `sin` | `RealOnReals` | `Total` | If `arg_mask & !31 == 0`, `31` (`Real`); otherwise `63` (`Complex`) |
| `cos` | `RealOnReals` | `Total` | If `arg_mask & !31 == 0`, `31` (`Real`); otherwise `63` (`Complex`) |
| `tan` | `RealOnReals` | `CosineNonzero` | If `arg_mask & !31 == 0`, `31` (`Real`); otherwise `63` (`Complex`) |
| `asin` | `RealValued` | `RealUnitInterval` | `31` (`Real`) across the domain |
| `acos` | `RealValued` | `RealUnitInterval` | `31` (`Real`) across the domain |
| `atan` | `RealValued` | `Real` | `31` (`Real`) across the domain |
| `exp` | `Exponential` | `Total` | If `arg_mask & !31 == 0`, `10` (`Positive`); otherwise `62` (`Nonzero`) |
| `log` | `Logarithm` | `Nonzero` | If `arg_mask & !10 == 0`, `31` (`Real`); otherwise `63` (`Complex`) |
| `sqrt` | `Root` | `Total` | Negative real (`!20`) -> `32`; positive (`!10`) -> `10`; nonnegative (`!11`) -> `11`; nonzero (`& 1 == 0`) -> `62`; else `63` |
| `rootn` | `Root` | `PositiveDegree` | Literal integer degree $n \ge 2$: same as `sqrt`; literal degree `1`: `arg_mask`; non-literal degree $n$ with negative real `u`: `62` (`Nonzero`, since $n = 1$ yields real `u`), other branches same as `sqrt` |
| `abs` | `Modulus` | `Total` | Zero (`1`) -> `1`; nonzero (`& 1 == 0`) -> `10`; else `11` |

## Testing obligations

1. **Property round-trip and extensibility.** `Property::ALL` covers all nine
   variants; `Display` and `FromStr` round-trip all nine lowercase names, reject
   unknown or non-lowercase names with `FaultKind::Syntax` (no span), and
   `Property` carries a `compile_fail,E0004` doc test verifying
   `#[non_exhaustive]` alongside `api/public-enums.txt` and `api/root-names.txt`.
2. **Explicit scopes and algebraic laws.** Independent `Assumptions` values do
   not interfere, `with` is idempotent on equivalent facts, and `merge` is
   commutative and associative.
3. **Reserved and invalid symbol names.** `pi`, `i`, and `undefined` each have
   negative examples failing with `FaultKind::Unsupported` and span `0..len` in
   both `with` and `ask_symbol`; invalid symbol syntax fails with
   `FaultKind::Syntax`.
4. **Storage cost metering.** `Assumptions::storage()` matches the formula and
   `with`/`merge` enforce `max_nodes` and `max_storage_bytes` at
   `LimitScope::Value`.
5. **Query decisions and evidence hygiene.** Queries return `(True, Proved)`,
   `(False, Refuted)`, and `(Unknown, Unknown)` with `evidence.truth() == truth`
   and never produce or upgrade `Evidence::NumericEvidence`.
6. **Registered function inference and registry dispatch.** All eleven
   registered functions are exercised with positive and negative/unknown query
   cases, and unit tests in `src/assumptions/tests.rs` verify that inference
   dispatches exclusively through `registry::items(id).inference`.
7. **Contradictions and error taxonomy.** Narrowing compatible facts and
   compatible merges succeed, while contradictory single-symbol facts and
   contradictory scope merges fail with `FaultKind::ContradictoryAssumptions`
   (`ErrorClass::Input`) leaving inputs and `Context::retained()` unchanged.
8. **Resource bounds, cancellation, randomized runs, and stack depth.** In
   `tests/assumptions.rs`:
   - `representative_assumptions_inputs_succeed_at_exact_limits_and_fail_one_below`
     verifies scope construction and merge (`12` work units total, `4`
     standalone merge work units, storage `(4, 14)`), direct symbol and
     `x * y^2` term queries (`10` work units), and eleven-function registry
     inference queries (`23` work units) at exact `max_work`, `max_nodes`, and
     `max_storage_bytes` limits (including with retained frames and
     temporaries) and one unit, node, or byte below (`ResourceLimit` with
     unchanged inputs and `Context::retained()`);
   - `cancellation_at_every_charge_point_of_assumptions_operations` verifies
     immediate cancellation (`0` work charged) and step-by-step cancellation
     at every charge point `1..=K` (`K = 8` for scope construction and merge,
     `K = 4` for standalone scope merge, `K = 7` for symbol and term queries,
     and `K = 23` for eleven-function inference) with unchanged inputs and
     `Context::retained()`;
   - `seeded_random_assumptions_operations_and_deep_query_never_panic` runs
     1,000 fixed-seed (`0x5EED_0000_0000_0104`) random library-entry calls
     across `with`, `merge`, `ask_symbol`, and `query` (covering all nine
     `Property` variants, all eleven registered functions, valid/reserved/invalid
     names, compatible and contradictory scopes, and mixed limits)
     deterministically without panicking while preserving inputs and
     `Context::retained()`, and queries a 2,500-deep nested call term on a
     2 MiB thread stack (`2,500` work units) without stack overflow.
9. **Text of a scope.** In `src/assumptions/tests.rs`, the text of each of the 26
   masks is pinned with the output bytes that it charges, and texts with positive
   and with negated properties fail under a limit of one byte less
   (`format_scope_covers_all_fourteen_masks_and_output_charging`,
   `format_scope_writes_the_twelve_masks_with_a_negated_property`); the masks
   that `with` can reach are computed, and the literals and the text of each
   give it back (`mask_basis_covers_every_constructible_six_class_mask_exactly`);
   the order of names and signs is pinned
   (`format_scope_orders_names_and_signs`); and a mask that no scope holds fails
   with `Fault(Internal)`.
