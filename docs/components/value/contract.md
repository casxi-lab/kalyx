# Value model and collection values

This contract specifies the value model, extensible value-kind
registry, erased polynomial wrapper, unified truth system, collection values,
and controlled iteration for release 0.3 of kalyx. It establishes the normative
interface shapes, resource accounting rules, key ordering, and requirement
mapping; the status below states which parts are implemented.

The [architecture](../../architecture.md#later-foundations) places the value
model (tier A2) and collection values and controlled iteration (tier A3 for the
collection tree and text core) among the foundations of release 0.3, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Request accounting and limits belong to the
[context](../context/contract.md), errors and `Settled<T>` states to
[errors and result states](../errors/contract.md), shared truth and result
classifications to [shared result types](../shared-results/contract.md), exact
numbers and coefficient rings to [exact numbers](../numbers/contract.md),
univariate polynomials to [polynomials](../polynomials/contract.md), canonical
terms to [the term core](../terms/contract.md), canonical text display and
output lines to [input syntax and semantics](../../semantics.md#value-kinds),
and canonical wire serialization and digests to
[stable value encoding and digests](../encoding/contract.md).

**Status.** The value-model core (`src/value.rs`, `src/value/kind.rs`,
`src/value/polynomial.rs`, `src/value/binary64.rs`, and the isolated private
atom adapter `src/value/atom.rs`) is implemented at tier A2 (specification
checked against `verification/Kalyx/Spec/Value/*`) for the extensible
value-kind registry (53 active built-in kinds matching all 53 rows of
`docs/semantics.md#value-kinds`: the 37 existing release 0.1--0.2 kinds, the 4
numerical kinds, the 5 collection kinds `0x44..=0x48`, `iterator` `0x49`,
`user-function` `0x4A`, `program` `0x4B`, `binary64` `0x4C`, `random-stream`
`0x4D`, `polynomial` `0x4E`, and `assumption-scope` `0x4F`, together with the 4
reserved non-constructible slots in `RESERVED_SLOTS` for 57 slots total),
closed five-ring `ErasedPolynomial` (including canonical display), finite
`Binary64Value` with pure-integer 28-byte display, unified `Truth` helpers,
cached $O(1)$ `Storage` accounting on `Value`, and zero-leak coverage in
`checks/allocation`. The core of [collection values](#collection-values)
(`src/value/collection.rs` with `src/value/collection/key.rs`,
`src/value/collection/tree.rs` and `src/value/collection/text.rs`), their
[operations](#operations) (`src/value/collection/operation.rs`) and their
[display](#display-of-collection-values) (`src/value/collection/display.rs`)
are implemented at tier A1 (tested with this contract): the five payloads,
their checked construction, their accessors, equalities, copies and storage
costs, the seven operations beside equality, and `Value::display` for values of
every kind. Only ten functions of `src/value/collection/tree.rs` and
`src/value/collection/text.rs` are at tier A3 (implementation proved), under the
formal target `collection-tree-text`; what is proved of six of them rests on
[assumptions](#proof-target-of-the-tree-and-text-core) that are not proved. The
other 48 active kinds each have a payload type, so an answer of every kind can be
held in a `Value`, inside a collection too. The values of
[literals](../syntax/contract.md#the-values-of-literals)
(`src/value/collection/literal.rs`), the second stage of
`kalyx::syntax::parse_literal`, are implemented at tier A1.
[Iterators](#iterators) (`src/value/collection/iteration.rs` with
`src/value/collection/iteration/driver.rs`,
`src/value/collection/iteration/enumeration.rs` and
`src/value/collection/iteration/graph.rs`) are implemented at tier A1: the
stages with their checked constructors, their forecasts,
storage costs, equalities, release and [display](#display-of-iterators), and
the [steps and the list of all elements](#steps-and-materialization). The payloads of
`user-function` and `program` are those of the [program
contract](../program/contract.md#capture-by-freeze-closure-semantics); the walks of
this component go through the values that a function has captured.
The 23 `Answer` variants of releases 0.1 and 0.2, the 4 numerical variants and
the earlier `Outcome` accessors in the
[command entry](../command/contract.md) are unchanged; `Answer::List`, an
answer of `session-vars`, of the [collection commands](#collection-commands),
of `literal` and of `iter-collect`, holds a `Value` of the kind `list`;
`Answer::Text`, `Answer::Tuple`, `Answer::Record` (also returned by
`iter-step`), `Answer::Map` and `Answer::Iterator` (returned by the
[iterator commands](#iterator-commands)) hold a `Value` of their kind, and
`Answer::Truth` holds a `Truth`; `Answer::AssumptionScope`, the answer of
`assume` and `assumptions`, holds an `Assumptions`; `Answer::Evidence`,
`Answer::Binary64Value`, `Answer::RandomStream` and `Answer::Polynomial`, which
`decode-value` and the commands that take a part out of a decoded collection give,
hold an `Evidence`, a `Binary64Value`, a `RandomStream` and an `ErasedPolynomial`,
and `Answer::UserFunction` and
`Answer::Program`, which the same commands and `program` and `call` give, and the
first of which `fn` gives, a `Value` of their kind. The
requirement IDs `COL-R01` through `COL-R20` are carried from the reference
collection contract at
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/collections/requirements.md`
and are never renumbered or reused.

## Scope

- **Included in release 0.3.**
  - Extensible value-kind registry with 53 constructible value kinds (37
    existing kinds from releases 0.1 and 0.2 plus 16 new kinds for release 0.3)
    and 4 reserved non-constructible slots (`quantity`, `date`, `distribution`,
    and `geometry`), totaling 57 registered slots.
  - Core `Value` representation with cached `O(1)` logical storage cost
    (`Storage`), static `KindDescriptor` metadata, a generic `dyn`-free
    collection tree core `Tree<Atom>`, and a single isolated private atom
    type-erasure adapter module outside the provable subset.
  - Closed-enum erased univariate polynomial wrapper `ErasedPolynomial` over
    the five base scalar coefficient rings of release 0.3 (`Rationals`,
    `PrimeField`, `NumberField`, `Integers`, and `ResidueRing`).
  - Unified three-valued `Truth` system (`Truth::True`, `Truth::False`,
    `Truth::Unknown`) absorbing `Boolean` without an independent boolean value
    kind.
  - Collection values (`text`, `list`, `tuple`, `record`, `map`), cross-kind
    typed map keys (`MapKey`), explicit-stack traversals without native
    recursion, and controlled lazy iterators with lower-bound materialization
    forecasts and canonical wire encoding.
  - Exact mapping of the 22 resource-limit names from the reference collection
    subset onto the existing 9-field `Limits` record without adding a tenth
    field.
- **Deferred to later releases.**
  - Multidimensional arrays and matrix-array conversions (`COL-R07`,
    `array cost`): release 0.5.
  - Explicit conversions of the indexed fields of specialized results to lists
    (`COL-R15`, `col-specialized`): deferred to release 0.6; `col-specialized`
    is not registered in the dispatch table of release 0.3 and fails as an
    unknown operation (`FaultKind::Unsupported`).
  - Typed columns, independent missingness bitmaps, and ordered data tables
    (`COL-R16` through `COL-R20`): release 0.6.
  - Constructible `distribution` values: release 0.6.
  - Constructible `quantity`, `date`, and `geometry` values: release 0.7.
  - Nested polynomial coefficient rings constructed from user input (such as
    polynomial rings over polynomial rings) and open custom coefficient rings
    beyond the five base rings: release 1.0 or a dedicated design decision.

## Core architecture

### Extensible value-kind registry

- **Value representation.** A `Value` stores `(KindId, Storage, ValuePayload)`
  with private fields:
  - `KindId` identifies one slot in the static value-kind descriptor table.
  - `Storage` caches the exact logical `(nodes, bytes)` cost of the value so
    `StorageCost::storage` and `Value::clone_checked` run in $O(1)$ time
    without traversing nested structures (verified by the depth-independence
    counting test
    `src/value/tests.rs::cached_storage_cost_is_o1_and_independent_of_value_depth`).
  - `ValuePayload` separates the generic collection core `Tree<Atom>` from
    non-collection atoms.
- **Static descriptor table.** Every registered value kind has a static
  `KindDescriptor` entry holding four static items: its canonical registry
  name (lowercase ASCII letters and `-`, never renamed or reused), its
  canonical wire tag (shared with
  [stable value encoding and digests](../encoding/contract.md#tag-space)), its
  release origin, and whether the input grammar has a syntax for it. The
  descriptor holds no function: display and the two equalities are required
  methods of the payload, `AtomPayload`, so a kind without them does not
  compile, and the encoder dispatches on the wire tag. Reserved slots are not
  descriptors but entries of the table `RESERVED_SLOTS`.
- **Zero central-enum churn and zero global mutable state.** Adding a new value
  kind (including `#[cfg(test)]` test-only kinds) registers a descriptor and
  uses the isolated atom adapter without modifying a central enum of all value
  variants. There is no global mutable registry, no lock, and no hash table.
- **Generic `dyn`-free collection core.** The collection kernel is a generic
  type `Tree<Atom>` covering `Text`, `List`, `Tuple`, `Record`, and `Map`
  without trait objects (`dyn`), closures, or interior mutability, so the
  collection tree and text core remain extractable into Lean 4 at tier A3.
- **Isolated non-subset atom adapter.** Non-collection atom payloads that
  require type erasure (`Box<dyn AtomPayload>` with `core::any::{Any, TypeId}`
  downcasting) are confined to the single private module `src/value/atom.rs`,
  which is explicitly excluded from the provable subset module list. The costs
  and the comparisons of the results that it erases are in `src/value/results.rs`,
  which is not in the list either.
- **Reserved future slots.** Four slots are pre-registered in `RESERVED_SLOTS`
  as non-constructible in release 0.3 with no constructor entry point:
  `quantity` (`0xC0`, target release 0.7), `date` (`0xC1`, target release 0.7),
  `distribution` (`0xC2`, target release 0.6), and `geometry` (`0xC3`, target
  release 0.7). Any attempt to construct, register as constructible, or decode
  a reserved slot in release 0.3 fails with `FaultKind::Unsupported`, while
  unassigned wire tags fail `resolve_constructible_tag` with
  `FaultKind::InvalidEncoding`.
- **Unchanged command surface.** `kalyx::command::Answer` and the existing
  `Outcome` accessors are not altered by the value-model skeleton.

### Heterogeneous polynomial erasure (`ErasedPolynomial`)

- **Preserved coefficient-ring traits.** `CoefficientRing`, `CoefficientField`,
  `PolynomialRing<K>`, and `Polynomial<K>` keep their generic signatures
  unchanged and sealed until release 1.0.
- **Closed five-ring dispatch enum.** Because trait-object erasure (`&dyn` and
  `Box<dyn>`) is not supported by the pinned Charon and Aeneas extraction
  pipeline, heterogeneous univariate polynomials in the value layer are wrapped
  by a closed enum `ErasedPolynomial` with five variants covering the base
  scalar rings of release 0.3:
  1. `Rationals` -- `(PolynomialRing<Rationals>, Polynomial<Rationals>)`
  2. `PrimeField` -- `(PolynomialRing<PrimeField>, Polynomial<PrimeField>)`
  3. `NumberField` -- `(PolynomialRing<NumberField>, Polynomial<NumberField>)`
  4. `Integers` -- `(PolynomialRing<Integers>, Polynomial<Integers>)`
  5. `ResidueRing` -- `(PolynomialRing<ResidueRing>, Polynomial<ResidueRing>)`
- **Container mixing and parent checking.** Collections such as `list`,
  `tuple`, `record`, and `map` may hold `ErasedPolynomial` values over
  different base rings side by side and downcast them accurately to their
  concrete `(PolynomialRing<K>, Polynomial<K>)`. For two `ErasedPolynomial`
  values from different variants or with unequal parent rings
  (`same_parent == false`), `add`, `subtract` and `multiply` fail with
  `FaultKind::VariableMismatch`, and `equals` returns `false`.
- **Storage cost of `ErasedPolynomial` (`0x4E`) versus bare
  `PolynomialRing::storage`.** An `ErasedPolynomial` value carries its parent
  ring and variable name on the wire (`0x4E`), so `ErasedPolynomial::storage`
  charges the variable name length $\ell$ for **both zero and constant
  polynomials** plus the parent coefficient-ring header, keeping wire length
  $O(\mathrm{storage})$ under `ENC-R07`:
  - Polynomial body: `ring.storage(poly)`, plus `(0, l)` when `poly.is_zero()`
    (giving `(1, 4 + l)` for a zero polynomial; nonzero constant and
    positive-degree polynomials already include $\ell$ in
    `PolynomialRing::storage`).
  - Parent coefficient-ring header added via `saturating_add`: `(0, 0)` for
    `Rationals` and `Integers`; `(1, |p| + 4)` for `PrimeField(p)`;
    `modulus.storage()` for `ResidueRing`; and `field.storage()` for
    `NumberField`.
  - Bare `PolynomialRing::storage` in `src/polynomial/terms.rs` is left
    unchanged at `(1, 4)` for the zero polynomial (preserving the release 0.2
    polynomial contract formula for bare polynomials without an embedded
    value-layer parent header).
- **Storage cost of the other kinds.** A `Value` costs what its payload costs,
  without an envelope of its own. Each formula has its home in the contract of the
  component that owns the payload: the term kinds, `number`, `constant` and
  `symbol` in the [architecture](../../architecture.md#storage-bytes) and the
  [terms contract](../terms/contract.md); the results of the
  [algebra](../algebra/contract.md#storage-cost-of-a-stored-result); the root kinds,
  `field-element` and the algebraic numbers in the
  [real-roots contract](../real-roots/contract.md) and `number-field` in the
  [numbers contract](../numbers/contract.md); `real-set` and `relation` in the
  [real-sets contract](../real-sets/contract.md); `function-value` and `series` in
  the [functions contract](../functions/contract.md); `query` and
  `assumption-scope` in the
  [assumptions contract](../assumptions/contract.md#storage-cost-and-work-charging);
  the multivariate ring and polynomial in the
  [multivariate contract](../multivariate/contract.md#rules); `evidence` in the
  [shared result types](../shared-results/contract.md#values); and the numerical
  kinds in the [numerical contract](../numerical/contract.md#charging-formulas).
  Those of `user-function` and `program` are in the
  [program contract](../program/contract.md#capture-by-freeze-closure-semantics) and
  that of `random-stream` in the [contract of random
  streams](../random-stream/contract.md#stream-state-randomstream-and-sampleresultt).
  `truth` costs `(1, 1)` and `binary64` `(1, 8)`, and the collection kinds have
  their [formulas](#storage-cost-formulas) below. The
  [specification of the encoding](../encoding/contract.md#formal-specification-partition)
  states the formulas of 25 kinds, the collections, iterators, functions, programs and
  streams among them, and takes those of the kinds with an opaque payload as a
  parameter.
- **No nested polynomial rings in 0.3.** No value kind in release 0.3 uses
  `PolynomialRing<K>` or `MultivariateRing<K>` as its coefficient ring
  (`multivariate-ring` and `multivariate-polynomial` are over `Rationals`, and
  `ErasedPolynomial` covers only the five base scalar rings). Nested polynomial
  coefficient rings from user input remain deferred.

### Unified `Truth` system

- **Single truth kind.** There is no separate `Boolean` value kind. The
  literals `true` and `false` construct `Truth::True` and `Truth::False` of the
  shared `Truth` type ([shared result types](../shared-results/contract.md));
  `Truth::Unknown` is the third value and has display keyword `unknown` without
  an input literal.
- **Two equalities and three-valued `equal`.** Rust `PartialEq` and `Eq`
  (`==`) on `Truth`, `truth_stored_eq`, and charged `Value::stored_eq` compare
  stored forms as a total two-valued equality (for example,
  `Truth::Unknown == Truth::Unknown` and `truth_stored_eq(Truth::Unknown,
  Truth::Unknown)` are `true`, matching test assertions and canonical
  representation equality). The user-level structural equality operation
  (`truth_equal` and `Value::equal`) returns `Truth` (`True` and `False` are
  reliable; `Unknown` carries no information), with `TRUTH_STORAGE =
  Storage::new(1, 1)` for wrapped `Truth` values:
  - Values of different kinds are `Truth::False`, with no implicit conversion
    across kinds.
  - Same-kind collections with differing lengths (`list`, `tuple`, `text`) or
    differing key sets (`record`, `map`) are `Truth::False`; otherwise
    component comparisons fold with `Truth::and` starting from `Truth::True`,
    following [three-valued equality](../shared-results/contract.md#combinations).
  - Two atoms of one kind other than `truth` with equal stored forms are
    `Truth::True`. With different stored forms they are `Truth::False` only
    where the canonical stored form decides the value, as the
    [table](#equality-of-atoms) says for each kind. An extension kind decides by
    the `AtomPayload::value_equal` of its payload, under the same rule.
  - Within `Truth`: `equal(Truth::True, Truth::True)` is `Truth::True`,
    `equal(Truth::False, Truth::False)` is `Truth::True`,
    `equal(Truth::True, Truth::False)` and `equal(Truth::False, Truth::True)`
    are `Truth::False`, and whenever either or both operands are
    `Truth::Unknown`, `equal` returns `Truth::Unknown`.
- **Iterator `filter` predicate semantics.** When a `filter` predicate evaluates
  to `Truth::True`, the element is kept; `Truth::False` skips it;
  `Truth::Unknown` ends the step or materialization as
  `Settled::State(MathState::Undecided)` (never an error variant); any
  non-`Truth` return value fails with `FaultKind::Unsupported`. A step that ends in
  one of these two ways, or because the function of a `filter` or a `map` gives no
  result, leaves the iterator in the state before the step, so no element is lost.

#### Equality of atoms

Two atoms of one kind have equal stored forms when the fields of the second column
are equal. The comparison reads them, charges at least one unit, and never looks at
the identity of a pointer. The last column is the answer of `Value::equal` for two
different stored forms.

| Kinds | What is compared | Different forms |
| --- | --- | --- |
| `number` | the number | `False` |
| `term` and the kinds of its shapes | the canonical term | `False` when both terms are numbers, otherwise `Unknown`: symbols, named and algebraic constants, calls, conditions and compound terms may have equal values, also against a number |
| `polynomial`, `binary64`, `evidence` | the ring with its variable and the terms; the bit pattern; the evidence | `False` |
| `random-stream` | the algorithm, the key, the counter and the path | `False`: the state is the value, also when two states give the same blocks |
| `real-algebraic`, `complex-algebraic` | the number, which its minimal polynomial and its root index name; not the isolating data | `False` |
| `precision`, `rounded-real` | every field | `False` |
| `number-field` | the minimal polynomial and the optional embedding | `False` |
| `field-element` | its field and its remainder | `False`: the field is a part of the value, so an element of another field is another value, also when the embeddings send both to the same number |
| `squarefree`, `factorization`, `partial-fractions`, `rational-function` | the name of the variable and every number, polynomial, multiplicity, power and condition | `False`: two quotients that differ only in their conditions are two values |
| `multivariate-ring`, `multivariate-polynomial`, `multivariate-division`, `multivariate-factorization` | the ring, which is the names of its variables in their order and the monomial order, and every number, polynomial and multiplicity | `False` |
| `root-count` | the two counts | `False` |
| `assumption-scope` | the class mask of every symbol | `False` |
| `complex-roots` | the name of the variable, the completeness, and each root as a `complex-algebraic` with its multiplicity | `False` |
| `real-set` | the canonical intervals | `False` |
| `roots` | the name of the variable, the completeness, and for each root its isolating interval, defining polynomial and multiplicity | `Unknown`: the same roots have other intervals after `RealRoots::refine` |
| `real-ball`, `complex-ball` | the endpoints and bits of the ball, the guarantee, both precisions and the method | `Unknown`: an enclosure does not decide the number that it holds |
| `divrem`, `gcdex`, `function-value`, `query`, `series`, `relation` | every part, with its scope where there is one | `Unknown`, since they hold terms |
| `iterator` | the stages in their states, down to the stored forms of the values that they hold | `Unknown`: iterators in different states can yield the same elements |
| `user-function` | the definition, node by node with its names, and the names and the stored forms of the captured values | `Unknown`: functions with different definitions can give the same results |
| `program` | the block, node by node | `Unknown`, for the same reason |

`src/value/tests.rs::algebraic_numbers_and_results_are_equal_by_their_stored_forms`
tests the rows of the algebraic numbers, `evidence` and the results made of terms,
`src/value/collection/iteration/tests.rs::equal_iterators_compare_by_their_stored_forms`
the row of `iterator`,
`src/program/function_tests.rs::functions_and_programs_are_equal_by_their_stored_forms`
those of `user-function` and `program`, and `src/value/payload_tests.rs` has one
test for each kind of the other rows and
`a_comparison_reads_every_part_of_a_result`.

### Depth enforcement and explicit-stack traversals

- **Boundary enforcement of `max_depth`.** Literal parsing and wire encoding
  and decoding ([stable value encoding](../encoding/contract.md#receiving-checks-limits-and-error-mapping))
  enforce `Limits::max_depth` (default `128`). Each nested collection
  container, iterator stage, or user function with its captures increments the
  nesting depth by 1, and the syntax of a function or a program adds
  [levels of its own](../encoding/contract.md#receiving-checks-limits-and-error-mapping);
  exceeding `max_depth` fails with `ErrorKind::ResourceLimit` naming
  `LimitField::Depth`. A term inside a value
  adds its own depth: the encoding counts the containers around a term and the
  depth of the term together, so `parse_literal` checks this sum for every term
  that it builds, besides the levels of its source, as the
  [values of literals](../syntax/contract.md#the-values-of-literals) state.
  The depth of a value that `parse_literal` gives is therefore at most the
  `max_depth` under which it was read. In a session a name in a literal can
  bring in a stored value, whose levels are not counted, so the value of the
  operand can be deeper.
- **Check of the levels of a value.** A crate-internal check, `check_depth` in
  `src/value/collection/iteration/graph.rs`, counts the containers and the
  iterator stages with an explicit worklist: the sides of a `zip` and the
  element that waits in it, the source and the function of a `map` or a `filter`, the
  sources of an enumeration and the value of any
  other stage are one level below their stage. A user function and a program count
  the [depth](../program/contract.md#capture-by-freeze-closure-semantics) that they
  keep from their construction, so the check does not enter them. It counts no level
  for a string or any other atom, so the depth of a term inside a value is not a part
  of its count.
  The check charges one unit for every step and ends at the first level beyond
  the limit (`a_value_of_exactly_max_depth_levels_is_admitted` and
  `one_level_beyond_max_depth_is_refused` in
  `src/value/collection/iteration/tests.rs`). The encoder calls it for a collection, an
  iterator, a function or a program and then compares the depth of each term
  together with the levels around it, so it counts as [the encoding
  states](../encoding/contract.md#receiving-checks-limits-and-error-mapping).
- **Runtime exemption bounded by storage and work.** Runtime construction and
  traversal (collection operations, repeated nested bindings, `zip`/`map`/
  `filter` iterator chains, stepping, materialization, and `Drop`, `Clone`,
  `PartialEq`, `Eq`, `Debug`, and `Display`) do not enforce `max_depth` on the
  values that they build or read. They are bounded instead by `max_nodes`,
  `max_storage_bytes`, and `max_work`: `Value::from_list` around a value of the
  depth 128 succeeds under default limits, since a value holds its cost and not
  its depth, and no traversal of it needs native stack. The constructor of an
  atom keeps its own check: an integer that a range or a count yields is a term
  of depth 1, which `Term::number` compares with `max_depth`
  (`one_level_beyond_max_depth_is_refused`).
- **Constant native stack.** Every runtime traversal and destructor uses an
  explicit heap stack so native call-stack usage is constant with respect to
  nesting depth. On a 2 MiB debug thread stack, an 8,191-deep nested list under
  default `max_nodes = 8192` and a 100,000-deep iterator chain must build,
  step, compare, display, and drop without stack overflow.
- **Encoding deep runtime values.** Because wire encoding enforces `max_depth`, encoding
  a runtime value deeper than `128` levels under default limits fails with
  `ResourceLimit(LimitField::Depth)`, unless a limit of its fields or `max_work` is
  exceeded first; callers that need to encode deeper values raise `max_depth`
  explicitly.

### Nine-field `Limits` mapping and unified session pool

- **No tenth limit field.** `Limits` retains its exact nine fields (`max_work`,
  `max_input_bytes`, `max_output_bytes`, `max_depth`, `max_nodes`,
  `max_storage_bytes`, `max_integer_bits`, `max_exponent`, `max_frames`),
  preserving the tenth reserved slot.
- **Unified session pool without hidden ratios.** Session bindings,
  session-scoped assumptions, open frames, reserved temporaries, and values
  being admitted share the unified `max_nodes` and `max_storage_bytes` pool
  directly through `Context::check_storage`, with no separate binding-count
  field and no hidden proportional sub-caps. Every binding accounts for at
  least 1 node plus its name bytes.
- **Mapping of reference resource names.** The 22 unique resource-limit names
  (42 check sites) in the reference collection subset
  (`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78`) map to `LimitField`
  by five rules:

| Rule | Target `LimitField` | Reference resource names (22 names, 42 sites) |
| --- | --- | --- |
| Rule 1: input and literal byte length | `InputBytes` (`max_input_bytes`) | `literal bytes` (1) |
| Rule 2: work, stepping, and cardinality work overflow | `Work` (`max_work`) | `iterator cardinality work` (1), `iterator positional work` (1) |
| Rule 3: node/element counts and infinite materialization forecast | `Nodes` (`max_nodes`) | `collection value nodes` (2), `iterator prediction nodes` (2), `cannot materialize a never-finishing iterator` (1, fails before step 0) |
| Rule 4: logical storage bytes, metadata, allocations, key cost, and two-component `(nodes, bytes)` checked-addition overflow (reports `Nodes` if node sum overflows, else `StorageBytes`) | `StorageBytes` (`max_storage_bytes`) or `Nodes` on node-sum overflow | Pure byte/metadata/allocation (8 names, 9 sites): `collection value bytes` (2), `iterator prediction bytes` (1), `iterator cardinality bytes` (1), `iterator metadata bytes` (1), `iterator number bytes` (1), `iterator positional bytes` (1), `iterator positional allocation` (1), `iterator key cost` (1). Two-component cost overflow (6 names, 20 sites): `collection cost` (11), `iterator cost` (3), `enumeration metadata` (3), `iterator metadata` (1), `enumeration element cost` (1), `iterator element cost` (1). Deferred to release 0.5 with arrays (1 name, 2 sites): `array cost` (2, follows Rule 4 when restored). |
| Rule 5: nesting of literals | `Depth` (`max_depth`) | `literal nesting` (3) |

Each check site of the reference, by the lines of its file under
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/`, goes
to the part of kalyx that takes over its code. The sites of `collection.rs`
and `collection/operation.rs` are in the parts that are implemented, and so is
every other site, as its row says, but those of arrays and of their literals,
which release 0.5 adds.

| Reference file | Lines | Resource name | `LimitField` | Goes to |
| --- | --- | --- | --- | --- |
| `collection.rs` | 69, 109, 111, 113, 150, 152, 154, 258, 728 | `collection cost` | `Nodes` or `StorageBytes` | the overflow of a cost in a constructor or in `Value::from_*` (implemented) |
| `collection.rs` | 268, 720 | `collection value nodes` | `Nodes` | the admission of a cost (implemented) |
| `collection.rs` | 271, 721 | `collection value bytes` | `StorageBytes` | the admission of a cost (implemented) |
| `collection/operation.rs` | 172 | `collection cost` | `Nodes` or `StorageBytes` | the overflow of the cost of a slice or concatenation in `Value::slice` or `Value::concatenate` (implemented) |
| `collection/literal.rs` | 183 | `collection cost` | `Nodes` or `StorageBytes` | the sum of the cost of a literal in `parse_literal` (implemented) |
| `collection/literal.rs` | 485, 622 | `literal nesting` | `Depth` | the levels of the source, and the containers with the term inside them, in `parse_literal` (implemented) |
| `collection/literal.rs` | 533 | `literal bytes` | `InputBytes` | the length of the source in `parse_literal` (implemented) |
| `collection/literal.rs` | 596 | `literal nesting` | `Depth` | array literals, 0.5 |
| `collection/iteration/mod.rs` | 381, 385 | `iterator cost` | `Nodes` or `StorageBytes` | the sum of the cost of a `map` or a `filter` in its constructor (implemented) |
| `collection/iteration/mod.rs` | 922 | `iterator cost` | `Nodes` or `StorageBytes` | the sum of the cost of an iterator in its constructor (implemented) |
| `collection/iteration/mod.rs` | 563 | `iterator metadata` | `Nodes` or `StorageBytes` | the sum of the cost of an enumeration in its constructor (implemented) |
| `collection/iteration/mod.rs` | 620 | `cannot materialize a never-finishing iterator` | `Nodes` | the check of a forecast (implemented) |
| `collection/iteration/mod.rs` | 629, 644 | `iterator prediction nodes` | `Nodes` | the check of a forecast (implemented) |
| `collection/iteration/mod.rs` | 652 | `iterator prediction bytes` | `StorageBytes` | the check of a forecast (implemented) |
| `collection/iteration/mod.rs` | 893 | `iterator element cost` | `Nodes` or `StorageBytes` | the cost of an element of a list in a step (implemented) |
| `collection/iteration/mod.rs` | 975, 978, 994 | `enumeration metadata` | `Nodes` or `StorageBytes` | the lengths and the sources of an enumeration in its constructor (implemented) |
| `collection/iteration/mod.rs` | 1046 | `enumeration element cost` | `Nodes` or `StorageBytes` | the cost of the elements that a step of an enumeration chooses (implemented) |
| `collection/iteration/graph.rs` | 126, 164 | `array cost` | `Nodes` or `StorageBytes` | arrays, 0.5 |
| `collection/iteration/graph.rs` | 221 | `iterator key cost` | `StorageBytes` | the cost of the keys in the collection core (implemented) |
| `collection/iteration/graph.rs` | 268 | `iterator number bytes` | `StorageBytes` | the integers of a range or a counter in its constructor (implemented) |
| `collection/iteration/enumeration.rs` | 173 | `iterator metadata bytes` | `StorageBytes` | the bytes of a count or of positions (implemented) |
| `collection/iteration/enumeration.rs` | 183 | `iterator cardinality bytes` | `StorageBytes` | the bytes of a count (implemented) |
| `collection/iteration/enumeration.rs` | 195 | `iterator cardinality work` | `Work` | the charge of the arithmetic of a count (implemented) |
| `collection/iteration/enumeration.rs` | 282 | `iterator positional bytes` | `StorageBytes` | the bytes of positions (implemented) |
| `collection/iteration/enumeration.rs` | 290 | `iterator positional work` | `Work` | the charge of a copy of positions (implemented) |
| `collection/iteration/enumeration.rs` | 305 | `iterator positional allocation` | `StorageBytes` | the allocation of positions (implemented) |

### Map key total order (`MapKey`)

- **Key variants.** `MapKey` has three variants:
  - `Bool(bool)` (wire key tag `0x00`), constructed only from definite truth
    values `Truth::False` and `Truth::True`. Using `Truth::Unknown` as a map
    key is rejected with `FaultKind::Unsupported`.
  - `Integer(Integer)` (wire key tag `0x01`).
  - `Text(String)` (wire key tag `0x02`), stored as raw UTF-8 without Unicode
    normalization.
- **Total order.** Keys are ordered by key-kind tag first (`0x00 < 0x01 < 0x02`)
  and lexicographically within each kind:
  - `Bool`: `false < true`;
  - `Integer`: mathematical integer order;
  - `Text`: UTF-8 byte order (identical to Unicode scalar value order).

  The order is reflexive, antisymmetric and transitive. Three tests of
  `src/value/collection/tests.rs` check one law each on 256 groups of keys of
  all three kinds, generated from a fixed seed, and that the check refuses a
  faulty order: `key_order::the_order_of_map_keys_is_reflexive`,
  `key_order::the_order_of_map_keys_is_antisymmetric` and
  `key_order::the_order_of_map_keys_is_transitive`.
- **Strict uniqueness and canonical order.** Map entries are stored in strictly
  ascending `MapKey` order. Record keys are valid identifier strings stored in
  strictly ascending UTF-8 byte order. Duplicate keys and non-identifier record
  keys in construction fail with `FaultKind::InvalidBinding` (while
  `Truth::Unknown` map keys fail with `FaultKind::Unsupported`), and duplicate
  or out-of-order keys in wire decoding fail with
  `FaultKind::InvalidEncoding`.

### Collection values

- **Payloads and stored forms.** `Text`, `List`, `Tuple`, `Record` and `Map`
  have private fields and are built only by their checked constructors. They
  store trees `Tree<Value>`; a record or map stores its keys in a separate
  vector in strictly ascending order. An atom position never holds a
  collection value: a collection that becomes an element is copied into the
  tree of its container, or moved into it when a literal is built, so every
  collection value has exactly one stored form and no traversal recurses.
  `Value::from_atom` refuses the descriptors of the five collection kinds and of
  `iterator` with `FaultKind::Unsupported`. Atoms are shared by reference
  counting, which no charge depends on. An [iterator](#iterators) in a
  collection value is an atom of its tree.
- **Construction order.** A constructor checks its keys, computes the cost of
  its result from the cached costs of its parts, checks the cost by the rules of
  `Context::check_storage` at `LimitScope::Value` after every addition,
  charges the cost, and only then allocates the result. The parts are added
  in the order of the input, the key of an entry before its value, and the
  error names the limit of the first addition that exceeds one, the nodes
  before the bytes. The specification (`produceChecked` in `Cost.lean`) checks
  the whole cost once, as `Value::from_list` and its siblings and
  `Value::clone_checked` do. Both forms refuse the same values; they may name
  different limits when the whole cost exceeds both
  (`budgets::construction_reports_the_first_addition_that_exceeds_a_limit`).
- **Where the cost lives.** The cost is computed once, when the `Value` is
  made, and is cached in its envelope and beside the payload that the envelope
  holds; no node of a tree holds a cost. `Value::from_text`, `from_list`,
  `from_tuple`, `from_record` and `from_map` compute it by one charged
  traversal of the stored form. The accessors `Value::as_text`, `as_list`,
  `as_tuple`, `as_record` and `as_map` borrow a payload; `downcast_atom` does
  not reach it, since the payload is stored together with its cost.
- **Reads are copies.** An element of a container is a part of its tree and
  not a `Value`, so the accessors that return elements, values or entries copy
  them and take the context. A read of one element computes the cost of the
  element, checks it at `LimitScope::Value` and charges it before the copy is
  made; `iter` and `values` first check the cost of all that they return, and
  return only when every copy is made, so a failure yields no element. A copy
  has the cost and the stored form of the value that it was made from.
- **Positions and keys.** Positions count from zero. A position that is not
  below the length and a key that no entry has fail with
  `FaultKind::Unsupported`; an accessor never answers with a default value. A
  key is found only by an equal key of its own kind.
- **Failure without a partial result.** A failed constructor or read returns no
  value and leaves its inputs and `Context::retained()` as they were, and
  dropping partly built trees takes no native recursion.

#### Constructors and accessors

These are all the public functions that make a collection value or a key and
all that read one, beside the [operations](#operations) on values, the
[steps and the list of all elements](#steps-and-materialization) of iterators
and [`parse_literal`](../syntax/contract.md#the-values-of-literals). Every
function that takes a context can also fail with
`ResourceLimit` naming `max_work`, with `Cancelled` and with
`DeadlineExceeded`, and every one that makes or copies a value with
`ResourceLimit` naming `max_nodes` or `max_storage_bytes`. The tests are in
`src/value/collection/tests.rs`, and every test named in a row covers each
function of the row. Those of `resources::` run the function with exactly the
work, nodes and bytes that it needs and with one unit less of each, cancel it
at its charges and expire its deadline; every failure returns the error alone
and leaves the input and the retained storage as they were. A function that
takes no context and has no fault cannot fail, so it has no failing test.

| Constructor | Result | Fault | Tests |
| --- | --- | --- | --- |
| `Text::new` | a string, without normalization | none | `resources::payloads_are_constructed_within_their_exact_bounds` |
| `List::from_values`, `Tuple::from_values` | copies of the values, in their order | none | `accessors::iteration_follows_the_stored_order`, `resources::payloads_are_constructed_within_their_exact_bounds` |
| `Record::from_entries` | copies of the entries, in the order of their keys | `InvalidBinding` for a key that is no identifier or repeats | `values::entries_are_stored_in_key_order_and_repeated_keys_are_refused`, `resources::payloads_are_constructed_within_their_exact_bounds` |
| `Map::from_entries` | copies of the entries, in the order of their keys | `InvalidBinding` for a repeated key | `values::entries_are_stored_in_key_order_and_repeated_keys_are_refused`, `resources::payloads_are_constructed_within_their_exact_bounds` |
| `MapKey::from_truth` | the key `MapKey::Bool` of a definite truth value | `Unsupported` for `Truth::Unknown` | `keys::an_unknown_truth_value_is_not_a_key` |
| `MapKey::Integer`, `MapKey::Text` | the key of any integer or any text | none; the variants take every value of their types | `keys::map_keys_are_ordered_by_kind_and_then_by_value` |
| `Value::from_text`, `from_list`, `from_tuple`, `from_record`, `from_map` | the value of a payload, with its cost | none | `resources::payloads_become_values_within_their_exact_bounds` |

| Accessor | Result | Fault | Tests |
| --- | --- | --- | --- |
| `Text::as_str` | the characters, borrowed | none | `accessors::a_payload_is_borrowed_by_the_accessor_of_its_kind_only` |
| `len`, `is_empty` of `List`, `Tuple`, `Record`, `Map` | the number of elements or entries, and whether it is zero | none | `accessors::iteration_follows_the_stored_order`, `accessors::empty_containers_yield_nothing` |
| `keys` of `Record`, `Map` | the keys in their order, borrowed | none | `values::entries_are_stored_in_key_order_and_repeated_keys_are_refused` |
| `get` of `List`, `Tuple` | a copy of the element at a position | `Unsupported` for a position out of range | `accessors::elements_are_read_by_positions_counted_from_zero`, `resources::elements_are_read_within_their_exact_bounds` |
| `get` of `Record`, `Map` | a copy of the value of a key | `Unsupported` for a key that is not there | `accessors::values_are_read_by_their_keys`, `resources::values_of_keys_are_read_within_their_exact_bounds` |
| `iter` of `List`, `Tuple` | copies of the elements, in their order | none | `accessors::iteration_follows_the_stored_order`, `resources::containers_are_read_within_their_exact_bounds` |
| `iter` of `Record`, `Map` | copies of the entries, in the order of their keys | none | `accessors::iteration_follows_the_stored_order`, `resources::containers_are_read_within_their_exact_bounds` |
| `values` of `Record`, `Map` | copies of the values, in the order of their keys | none | `accessors::iteration_follows_the_stored_order`, `resources::containers_are_read_within_their_exact_bounds` |
| `Value::as_text`, `as_list`, `as_tuple`, `as_record`, `as_map` | the payload, borrowed, or `None` for a value of another kind | none | `accessors::a_payload_is_borrowed_by_the_accessor_of_its_kind_only` |

#### Operations

The operations are methods of `Value`, so a caller that holds a value of any
kind needs no accessor first. An operation other than equality checks the kinds
of its operands before it charges anything, then the position, the range or the
key, and then the cost of its result. It takes positions as `usize` and keys as
`MapKey`; the [collection commands](#collection-commands) turn the text or the
value of an operand into one. A slice includes its start and excludes its end.
The positions and the length of a string count its characters, the Unicode
scalar values, and not its bytes.

`Value::element`, `field` and `lookup` read through the same functions as `get`
of the payloads, with the same charges, errors and results. The cost of a slice
is computed from the stored form of its elements, and the cost of a
concatenation from the cached costs of the operands: their sum less one
container or string, `(1, 8)`, taken from the first operand before the sum is
checked. The cost of an operand is not checked again under the limits of the
request: it was admitted when the operand was made, and only the result counts.

The table follows the rules of the tables above. The tests are in
`src/value/collection/tests.rs`; `operations::errors_name_the_operation_and_keep_their_order`
covers the faults, their order and that a wrong kind is refused before any
charge, for every row but equality,
`operations::every_operation_needs_its_exact_work` the work of every row, and
`resources::random_operations_agree_with_a_plain_model` runs 256 seeded random
requests over all rows and the display.

| Operation | Kinds | Result | Faults, in the order of the checks | Tests |
| --- | --- | --- | --- | --- |
| `Value::length` | `text`, `list`, `tuple`, `record`, `map` | the number of characters, elements or entries | `Unsupported` for another kind | `operations::ex1_list_length_element_and_slice`, `operations::ex2_strings_count_characters`, `resources::lengths_are_counted_within_their_exact_bounds` |
| `Value::element` | `text`, `list`, `tuple` | the character at a position, as a string, or a copy of the element | `Unsupported` for another kind, then for a position out of range | `operations::ex1_list_length_element_and_slice`, `operations::ex2_strings_count_characters`, `resources::elements_of_values_are_read_within_their_exact_bounds` |
| `Value::slice` | `text`, `list`, `tuple` | the part of a range, as a value of the same kind | `Unsupported` for another kind, then for an end beyond the length; then `InvalidInterval` for a start after the end | `operations::slices_and_concatenations_of_generated_values`, `resources::slices_are_made_within_their_exact_bounds` |
| `Value::concatenate` | two of `text`, two of `list` or two of `tuple` | the contents of the first value and then of the second | `Unsupported` for two values of any other kinds | `operations::ex3_concatenation_and_display`, `operations::a_type_mismatch_comes_before_the_cost_of_the_result`, `resources::concatenations_are_made_within_their_exact_bounds`, `incremental::a_concatenation_beyond_u64_exceeds_every_limit` |
| `Value::equal` | every kind | the [three-valued equality](#unified-truth-system) | none; two kinds are `Truth::False` | `operations::ex7_equality_is_three_valued`, `resources::nested_values_are_compared_within_their_exact_bounds` |
| `Value::field` | `record` | a copy of the value of a field | `Unsupported` for another kind, then for a missing field | `resources::fields_and_entries_are_found_within_their_exact_bounds` |
| `Value::lookup` | `map` | a copy of the value of a key | `Unsupported` for another kind, then for a missing key | `resources::fields_and_entries_are_found_within_their_exact_bounds` |
| `Value::contains_key` | `map` | whether an entry has a key | `Unsupported` for another kind; a missing key is the answer `false` | `resources::fields_and_entries_are_found_within_their_exact_bounds` |

#### Display of collection values

`Value::display` returns the canonical text of a value of any kind. A
collection value displays in the constructor forms of the
[input grammar](../../semantics.md#extended-scope-masks-literals-strings-and-programs):

- `text`: the characters between double quotes, with `\"`, `\\`, `\n`, `\r`
  and `\t` for the quote, the backslash, the line feed, the carriage return and
  the tab, and `\u{...}` in lowercase hexadecimal without leading zeros for
  every other control character;
- `list` and `tuple`: `list(e1, e2)` and `tuple(e1, e2)`, with `tuple(e1)` for
  one element and `list()` and `tuple()` for none;
- `record`: `record(a: v, b: w)` with the keys as they are, in their order, and
  `record()`;
- `map`: `map(true: v, 2: w, "c": u)` in the order of the keys, with truth keys
  as `true` and `false`, integer keys in decimal and text keys as `text`, and
  `map()`.

An element displays as the value does on its own. The text depends only on the
stored form, so it does not depend on the way in which the value was built. The
display is for reading, and the wire encoding for identity: a symbol displays as
its name, so the symbol `true` and the truth value display alike, and so do the
symbol `unknown`, `Truth::Unknown` and `Evidence::Unknown`; the display of a
kind of an answer is the text field of its
[answer line](../../semantics.md#output-lines), so that of a `function-value`,
`query` or `series` leaves out its condition and its scope, and that of a
`rational-function` or `partial-fractions` its conditions; and the display of
an atom may hold a comma, as that of a polynomial or of an
[iterator](#display-of-iterators) does. A `number-field` without an embedding, which
no answer holds, displays as `field(p)` with the minimal polynomial `p`, without an
index, and so does the field of a `field-element`
(`payload_tests::a_number_field_without_an_embedding_has_a_text`).

Every step of the walk over the containers charges one unit, and every piece of
text is charged by `Context::charge_output` before it is written. A failure
returns the error alone and no part of the text. The bits of an integer key and
of a number are checked against `max_integer_bits` before their conversion to
decimal. The walk holds the open containers on one explicit stack, and
`AtomPayload::write_display`, which writes an atom, never calls
`Value::display`, so nesting takes no native recursion.

The forms of `fmt::Debug` walk no nesting, since a debug form has no context to
charge a walk over the elements to. A value shows its kind, tag and cost, and
`List`, `Tuple`, `Record` and `Map` show the number of their elements or
entries and none of them. The exception is `Text`, which holds no other value:
its debug form shows the whole string, without a charge
(`values::debug_output_names_every_kind`).

The tests are
`src/value/tests.rs::algebraic_numbers_and_results_display_as_in_their_answers`
for the payloads of algebraic numbers, evidence and results made of terms, one test
for each of the 20 kinds of `src/value/payload_tests.rs` for the numerical values,
the number fields, the random streams and the other results, and
`values::displays_determine_the_kind`,
`resources::displays_are_written_within_their_exact_bounds` and
`operations::deep_values_are_operated_on_without_native_recursion` in
`src/value/collection/tests.rs`, and one test for each kind in `tests/value.rs`,
`<kind>_value_display_determinism_and_output_bounds`; for `iterator` they are
`iterator_display_determinism_and_output_bounds` and
`iterator_display_grammar_parses_back`, for `random-stream`
`random_stream_display_determinism_and_output_bounds` and
`random_stream_display_grammar_parses_back`, and those of `user-function` and `program` are
`<kind>_display_determinism_and_output_bounds` and `<kind>_display_reads_back`.

#### Storage cost formulas

Costs are `(nodes, bytes)` pairs. A container adds the costs of its elements
or values to its own cost, and a record or map adds the cost of every key. All
sums are checked: a sum beyond `u64::MAX` exceeds every limit and is reported
with `LimitAmount::Bound(u64::MAX)`; the first addition that overflows is
reported as `LimitField::Nodes` when its nodes overflow and as
`LimitField::StorageBytes` otherwise. The tests are in
`src/value/collection/tests.rs`, and that of an iterator in
`src/value/collection/iteration/tests.rs`.

| Part | Cost | Test |
| --- | --- | --- |
| Container: `list`, `tuple`, `record`, `map` | `(1, 8)` | `formulas::a_container_costs_one_node_and_eight_bytes` |
| String of $b$ UTF-8 bytes | `(1, 8 + b)` | `formulas::a_string_costs_one_node_and_eight_bytes_plus_its_utf8_bytes` |
| Record key of $b$ UTF-8 bytes | `(0, b)` | `formulas::a_record_key_adds_its_utf8_bytes_and_no_node` |
| Map key `MapKey::Text` of $b$ UTF-8 bytes | `(0, b)` | `formulas::a_text_map_key_adds_its_utf8_bytes` |
| Map key `MapKey::Integer` of bit length $\ell$ | `(0, l + 4)`, the bytes of the integer as a value | `formulas::an_integer_map_key_adds_its_bit_length_plus_four_bytes` |
| Map key `MapKey::Bool` | `(0, 1)`, the bytes of a truth value | `formulas::a_truth_map_key_adds_one_byte` |
| Iterator, beside its stages | `(1, 8)` | `iterator_costs_follow_the_formula_and_each_limit_is_exact` |
| Stage of an iterator whose forecast has $f$ bytes | `(1, 16 + f)`, and 8 bytes more for every position and every source of an enumeration | `iterator_costs_follow_the_formula_and_each_limit_is_exact` |
| Integer of bit length $\ell$ in a stage | `(1, l + 4)`, the cost of the integer | `iterator_costs_follow_the_formula_and_each_limit_is_exact` |
| Value in a stage, also the element that waits in a `zip` and a source of an enumeration | its cached cost | `iterator_costs_follow_the_formula_and_each_limit_is_exact` |
| User function in a `map` or a `filter` stage | its [cost as a value](../program/contract.md#capture-by-freeze-closure-semantics) | `iterator_costs_follow_the_formula_and_each_limit_is_exact` |

The forecast of a stage has $f = \lceil \ell / 8 \rceil$ bytes when it is a
number of bit length $\ell$, so none for the number zero, and $f = 0$ when it is
not. An iterator adds the costs of all its stages, those of the two sides of a
`zip` and of the source of a `map` or a `filter` included, and `(1, 8)` once. The range from 0 to 2 in steps of 1 costs
`(5, 40)`: `(1, 8)` for the iterator, `(1, 17)` for its stage, whose forecast 2
has one byte, and `(1, 4)`, `(1, 6)` and `(1, 5)` for the integers 0, 2 and 1.

The cached cost equals the cost computed from the stored form after every
construction, insertion, deletion, replacement, slice and concatenation
(`incremental::sequences_keep_their_cost_under_random_changes` and
`incremental::keyed_containers_keep_their_cost_under_random_changes`), and the
overflow of either component is tested by
`costs::name_the_component_that_overflows` and
`incremental::a_sum_beyond_u64_exceeds_every_limit`.

#### Work and complexity

Below, $n$ is the number of elements or entries of the container, $N$ the
number of nodes of the value and $b$ the bytes of the keys and strings that an
operation reads or copies. Every step of a traversal charges one unit; a
comparison of two strings or keys charges the smaller of their byte costs plus
one before it reads them, and a copy charges the nodes and bytes of its result.

| Operation | Work | Test |
| --- | --- | --- |
| `Value::storage` | $O(1)$, uncharged | `depth_independence::copies_and_comparisons_of_deep_lists_compute_no_cost` |
| `Value::clone_checked` | one unit | `depth_independence::copies_and_comparisons_of_deep_lists_compute_no_cost` |
| `Value::equal`, `Value::stored_eq` | $O(N + b)$ for the smaller value; no cost is computed again | `depth_independence::copies_and_comparisons_of_deep_lists_compute_no_cost`, `equality::strings_are_charged_by_the_shorter_length_before_comparing` |
| Sort of the keys in `Record::from_entries` and `Map::from_entries` | at most $n \lceil \log_2 n \rceil$ comparisons | `keys::doubling_the_keys_multiplies_the_comparisons_by_at_most_two_and_a_half` |
| Constructors, beside the sort | $O(N + b)$ | `values::constructors_charge_their_parts_their_cost_and_their_steps`, `copies::copies_every_kind_and_charges_one_unit_per_step` |
| `get` of `List`, `Tuple` | $O(N + b)$ of the element, whatever else the container holds | `accessors::reads_charge_the_values_that_they_copy` |
| `get` of `Record`, `Map` | at most $\lfloor \log_2 n \rfloor + 1$ comparisons of keys and $O(N + b)$ of the value | `keys::the_search_finds_every_key_in_logarithmic_comparisons`, `accessors::reads_charge_the_values_that_they_copy` |
| `Value::length` | one unit; for a string, one for every byte | `operations::work_follows_the_parts_that_are_read_or_copied` |
| `Value::element` | as `get`; for a string, $O(b)$ of the string | `accessors::reads_charge_the_values_that_they_copy`, `operations::work_of_strings_follows_the_bytes_that_are_read_or_copied` |
| `Value::slice` | $O(N + b)$ of the result, whatever else the value holds; for a string, $O(b)$ of the string | `operations::work_follows_the_parts_that_are_read_or_copied`, `operations::work_of_strings_follows_the_bytes_that_are_read_or_copied` |
| `Value::concatenate` | $O(N + b)$ of the result | `operations::work_follows_the_parts_that_are_read_or_copied`, `operations::work_of_strings_follows_the_bytes_that_are_read_or_copied` |
| `Value::field`, `Value::lookup`, `Value::contains_key` | as `get`; `contains_key` without the copy of the value | `keys::the_search_finds_every_key_in_logarithmic_comparisons`, `operations::work_follows_the_parts_that_are_read_or_copied`, `resources::fields_and_entries_are_found_within_their_exact_bounds` |
| `Value::display` of a collection value | one unit for every element, entry and container, the output bytes, and the work of the display of every atom | `operations::work_follows_the_parts_that_are_read_or_copied` |
| `iter` and `values` | $O(N + b)$ of the container | `accessors::reads_charge_the_values_that_they_copy` |
| `Value::from_text`, `from_list`, `from_tuple`, `from_record`, `from_map` | $O(N)$, one traversal | `values::constructors_charge_their_parts_their_cost_and_their_steps`, `costs::agree_with_the_cost_formula` |

### Collection commands

Nine operations in the [command entry](../command/contract.md#the-dispatch-table)
expose collection operations and literal evaluation through `execute`,
`Session::execute` and `session-set`: `col-len`, `col-elem`, `col-slice`,
`col-concat`, `col-equal`, `col-field`, `col-lookup`, `col-contains` and
`literal`. Every one reads `input`, ignores `variable`, is non-mutating and
needs no session. `col-specialized` (`COL-R15`) is deferred to release 0.6 and
is not registered in release 0.3 (requesting it fails at step 2 with
`FaultKind::Unsupported` as an unknown operation).

| Operation | Operands | Result | Behavior and check order |
| --- | --- | --- | --- |
| `col-len` | `input` (`literal_input`) | `Answer::Term` | Number of characters (`text`), elements (`list`, `tuple`) or entries (`record`, `map`); `FaultKind::Unsupported` for other kinds |
| `col-elem` | `input`, `position` (`literal_input`) | the `Answer` of the element | Checks that `input` is a sequence (`text`, `list`, `tuple`) at operand 0 before converting `position` to a non-negative `usize` at operand 1; returns the one-character string or element; `FaultKind::Unsupported` if out of range |
| `col-slice` | `input`, `start`, `end` (`literal_input`) | `Answer::Text`, `Answer::List`, or `Answer::Tuple` | Checks that `input` is a sequence at operand 0 before converting `start` and `end` to non-negative `usize`; checks `end > len` (`FaultKind::Unsupported`) before `start > end` (`FaultKind::InvalidInterval`); returns the half-open slice `[start, end)` |
| `col-concat` | `input`, `right` (`literal_input`) | `Answer::Text`, `Answer::List`, or `Answer::Tuple` | Concatenates two strings, two lists or two tuples; `FaultKind::Unsupported` on kind mismatch or non-sequence |
| `col-equal` | `input`, `right` (`literal_input`) | `Answer::Truth` | Three-valued structural equality via `Value::equal` over values of any kind |
| `col-field` | `input` (`literal_input`), `field` (`identifier`) | the `Answer` of the field value | Validates `field` as `[A-Za-z_][A-Za-z0-9_]*` (`FaultKind::Syntax` with span on invalid text, never looked up as a session binding), then returns the record field or `FaultKind::Unsupported` if `input` is not a record or lacks the field |
| `col-lookup` | `input`, `key` (`literal_input`) | the `Answer` of the entry value | Checks that `input` is a `map` at operand 0 before converting `key` to `MapKey` at operand 1; returns the entry value or `FaultKind::Unsupported` if absent |
| `col-contains` | `input`, `key` (`literal_input`) | `Answer::Truth` | Checks that `input` is a `map` at operand 0 before converting `key` to `MapKey` at operand 1; returns `Truth::True` or `Truth::False` |
| `literal` | `input` (`literal_input`) | the `Answer` of the value | Evaluates any literal, collection, string, truth value, expression or bound name and returns its value with its exact `Answer` variant |

- **Operand reading and unbound bare names.** All `literal_input` operands of
  `col-len`, `col-elem`, `col-slice`, `col-concat`, `col-field`, `col-lookup`
  and `col-contains` reject an input or role whose whole text is one bare symbol
  without a binding as soon as that operand is read in step 7, failing with
  `FaultKind::UnknownSymbol`, without a span, at that operand's index — in both
  `Session::execute` and stateless `execute` (where no symbol has a binding).
  Thus `col-concat` of `missing` with `right = "1 +"` fails with
  `UnknownSymbol` at operand 0 before reading `right`, and `col-elem` of `1`
  with `position = "missing"` fails with `UnknownSymbol` at operand 1. By
  contrast, `literal` and `col-equal` accept every value and keep an unbound
  bare symbol as a symbol term (`Answer::Term`). In every `literal_input`
  operand, `true` and `false` always read as `Truth::True` and `Truth::False`,
  even if a session binds `true` or `false`; a bare bound name inside a
  container copies its stored value whole without counting its nested levels
  toward `max_depth`, while a parenthesized name `(r)` is read as an expression
  ([bound names in operands](../session/contract.md#bound-names-in-operands)).
- **Position and map-key conversions.** Non-negative integer positions for
  `col-elem` and `col-slice` are converted from exact integer terms to `usize`
  without truncation: negative numbers, non-integer rationals, integers
  $\ge 2^{64}$ (such as $2^{64}$ or $2^{200}$) and non-numeric values fail with
  `FaultKind::Unsupported` without a span at the operand index of the position.
  Because sequence kind is checked before position conversion, `col-elem` of `1`
  with `position = "1/2"` fails at operand 0. Map keys for `col-lookup` and
  `col-contains` accept definite truth values (`true`, `false`), exact integers
  of arbitrary precision (charged by integer storage bytes plus one) and strings
  (charged by UTF-8 bytes plus one); `Truth::Unknown` and any other value kind
  fail with `FaultKind::Unsupported` without a span at the `key` operand index
  after the `map` kind check at operand 0. A failed charge of the key is at the
  `key` operand index too. Every other error of step 8 is at the operand 0: a
  position at or beyond the length, an end beyond the length, a start after the
  end, an input that is no record, an absent field or key, and two values that
  cannot be joined. So `col-elem` of `[1]` with `position = "5"` fails at the
  operand 0, and with `position = "2^64"` at the operand 1.
- **Field names in `col-field`.** The `field` operand is trimmed of ASCII
  whitespace, charged by its bytes plus one and checked as an identifier
  `[A-Za-z_][A-Za-z0-9_]*` (including reserved names and keywords such as
  `then`, `pi`, `i`, `undefined`, `true`, `false` and `list`). It is never
  looked up in session bindings, so a binding named `field` does not shadow a
  record field named `field`. Any non-identifier text (such as `""`, `"\"a\""`,
  `"1a"` or `"a-b"`) fails with `FaultKind::Syntax` carrying the trimmed span at
  operand 1.
- **Structural equality in `col-equal`.** `col-equal` delegates to
  `Value::equal`, so two values of different kinds compare `Truth::False`, two
  `Truth::Unknown` values compare `Truth::Unknown`, two terms decide equality as
  the term core does (equal canonical terms give `Truth::True`, distinct numbers
  give `Truth::False`, and other pairs give `Truth::Unknown`), and collections
  fold element comparisons with `Truth::and`.
- **`literal` compared with `simplify` and `eval`.**

| Property | `literal` | `simplify` | `eval` |
| --- | --- | --- | --- |
| Start symbol | `literal_input` | `input` | `input` |
| Free symbol (e.g., `x`) | `Answer::Term` (`value` line) | `Answer::Term` (`value` line) | `FaultKind::UnknownSymbol` |
| `true` / `false` | `Answer::Truth` (`answer` line; never shadowed by session bindings) | `Answer::Term` (symbol `true` / `false`); when a session binds the name, what `simplify` gives for any other bound name | `FaultKind::UnknownSymbol`; when a session binds the name, what `eval` gives for any other bound name |
| Strings and collection literals | `Answer::Text`, `List`, `Tuple`, `Record`, `Map` (`answer` line) | `FaultKind::Syntax` | `FaultKind::Syntax` |
| Bare bound name in a session | returns any stored value whole with its `Answer` variant | returns non-`term` / non-rational-function / non-factorization / non-squarefree stored values whole; canonicalizes terms | evaluates bound expression to a closed `Answer::Term` |
| `session-set` support | yes | yes | yes |

### Iterators

An iterator, `IteratorValue`, is a state from which a sequence of values
follows, one element after another. Its value has the kind `iterator` and is an
atom of the collection values that hold it. The operations that make a step and
that collect the elements in a list are
[below](#steps-and-materialization).

- **Stages.** An iterator holds one of eight root stages: a range, a count
  without end, one value again and again, a list, a `zip` of two iterators, a
  `map` or a `filter`, which applies a [user function](../program/contract.md) to the
  elements of another iterator, or
  an enumeration, which is a product, the permutations or the combinations. A
  finished iterator keeps its stage; there is no stage of its own for it, and
  the empty iterator that some constructors return goes through an empty list.
- **Conventions.** A range includes its start and excludes its end; it goes up
  for a positive step and down for a negative one, and a step of zero fails with
  `FaultKind::InvalidInterval`. The positions of a list and of an enumeration
  count from zero. An enumeration chooses positions and not values, so equal
  elements at two positions are two choices, and it yields its choices in the
  lexicographic order of their positions: the last position moves first. A step
  of a `zip` asks one side only, first the left one and then the right one. A
  `map` and a `filter` hold the function as a value, with what it has captured, so
  they go on as before when its name gets another function. The constructor does not
  look at the number of its parameters: with another number than one the step that
  calls it fails with `FaultKind::InvalidBinding`, as a call in a program does. The
  constructors and the step state these rules only in their documentation, so
  they do not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions).
- **Sharing.** Every stage is a node behind a reference count. A copy of an
  iterator shares its root, and a `zip`, a `map` and a `filter` share the stages of
  the iterators that they are made of. A
  step and the collection of the elements move only the nodes that they hold
  alone in place; a node with another holder never changes, and a changed copy of
  it shares its parts. The storage cost and every charge count a shared part once
  for each holder, as if it were a copy, and the work of a step does not depend
  on the holders (`the_work_of_a_step_does_not_depend_on_other_holders`,
  `the_work_with_functions_does_not_depend_on_other_holders`).
- **Construction order.** A constructor checks its arguments, computes the cost
  of its result from the cached costs of its parts, checks the cost by the rules
  of `Context::check_storage` at `LimitScope::Value`, charges it, and only then
  allocates the result. The error names the limit of the first addition that
  exceeds one, the nodes before the bytes. A constructor computes no element. A
  failure returns no iterator and leaves the arguments and `Context::retained()`
  as they were.
- **Forecast.** `IteratorValue::forecast` answers how many elements are left:
  `Exact(n)`, `Unknown` or `Never`. `Exact(n)` means that a run yields at most $n$
  elements, and exactly $n$ when it ends, `Never` that no run ends, and `Unknown` that
  the state does not tell. More holds without a `filter`, as long as no user function
  stops a step: with `Exact(n)` the run yields $n$ elements and ends, and with `Never`
  it yields elements without end. A `filter` can take this away: a `zip` of a list of
  three elements with a `filter` that rejects every element of a counter has the
  forecast `Exact(3)`, yields nothing and never ends. The number of a range is
  $\lceil \lvert e - s \rvert / \lvert d \rvert \rceil$
  for the start $s$, the end $e$ and the step $d$ when the step leads towards the
  end, and zero otherwise. That of a `zip` is the smaller of the forecasts of its
  sides, where `Never` is larger than every number; an element of the left side
  that waits for its partner still counts to the left side. When one side is
  `Unknown`, so is the forecast of the `zip`, unless the other side has no element
  left. A `map` has the forecast of its source, and so has a
  `filter` when its source has no element left or never ends; any other `filter` is
  `Unknown` (`a_filter_forecasts_only_the_end_and_endlessness`). Apart from it no stage is `Unknown` by itself. A forecast follows from the
  state of the stage and is not a part of the stored form.
- **Check of a forecast.** The elements can be collected in a list only when the
  list fits the limits beside what the request retains. It costs at least one node
  and eight bytes and one node for every element of an exact forecast. A
  crate-internal check compares these bounds with `max_nodes` and then with
  `max_storage_bytes`, refuses an iterator that never ends with `ResourceLimit`
  naming `max_nodes`, and charges nothing and changes nothing
  (`the_forecast_is_checked_without_a_charge`). `IteratorValue::materialize`
  calls it before the first step and before it observes a cancellation or a
  deadline (`a_forecast_rejects_before_the_first_step`).
- **Equality.** Two iterators have equal stored forms when they have the same
  stages in the same states over values of equal stored forms. `Value::equal`
  answers `Truth::True` for them and `Truth::Unknown` for any other two iterators,
  never `Truth::False`: the ranges from 0 to 3 and from 0 to 4 in steps of 2 yield
  the same elements. The comparison walks the stages, the iterators inside the
  values that they hold and the containers around them with one explicit worklist.
  Every step of the walk charges one unit, and that both sides share a node does
  not shorten it.
- **Release.** Dropping the last holder of an iterator releases what it holds
  with an explicit worklist too, through the sides of a `zip`, the source of a `map` or
  a `filter`, the iterators that
  a stage holds as a value, and the containers that hold iterators. A part with
  another holder only loses a reference. The worklists of both walks have at most
  a few entries for every level of the nesting, however many elements the
  containers have
  (`iterator_worklists_follow_depth_instead_of_sibling_width`,
  `iterator_worklists_bound_deep_shared_and_final_owner_paths`). An entry of the
  release, unlike one of the comparison, holds a reference to every iterator in
  the values that one stage held, so the memory of the release also grows with
  the number of iterators side by side.

The tables follow the rules of the tables of the
[collection values](#constructors-and-accessors). Their tests are in
`src/value/collection/iteration/tests.rs`;
`constructors_store_the_first_state_with_its_forecast_and_cost` and
`iterators_are_built_and_stepped_within_their_exact_bounds` cover every
constructor of `IteratorValue`, the latter with exactly the work, nodes and bytes
that it needs and with one unit less of each, cancelled at every charge and with
an expired deadline.

| Constructor | Result | Fault | Tests |
| --- | --- | --- | --- |
| `IteratorValue::range` | the integers from a start in steps, up to but excluding an end | `InvalidInterval` for a step of zero | `ranges_forecast_the_integers_before_their_end`, `zero_steps_and_values_that_are_no_list_are_refused` |
| `IteratorValue::counter` | the integers from a start in steps, without end | `InvalidInterval` for a step of zero | `zero_steps_and_values_that_are_no_list_are_refused` |
| `IteratorValue::repeat` | one value, again and again | none | `iterators_are_built_and_stepped_within_their_exact_bounds` |
| `IteratorValue::list` | the elements of a list, in their order | `Unsupported` for a value that is no list | `zero_steps_and_values_that_are_no_list_are_refused` |
| `IteratorValue::zip` | the pairs, as tuples, of the elements of two iterators, up to the end of the first one that ends | none | `a_zip_forecasts_the_side_that_ends_first`, `a_zip_names_the_first_limit_that_its_cost_exceeds` |
| `IteratorValue::map` | the results of a user function for the elements of an iterator | `Unsupported` for a value that is no user function | `a_map_gives_results_and_a_filter_gives_elements` |
| `IteratorValue::filter` | the elements of an iterator for which a user function gives `Truth::True` | `Unsupported` for a value that is no user function | `a_map_gives_results_and_a_filter_gives_elements` |
| `IteratorValue::product` | the tuples of one element of each list, and the empty tuple alone for no list | `Unsupported` for a source that is no list | `choices_of_no_positions_are_the_product_without_factors`, `enumerations_without_a_choice_are_the_empty_list`, `zero_steps_and_values_that_are_no_list_are_refused` |
| `IteratorValue::permutations`, `combinations` | the tuples of $k$ elements of a list at distinct positions, or at increasing ones; the empty tuple alone for $k = 0$, and none for a $k$ beyond the length | `Unsupported` for a source that is no list | `choices_of_no_positions_are_the_product_without_factors`, `enumerations_without_a_choice_are_the_empty_list`, `zero_steps_and_values_that_are_no_list_are_refused` |
| `Value::from_iterator` | the value of an iterator, with its cost | none | `iterator_costs_follow_the_formula_and_each_limit_is_exact` |

| Accessor | Result | Fault | Tests |
| --- | --- | --- | --- |
| `IteratorValue::forecast` | the forecast, borrowed, without a charge | none | `constructors_store_the_first_state_with_its_forecast_and_cost` |
| `Value::as_iterator` | the iterator, borrowed, or `None` for a value of another kind | none | `accessors::a_payload_is_borrowed_by_the_accessor_of_its_kind_only` in `src/value/collection/tests.rs` |

`zip` is a method of its left side, and `map` and `filter` are methods of their source.
The work of the operations is below, with
$N$ and $b$ as in the [table above](#work-and-complexity).

| Operation | Work | Test |
| --- | --- | --- |
| Constructors of `IteratorValue` | the nodes and bytes of the cost of the result, the arithmetic of the forecast, and a constant number of units for every source and position of an enumeration | `iterators_are_built_and_stepped_within_their_exact_bounds` |
| `Value::from_iterator` | one unit | `iterator_costs_follow_the_formula_and_each_limit_is_exact` |
| `Value::equal`, `Value::stored_eq` | $O(N + b)$ for the smaller value | `iterators_are_compared_within_their_exact_bounds` |
| `Value::display` | the output bytes, and one unit for every length and every position of an enumeration | `iterators_are_displayed_within_their_exact_bounds` |

The other tests of iterators as values, beside those of the steps, are
`equal_iterators_compare_by_their_stored_forms`,
`parts_held_twice_are_released_with_their_last_holder`,
`iterator_leaf_fallback_matches_independent_pair_classes` and
`iterator_leaf_fallback_keeps_deep_mixed_captures_on_a_fixed_stack`.

#### Steps and materialization

`IteratorValue::step` makes one step. It answers an `IteratorAdvance` with the
`outcome` of the step and `next`, the iterator after it.
`IteratorValue::materialize` steps until the iterator ends and answers the list
of its elements. Both leave the iterator that they are called on as it is, and
both are the same loop, `Cursor::poll` in
`src/value/collection/iteration/driver.rs`. They return `Settled`, whose value is
the only case that occurs without a user function; a state comes from a `filter` whose
function does not decide, or from a call that ends in one.

- **Outcomes.** `IteratorStep` is `Yield` with the next element, `Skip` for a
  step that gives no element although a later one may, or `Done`. A step of a
  `map` or a `filter` asks its source, and answers `Skip` or `Done` when that does. For
  an element the `map` yields the result of its function; the `filter` yields the
  element for `Truth::True` and answers `Skip` for `Truth::False`, and its other answers
  are [above](#unified-truth-system). A step of a
  `zip` asks one of its sides. The element of the left side then waits in the
  stage and the step answers `Skip`; the next step asks the right side and yields
  the pair as a tuple. A side that is a `zip` can answer `Skip` itself, which the
  outer one passes on. A `zip` ends when the side that it asks ends, so the
  elements of a longer right side are not asked for, and one element of a longer
  left side waits for good
  (`zip_takes_three_steps_and_ends_with_the_input_it_consults`).
- **End.** A step that answers `Done` changes nothing: `next` is the iterator
  that was asked, with its stage, its sources and an element that waits, and
  every further step answers `Done` again
  (`finished_iterators_stay_finished_and_keep_their_stage`). An iterator that has
  ended has the forecast 0 and still costs what it holds.
- **Calls.** A step calls a function for each `map` and each `filter` on its path that
  gets an element, the innermost one first. The call runs as in a
  [program](../program/contract.md), in a frame of its own, and the iterator takes none.
  `IteratorValue::step` and `IteratorValue::materialize` run it without a session, where
  a free name that the function has not captured is a symbol and nothing is assumed; the
  [commands](#iterator-commands) and programs run it under the assumptions of the
  session. The loop stops at the call and goes on with its result, so a function that
  goes through an iterator of its own takes no native stack
  (`a_function_of_a_step_goes_through_another_iterator` in
  `src/command/program/iterator_tests.rs`).
- **Integers.** The bits of an integer are checked against `max_integer_bits` by
  the step that yields it and not by the one before, which stores it
  (`a_counter_reports_the_integer_limit_only_at_the_step_that_needs_it`). A range
  stores its end in the place of an integer at or past it, so its state never has
  more bits than its arguments
  (`signed_big_ranges_have_exact_remaining_forecasts_and_no_sentinel_overflow`).
- **Depth.** Neither operation checks the nesting of the iterator or of a result
  against `max_depth`. Each value that a step makes is checked by its own
  constructor, and only `Term::number` reads that limit: the step of a range or a
  count that yields an integer fails when `max_depth` is 0, and the elements of a
  list are yielded under that limit too, however deep they are
  (`one_level_beyond_max_depth_is_refused`).
- **Errors.** Without a user function both fail with `ResourceLimit`, `Cancelled` or
  `DeadlineExceeded` only. With one they also have the errors of its calls,
  `FaultKind::InvalidBinding` for a function that does not take one argument, and
  `FaultKind::Unsupported` for a `filter` whose function gives no truth value
  (`a_filter_decides_by_a_truth_value_and_a_function_may_end_in_a_state`). `materialize` refuses an iterator that never ends with `ResourceLimit`
  naming `max_nodes`. A failure gives no part of the result, and it leaves the
  iterator and `Context::retained()` as they were
  (`iterators_are_built_and_stepped_within_their_exact_bounds`,
  `random_requests_end_with_their_value_or_a_listed_error`). The positions of an
  enumeration are [checked](#canonical-forms-of-iterators-user-functions-and-programs)
  by every step that moves them.
- **Storage.** During a step the whole cost of the iterator is reserved, and
  beside it that of the value on its way up; `materialize` also keeps the cost of
  the list of the elements so far, which starts at `(1, 8)`, and between two steps
  that of the iterator
  (`accumulator_admission_includes_the_live_cursor_before_append`,
  `existing_iterator_measurement_does_not_recount_frames_but_copy_reserves_pending`).
  No part is counted twice: what is replaced is given up before what replaces it
  is checked, and a new value is checked, charged and made before it is reserved,
  since its constructor checks it beside everything that is reserved
  (`values_beyond_a_limit_are_refused_before_their_charge`). While a function runs, the
  iterator, the list so far and the element that a `filter` keeps stay reserved, beside
  the frame of the call and what it holds. This holds
  - for each stage on the path, from the leaf to the root, which gets its new
    state while the stages above it still have the old one;
  - for the pair of a `zip`, in the place of the element that waited and of the
    one from the right side;
  - for an element that goes into the list, in the place of the element and of the
    list before it;
  - and for the list at the end, which `Value::from_list` checks once more after
    the iterator and the list of the elements are given up.

  An enumeration makes its tuple first and then moves its positions, and the copy
  on which it moves $w$ of them, `(1, 8w)`, is counted beside both. The range from
  0 to 2 in steps of 1 costs `(5, 40)`; after its first step it costs `(5, 41)`
  and the 0 that it yields costs `(1, 4)`, so the step needs `(6, 45)`
  (`existing_iterator_measurement_does_not_recount_frames_but_copy_reserves_pending`).
  These limits hold whatever `max_work` allows
  (`storage_limits_hold_without_a_work_limit`).

The path of a step runs from the root through the side that each `zip` asks to
the stage that answers. The own cost of a stage is what the
[cost formulas](#storage-cost-formulas) give for the stage and for the integers in
it: its node, its forecast, its integers and its positions, without the stages
and values that it holds. A step adds up these charges, and
`iterators_are_built_and_stepped_within_their_exact_bounds` states their sums,
worked out by hand, for twelve steps of nine iterators and for the lists of seven:

| Part | Work |
| --- | --- |
| Call of `step` or `materialize` | one unit |
| Stage on the path | two units, also when the step ends the iterator |
| Stage on the path, unless the step ends the iterator | the nodes and the bytes of its own cost in the new state |
| Range | one unit for each comparison with the end, before and after, and one for the next integer |
| Count | one unit for the next integer |
| Integer that is yielded | its nodes and bytes, one unit for the term and one for the value |
| Value that is repeated | its nodes and bytes |
| Element of a list | as `List::get` |
| Enumeration that has not ended | one unit for each source and for each position, whether or not the stage is shared; the nodes and bytes of the tuple, the walks that compute the costs of the chosen elements and copy them, and `Value::from_tuple`; and the move to the next positions |
| Forecast of any of these stages that is a number | one unit |
| Forecast of a `zip` | one unit when an element waits beside a number, one to compare two numbers, and the bytes of the result |
| Forecast of a `map` or a `filter` | the bytes of the result |
| Element that a `map` or a `filter` on the path gets | the work of the call, one unit for its result, and for a `filter` one more for the copy of the element that the function gets |
| Each pair that a `zip` on the path completes | as `Tuple::from_values` and `Value::from_tuple` |
| List of `materialize` | the nodes and bytes of the empty list; for each element, its nodes and bytes and the steps of its copy; and `Value::from_list` at the end |

The work of one step, for a path of $d$ stages:

| Step | Computed costs of a stage | Work | Test |
| --- | --- | --- | --- |
| Any that yields or skips | $d$ | $O(d)$, the bytes of the integers and forecasts in the stages on the path, the value that the leaf yields, and the tuple of every `zip` that completes a pair, with copies of its two parts; one step can complete a pair at every `zip` on the path | `a_step_computes_the_cost_of_the_nodes_on_its_path_only`, `iterators_are_built_and_stepped_within_their_exact_bounds`, `one_step_completes_a_pair_at_every_zip_whose_left_element_waits` |
| With functions | $d$ | as above, and the work of a call for each `map` and each `filter` on the path that gets an element | `iterators_are_built_and_stepped_within_their_exact_bounds` |
| That ends the iterator | 0 | $O(d)$ | `a_step_computes_the_cost_of_the_nodes_on_its_path_only` |
| Of a list | $d$ | as above, whatever the length of the list | `doubling_the_steps_multiplies_the_cost_calls_by_at_most_two_and_a_half` |
| Of a product of $m$ sources | $d$ | $O(m)$ more | `iterators_are_built_and_stepped_within_their_exact_bounds` |
| Of the combinations of $k$ elements | $d$ | $O(k)$ more | `iterators_are_built_and_stepped_within_their_exact_bounds` |
| Of the permutations of $k$ elements | $d$ | $O(k^3)$ more, whatever the length of the source, since the search for the next positions reads the chosen ones for each candidate at each place | `the_work_of_a_permutation_step_is_cubic_in_its_positions_only` |

The work of `materialize`:

| Part | Work | Test |
| --- | --- | --- |
| Check of the forecast | $O(1)$, uncharged | `the_forecast_is_checked_without_a_charge` |
| Steps | the sum of the steps above; no step computes the cost of a source again or copies a stage beside its path | `doubling_a_list_multiplies_the_cost_calls_of_its_materialization_by_at_most_two_and_a_half` |
| Result | $O(N + b)$ of the list, whose elements are copied into it once | `iterators_are_built_and_stepped_within_their_exact_bounds` |

A chain of $d$ `zip` stages over leaves that yield values of a bounded cost
therefore takes $d + 1$ steps and $O(d^2)$ work for one element. Nested through
the left sides, each of these steps completes at most one pair and takes $O(d)$
work. Nested through the right sides, the last step completes all $d$ pairs, each
of which copies the ones inside it, and takes $O(d^2)$ work by itself; with
counts from 0 as the leaves it takes $10d^2 + 34d + 40$ units, against $20d + 64$
through the left sides
(`one_step_completes_a_pair_at_every_zip_whose_left_element_waits`).

A step, a comparison, a copy, the display and the release of 100,000 nested `zip`
stages, of as many nested `map` or `filter` stages, and of 100,000 lists and iterators
in turn, run on a native stack of
256 KiB (`a_hundred_thousand_nested_zips_use_a_fixed_stack`,
`a_hundred_thousand_nested_maps_and_filters_use_a_fixed_stack`,
`a_hundred_thousand_alternating_lists_and_iterators_use_a_fixed_stack`); so does
the list of the elements when the innermost left side is empty.

| Operation | Result | Tests |
| --- | --- | --- |
| `IteratorValue::step` | the outcome of one step, and the iterator after it | `positional_enumerations_match_independent_fixed_oracles`, `elements_keep_the_containers_and_keys_that_they_hold`, `cancellation_deadline_and_stricter_receiving_limits_cover_retained_inputs` |
| `IteratorValue::materialize` | the list of all elements, in their order | the same, and `huge_natural_choice_counts_are_empty_instead_of_word_conversion_errors` |

#### Display of iterators

The display of an iterator names its root stage and the state that the stage has
reached, and computes no element:

- a range: `iterator(range, next=0, end=5, step=1)`;
- a count without end: `iterator(count, next=0, step=1)`;
- one value again and again: `iterator(repeat, value=list)`, with the name of the
  kind of the value;
- a list: `iterator(list, position=0, length=3)`;
- a `zip`: `iterator(zip, pending=none)`, or the name of the kind of the element
  of the left side that waits, as in `pending=term`;
- a `map` or a `filter`: `iterator(map, function=inc)` and
  `iterator(filter, function=big)`, with the name of the function;
- an enumeration:
  `iterator(enumeration, kind=product, lengths=[2, 3], positions=[0, 0], done=false)`,
  where the kind is `product`, `permutation` or `combination`, the lengths are
  those of its sources, and `done` is `true` once its last choice, whose positions
  stay, has been yielded. A product without sources shows `lengths=[]` and
  `positions=[]`.

`next` is the integer that the next step yields, and `position` the position of
the element that it yields, if there is one: a range without a further element
has a `next` at or past its `end`, and a list a `position` equal to its
`length`. The text of a range or a count shows the whole state. The others leave
out the values that they hold, the sides of a `zip` and the source of a `map` or a
`filter`, so iterators of
different stored forms can display alike, and the length of the text does not
depend on what is nested.

The bits of an integer are checked against `max_integer_bits` before its
conversion to decimal, and every piece of text is charged by
`Context::charge_output` before it is written. A failure returns no part of the
text. The debug form of an iterator shows its forecast only.

The tests are the two of `tests/value.rs` that
[the display of collection values](#display-of-collection-values) names, and
`iterators_are_displayed_within_their_exact_bounds` in
`src/value/collection/iteration/tests.rs`.

### Iterator commands

Twelve operations in the [command entry](../command/contract.md#the-dispatch-table)
expose controlled iteration through `execute`,
`Session::execute` and `session-set`: `iter-range`, `iter-counter`,
`iter-repeat`, `iter-list`, `iter-map`, `iter-filter`, `iter-zip`, `iter-product`,
`iter-permutations`,
`iter-combinations`, `iter-collect` and `iter-step`. All twelve ignore `variable`,
are non-mutating and can be requested without a session. No literal writes an
iterator, though, so `iter-map`, `iter-filter`, `iter-zip`, `iter-collect` and
`iter-step` give a value
only in a session that binds one or a function that gives one; `execute` without a
session always ends them with an error. `iter-product` reads only its repeatable
`source` role (`Reads::RolesOnly`) and ignores `input` in `Request` and line
mode (while argument mode of the command-line program rejects any non-empty
positional argument with a usage error); the other eleven read `input`. A program can
[run](../syntax/contract.md#commands-that-a-program-may-run) all twelve.

| Operation | Operands | Result | Behavior and check order |
| --- | --- | --- | --- |
| `iter-range` | `input`, `end` (required), `step` (optional, default `1`), all `literal_input` | `Answer::Iterator` | Reads `input`, `end` and optional `step`; converts `start` (operand `0`), `end` and `step` as exact integers, rejecting zero `step` with `FaultKind::InvalidInterval` at `step`'s index; constructs the half-open range via `IteratorValue::range` |
| `iter-counter` | `input`, `step` (optional, default `1`), all `literal_input` | `Answer::Iterator` | Reads `input` and optional `step`; converts `start` (operand `0`) and `step` as exact integers, rejecting zero `step` with `FaultKind::InvalidInterval` at `step`'s index; constructs the unbounded counter via `IteratorValue::counter` |
| `iter-repeat` | `input` (`literal_input`) | `Answer::Iterator` | Reads `input` of any kind, keeping an unbound bare symbol as a symbol term; constructs the unbounded constant iterator via `IteratorValue::repeat` |
| `iter-list` | `input` (`literal_input`) | `Answer::Iterator` | Reads `input`; constructs the list cursor via `IteratorValue::list` (`FaultKind::Unsupported` if not a `list`) |
| `iter-map` | `input`, `function` (required), both `literal_input` | `Answer::Iterator` | Reads `input` and `function`; verifies `input` is an `iterator` at operand `0`, then `function` is a `user-function` at `function`'s index, which only the name of a binding or a [call](../session/contract.md#calls-in-operands) can give; constructs the iterator of its results via `IteratorValue::map` |
| `iter-filter` | `input`, `function` (required), both `literal_input` | `Answer::Iterator` | Reads and checks its operands like `iter-map`; constructs the iterator of the accepted elements via `IteratorValue::filter` |
| `iter-zip` | `input`, `right` (required), both `literal_input` | `Answer::Iterator` | Reads `input` and `right`; verifies `input` is an `iterator` at operand `0`, then `right` is an `iterator` at `right`'s index; constructs the paired iterator via `IteratorValue::zip` |
| `iter-product` | `source` (repeatable `0+`, `literal_input`); `input` and `variable` ignored | `Answer::Iterator` | Reads every `source` entry in table order before any kind check; verifies each `source` is a `list` at its own operand index; constructs the Cartesian product via `IteratorValue::product` (zero sources yields the single empty tuple; any empty source short-circuits to an empty iterator without retaining all sources) |
| `iter-permutations` | `input`, `count` (required), both `literal_input` | `Answer::Iterator` | Reads `input` and `count`; verifies `input` is a `list` at operand `0`, converts `count` at `count`'s index (non-negative exact integer; any count $\ge 2^{64}$ maps to `usize::MAX` and yields an empty iterator); constructs ordered positional choices via `IteratorValue::permutations` |
| `iter-combinations` | `input`, `count` (required), both `literal_input` | `Answer::Iterator` | Reads `input` and `count`; verifies `input` is a `list` at operand `0`, converts `count` at `count`'s index (non-negative exact integer; any count $\ge 2^{64}$ maps to `usize::MAX` and yields an empty iterator); constructs increasing positional choices via `IteratorValue::combinations` |
| `iter-collect` | `input` (`literal_input`) | `Answer::List`, or `Settled::State` | Reads `input`; verifies `input` is an `iterator` at operand `0`; materializes all elements like `IteratorValue::materialize` (refusing unbounded iterators with `ResourceLimit` naming `max_nodes`), and ends in a state where a function or a `filter` does |
| `iter-step` | `input` (`literal_input`) | `Answer::Record`, or `Settled::State` | Reads `input`; verifies `input` is an `iterator` at operand `0`; advances one step like `IteratorValue::step` and returns a canonical record with fields `next` (`iterator`), `status` (`"done"`, `"skip"`, or `"yield"`), and, on `"yield"`, `value`, or ends in a state as `iter-collect` does |

- **Operand reading, unbound bare names, and `iter-product`.** All
  `literal_input` operands of the eleven strict commands (`iter-range`,
  `iter-counter`, `iter-list`, `iter-map`, `iter-filter`, `iter-zip`,
  `iter-permutations`,
  `iter-combinations`, `iter-collect`, `iter-step`, and every `source` entry of
  `iter-product`) reject a bare unbound symbol as soon as that operand is read
  in step 7 with `FaultKind::UnknownSymbol`, without a span, at that operand's
  index — in both `Session::execute` and stateless `execute`. By contrast,
  `iter-repeat` accepts any value and keeps an unbound bare symbol as a symbol
  term, like `literal` and `col-equal`. In `iter-product`, every `source` entry
  is read in table order before any list-kind check runs, so a syntax error or
  unbound bare symbol in a later `source` is reported ahead of a non-list fault
  in an earlier `source`; with zero `source` entries it yields the single empty
  tuple `tuple()`, and if any `source` is an empty list `IteratorValue::product`
  returns the empty iterator without retaining copies of the remaining lists.
- **Step-8 operand indices for every error.** Each step-8 failure carries the
  entry frame of its operation and one specific operand index (without a span):
  - Exact integer conversion in `iter-range` and `iter-counter` checks that the
    operand is an integer term (`FaultKind::Unsupported` otherwise) and charges
    the integer's storage bytes plus one before cloning; both the wrong-kind
    fault and any charge failure (`ResourceLimit`, `Cancelled`,
    `DeadlineExceeded`) report at that operand's index (`0` for `input`,
    `end`'s index for `end`, and `step`'s index for `step`).
  - Zero `step` in `iter-range` and `iter-counter` is checked immediately after
    reading `step` as an integer and fails with `FaultKind::InvalidInterval` at
    `step`'s operand index.
  - Non-negative enumeration count conversion in `iter-permutations` and
    `iter-combinations` checks that `count` is a non-negative integer term
    (`FaultKind::Unsupported` otherwise) and charges one work unit; both the
    wrong-kind fault and any charge failure report at `count`'s operand index.
    A non-negative integer $\ge 2^{64}$ maps to `usize::MAX`, which exceeds
    every in-memory list length and yields an empty iterator without overflow.
  - Kind checks on `input` (`iter-list`, `iter-map`, `iter-filter`, `iter-zip`,
    `iter-permutations`,
    `iter-combinations`, `iter-collect`, `iter-step`) report
    `FaultKind::Unsupported` at operand `0`; the kind checks on `right` in
    `iter-zip` and on `function` in `iter-map` and `iter-filter` report
    `FaultKind::Unsupported` at the operand index of that role;
    each non-list `source` in `iter-product` reports `FaultKind::Unsupported`
    at that `source`'s operand index.
  - Iterator construction (`IteratorValue::range`, `counter`, `repeat`, `list`,
    `map`, `filter`, `zip`, `product`, `permutations`, `combinations`), wrapping into a
    value (`Value::from_iterator`), materialization in `iter-collect`, advancing one
    step in `iter-step`, the calls of functions in both,
    and building the step record (`Value::from_iterator`, `Text::new`,
    `Value::from_text`, `Record::from_entries`, `Value::from_record` in
    `iter-step`) report every fault, `ResourceLimit`, `Cancelled`, and
    `DeadlineExceeded` failure at operand `0`.
- **Extracting values and stepping at the `max_integer_bits` edge.** Because
  `iter-step` returns a `record` (`next`, `status`, and optional `value`) and
  the output line of an `iterator` or `record` shows neither the conditions nor
  the assumptions of the values inside it, retrieving the next iterator or a
  yielded element (including inspecting its own condition or assumptions) uses
  `iter-step` followed by `col-field` on `next` or `value`. When stepping an
  `iter-counter` at the `max_integer_bits` boundary, the step itself can
  succeed — yielding the current integer that fits `max_integer_bits` while
  storing the next integer one step further, whose bit width is not checked
  until a subsequent step attempts to yield it — while serializing the `answer`
  or `committed` line of the step record fails with `ResourceLimit` naming
  `max_integer_bits` when formatting `next` in the record's `iterator` field.
  Under `session-set`, the binding commits and `serialize` emits no line under
  the request context.
- **Resource limits.** All twelve iterator commands are governed solely by the
  nine fields of `Limits` (`max_work`, `max_nodes`, `max_storage_bytes`,
  `max_integer_bits`, `max_input_bytes`, `max_output_bytes`, `max_depth`,
  `max_exponent`, `max_frames`), with no separate item-count or step-count
  limit; `iter-collect` rejects unbounded iterators via `max_nodes` through the
  preflight forecast check of `IteratorValue::materialize`.

### Canonical display of `binary64` values

- A `binary64` value stores a private finite IEEE 754 binary64 `u64` bit
  pattern; non-finite bit patterns (exponent `0x7FF`: NaN, `+inf`, `-inf`) are
  never constructible.
- `+0.0` (`0x0000000000000000`) and `-0.0` (`0x8000000000000000`) are distinct
  values.
- Canonical text display is `binary64(0x<16-hex>)` with 16 lowercase
  hexadecimal digits computed purely by integer shifts and masking (zero
  floating-point instructions, zero platform float formatting, fixed length 28
  bytes, lossless bijection with the `u64` bit pattern):
  - `+0.0`: `binary64(0x0000000000000000)`
  - `-0.0`: `binary64(0x8000000000000000)`
  - `1.5`: `binary64(0x3ff8000000000000)`
  - `0.1`: `binary64(0x3fb999999999999a)`
  - $2^{-1074}$: `binary64(0x0000000000000001)`
- On hosts without hardware IEEE 754 FMA or on softfloat targets, `binary64`
  values decode, validate, compare, hash, store, and display identically using
  pure integer operations; only floating-point arithmetic entry points are
  compile-time target gated.

### Canonical forms of iterators, user functions, and programs

- **Iterators are stably encodable.** Contrary to the earlier reference
  collection contract at
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/collections/contract.md`,
  which stated that iterators have no stable encoding, iterators in kalyx have
  a canonical wire representation defined in
  [stable value encoding and digests](../encoding/contract.md#composite-iterators-user-functions-and-programs):
  a pruned rooted stage tree linearized in deterministic left-before-right
  depth-first post-order with cursor state and without the derived `forecast`
  (recomputed on decode), covering finite and infinite iterators alike
  (`CollectionCursor`, `Range`, `Count`, `Repeat`, `Zip` with optional pending
  left item, `Enumeration`, and higher-order `Map` and `Filter`).
- **One stored form of each enumeration.** A product stores $k = 0$. A
  permutation or a combination stores a $k$ of at least one and at most the
  length of its source: for $k = 0$ the constructor checks that the source is a
  list and stores the product without factors, whose one element is the empty
  tuple and which retains no source, and for a $k$ beyond the length it stores
  the cursor of an empty list, as it does for a product with an empty factor
  (`choices_of_no_positions_are_the_product_without_factors` and
  `enumerations_without_a_choice_are_the_empty_list` in
  `src/value/collection/iteration/tests.rs`).
- **Positions of an enumeration.** The move to the next positions fails with
  `FaultKind::DimensionMismatch`, with the positions unchanged, when a
  permutation or a combination has not exactly one length, the number of
  positions is wrong, a position is not below the length of its source, a
  permutation repeats a position or the positions of a combination do not
  increase. An enumeration without a choice, by a $k$ beyond the length or by
  an empty factor, answers that there are no next positions before the
  positions are checked, so for it the rules on positions do not apply. The
  constructors make no state that fails, so the tests give one to the move
  itself (`malformed_enumeration_states_are_refused` in
  `src/value/collection/iteration/enumeration.rs`).
- **User functions and programs.** User functions represent `(name, mode,
  distinct parameter list, compiled canonical body AST, frozen value captures
  in strictly ascending UTF-8 key order)` without raw source text or
  whitespace. Programs represent a compiled canonical statement-block AST
  without spans or whitespace.

## Value-kind registry table

Release 0.3 freezes 53 constructible value kinds (37 existing kinds from
releases 0.1 and 0.2 plus 16 new kinds for release 0.3) and 4 reserved
non-constructible slots, totaling 57 registered slots. All of them are
implemented: [the table of value kinds](../../semantics.md#value-kinds) lists the
53 constructible kinds (the 37 existing kinds from releases 0.1 and 0.2 plus the
16 release 0.3 kinds: `precision`, `real-ball`, `complex-ball`, `rounded-real`,
`text`, `list`, `tuple`, `record`, `map`, `iterator`, `user-function`, `program`,
`binary64`, `random-stream`, `polynomial`, and `assumption-scope`), matching the
53 active built-in entries in `VALUE_KINDS` alongside the 4 reserved
non-constructible slots in `RESERVED_SLOTS` (57 slots total). The
input syntax of the five collection kinds in the table below is read by
[`parse_literal`](../syntax/contract.md#collection-and-string-literals) and, in
the command entry, by the [collection commands](#collection-commands), `literal`
and the [iterator commands](#iterator-commands), which return values of
`Answer::Truth`, `Answer::Text`, `Answer::List`, `Answer::Tuple`,
`Answer::Record`, `Answer::Map` and `Answer::Iterator`.

### Existing kinds from releases 0.1 and 0.2 (37 kinds, tags `0x00..=0x24`)

| No. | Kind name | Origin | Wire tag | Input syntax | Canonical display summary |
| --- | --- | --- | --- | --- | --- |
| 1 | `term` | `Answer::Term` | `0x00` | Yes | Canonical term expression ([terms display](../terms/contract.md#display)) |
| 2 | `divrem` | `Answer::Divrem` | `0x01` | No | `quotient: <term>; remainder: <term>` (display grammar) |
| 3 | `gcdex` | `Answer::Gcdex` | `0x02` | No | `left: <term>; right: <term>; gcd: <term>` (display grammar) |
| 4 | `squarefree` | `Answer::Squarefree` | `0x03` | No | Content factor and square-free factor list with multiplicities (display grammar) |
| 5 | `roots` | `Answer::Roots` | `0x04` | No | Isolated real root list with intervals and multiplicities (display grammar) |
| 6 | `root-count` | `Answer::RootCount` | `0x05` | No | Distinct and multiplicity-weighted real root counts (display grammar) |
| 7 | `function-value` | `Answer::FunctionValue` | `0x06` | Yes | Canonical term with condition and assumption scope |
| 8 | `factorization` | `Answer::Factorization` | `0x07` | No | Content factor and irreducible factor powers (display grammar) |
| 9 | `partial-fractions` | `Answer::PartialFractions` | `0x08` | No | Polynomial part, partial fraction terms, and condition (display grammar) |
| 10 | `rational-function` | `Answer::RationalFunction` | `0x09` | No | Reduced numerator, denominator, and condition (display grammar) |
| 11 | `query` | `Answer::Query` | `0x0A` | No | `<truth>; evidence: <evidence>` with condition and scope (display grammar) |
| 12 | `multivariate-ring` | `Answer::MultivariateRing` | `0x0B` | No | Ring variable list and monomial order descriptor (display grammar) |
| 13 | `multivariate-polynomial` | `Answer::MultivariatePolynomial` | `0x0C` | No | Ordered multivariate polynomial with parent ring (display grammar) |
| 14 | `multivariate-division` | `Answer::MultivariateDivision` | `0x0D` | No | Quotient list and remainder with parent ring (display grammar) |
| 15 | `multivariate-factorization` | `Answer::MultivariateFactorization` | `0x0E` | No | Content factor and multivariate factor powers (display grammar) |
| 16 | `series` | `Answer::Series` | `0x0F` | No | Truncated Taylor or Laurent series with `O(...)`, condition, and scope (display grammar) |
| 17 | `real-algebraic` | `Answer::RealAlgebraic` | `0x10` | Yes | Canonical rational or `root(<poly>, <index>)` in variable `"x"` (wire format encodes canonical identity, not isolating interval) |
| 18 | `complex-algebraic` | `Answer::ComplexAlgebraic` | `0x11` | Yes | Canonical real algebraic or `croot(<poly>, <index>)` in variable `"x"` (wire format encodes canonical identity, not isolating box) |
| 19 | `complex-roots` | `Answer::ComplexRoots` | `0x12` | No | Isolated complex root list with boxes and multiplicities (display grammar) |
| 20 | `real-set` | `Answer::RealSet` | `0x13` | Yes | Canonical disjoint interval union (`union(I1, ...)`), single interval, `union()`, or `reals()` |
| 21 | `relation` | `Answer::RealRelation` | `0x14` | No | Solved univariate real relation with solution set, domain, completeness, and residual (display grammar) |
| 22 | `number-field` | `Answer::NumberField` | `0x15` | Yes | Embedded algebraic number field `Q(<gen>)` with certified minimal polynomial |
| 23 | `field-element` | `Answer::FieldElement` | `0x16` | Yes | Reduced remainder paired with its embedded parent field |
| 24 | `number` | `TermKind::Number` | `0x17` | Yes | Reduced exact rational `n` or `n/d` (`d > 0`, `gcd(|n|, d) = 1`, zero written `0`) |
| 25 | `constant` | `TermKind::Constant` | `0x18` | Yes | Named exact constant (`pi`, `i`) |
| 26 | `algebraic-constant` | `TermKind::Constant` (real algebraic) | `0x19` | Yes | Embedded real algebraic constant (`root(...)`) |
| 27 | `complex-algebraic-constant` | `TermKind::Constant` (complex algebraic) | `0x1A` | Yes | Embedded complex algebraic constant (`croot(...)`) |
| 28 | `symbol` | `TermKind::Symbol` | `0x1B` | Yes | Valid identifier `[A-Za-z_][A-Za-z0-9_]*` |
| 29 | `call` | `TermKind::Call` (`Registered`) | `0x1C` | Yes | `<fn_name>(<arg1>, ...)` |
| 30 | `piecewise` | `TermKind::Call` (`Formal`) | `0x1D` | Yes | `piecewise(<cond>, <then>, <else>)` |
| 31 | `formal-call` | `TermKind::Call` (`Formal`) | `0x1E` | Yes | `derivative(...)` or `substitute(...)` |
| 32 | `power` | `TermKind::Power` | `0x1F` | Yes | `<base>^<exp>` with canonical precedence and grouping |
| 33 | `product` | `TermKind::Product` | `0x20` | Yes | Canonically ordered factor product |
| 34 | `sum` | `TermKind::Sum` | `0x21` | Yes | Canonically ordered monomial sum |
| 35 | `condition` | `TermKind::Condition` | `0x22` | Yes | Canonical boolean combination of atomic relations and predicates |
| 36 | `truth` | `Truth` (unified with `Boolean` in 0.3) | `0x23` | Yes (`true`, `false`; `unknown` display only) | `true`, `false`, or `unknown` |
| 37 | `evidence` | `Answer::Evidence`, and a sub-value of `Answer::Query` | `0x24` | No (`decode-value` command) | `proved`, `refuted`, `numeric-evidence`, or `unknown` (display grammar) |

### New constructible kinds in release 0.3 (16 kinds, tags `0x40..=0x4F`)

| No. | Kind name | Component area | Wire tag | Input syntax | Canonical display summary |
| --- | --- | --- | --- | --- | --- |
| 38 | `precision` | Numerical evaluation | `0x40` | No (`precision` command) | Deterministic ASCII precision specification `bits: <b>; rounding: <r>; abs: <a>; rel: <rel>; guards: <i>..<m>; iterations: <n>` |
| 39 | `real-ball` | Numerical evaluation | `0x41` | No (`ball`, `approx` commands) | Exact rational-endpoint enclosure `[<lo>, <hi>]; guarantee: <guarantee_keyword>; bits: <b>; working_bits: <w>; method: <method>` (field 6 of an `answer` line, field 7 of a `committed` line, read back by the display grammar) with display-only trailing decimal summary `<mid> +/- <rad>` in field 9 of 9-field `answer` lines and in field 10 of 10-field `committed` lines |
| 40 | `complex-ball` | Numerical evaluation | `0x42` | No (`ball`, `approx` commands) | Exact rational-endpoint interval pair `([<rlo>, <rhi>], [<ilo>, <ihi>]); guarantee: <guarantee_keyword>; bits: <b>; working_bits: <w>; method: <method>` (field 6 of an `answer` line, field 7 of a `committed` line, read back by the display grammar) with display-only trailing decimal summary `(<mid_re> +/- <rad_re>, <mid_im> +/- <rad_im>)` in field 9 of 9-field `answer` lines and in field 10 of 10-field `committed` lines |
| 41 | `rounded-real` | Numerical evaluation | `0x43` | No (`round` command) | Deterministic ASCII rounded value with explicit rounding mode and precision metadata |
| 42 | `text` | Collection values | `0x44` | Yes (`"..."`) | Double-quoted UTF-8 string escaping `"`, `\`, and control characters |
| 43 | `list` | Collection values | `0x45` | Yes | Unambiguous list display traversed with an explicit stack |
| 44 | `tuple` | Collection values | `0x46` | Yes | Unambiguous tuple display distinct from parenthesized expressions, explicit stack |
| 45 | `record` | Collection values | `0x47` | Yes | Identifier-keyed record display in strictly ascending UTF-8 key order, distinct from `map` |
| 46 | `map` | Collection values | `0x48` | Yes | Typed-key map display in strictly ascending `MapKey` order, distinct from `record` |
| 47 | `iterator` | Controlled iteration | `0x49` | No (`iter-*` commands) | [Root stage with its state](#display-of-iterators), without the values that it holds; no element is computed |
| 48 | `user-function` | User functions and programs | `0x4A` | Yes (`fn ...`) | [Canonical signature](../program/contract.md#canonical-display-and-wire-encoding) `fn <name>(<params>)`, mode (`=` or `:=`), canonical body, and `; captures: [<names>]` with the UTF-8 sorted names of the captures, without their values |
| 49 | `program` | User functions and programs | `0x4B` | Yes (`program { ... }`) | [Canonical text](../program/contract.md#canonical-text-of-a-unit) of the compiled statement block `program { <stmts> }` |
| 50 | `binary64` | Value model / scalar float | `0x4C` | No (`decode-value` command) | `binary64(0x<16-hex>)` (fixed 28 bytes, pure integer bit shifts, distinguishes `+0.0` and `-0.0`) |
| 51 | `random-stream` | Reproducible randomness | `0x4D` | No (`rand-stream`, `rand-fork` and `decode-value` commands) | [Deterministic descriptor](../random-stream/contract.md#canonical-display-and-wire-encoding) `random-stream(<alg>, key=..., counter=..., path=...)` |
| 52 | `polynomial` | Value model (`ErasedPolynomial`) | `0x4E` | No (`decode-value` command) | Canonical `<domain_header>:<var>:<sparse_terms>` with explicit parent domain header and canonical term order |
| 53 | `assumption-scope` | Assumptions and sessions | `0x4F` | Yes (`scope_input`, and `-` for no facts) | The [text of the scope](../assumptions/contract.md#text-of-a-scope) without braces, sorted by symbol, as in the assumptions field of an answer line, and `-` for a scope without facts |

### Reserved non-constructible slots (4 slots, tags `0xC0..=0xC3`)

| Slot | Kind name | Planned release | Wire tag | Input syntax | Release 0.3 behavior |
| --- | --- | --- | --- | --- | --- |
| 54 | `quantity` | 0.7 | `0xC0` | No | Non-constructible; wire decode fails with `FaultKind::Unsupported` |
| 55 | `date` | 0.7 | `0xC1` | No | Non-constructible; wire decode fails with `FaultKind::Unsupported` |
| 56 | `distribution` | 0.6 | `0xC2` | No | Non-constructible; wire decode fails with `FaultKind::Unsupported` |
| 57 | `geometry` | 0.7 | `0xC3` | No | Non-constructible; wire decode fails with `FaultKind::Unsupported` |

## Public API to Lean specification mapping

Every public type, constant, and function of the implemented value-model core
(`src/value.rs`, `src/value/kind.rs`, `src/value/atom.rs`,
`src/value/polynomial.rs`, and `src/value/binary64.rs`) and of the collection
values and iterators (`src/value/collection.rs`,
`src/value/collection/key.rs`, `src/value/collection/operation.rs`,
`src/value/collection/iteration.rs` and
`src/value/collection/iteration/driver.rs`) maps to the formal specification in
`verification/Kalyx/Spec/Value/` (`Kinds.lean`, `Truth.lean`,
`Collections.lean`, `TreeText.lean`, and `Cost.lean`) as follows:

| Rust item (`src/value*`) | Formal specification counterpart (`verification/Kalyx/Spec/Value/`) | Notes |
| --- | --- | --- |
| `Value` (`src/value.rs`) | `Cost.lean`: `CachedValue A` | Runtime envelope caching `(KindDescriptor, Storage, AtomBox)` so `StorageCost::storage` is $O(1)$ (`CachedValue.Consistent`). |
| `Value::from_truth`, `Value::from_term`, `Value::from_polynomial`, `Value::from_binary64`, `Value::from_random_stream`, `Value::from_atom` | `Cost.lean`: `CachedValue.mk`, `checkStorage`, `Costing.nodes_pos`; `Kinds.lean`: `resolveConstructibleTag` | Rejects reserved slots and, in `from_atom`, the collection kinds and `iterator`, `0x44..=0x49` (`FaultKind::Unsupported`), tags `> 0xBF` (`FaultKind::InvalidEncoding`), and zero-node payloads (`FaultKind::Internal`); checks `LimitScope::Value` and charges 1 work unit. |
| `Value::from_text`, `Value::from_list`, `Value::from_tuple`, `Value::from_record`, `Value::from_map` | `Cost.lean`: `cost`, `CachedValue.Consistent`, `checkStorage` | Compute the cost of the stored form once, cache it, and admit it as `from_atom` does. |
| `Value::from_iterator` | `Cost.lean`: `CachedValue.mk`, `checkStorage` | Admits the cost that the iterator caches, as `from_atom` does. |
| `Value::clone_checked` | `Cost.lean`: `checkStorage` | $O(1)$ reference-counted clone checking cached `Storage` and charging 1 work unit. |
| `Value::descriptor`, `Value::kind_id`, `Value::kind_name`, `Value::kind_tag` | `Cost.lean`: `CachedValue.kind`; `Kinds.lean`: `ValueKind.descriptor` | Accessors over cached static descriptor metadata. |
| `Value::as_truth`, `Value::as_term`, `Value::as_polynomial`, `Value::as_binary64`, `Value::as_random_stream`, `Value::downcast_atom` | `Kinds.lean`: `ErasedPoly.downcast` (for `ErasedPolynomial`); runtime `TypeId` downcast for atoms | Checked concrete-type recovery returning `None` on kind or type mismatch. |
| `Value::as_text`, `Value::as_list`, `Value::as_tuple`, `Value::as_record`, `Value::as_map` | `Collections.lean`: the constructors of `Val` | Borrow the payload of a collection kind, or `None` for another kind. |
| `Value::as_iterator` | Runtime `TypeId` downcast | Borrows the iterator, or `None` for another kind. |
| `Text` (`new`, `as_str`) | `Collections.lean`: `Val.text`; `Cost.lean`: `stringCost` | A string as UTF-8 bytes without normalization. |
| `List`, `Tuple` (`from_values`, `len`, `is_empty`, `get`, `iter`) | `Collections.lean`: `Val.list`, `Val.tuple`, `length`, `index`; `TreeText.lean`: `Tree`, `copyItems` | Sequences that store copies of their elements in order; a position out of range fails with `FaultKind::Unsupported`. |
| `Record` (`from_entries`, `len`, `is_empty`, `keys`, `values`, `get`, `iter`) | `Collections.lean`: `recordOfEntries`, `isIdentifier`, `RecordFieldsWF`, `field` | Entries in any order; keys that are no identifiers or repeat fail with `FaultKind::InvalidBinding`, and a missing key with `FaultKind::Unsupported`. |
| `Map` (`from_entries`, `len`, `is_empty`, `keys`, `values`, `get`, `iter`) | `Collections.lean`: `mapOfEntries`, `MapEntriesWF`, `lookup` | Entries in any order; repeated keys fail with `FaultKind::InvalidBinding`, and a missing key with `FaultKind::Unsupported`. |
| `IteratorValue` (`range`, `counter`, `repeat`, `list`, `zip`, `product`, `permutations`, `combinations`, `map`, `filter`, `forecast`, `StorageCost`), `IteratorForecast` | No counterpart in `Spec/Value/`; the encoding specifies the stages and their forecasts and costs (`verification/Kalyx/Spec/Encoding/Stages.lean`: `Stage`, `Forecast`, `stageCost`) | The [iterators](#iterators); a step of zero fails with `FaultKind::InvalidInterval`, a source that is no list and a function that is no user function with `FaultKind::Unsupported`. |
| `IteratorValue::step`, `IteratorAdvance`, `IteratorStep` | No counterpart in `Spec/Value/`; the encoding specifies what a step gives (`verification/Kalyx/Spec/Encoding/Stepping.lean`: `Stage.advance`, `StepOutcome`) | One [step](#steps-and-materialization) without a change to the iterator; the specification says nothing of its cost and its limits. |
| `IteratorValue::materialize` | No counterpart in `Spec/Value/`; `verification/Kalyx/Spec/Encoding/Stepping.lean`: `Stage.outcomes` | The list of the values that the steps yield, after the check of the forecast. |
| `MapKey`, `MapKey::from_truth` | `Truth.lean`: `MapKey`, `MapKey.cmp`, `MapKey.ofTruth`; `Cost.lean`: `Costing.mapKeyBytes` | `Ord` is the total order of the keys; `Truth::Unknown` fails with `FaultKind::Unsupported`. |
| `Value::equal` | `Collections.lean`: `equal`; `Truth.lean`: `Truth.equal` | Charged user-level three-valued equality without `Rc::ptr_eq` shortcuts; distinct kinds return `Truth::False`, and terms that are not both numbers and iterators return `Truth::True` or `Truth::Unknown`. |
| `Value::stored_eq` | `Collections.lean`: `storedEq`; `Truth.lean`: `Truth.storedEq` | Charged total two-valued stored-form equality (`Truth::Unknown` equals `Truth::Unknown`). |
| `Value::length`, `Value::element`, `Value::slice`, `Value::concatenate`, `Value::field`, `Value::lookup`, `Value::contains_key` | `Collections.lean`: `length`, `index`, `slice`, `concat`, `field`, `lookup`, `contains` | The operations on values of every kind; a wrong kind, a position or end out of range and a missing key fail with `FaultKind::Unsupported`, a start after the end with `FaultKind::InvalidInterval`. |
| `Value::display` | `Kinds.lean`: `binary64Display` (for `binary64`); the display of the other kinds has no counterpart | Charged canonical text without partial output; dispatches to `AtomPayload::write_display`. |
| `StorageCost for Value` | `Cost.lean`: `CachedValue.cached` (`CachedValue.Consistent`) | Returns cached `(nodes, bytes)` in $O(1)$ time. |
| `TRUTH_STORAGE` | `Cost.lean`: `Costing.atomCost` / `nodes_pos` (`Storage.mk 1 1`) | Fixed `(1, 1)` storage cost for unified `Truth` atoms. |
| `truth_from_bool` | `Truth.lean`: `Truth.ofBool` | Embeds `bool` into unified `Truth`. |
| `truth_to_bool` | `Truth.lean`: `Truth.toBool?` | Extracts `Option<bool>` (`None` on `Truth::Unknown`). |
| `truth_equal` | `Truth.lean`: `Truth.equal` | Three-valued structural equality on `Truth` (`equal(True, True) = True`). |
| `truth_stored_eq` | `Truth.lean`: `Truth.storedEq` | Two-valued stored-form equality on `Truth`. |
| `KindId`, `KindId::from_tag`, `KindId::from_name`, `KindId::tag` | `Kinds.lean`: `ValueKind`, `ValueKind.ofTag?`, `resolveConstructibleTag` | Canonical kind identifier keyed by 1-byte wire tag. |
| `KindOrigin` | `Kinds.lean`: `KindOrigin` | Release origin (`Existing0102`, `Release03`, plus runtime `Extension` for `0x60..=0xBF`). |
| `KindDescriptor`, `KindDescriptor::extension`, `id`, `name`, `tag`, `origin`, `has_input_syntax` | `Kinds.lean`: `KindDescriptor`, `ValueKind.descriptor` | Static descriptor entry; `extension` validates `0x60..=0xBF` without enum churn. |
| `ReservedSlot`, `RESERVED_SLOTS`, `name`, `tag`, `target_release` | `Kinds.lean`: `reservedSlotTags` (`[0xC0, 0xC1, 0xC2, 0xC3]`) | Four reserved non-constructible future slots (`quantity`, `date`, `distribution`, `geometry`). |
| `TagClass`, `classify_tag` | `Kinds.lean`: `TagClass`, `classifyTag` | Partitions 1-byte tags into `Active`, `Reserved`, or `Unassigned`. |
| `KIND_TERM`, `KIND_TRUTH`, `KIND_TEXT`, `KIND_LIST`, `KIND_TUPLE`, `KIND_RECORD`, `KIND_MAP`, `KIND_ITERATOR`, `KIND_USER_FUNCTION`, `KIND_PROGRAM`, `KIND_BINARY64`, `KIND_RANDOM_STREAM`, `KIND_POLYNOMIAL`, `VALUE_KINDS` | `Kinds.lean`: `ValueKind.all`, `ValueKind.descriptor`, `totalRegisteredSlots` | Active built-in descriptor constants and table (53 active built-ins + 4 reserved = 57 slots). |
| `is_kind_name` | `Kinds.lean`: `isKindName`, `isAsciiLower`, `isAsciiDigit` | Canonical lowercase ASCII kind-name syntax predicate. |
| `find_kind`, `find_kind_by_tag`, `find_reserved`, `find_reserved_by_tag` | `Kinds.lean`: `ValueKind.ofTag?`, `reservedSlotTags` | Total table lookup helpers on `VALUE_KINDS` and `RESERVED_SLOTS`. |
| `resolve_constructible_tag`, `resolve_constructible_name` | `Kinds.lean`: `resolveConstructibleTag` | Construction/decode boundary: active succeeds, reserved fails `Unsupported`, unassigned tag fails `InvalidEncoding`. |
| `KindRegistry` (`new`, `register_extension`, `active_count`, `find_kind`, `find_kind_by_tag`, `classify_tag`, `resolve_constructible_tag`, `resolve_constructible_name`) | `Kinds.lean`: `ValueKind.all`, `classifyTag`, `resolveConstructibleTag` | Local, non-global extension registry layering caller-supplied `0x60..=0xBF` descriptors over `VALUE_KINDS` without mutable globals. |
| `AtomPayload` (`src/value/atom.rs`) | Runtime type-erasure boundary (intentionally outside `verification/Kalyx/Spec/Value/`) | Isolated `Box<dyn AtomPayload>` / `TypeId` adapter excluded from the provable subset; delegates storage, the two equalities and display (`write_display`) to typed payloads. Implemented for the payload of every active kind. `src/value/results.rs`, outside the subset too, holds the storage costs and the comparisons of the results of the algebra and root operations. |
| `BaseScalarRing`, `BaseScalarRing::ALL` (`src/value/polynomial.rs`) | `Kinds.lean`: `BaseScalarRing`, `BaseScalarRing.all` | Closed five base scalar coefficient rings (`Rationals`, `PrimeField`, `NumberField`, `Integers`, `ResidueRing`). |
| `ErasedPolynomial` (`from_*`, `base_ring`, `variable`, `is_zero`, `degree`, `term_count`, `as_*`, `into_*`, `same_parent`, `check_same_parent`, `equals`, `negate`, `add`, `subtract`, `multiply`, `display`, `StorageCost`) | `Kinds.lean`: `ErasedPoly`, `ErasedPoly.downcast`, `ErasedPoly.checkPair`; `Cost.lean`: `checkStorage` | Closed five-ring dispatch enum rejecting mismatched ring/parent pairs with `FaultKind::VariableMismatch`; zero-polynomial storage `(1, 4 + l)` plus ring header keeps wire length $O(\mathrm{storage})$ while bare `PolynomialRing::storage` stays `(1, 4)`. |
| `BINARY64_STORAGE`, `BINARY64_DISPLAY_BYTES` (`src/value/binary64.rs`) | `Cost.lean`: `Costing.atomCost` (`Storage.mk 1 8`); `Kinds.lean`: `binary64Display` (28 ASCII bytes) | Fixed `(1, 8)` logical storage and fixed 28-byte display length. |
| `is_finite_bits` | `Kinds.lean`: `binary64Exponent`, `isFiniteBinary64Bits` | Rejects IEEE 754 exponent `0x7FF` (NaN, `+inf`, `-inf`). |
| `Binary64Value` (`from_bits`, `from_scalar`, `to_bits`, `to_scalar`, `equals`, `display_bytes`, `display`, `write_display`, `StorageCost`) | `Kinds.lean`: `mkBinary64Bits`, `lowerHexDigit`, `binary64HexDigits`, `binary64Display` | Finite-only `u64` bit-pattern scalar (`+0.0 != -0.0`) with pure-integer lowercase hex display `binary64(0x<16-hex>)` and zero partial output on limit failure. |

## Reference `Value` variants mapping (104 variants)

The reference implementation at
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment.rs`
defines a central 104-variant `pub enum Value`. kalyx replaces that central
enum with the extensible static descriptor table (`VALUE_KINDS` and
`KindRegistry`) and accounts for all 104 reference variants below.

For `polynomial` (`0x4E`, covering reference variants `Polynomial` and
`FieldPolynomial`), `ErasedPolynomial::storage` explicitly charges the parent
variable name length $\ell$ for zero polynomials (`(1, 4 + l)` plus the parent
coefficient-ring header), matching the canonical wire encoding cost invariant
$O(\mathrm{storage})$, while the bare release 0.2 `PolynomialRing::storage` in
`src/polynomial/terms.rs` remains unchanged at `(1, 4)` for zero.

| No. | Reference variant | kalyx value kind / disposition | Wire tag | Target release |
| --- | --- | --- | --- | --- |
| 1 | `EquilibriumSensitivity` | Deferred (dynamical systems / sensitivity analysis) | -- | 0.6+ |
| 2 | `SensitivityModel` | Deferred (sensitivity analysis) | -- | 0.6+ |
| 3 | `SensitivityOptions` | Deferred (sensitivity analysis) | -- | 0.6+ |
| 4 | `SensitivityResult` | Deferred (sensitivity analysis) | -- | 0.6+ |
| 5 | `SensitivitySample` | Deferred (sensitivity analysis) | -- | 0.6+ |
| 6 | `DynamicFitModel` | Deferred (dynamic parameter fitting) | -- | 0.6+ |
| 7 | `DynamicFitResult` | Deferred (dynamic parameter fitting) | -- | 0.6+ |
| 8 | `Model` | Deferred (numerical function models / nonlinear analysis) | -- | 0.5+ |
| 9 | `OdeModel` | Deferred (numerical ODE solvers) | -- | 0.6+ |
| 10 | `OdeOptions` | Deferred (numerical ODE solvers) | -- | 0.6+ |
| 11 | `OdeEvent` | Deferred (numerical ODE solvers) | -- | 0.6+ |
| 12 | `OdeResult` | Deferred (numerical ODE solvers) | -- | 0.6+ |
| 13 | `OdeSample` | Deferred (numerical ODE solvers) | -- | 0.6+ |
| 14 | `OptimizationResult` | Deferred (numerical optimization) | -- | 0.6+ |
| 15 | `LeastSquaresModel` | Deferred (nonlinear least squares) | -- | 0.6+ |
| 16 | `LeastSquaresResult` | Deferred (nonlinear least squares) | -- | 0.6+ |
| 17 | `RootCertificate` | Deferred (nonlinear root certification) | -- | 0.6+ |
| 18 | `RootSearchResult` | Deferred (nonlinear root search) | -- | 0.6+ |
| 19 | `NonlinearOptions` | Deferred (nonlinear solver options) | -- | 0.6+ |
| 20 | `RootResult` | Deferred (nonlinear root finding) | -- | 0.6+ |
| 21 | `Callable` | Active: `user-function` | `0x4A` | 0.3 |
| 22 | `Iterator` | Active: `iterator` | `0x49` | 0.3 |
| 23 | `Array` | Deferred (multidimensional arrays, `COL-R07`) | -- | 0.5 |
| 24 | `Column` | Deferred (typed columns, `COL-R16`--`COL-R20`) | -- | 0.6 |
| 25 | `DataTable` | Deferred (ordered data tables, `COL-R18`--`COL-R20`) | -- | 0.6 |
| 26 | `Bound` | Sub-value of `real-set` (`kalyx::real_sets::Endpoint`, not a standalone value kind) | `0x13` (parent) | 0.2 |
| 27 | `Analysis` | Replaced by `function-value` (`0x06`) and `series` (`0x0F`); further calculus analysis deferred | `0x06` / `0x0F` | 0.2 / 0.5 |
| 28 | `Integer` | Subsumed by exact `number` (`0x17`) / `term` (`0x00`) and `kalyx::number::Integer` | `0x17` / `0x00` | 0.1--0.2 |
| 29 | `Ode` | Deferred (symbolic ODE solutions) | -- | 0.5+ |
| 30 | `Precision` | Active: `precision` | `0x40` | 0.3 |
| 31 | `Enclosure` | Active: `complex-ball` (`0x42`) and `real-ball` (`0x41`) | `0x42` / `0x41` | 0.3 |
| 32 | `Numeric` | Active: `real-ball` (`0x41`) / `complex-ball` (`0x42`) with `Settled::State` for non-converged outcomes | `0x41` / `0x42` | 0.3 |
| 33 | `RoundedReal` | Active: `rounded-real` | `0x43` | 0.3 |
| 34 | `Assumptions` | Active: `assumption-scope` (`kalyx::assumptions::Assumptions` in 0.2) | `0x4F` | 0.2 / 0.3 |
| 35 | `Function` | Active: `function-value` | `0x06` | 0.2 |
| 36 | `EquationSolutions` | Deferred (symbolic equation solver; univariate real inequalities use `relation` `0x14`) | -- | 0.4--0.5 |
| 37 | `Truth` | Active: `truth` (unified three-valued truth) | `0x23` | 0.2 / 0.3 |
| 38 | `PolynomialRing` | Active: `multivariate-ring` (`0x0B`); univariate rings carried inside `polynomial` (`0x4E`) | `0x0B` / `0x4E` | 0.2 / 0.3 |
| 39 | `GroebnerBasis` | Deferred (ideals and Groebner bases) | -- | 0.4 |
| 40 | `PolynomialSystem` | Deferred (polynomial systems) | -- | 0.4 |
| 41 | `MultiPolynomial` | Active: `multivariate-polynomial` | `0x0C` | 0.2 |
| 42 | `MultiDivision` | Active: `multivariate-division` | `0x0D` | 0.2 |
| 43 | `MultiFactorization` | Active: `multivariate-factorization` | `0x0E` | 0.2 |
| 44 | `MultiRationalFunction` | Deferred (multivariate rational functions / fraction fields) | -- | 0.4 |
| 45 | `Number` | Active: `number` (`TermKind::Number`) / `term` | `0x17` / `0x00` | 0.1 |
| 46 | `Boolean` | Unified into `truth` (`0x23`); no separate `boolean` kind in kalyx | `0x23` | 0.3 |
| 47 | `Text` | Active: `text` | `0x44` | 0.3 |
| 48 | `List` | Active: `list` | `0x45` | 0.3 |
| 49 | `Tuple` | Active: `tuple` | `0x46` | 0.3 |
| 50 | `Record` | Active: `record` | `0x47` | 0.3 |
| 51 | `Map` | Active: `map` | `0x48` | 0.3 |
| 52 | `IterationLimit` | Eliminated as a value kind; represented by `Settled::State(MathState::IterationLimit)` | -- | 0.1 / 0.3 |
| 53 | `ComplexAlgebraic` | Active: `complex-algebraic` (`0x11`) and `complex-algebraic-constant` (`0x1A`) | `0x11` / `0x1A` | 0.2 |
| 54 | `ComplexRoots` | Active: `complex-roots` | `0x12` | 0.2 |
| 55 | `NumberField` | Active: `number-field` | `0x15` | 0.2 |
| 56 | `FieldElement` | Active: `field-element` | `0x16` | 0.2 |
| 57 | `FieldPolynomial` | Active: `polynomial` (`ErasedPolynomial::NumberField`, zero-poly cost `(1, 4 + l)` plus field header) | `0x4E` | 0.3 |
| 58 | `FieldFactorization` | Deferred (polynomial factorization over number fields) | -- | 0.4 |
| 59 | `RealAlgebraic` | Active: `real-algebraic` (`0x10`) and `algebraic-constant` (`0x19`) | `0x10` / `0x19` | 0.2 |
| 60 | `RealSet` | Active: `real-set` | `0x13` | 0.2 |
| 61 | `RealRelation` | Active: `relation` | `0x14` | 0.2 |
| 62 | `Bezout` | Active: `gcdex` | `0x02` | 0.2 |
| 63 | `PartialFractions` | Active: `partial-fractions` | `0x08` | 0.2 |
| 64 | `Symbolic` | Active: `term` (`0x00`, with canonical shapes `0x17..=0x22`) | `0x00` | 0.1--0.2 |
| 65 | `Polynomial` | Active: `polynomial` (`ErasedPolynomial` over the 5 base scalar rings; zero-poly cost `(1, 4 + l)` plus ring header, bare `PolynomialRing::storage` untouched at `(1, 4)`) | `0x4E` | 0.3 |
| 66 | `Factorization` | Active: `factorization` | `0x07` | 0.2 |
| 67 | `SquareFree` | Active: `squarefree` | `0x03` | 0.2 |
| 68 | `RationalFunction` | Active: `rational-function` | `0x09` | 0.2 |
| 69 | `Roots` | Active: `roots` | `0x04` | 0.2 |
| 70 | `RootCount` | Active: `root-count` | `0x05` | 0.2 |
| 71 | `Solutions` | Covered for univariate real inequalities by `real-set` (`0x13`) / `relation` (`0x14`); general algebraic solution sets deferred | `0x13` / `0x14` | 0.2 / 0.4 |
| 72 | `AlgebraicMatrix` | Deferred (exact matrices over algebraic number fields) | -- | 0.4 |
| 73 | `AlgebraicLu` | Deferred (exact LU over algebraic number fields) | -- | 0.4 |
| 74 | `SparseIterativeResult` | Deferred (sparse numerical linear algebra) | -- | 0.6 |
| 75 | `SparseOperator` | Deferred (sparse numerical linear algebra) | -- | 0.6 |
| 76 | `SparseLu` | Deferred (sparse numerical linear algebra) | -- | 0.6 |
| 77 | `SparseMatrix` | Deferred (sparse numerical linear algebra) | -- | 0.6 |
| 78 | `NumericSpectrum` | Deferred (numerical linear algebra) | -- | 0.6 |
| 79 | `NumericRank` | Deferred (numerical linear algebra) | -- | 0.6 |
| 80 | `NumericMatrixResult` | Deferred (numerical linear algebra) | -- | 0.6 |
| 81 | `NumericFactorization` | Deferred (numerical linear algebra) | -- | 0.6 |
| 82 | `MatrixEstimate` | Deferred (numerical linear algebra) | -- | 0.6 |
| 83 | `BallMatrix` | Deferred (numerical linear algebra / a-posteriori verification bridge) | -- | 0.6 |
| 84 | `NumericMatrix` | Deferred (binary64 matrices) | -- | 0.6 |
| 85 | `MatrixOdeSolution` | Deferred (matrix ODE solutions) | -- | 0.6 |
| 86 | `SingularValueDecomposition` | Deferred (numerical linear algebra) | -- | 0.6 |
| 87 | `MinimumNormLeastSquares` | Deferred (numerical linear algebra) | -- | 0.6 |
| 88 | `RationalCanonical` | Deferred (exact matrix canonical forms) | -- | 0.4 |
| 89 | `Eigenstructure` | Deferred (exact eigenstructure) | -- | 0.4 |
| 90 | `JordanForm` | Deferred (exact Jordan normal form) | -- | 0.4 |
| 91 | `HermitianSpectrum` | Deferred (numerical/spectral linear algebra) | -- | 0.6 |
| 92 | `QrDecomposition` | Deferred (numerical linear algebra) | -- | 0.6 |
| 93 | `LdlDecomposition` | Deferred (numerical linear algebra) | -- | 0.6 |
| 94 | `CholeskyDecomposition` | Deferred (numerical linear algebra) | -- | 0.6 |
| 95 | `LeastSquares` | Deferred (linear least squares) | -- | 0.4 / 0.6 |
| 96 | `AlgebraicLinearSolution` | Deferred (exact linear systems over algebraic fields) | -- | 0.4 |
| 97 | `FunctionMatrix` | Deferred (matrices of function expressions) | -- | 0.4--0.5 |
| 98 | `ParameterMatrix` | Deferred (parametric matrices over `K[x]`) | -- | 0.4 |
| 99 | `ParameterLinearSolution` | Deferred (parametric linear systems) | -- | 0.4 |
| 100 | `Matrix` | Deferred (exact matrices over `Q`, `Z`, and `K[x]`) | -- | 0.4 |
| 101 | `LinearSolution` | Deferred (exact linear systems) | -- | 0.4 |
| 102 | `LuDecomposition` | Deferred (exact LU decomposition) | -- | 0.4 |
| 103 | `RankFactorization` | Deferred (exact rank factorization) | -- | 0.4 |
| 104 | `Division` | Active: `divrem` | `0x01` | 0.2 |

### Branches cut from the reference collection modules

The code of
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection.rs`
and of its submodule `tree.rs` names other parts of the reference on 177
lines, which the collection core of kalyx does not have; the submodule
`text.rs` names none. The variants of `Value` on these lines have the
destinations of the table above, and each group of lines goes to the release
and part below. The [porting record](../../../PORTING.md#lines-cut-from-the-reference-collection-modules)
lists the line numbers of every group.

| Cut references | Lines in `collection.rs` | Lines in `tree.rs` | Goes to |
| --- | --- | --- | --- |
| Matrices: the variants `Matrix`, `AlgebraicMatrix`, `FunctionMatrix`, `ParameterMatrix`, `SparseMatrix`, `NumericMatrix`, `NumericMatrixResult`, `MatrixEstimate`, `BallMatrix`, `MatrixOdeSolution` and their leaf comparison | 24 | 0 | the kind of each matrix, in its release above; its payload then compares itself by `AtomPayload` |
| Arrays: the variant `Array`, the tree of an array, its extents and their cost | 26 | 20 | release 0.5 |
| Data: the variants `Column` and `DataTable`, their trees and the module of data operations | 22 | 23 | release 0.6 |
| Conversions of specialized results | 1 | 0 | release 0.6 |
| Environment: the cost pair and the four budgets of a value | 14 | 9 | `Storage` and `Context::check_storage` (implemented) |
| Environment: the cost of a binding, and the error of an unbound name | 4 | 0 | the [session environment](../session/contract.md) (implemented) and the collection commands, 0.3 |
| User functions: the variant `Callable` and the comparison of functions and captures; one of the lines also imports the binding of the environment | 21 | 0 | [user functions and programs](../program/contract.md), 0.3 |
| Iteration: the variant `Iterator` and the module of iterators | 8 | 0 | the [iterators](#iterators) (implemented) |
| Collection operations | 3 | 0 | the [operations](#operations) (implemented) |
| Display and literals: their modules | 2 | 0 | the [display](#display-of-collection-values) and the [literals](../syntax/contract.md#the-values-of-literals) (implemented) |

The submodules
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection/operation.rs`
and
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection/display.rs`
name such parts on 177 and 47 lines. A line that names several parts counts in
each of its groups below, and the
[porting record](../../../PORTING.md#lines-cut-from-the-reference-collection-modules)
lists the lines.

| Cut references | Lines in `operation.rs` | Lines in `display.rs` | Goes to |
| --- | --- | --- | --- |
| Operands by value, name or literal text, and the enumeration of the operations | 113 | 0 | the collection commands, 0.3 |
| Positions as exact numbers and their messages | 11 | 0 | the collection commands, 0.3; the operations take `usize` |
| Evaluation of the text of a position | 4 | 0 | the collection commands, 0.3 |
| The environment and its bindings | 9 | 0 | the [session environment](../session/contract.md) (implemented) and the collection commands, 0.3 |
| The cost pair of an operand | 6 | 0 | `Storage` and the cached cost of a value (implemented) |
| Construction from operands | 29 | 0 | the checked constructors above (implemented) |
| Reading of literal text | 2 | 0 | the [literals](../syntax/contract.md#the-values-of-literals) of collection values (implemented) |
| The answer as a Boolean value | 1 | 0 | the `bool` of `Value::contains_key` (implemented) |
| Debug forms that show every element | 0 | 27 | not taken over; the debug forms stay [shallow](#display-of-collection-values) |
| Arrays | 26 | 17 | release 0.5 |
| Conversions between arrays and matrices | 6 | 0 | release 0.5 |
| Typed columns and data tables | 2 | 4 | release 0.6 |
| Conversions of specialized results | 5 | 0 | release 0.6 |

The modules
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection/iteration/mod.rs`
and
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection/iteration/graph.rs`
name such parts on 223 and 177 lines, each in one group below, and
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection/iteration/enumeration.rs`
names none. The 252 lines of
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection/iteration/operation.rs`,
which take the operands of the commands of iterators by name, go to the
[iterator commands](#iterator-commands) (implemented), which are written anew
but for the name and the three-outcome match of `step_record`. The
[porting record](../../../PORTING.md#lines-cut-from-the-reference-iteration-modules)
lists the lines.

| Cut references | Lines in `iteration/mod.rs` | Lines in `graph.rs` | Goes to |
| --- | --- | --- | --- |
| User functions: the stages `Map` and `Filter`, the pending call and the captures | 221 | 141 | the [steps](#steps-and-materialization) and the machine of [programs](../program/contract.md) (implemented, the machine written anew) |
| Operands by name: the module `operation` and its export | 2 | 0 | the [iterator commands](#iterator-commands) (implemented) |
| Arrays | 0 | 31 | release 0.5 |
| Data: columns and data tables | 0 | 5 | release 0.6 |

## Requirements disposition (`COL-R01` through `COL-R20`)

Every requirement identifier from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/collections/requirements.md`
is accounted for below without renumbering or reuse.

| Requirement | Summary | Release 0.3 status | Notes and disposition |
| --- | --- | --- | --- |
| `COL-R01` | Structural three-valued equality | Active (adapted) | Covers atoms, iterators included, `text`, `list`, `tuple`, `record`, `map`; unifies `Boolean` into `Truth` and folds with `Truth::and`. Array equality deferred to 0.5; typed columns/tables to 0.6. |
| `COL-R02` | Well-formedness and construction | Active (adapted) | Enforces strictly ascending UTF-8 identifier keys for `record` and strictly ascending `MapKey` order (`0x00 Bool < 0x01 Integer < 0x02 Text`, rejecting `Truth::Unknown`) for `map`. Array shape invariant deferred to 0.5. |
| `COL-R03` | Element access | Active | Zero-based indexing for `text` (one-character string), `list`, and `tuple`; out-of-range and type mismatches report `FaultKind::Unsupported`. Implemented by `Value::element`, `List::get` and `Tuple::get`. |
| `COL-R04` | Slices | Active | Half-open `[lo, hi)` slicing for `text`, `list`, and `tuple`; `hi > len` reports `FaultKind::Unsupported`, `lo > hi` reports `FaultKind::InvalidInterval`. Implemented by `Value::slice`. |
| `COL-R05` | Length and concatenation | Active | Length for `text`, `list`, `tuple`, `record`, `map`; same-kind concatenation for `text`, `list`, `tuple`. Implemented by `Value::length` and `Value::concatenate`. |
| `COL-R06` | Record fields and map lookup | Active (adapted) | Present key/field returns its value; missing key/field fails with `FaultKind::Unsupported`. Map lookup uses `MapKey` and rejects `Truth::Unknown` with `FaultKind::Unsupported`. Implemented by `Value::field`, `Value::lookup`, `Record::get` and `Map::get`; `Value::contains_key` answers whether a key is present. |
| `COL-R07` | Arrays and matrices | Deferred (release 0.5) | Multidimensional arrays and matrix-array conversion are not implemented in release 0.3. |
| `COL-R08` | Exact logical storage costs | Active (adapted) | Exact `(nodes, bytes)` `Storage` cached in $O(1)$ per `Value`. Array and typed-table cost formulas deferred to 0.5 and 0.6. |
| `COL-R09` | Check before allocating | Active (adapted) | Checks precomputed result `Storage` via `Context::check_storage` against the unified 9-field `Limits` (`max_nodes`, `max_storage_bytes`) including open frames and reserved temporaries. |
| `COL-R10` | Atomic assignment | Active | [Restated](#requirements-restated-for-kalyx): one pool of `max_nodes` and `max_storage_bytes`; an overflow of the version is `FaultKind::Internal`. Implemented by the [session environment](../session/contract.md#execution-versioning-and-atomic-commit). |
| `COL-R11` | Charges of operations | Active | Every operation charges work monotonically through `Context::charge`, respects deadlines and cancellation, and never modifies `Limits`. The [proof target of the tree and text core](#proof-target-of-the-tree-and-text-core) covers the charges of the copy and equality traversals, under its assumptions, for `COL-R01` and for this requirement. |
| `COL-R12` | Loops | Active | [Restated](#requirements-restated-for-kalyx): the one pool of `Limits`; a loop cannot catch a request failure. |
| `COL-R13` | Iterators and generators | Active (adapted) | [Restated](#requirements-restated-for-kalyx): an undecided `filter` predicate settles to `MathState::Undecided`; the one pool of `Limits`. Covers `CollectionCursor`, `Range`, `Count`, `Repeat`, `Zip`, `Enumeration`, `Map`, and `Filter`, all [implemented](#iterators) with their [steps](#steps-and-materialization). Clears the earlier deviation: iterators have a canonical wire encoding. |
| `COL-R14` | Materialization with a prediction | Active | Checks lower-bound forecast before stepping; known-infinite iterators fail with `ResourceLimit(LimitField::Nodes)` before step 0. The [check](#iterators) and the [materialization](#steps-and-materialization) that calls it are implemented. Forecast is derived and recomputed on wire decode. |
| `COL-R15` | Explicit specialized conversion | Deferred (release 0.6) | The conversion of a finite indexed field of a specialized answer to a `list` in member order (with two-index rows as `tuple` elements) is planned for release 0.6, with typed columns and data tables; `col-specialized` is not registered in the dispatch table of release 0.3 and fails with `FaultKind::Unsupported` as an unknown operation. |
| `COL-R16` | Typed column classes | Deferred (release 0.6) | Typed column values are planned for release 0.6. |
| `COL-R17` | Independent missingness and access | Deferred (release 0.6) | Packed LSB-first missingness bitmaps and missing-aware cell access are planned for release 0.6. |
| `COL-R18` | Ordered data tables and equality | Deferred (release 0.6) | Ordered data tables are planned for release 0.6. |
| `COL-R19` | Complete storage cost and admission | Deferred (release 0.6) | Typed column and data-table storage accounting is planned for release 0.6. |
| `COL-R20` | Public composition and failure order | Deferred (release 0.6) | Public data-table command and library operation family is planned for release 0.6. |

### Requirements restated for kalyx

Three requirements read differently in kalyx, since it has one pool of limits
in place of separate budgets of values, frames and the environment, and keeps
[request failures apart from result states](../../conventions/public-api.md#2-errors-separate-from-result-states).
The rest of each requirement is as in the reference.

- **`COL-R10`, atomic assignment.** An assignment into the session environment
  either binds the name to the new value, leaves every other binding as it is
  and advances the version by exactly one, or changes neither the bindings nor
  the version. The bindings after the assignment, with the replaced one
  counted once, share `max_nodes` and `max_storage_bytes` with everything else
  that the request retains; an excess is `ResourceLimit` naming that field,
  and there is no separate limit on the number of bindings. An assignment at the
  version `u64::MAX` fails with `FaultKind::Internal`, where the reference
  reports `ResourceLimit`: no field of `Limits` governs the version, so no
  larger limit would help
  ([no hidden caps](../../conventions/public-api.md#6-no-hidden-caps)). The
  [session environment](../session/contract.md#execution-versioning-and-atomic-commit)
  fixes the order of the checks.
- **`COL-R12`, loops.** A loop charges every step of its iterator and of its
  body against `max_work` before the step is made, and the bindings of its
  frame count toward `max_nodes` and `max_storage_bytes` with everything else
  that the request retains, where the reference has separate totals of the
  environment. A request failure (`Fault`, `ResourceLimit`, `Cancelled` or
  `DeadlineExceeded`) ends the loop and the program with that failure. The
  body cannot catch, observe, retry or replace it, and the work charged before
  it stays charged. An undecided condition or predicate, in the body or in a
  step of the iterator, ends the loop in
  `Settled::State(MathState::Undecided)`, where the reference reports an error;
  this is a result state and not a request failure.
  [Programs](../program/contract.md#program-blocks-and-control-flow) state the
  statement `for` and the conditions of its body.
- **`COL-R13`, iterators and generators.** A `filter` whose predicate answers
  `Truth::Unknown` ends the step or the materialization in
  `Settled::State(MathState::Undecided)`, where the reference reports an error;
  a predicate that answers no truth value fails with `FaultKind::Unsupported`
  (`filterDecision` in `Truth.lean`). The limits that stop an iterator are
  fields of the one `Limits`, by the rules of the
  [mapping above](#nine-field-limits-mapping-and-unified-session-pool). `zip`
  ends with the shorter of its two inputs. Release 0.3 has no other operation
  that takes several lists element by element, so no operation compares their
  lengths first.

## Testing obligations

The value-model test suites (`src/value/tests.rs`,
`src/value/collection/tests.rs`, `src/value/collection/iteration/tests.rs`,
`src/value/collection/iteration/enumeration.rs`,
`src/value/collection/literal/tests.rs`, `tests/value.rs`,
`tests/literals.rs`, `tests/literal_properties.rs`, and
`checks/allocation/src/main.rs`) cover:

1. **Extensible kind registration.** Adding a test-only value kind via the
   descriptor table and isolated atom adapter without modifying a central enum;
   verifying all constructible kinds (53 in `VALUE_KINDS` and
   `docs/semantics.md#value-kinds`) are
   registered and all 4 reserved slots reject construction and decoding with
   `FaultKind::Unsupported`. One value of each kind other than the collections is
   stored, displayed, compared and encoded
   (`src/encoding/tests.rs::every_kind_of_one_value_can_be_stored_and_encoded`), and
   the storage costs of the results are summed by hand from their formulas
   (`src/value/payload_tests.rs`).
2. **Heterogeneous polynomials.** Storing `ErasedPolynomial` values over all
   five base scalar rings in one collection, exact downcasting, direct
   `Value::equal` / `Value::stored_eq` wrapper checks, canonical display and
   display-grammar read-back, `FaultKind::VariableMismatch` on cross-ring or
   unequal-parent operations, and zero-polynomial `(1, 4 + l)` storage
   accounting alongside untouched bare `PolynomialRing::storage` `(1, 4)`.
3. **Unified `Truth` and `MapKey` order.** `equal(Truth::True, Truth::True) ==
   Truth::True` (never `Truth::Unknown`), full 3x3 three-valued and stored
   equality tables; `Truth::Unknown` rejected as a `MapKey` with
   `FaultKind::Unsupported`, `filter` settling `Truth::Unknown` to
   `Settled::State(MathState::Undecided)`, and
   reflexivity, antisymmetry and transitivity of the `MapKey` order across
   `Bool < Integer < Text`, by the three tests of `key_order::` on 256 groups
   each.
4. **Cached $O(1)$ storage, limits, cancellation, deadlines, and deep nesting.**
   - Cached $O(1)$ `(nodes, bytes)` depth-independence counting test:
     `src/value/tests.rs::cached_storage_cost_is_o1_and_independent_of_value_depth`,
     and for nested lists
     `src/value/collection/tests.rs::depth_independence::copies_and_comparisons_of_deep_lists_compute_no_cost`.
   - The formulas, the incremental sums and the sort of the keys of
     [collection values](#collection-values), with the tests that its tables
     name.
   - Exact and exact-minus-1 budget checks (`max_work`, `max_nodes`,
     `max_storage_bytes`, `max_output_bytes`), cancellation at every charge
     point `1..=K`, rollback and `Context::retained()` invariance, fake-clock
     deadlines, 2 MiB stack safety for deep wrapped values, and 256 seeded
     random inputs with zero panics (`tests/value.rs`).
   - The same for the construction, the accessors, the
     [operations](#operations) and the display of the five collection kinds
     (`resources::`), with a deadline at every reading of the clock for
     iteration, and twice 256 seeded random requests compared with plain
     vectors
     (`resources::random_requests_end_with_their_value_or_a_listed_error`,
     `resources::random_operations_agree_with_a_plain_model`).
     Cancellation is injected at every charge of a request of at most 4,096
     charges and at 192 charges, the first and last 64 included, of the
     constructions of 8,191 levels and 4,000 entries; the same constructions
     of 64 levels and 40 entries are cancelled at every charge. Two ignored
     tests, `resources::the_deepest_sequences_are_cancelled_at_every_charge`
     and `resources::wide_keyed_containers_are_cancelled_at_every_charge`,
     cancel the long constructions at every charge too; a default run leaves
     them out because their work is quadratic.
   - The same for the constructors, the steps, the lists of the elements, the
     comparison and the display of [iterators](#iterators), cancelled at every
     charge
     (`iterators_are_built_and_stepped_within_their_exact_bounds`,
     `iterators_are_compared_within_their_exact_bounds` and
     `iterators_are_displayed_within_their_exact_bounds`), and every amount of
     work up to the one needed for the count, the first positions and the next
     positions of enumerations
     (`every_budget_prefix_preserves_errors_work_and_borrowed_positions`). The
     amount needed is stated in all four tests and not read from the run, and so
     is the storage that a step or a list of elements needs.
   - Every step of 256 seeded random iterators compared with a plain model, and
     their requests under random limits and cancellations
     (`src/value/collection/iteration/tests.rs::random_requests_end_with_their_value_or_a_listed_error`).
   - Zero leaked bytes across 100 repeated runs per case under the counting
     allocator (`checks/allocation/src/main.rs`), with one case for each of
     the five collection kinds, three for iterators (the steps, copies,
     comparisons, lists and displays of one iterator of each constructor; a
     step, a copy, a comparison of the stored forms and the display of 1,000
     nested `zip` stages, and of lists and iterators in turn at 1,000 levels;
     and lists that fail on the way), and one for stateless collection, literal
     and iterator command requests (including error, fallback-line and tight
     `max_output_bytes` paths).
   - Construction, copies, comparisons, operations, display and release of
     lists nested 8,191 and 100,000 deep, and reads of such lists as the field
     of a record and the entry of a map, on a 64 KiB stack.
   - Construction, comparison and release of iterators nested 5,000 deep,
     through the sides of `zip`, through values that repeat iterators and
     through lists, on a 256 KiB stack.
   - Construction, a step, comparison, copies, display and release of iterators
     nested 100,000 deep, through the left sides of `zip` and through lists and
     repeated values in turn, on a 256 KiB stack.
   - The values of [literals](../syntax/contract.md#the-values-of-literals):
     equal to those of the constructors, with the same cost, exact and
     exact-minus-1 budgets, cancellation at every charge point, deadlines, and
     literals nested 100,000 deep on a 2 MiB stack.
   - `max_depth` at parse and encode boundaries only, with literals of exactly
     `max_depth` and one more (`the_containers_and_the_term_inside_share_max_depth`),
     which the encoding takes and refuses in the same way when a term stands innermost
     (`every_literal_that_the_default_depth_admits_is_encoded_and_read_back` and
     `a_literal_one_level_deeper_is_refused_by_the_reader_and_by_the_encoding` in
     `src/encoding/collection_tests.rs`); the check of the levels of a value has a test
     at its limit and one a level beyond it. The constructors of iterators and the steps
     do not check the depth of an iterator; the values that a step makes are checked by
     their own constructors, so with a limit of 0 the integer of a range or a count is
     refused and an element of a list is not (`one_level_beyond_max_depth_is_refused`).
5. **Canonical `binary64` display and zero float formatting.** Exact 28-byte
   integer-formatted output for `+0.0`, `-0.0`, normal, and subnormal values,
   bit-pattern equality distinguishing `+0.0` from `-0.0`, rejection of NaN and
   `+inf` / `-inf` with `FaultKind::InvalidEncoding`, zero partial output on
   `max_output_bytes` exhaustion, display-grammar read-back, and structural
   verification that `src/value/binary64.rs` contains zero floating-point
   formatting imports or calls (`src/value/tests.rs::binary64_value_source_contains_zero_float_formatting`).

## Extractability

The implemented value-model core modules follow the
[provable Rust subset](../../conventions/provable-subset.md) (explicit `while`
index loops with at most one loop per helper, no closures or iterator
combinators, no interior mutability, no `static mut`, and no `cfg` attributes
outside `#[cfg(test)]` modules, apart from the lint expectations named below)
and are checked by the `subset` step of `cargo xtask check`. The seven files of
the collection values are at tier A1 (tested with this contract), but for ten
functions of `src/value/collection/tree.rs` and `src/value/collection/text.rs` at
tier A3 (implementation proved), and the others are at tier A2 (specification
checked). Of the functions in these files, only those that the [proof target of
the tree and text core](#proof-target-of-the-tree-and-text-core) proves or
reaches are part of the tier A3 coverage ratchet:

```paths
src/value.rs
src/value/binary64.rs
src/value/collection.rs
src/value/collection/display.rs
src/value/collection/key.rs
src/value/collection/literal.rs
src/value/collection/operation.rs
src/value/collection/text.rs
src/value/collection/tree.rs
src/value/kind.rs
src/value/polynomial.rs
```

- `src/value/atom.rs` is intentionally excluded from the `paths` block above
  and lies outside the provable subset because it isolates
  `Box<dyn AtomPayload>` and `core::any::{Any, TypeId}` downcasting, which the
  pinned Charon and Aeneas extraction pipeline does not translate.
- `src/value/collection/iteration.rs`,
  `src/value/collection/iteration/driver.rs`,
  `src/value/collection/iteration/enumeration.rs` and
  `src/value/collection/iteration/graph.rs` are not in the block either:
  controlled iteration is at tier A1, and no proof target is planned for it.
- Ten functions of the `dyn`-free collection tree and text core
  (`src/value/collection/tree.rs` and `src/value/collection/text.rs`) are at tier
  A3 (implementation proved), under the formal target `collection-tree-text` of
  `verification/targets.json`. The functions of the core reach atoms and keys
  only through two crate-internal traits, so they contain neither type erasure
  nor integer arithmetic of keys. The functions that the target reaches charge
  through the function `charge` of `tree.rs`, which only calls
  `Context::charge`: two targets may not both reach one external item
  ([rule R6](../../conventions/provable-subset.md#enumeration-names-across-targets-r6)),
  so the target cuts this function in place of the method. The function
  `take_children` uses `std::mem::replace`, of which the library of the proof
  tools has a model, in place of `std::mem::take`, of which it has none, and
  carries `#[expect(clippy::mem_replace_with_default, ..)]` with that reason.
  The function `check_items`, which only the tests call, because a session
  [never checks again](../session/contract.md#complexity) the values that it
  holds, carries `#[cfg_attr(not(test), expect(dead_code, ..))]` with its
  reason, which changes a lint and not the code: the function is the same in
  every build.

The target `collection-tree-text` is formal: the proof gate extracts its
functions, audits the theorems of its 14 statements and checks that each of its
registered mutants is rejected. Its ten functions are the only ones of the
collection values at tier A3. `same_keys` has a statement of its own and
`copy_keys` has clauses in that of `copy_items`, which are proved too, but the
target lists both functions as `unclosed`, so they do not count at tier A3.
Which functions a target proves or leaves open is read from
`verification/targets.json` and `verification/open.json`, and this contract
keeps no list of them; the next section says what the statements of the target
assume.

### Proof target of the tree and text core

The target `collection-tree-text` proves that ten functions of
`src/value/collection/tree.rs` and `src/value/collection/text.rs`, as Charon and
Aeneas translate them, compute the functions of `Kalyx.Spec.Value.TreeText`, for
every implementation of the crate-internal traits `Atom` and `Key` that meets
the conditions below. The statements are in
`verification/Kalyx/Statements/CollectionTreeText/` and their proofs in
`verification/Kalyx/Proofs/CollectionTreeText/`. What a statement assumes of a
function that the extraction leaves without a body is a premise and is not
proved. Every statement about a function says that the function returns normally,
so it neither panics nor runs forever, and that it returns the whole result of
the specification: the value and the context after it, or the error of a failed
charge, or of a failed comparison of two atoms, and the context after that.

| Statement | What it says |
| --- | --- |
| `StartsCharacterRefines`, `SmallerRefines`, `SliceBoundsRefines`, `FinishRefines` | `starts_character`, `smaller`, `slice_bounds` and `finish` return the value of the specification for every input, without an assumption |
| `CharCountRefines`, `CharOffsetRefines` | `char_count` and `char_offset` return the whole result of the specification on the bytes of the text, also on bytes that are no valid UTF-8 |
| `CompareKeysRefines`, `SameKeysRefines` | The same for `compare_keys` and for `same_keys`, which `equal_walk` calls; the answer `true` of `same_keys` means that the two lists of keys are the same, entry by entry, as far as the order of the keys tells them apart |
| `CopyItemsRefines`, `EqualWalkRefines`, `EqualItemsRefines` | The same for the traversals `copy_items`, `equal_walk` and `equal_items` |
| `TreeAbstractionFaithful` | Reading an extracted tree as a tree of the specification loses nothing: two trees whose images agree under every map of the integers are the same tree |
| `PremisesSatisfiable` | The assumptions below can hold together |
| `CollectionVectorWitnesses` | The extracted functions give the written-out results of 51 fixed inputs: 22 without an assumption, and 29 under the assumptions, for a request without a deadline that is not cancelled |

The assumptions say that comparing and copying always return, so the result
alone does not show that a function charges before it compares or copies, as the
[work of the operations](#work-and-complexity) requires. Other clauses show it
and take no assumption on comparing or copying, so they hold whatever comparing
and copying do. If a charge fails, the function returns that error and the
context after it; where a function charges nothing itself, all that it does is
said:

- The first clause of `CompareKeysRefines` is the equation of the whole of
  `compare_keys`, which charges before it calls `order`.
- By `SameKeysRefines` an error of `compare_keys` on the first pair of keys ends
  `same_keys`, and one on any pair ends its loop; on two lists of different
  lengths `same_keys` returns `false` and the context as it was.
- By `CopyItemsRefines` a charge that fails ends `copy_items` at its first step
  and its loop at every step, and ends `copy_keys` at every key; an error of
  `copy_keys` ends the loop of `copy_items`.
- By `EqualWalkRefines` a charge that fails ends `equal_walk` at its first step
  and its loop at every step, the charge for two strings included; an error of
  `same_keys` ends the loop.
- The first clause of `EqualItemsRefines` is the equation of the whole of
  `equal_items`: on two lists of the same length it is `equal_walk`, and on
  others it returns `False` and the context as it was. So a charge that fails
  ends it as it ends `equal_walk`.

The clauses about a loop hold from every state of it, so they speak of every step
and not only of the first. Three things stay open:

- What follows the last charge that a step makes itself, once it has succeeded,
  until the next step begins or the function returns, is fixed by the result
  alone, except that the clauses above fix what the step does before a call of
  `copy_keys` or `same_keys` that charges. A string or a key that is read or
  copied elsewhere there without a charge does not show: one of the next step, one
  of a pair that need not be compared, such as the keys of two records with
  different numbers of entries, or one of the step itself, a second time. The code
  has no such reading or copy.
- The order of copying is fixed only in part. A `copy_items` that copied the
  entries of a container before it called `copy_keys` would not meet its
  statement. One that charged for all keys, then copied the entries and then the
  keys would meet it, and so would one that copied a container of atoms and
  strings from its end and reversed the copies: every charge of the copy is of
  one unit and the copies are the same. This contract asks for no order.
- Whether `char_count` and `char_offset` read a byte before its charge: reading
  a byte of a slice calls no declared function and always succeeds, so the
  translated code does not show it. This contract asks for one unit for each byte.

The extraction leaves eleven functions without a body. The generated code
declares them with the keyword `axiom` of Lean, with a type and no property, so
every property that a statement needs is an assumption of the statement. Ten of
the functions have one assumption each, which the table lists; `Vec::append`,
which only the `drop` of a tree calls, has none, and no statement mentions it.
The assumptions are part of what the target trusts: nothing in the proof checks
them against the code, and the last column gives the reason to accept them.
Exhausted memory has no model: wherever the code allocates, for a copied string or
key, for a vector that grows or for the message of a failed charge, the statements
take for granted that the allocation succeeds.

| Function | Assumption | Called by | Why the code meets it |
| --- | --- | --- | --- |
| `Vec::pop` | `PopsLast`: it returns; it takes the last element off a vector that has one and leaves the others in their order; on an empty vector it returns `None` and leaves the vector empty | `copy_items`, `equal_walk`; also the `drop` of a tree, which no statement covers | The documentation of the standard library |
| `String::len` | `StringLen`: for a string of at most `isize::MAX` bytes it returns the number of its UTF-8 bytes | `equal_walk` for texts, `logical_bytes` of `Key` for `String` for record keys | A `String` is a `Vec<u8>`, and no allocation of Rust has more than `isize::MAX` bytes |
| `PartialEq::eq` of `String` | `StringEq`: it returns `true` exactly for equal strings, without normalization | `equal_walk` for texts, whose `a != b` is the negation of `eq`; also the derived equality of `CauseFrame`, which no statement covers | It compares the bytes, and two strings are equal exactly when their UTF-8 bytes are |
| `Ord::cmp` of `String` | `StringCmp`: it returns `compareString` of the specification | `order` of `Key` for `String`, for record keys | The documentation of the standard library: strings are ordered by their bytes. `compareString` compares characters; that it gives the order of the UTF-8 bytes is a part of the planned statement `Kalyx.Statements.Encoding.MapKeyTagAndCanonicalOrder`, and `Kalyx.Proofs.Encoding.KeyOrder.compareString_lt_iff` proves this part |
| `Clone::clone` of `String` | `StringClone`: it returns the same string | `copy_items` for texts, `copy` of `Key` for `String` for record keys | The documentation of the standard library |
| `str::as_bytes` | `BytesOf`: it returns some list of bytes, of which the statement then speaks | `char_count`, `char_offset` | The documentation of the standard library. That the list is the UTF-8 encoding of the text is trusted and not stated |
| `charge` of `tree.rs` | `ChargeRefines`: on every context that the statement speaks of it returns, and a charge function of the specification gives its success or error, and the context after it in both cases | `char_count`, `char_offset`, `compare_keys`, `copy_items`, `copy_keys`, `equal_walk` | It only calls `Context::charge`, whose own code has no panicking path; that the clock and the probe of the caller return is assumed. See the remarks on the clock and on the payloads below |
| `logical_bytes` of `Key` for `MapKey` | `MapKeyCompares`: for a key whose text has at most `isize::MAX` bytes it returns a number less than `u64::MAX` that depends only on the value of the key | `equal_walk`, for map keys | One byte for a truth value, the bytes of a text, and four bytes more than the bits of an integer, added with saturation. An integer that reaches the bound does not fit in memory |
| `order` of `Key` for `MapKey` | `MapKeyCompares`: it returns `MapKey.cmp` of the specification: truth values, then integers, then texts | `equal_walk`, for map keys | It is the derived order of `MapKey`, whose variants are declared in that order |
| `copy` of `Key` for `MapKey` | `MapKeyCopies`: it returns the same key | `copy_items`, for map keys | It is the derived `clone` |

`MapKeyImplements` is `MapKeyCompares` together with `MapKeyCopies`; a statement
takes only the one that its function needs.

The extraction also starts from the equality that Rust derives for `CauseFrame` in
`src/error.rs`, which is not a function that the target proves: the target lists
it under `derived`, and no statement mentions it. The generated code declares a
function without a body only where an extracted function calls it, and of the
others only `equal_walk` calls `PartialEq::eq` of `String`, by `a != b`. The
equality of `CauseFrame` calls it too, so the declaration that the statements name
stays when an edit of the source removes this comparison: the statements still
compile, and the gate can judge the edit.

Two types are left without content. `Observer`, the clock and the cancellation
probe that a `Context` holds, enters only as a field of `Context`, and no
statement says anything of it. `Integer`, the integer of a map key, is read
through a map to the integers. The statements hold for every such map and do not
assume that one keeps all integers apart, which cannot be shown of a type
without content. Trees whose images agree under every map are equal, their
integers included, and this is what `TreeAbstractionFaithful` says.

- **The charge.** A statement holds for every charge function of the
  specification and every relation between the contexts of the code and those of
  the specification for which `ChargeRefines` holds. With the relation of
  equality the conclusion is about the context itself. With the charge function
  that only counts work, `workChargeModel`, the relation leaves out the requests
  with a deadline and those that are cancelled before they end, and the
  conclusion gives the exact work.
- **The clock and the cancellation.** `Context::charge` calls the `Clock` and the
  `CancelProbe` of the request, which the caller may implement: they have to
  return without a panic, and a clock or a probe that does not is outside the
  statements. Their answers change while a request runs, and the statements treat
  the outcome of a charge as a function of the context and of the units. A single
  run allows this, since it never charges twice from the same context: every
  charge of these functions is of at least one unit, a charge that succeeds
  increases the work of the context, and at the first charge that fails the
  function returns and charges nothing more. Between two charges `same` of an atom
  also holds the context. No operation of `Context` makes its work smaller,
  `Context::restore` included, so the work never falls as long as `same` leaves
  the context of the request in its place, which is a condition on the payloads
  below. The `same` of a `Value` charges the context itself, and its outcome is a
  function of the context and the two atoms for the same reason. So some function
  gives the outcomes of the run. This is an argument about one run and no theorem,
  and it does not say that two runs of a request end alike.
- **The payloads of values.** Outside the tests `Value` alone implements `Atom`,
  and a `Value` may hold a payload that the caller implements (`AtomPayload`,
  `Value::from_atom`), also inside a collection or an iterator. Comparing two
  values reaches three of its methods: `value_equal`, which `same` calls;
  `stored_eq`, which `same` calls for a value that an iterator holds; and
  `as_any`, which finds the type of the payload for both. They have to return
  without a panic. `value_equal` and `stored_eq` may charge the context that they
  are given but must not put another context in its place, since the work could
  then fall. A payload that does not keep to this is outside the statements. The
  payloads of kalyx are all in `src/value/atom.rs`: those of truth values,
  terms, polynomials and binary64 numbers, those that the macro `atom_payload!`
  writes, and `Costed` for the collections. None of them puts another context in
  the place of the one that it is given. That their comparisons return is
  assumed with `AtomCompares` and not proved here. Copying a `Value` counts one
  more reference and calls no function of its payload.
- **Conditions on the caller.** `AtomReturns` asks of the implementation of `Atom`
  that `duplicate` returns (`AtomDuplicates`, for `copy_items`) and that `same`
  returns with an outcome that the context and the two atoms determine
  (`AtomCompares`, for the comparisons); for the atoms of the crate this is the
  condition on the payloads above. `KeyImplements` asks that the keys in the
  statement have a length less than `u64::MAX` and are measured and compared as
  the specification says; that `Key` for `String` does so is the third clause of
  `CompareKeysRefines`. `StackFits` asks that a traversal has at most `usize::MAX`
  steps, `StringsFit` that no text and no text of a key has more than `isize::MAX`
  bytes, and `SameLength`, for `equal_walk` alone, that both lists have the same
  length, which `equal_items` and `equal_walk` itself check before they compare
  two lists.
- **What satisfiability shows.** `PremisesSatisfiable` gives one choice of
  functions that meets the assumptions together, so no statement holds for want
  of such a choice. It does not show that the functions of Rust meet them, nor
  that a `Context` exists, since nothing is known of the type `Observer`.
- **Not covered: `Drop for Tree`.** The compiler calls it wherever a tree goes
  out of scope, for instance for the emptied container in `take_children_of` and
  for the partial copy when a charge fails. It is translated with the type, but
  no translated function contains a call of it, so no statement covers it or
  `Vec::append`: neither that it returns nor that it frees every node. It charges
  nothing and changes no result. The tests of deep nesting and the allocation
  check cover it.

### Generated source mutants of the tree and text core

Besides the 9 mutants that the target registers, `cargo xtask formal mutants`
makes small edits of its own, such as another operator, another literal or
`false` for a condition, in the ten functions that the target lists in `proves`
([source mutants](../../formal-verification.md#source-mutants)). An edit counts
as rejected when an error of its build falls inside a theorem that the
obligations of the target list in `verification/targets.json`. The tool has nine
operators. The edits of `condition`, which puts `true` and `false` for the
condition of an `if` and for the guard of a `match` arm, are in the table below,
and the list `verification/mutants/collection-tree-text.json` is for those of
the other eight.

The list records the hosted run `52105670526` on commit
`a3597289ce09dbaaca755829ff649faeb72fb465`, which took these eight operators. It
has 64 edits: 64 rejected, 0 listed as survivors and 0 not translated. Its
`not_unique`, the number of places left out, is 0.

One of these edits changes nothing: `a <= b` for `a < b` in `smaller`, whose two
branches agree when the two numbers are equal. The proofs reject it because they
follow the text of the extracted code.

The edits of `condition` are not in the list, because a run that takes them
writes none: two of them have no verdict, and one such edit is enough. The
hosted run `52093740730` on commit `8fc33980e73cf03ef0a396830f1303aab35a40dc`
took all nine operators and made 96 edits. Its receipt, with the SHA-256
`d17fa8bc7d59bb20e966d961b9351aebfce9ac91c3f2a883e67a732d77c0ca3f`, is
`REJECTED` as a whole and gives these two edits as the only reason. The target
itself is verified in it, and the other 94 edits are rejected by the proofs. The
table gives the 32 edits of `condition`, at 16 places. The results are from the
logs of that run, and the places are those of its commit:

| Place | Function | Condition | Kind | `true` | `false` |
| --- | --- | --- | --- | --- | --- |
| `text.rs:26:11` | `char_count` | `starts_character(bytes[index])` | `if` | Rejected | Rejected |
| `text.rs:43:11` | `char_offset` | `starts_character(bytes[index])` | `if` | Rejected | Rejected |
| `text.rs:44:15` | `char_offset` | `seen == position` | `if` | Rejected | Rejected |
| `tree.rs:127:7` | `smaller` | `a < b` | `if` | Rejected | Rejected |
| `tree.rs:191:11` | `copy_items` | `next < items.len()` | `if` | Rejected | No verdict: a generated function lacks a parameter, so the statements cannot be checked |
| `tree.rs:312:7` | `equal_items` | `left.len() != right.len()` | `if` | Rejected | Rejected |
| `tree.rs:328:11` | `equal_walk` | `next < xs.len()` | `if` | Rejected | No verdict: a generated function lacks a parameter, so the statements cannot be checked |
| `tree.rs:343:27` | `equal_walk` | `a != b` | `if` | Rejected | Rejected |
| `tree.rs:350:38` | `equal_walk` | `cs.len() == ds.len()` | Guard | Rejected | Rejected |
| `tree.rs:354:39` | `equal_walk` | `cs.len() == ds.len()` | Guard | Rejected | Rejected |
| `tree.rs:358:44` | `equal_walk` | `cs.len() == ds.len()` | Guard | Rejected | Rejected |
| `tree.rs:359:27` | `equal_walk` | `!same_keys(ks, ls, context)?` | `if` | Rejected | Rejected |
| `tree.rs:367:41` | `equal_walk` | `cs.len() == ds.len()` | Guard | Rejected | Rejected |
| `tree.rs:368:27` | `equal_walk` | `!same_keys(ks, ls, context)?` | `if` | Rejected | Rejected |
| `tree.rs:593:7` | `slice_bounds` | `hi > length` | `if` | Rejected | Rejected |
| `tree.rs:595:14` | `slice_bounds` | `lo > hi` | `if` | Rejected | Rejected |

Thirty of the 32 are rejected. The other two are neither rejected nor survivors:
`false` for `next < items.len()` in `copy_items` and for `next < xs.len()` in
`equal_walk`. No code that uses an atom can then be reached, so the function
that is generated for the loop no longer takes the implementation of `Atom` as a
parameter. `CopyItemsLoopStops` and `EqualWalkLoopStops`, which
`CopyItemsRefines` and `EqualWalkRefines` contain, give it this parameter, so
the statements do not type check, and an error in a statement says nothing about
the proofs.

- **The guards of `equal_walk`.** The function has four `match` arms with a
  guard, for two lists (`tree.rs:350`), two tuples (`tree.rs:354`), two records
  (`tree.rs:358`) and two maps (`tree.rs:367`). Each is edited to `true` and to
  `false`, and the proofs reject all eight edits. Two of the eight change
  nothing that a caller can observe: `true` for the guard of the records and for
  that of the maps. A record or a map holds one key for each child, so two of
  them with different numbers of children have different numbers of keys.
  `same_keys` then returns `false` without a charge, and the walk answers
  `False` as before. `EqualWalkRefines` also covers trees in which the two
  numbers differ. No other edit in the table is like these two: each of the
  others changes a result or the work charged, or leads to a panic, in some call
  of an operation on values.
- **`finish`.** Its body holds nothing that the tool edits. The registered
  mutant `finish-tuple-as-list` edits it.
- **`copy_keys` and `same_keys`.** The target lists them in `unclosed`, whose
  functions the tool does not edit, and no registered mutant edits them;
  `same-key-prefix-only` edits `same_keys_walk`, which `same_keys` calls. The
  clauses about `copy_keys` in `CopyItemsRefines` and the statement
  `SameKeysRefines` are proved, but no mutant shows that they reject a wrong
  body of either function.

## Current deviations

None. The earlier deviation in
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/collections/contract.md`
stating that iterators have no stable encoding is explicitly cleared: iterators
have a canonical wire representation defined in
[stable value encoding and digests](../encoding/contract.md#composite-iterators-user-functions-and-programs).

The reference pages of the collection values disagree with their code or with
each other in five more places. kalyx takes none of them over. The paths are
those of `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78`; a page without
a directory is in `docs/domains/cross-cutting/collections/`.

| Reference page | Disagreement | In kalyx |
| --- | --- | --- |
| `contract.md`, lines 67 and 348--350 | They say that typed columns and data tables are not implemented, while `src/environment/collection/data.rs` defines `Column` and `DataTable`. | Both are [deferred](#scope) to release 0.6, and no code of kalyx has them. |
| `contract.md`, line 918 | It counts 101 variants of `Value`; `src/environment.rs` has 104. | The [table of the variants](#reference-value-variants-mapping-104-variants) has all 104. |
| `requirements.md`, lines 456--458 | The proof path of `COL-R11` omits the obligation on the charges of the traversals, which `proof.md` assigns to `COL-R01` and `COL-R11`. | The row of `COL-R11` in the [requirements](#requirements-disposition-col-r01-through-col-r20) names it. |
| `docs/domains/language-workflow/README.md`, lines 229--231 and 306--308 | It requires an element-wise operation that compares the lengths of its lists first; the only operation on several lists, `zip` of `contract.md`, lines 757--764, ends with the shorter one. | [`COL-R13`](#requirements-restated-for-kalyx) says that `zip` ends with the shorter input and that release 0.3 has no other such operation. |
| `proof.md`, lines 117--124, 152--156 and 240 | Its lists of the functions without a proof omit `clone_keys`, `copy_keys` and `same_keys` for the target `collection-values` and `key_cost` and `compare_keys` for `collection-costs`, which `verification/targets.json` has. Line 240 calls the statement of `compare_keys`, which a registered target proves, a candidate. | The [contract](#extractability) refers to the registered targets for the functions that are proved or left open, and lists only what their statements assume. |
