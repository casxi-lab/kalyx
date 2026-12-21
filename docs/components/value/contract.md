# Value model and collection values

This contract specifies the planned value model, extensible value-kind
registry, erased polynomial wrapper, unified truth system, collection values,
and controlled iteration for release 0.3 of kalyx. It establishes the normative
interface shapes, resource accounting rules, key ordering, and requirement
mapping ahead of the formal specification and implementation modules.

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
`src/value/polynomial.rs`, and the isolated private atom adapter
`src/value/atom.rs`) is implemented for the extensible value-kind registry
(42 active built-in kinds: all 41 existing kinds currently in
`docs/semantics.md#value-kinds` plus `polynomial` `0x4E`, together with the 4
reserved non-constructible slots), closed five-ring `ErasedPolynomial`, unified
`Truth` helpers, and cached $O(1)$ `Storage` accounting on `Value`. The
`binary64` value wrapper, collection values (`Tree<Atom>`), and controlled
iteration remain planned for release 0.3. Existing `Answer` variants (23
variants) and `Outcome` accessors in the [command entry](../command/contract.md)
remain unchanged. The requirement IDs `COL-R01` through `COL-R20` are carried
from the reference collection contract at
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/collections/requirements.md`
and are never renumbered or reused.

## Scope

- **Included in release 0.3 (planned).**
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
  - Exact mapping of the 21 resource-limit names from the reference collection
    subset onto the existing 9-field `Limits` record without adding a tenth
    field.
- **Deferred to later releases.**
  - Multidimensional arrays and matrix-array conversions (`COL-R07`,
    `array cost`): release 0.5.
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
    `StorageCost::storage` runs in $O(1)$ time without traversing nested
    structures.
  - `ValuePayload` separates the generic collection core `Tree<Atom>` from
    non-collection atoms.
- **Static descriptor table.** Every registered value kind has a static
  `KindDescriptor` entry holding its canonical registry name (lowercase ASCII
  letters and `-`, never renamed or reused), its canonical wire tag (shared
  with [stable value encoding and digests](../encoding/contract.md#tag-space)),
  whether the slot is reserved (non-constructible), and its hooks for display,
  structural equality, and canonical wire encoding.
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
  which is explicitly excluded from the provable subset module list.
- **Reserved future slots.** Four slots are pre-registered in `RESERVED_SLOTS`
  as non-constructible in release 0.3 with no constructor entry point:
  `quantity` (`0xC0`, target release 0.7), `date` (`0xC1`, target release 0.7),
  `distribution` (`0xC2`, target release 0.6), and `geometry` (`0xC3`, target
  release 0.7). Any attempt to construct, register as constructible, or decode
  a reserved slot in release 0.3 fails with `FaultKind::Unsupported`, while
  unassigned wire tags fail `resolve_constructible_tag` with
  `FaultKind::InvalidEncoding`.
- **Unchanged command surface.** `kalyx::command::Answer` (23 variants) and the
  existing `Outcome` accessors are not altered by the value-model skeleton.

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
  concrete `(PolynomialRing<K>, Polynomial<K>)`. Binary polynomial operations
  on two `ErasedPolynomial` values from different variants or with unequal
  parent rings (`same_parent == false`) fail with
  `FaultKind::VariableMismatch`.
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
  - Within `Truth`: `equal(Truth::True, Truth::True)` is `Truth::True`,
    `equal(Truth::False, Truth::False)` is `Truth::True`,
    `equal(Truth::True, Truth::False)` and `equal(Truth::False, Truth::True)`
    are `Truth::False`, and whenever either or both operands are
    `Truth::Unknown`, `equal` returns `Truth::Unknown`.
- **Iterator `filter` predicate semantics.** When a `filter` predicate evaluates
  to `Truth::True`, the element is kept; `Truth::False` skips it;
  `Truth::Unknown` ends the step or materialization as
  `Settled::State(MathState::Undecided)` (never an error variant); any
  non-`Truth` return value fails with `FaultKind::Unsupported`.

### Depth enforcement and explicit-stack traversals

- **Boundary enforcement of `max_depth`.** Literal parsing and wire encoding
  and decoding ([stable value encoding](../encoding/contract.md#receiving-checks-limits-and-error-mapping))
  enforce `Limits::max_depth` (default `128`). Each nested collection
  container, iterator stage link, or closure capture layer increments the
  nesting depth by 1; exceeding `max_depth` fails with
  `ErrorKind::ResourceLimit` naming `LimitField::Depth`.
- **Runtime exemption bounded by storage and work.** Runtime construction and
  traversal (collection operations, repeated nested bindings, `zip`/`map`/
  `filter` iterator chains, stepping, materialization, and `Drop`, `Clone`,
  `PartialEq`, `Eq`, `Debug`, and `Display`) do not enforce `max_depth`. They
  are bounded instead by `max_nodes`, `max_storage_bytes`, and `max_work`.
- **Constant native stack.** Every runtime traversal and destructor uses an
  explicit heap stack so native call-stack usage is constant with respect to
  nesting depth. On a 2 MiB debug thread stack, an 8,191-deep nested list under
  default `max_nodes = 8192` and a 100,000-deep iterator chain must build,
  step, compare, display, and drop without stack overflow.
- **Encoding deep runtime values.** Because wire encoding enforces `max_depth`,
  encoding a runtime value deeper than `128` levels under default limits
  deterministically fails with `ResourceLimit(LimitField::Depth)`; callers that
  need to encode deeper values raise `max_depth` explicitly.

### Nine-field `Limits` mapping and unified session pool

- **No tenth limit field.** `Limits` retains its exact nine fields (`max_work`,
  `max_input_bytes`, `max_output_bytes`, `max_depth`, `max_nodes`,
  `max_storage_bytes`, `max_integer_bits`, `max_exponent`, `max_frames`),
  preserving the tenth reserved slot.
- **Unified session pool without hidden ratios.** Session bindings, open
  frames, reserved temporaries, and values being admitted share the unified
  `max_nodes` and `max_storage_bytes` pool directly through
  `Context::check_storage`, with no separate binding-count field and no hidden
  proportional sub-caps. Every binding accounts for at least 1 node plus its
  name bytes.
- **Mapping of reference resource names.** The 21 unique resource-limit names
  (39 check sites) in the reference collection subset
  (`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78`) map to `LimitField`
  by four rules:

| Rule | Target `LimitField` | Reference resource names (21 names, 39 sites) |
| --- | --- | --- |
| Rule 1: input and literal byte length | `InputBytes` (`max_input_bytes`) | `literal bytes` (1) |
| Rule 2: work, stepping, and cardinality work overflow | `Work` (`max_work`) | `iterator cardinality work` (1), `iterator positional work` (1) |
| Rule 3: node/element counts and infinite materialization forecast | `Nodes` (`max_nodes`) | `collection value nodes` (2), `iterator prediction nodes` (2), `cannot materialize a never-finishing iterator` (1, fails before step 0) |
| Rule 4: logical storage bytes, metadata, allocations, key cost, and two-component `(nodes, bytes)` checked-addition overflow (reports `Nodes` if node sum overflows, else `StorageBytes`) | `StorageBytes` (`max_storage_bytes`) or `Nodes` on node-sum overflow | Pure byte/metadata/allocation (8 names, 9 sites): `collection value bytes` (2), `iterator prediction bytes` (1), `iterator cardinality bytes` (1), `iterator metadata bytes` (1), `iterator number bytes` (1), `iterator positional bytes` (1), `iterator positional allocation` (1), `iterator key cost` (1). Two-component cost overflow (6 names, 20 sites): `collection cost` (11), `iterator cost` (3), `enumeration metadata` (3), `iterator metadata` (1), `enumeration element cost` (1), `iterator element cost` (1). Deferred to release 0.5 with arrays (1 name, 2 sites): `array cost` (2, follows Rule 4 when restored). |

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
- **Strict uniqueness and canonical order.** Map entries are stored in strictly
  ascending `MapKey` order. Record keys are valid identifier strings stored in
  strictly ascending UTF-8 byte order. Duplicate keys and non-identifier record
  keys in construction fail with `FaultKind::InvalidBinding` (while
  `Truth::Unknown` map keys fail with `FaultKind::Unsupported`), and duplicate
  or out-of-order keys in wire decoding fail with
  `FaultKind::InvalidEncoding`.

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
  (`CollectionCursor`, `Range`, `Count`, `Zip` with optional pending left item,
  `Enumeration`, and higher-order `Map` and `Filter`).
- **User functions and programs.** User functions represent `(name, mode,
  distinct parameter list, compiled canonical body AST, frozen value captures
  in strictly ascending UTF-8 key order)` without raw source text or
  whitespace. Programs represent a compiled canonical statement-block AST
  without spans or whitespace.

## Value-kind registry table

Release 0.3 freezes 53 constructible value kinds (37 existing kinds from
releases 0.1 and 0.2 plus 16 new kinds for release 0.3) and 4 reserved
non-constructible slots, totaling 57 registered slots. Rows for the 16 new
kinds are added to [the table of value kinds](../../semantics.md#value-kinds)
as their implementing modules land; the existing 37-row table in
`docs/semantics.md` remains unchanged until then.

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
| 37 | `evidence` | `Evidence` (sub-value) | `0x24` | No | `proved`, `refuted`, `numeric-evidence`, or `unknown` (display grammar) |

### New constructible kinds in release 0.3 (16 kinds, tags `0x40..=0x4F`)

| No. | Kind name | Component area | Wire tag | Input syntax | Canonical display summary |
| --- | --- | --- | --- | --- | --- |
| 38 | `precision` | Numerical evaluation | `0x40` | No (`precision` command) | Deterministic ASCII precision specification (`bits=<n>` and rounding/guard parameters) |
| 39 | `real-ball` | Numerical evaluation | `0x41` | No (`ball`, `approx` commands) | Exact rational-endpoint enclosure `[<lo>, <hi>]; guarantee: <guarantee_keyword>; bits: <b>; working_bits: <w>; method: <method>` (field 6, read back by the display grammar) with display-only trailing decimal summary `<mid> +/- <rad>` in field 9 of 9-field `answer` lines |
| 40 | `complex-ball` | Numerical evaluation | `0x42` | No (`ball`, `approx` commands) | Exact rational-endpoint interval pair `([<rlo>, <rhi>], [<ilo>, <ihi>]); guarantee: <guarantee_keyword>; bits: <b>; working_bits: <w>; method: <method>` (field 6, read back by the display grammar) with display-only trailing decimal summary `(<mid_re> +/- <rad_re>, <mid_im> +/- <rad_im>)` in field 9 of 9-field `answer` lines |
| 41 | `rounded-real` | Numerical evaluation | `0x43` | No (`round` command) | Deterministic ASCII rounded value with explicit rounding mode and precision metadata |
| 42 | `text` | Collection values | `0x44` | Yes (`"..."`) | Double-quoted UTF-8 string escaping `"`, `\`, and control characters |
| 43 | `list` | Collection values | `0x45` | Yes | Unambiguous list display traversed with an explicit stack |
| 44 | `tuple` | Collection values | `0x46` | Yes | Unambiguous tuple display distinct from parenthesized expressions, explicit stack |
| 45 | `record` | Collection values | `0x47` | Yes | Identifier-keyed record display in strictly ascending UTF-8 key order, distinct from `map` |
| 46 | `map` | Collection values | `0x48` | Yes | Typed-key map display in strictly ascending `MapKey` order, distinct from `record` |
| 47 | `iterator` | Controlled iteration | `0x49` | No (`iter-*` commands) | Deterministic root-stage and cursor descriptor (never materialized on display, explicit stack) |
| 48 | `user-function` | User functions and programs | `0x4A` | Yes (`fn ...`) | Canonical signature `fn <name>(<params>)`, mode (`=` or `:=`), canonical body, and UTF-8 sorted captures |
| 49 | `program` | User functions and programs | `0x4B` | Yes (`program { ... }`) | Compiled canonical statement-block AST `program { <stmts> }` |
| 50 | `binary64` | Value model / scalar float | `0x4C` | No (library API / wire decode) | `binary64(0x<16-hex>)` (fixed 28 bytes, pure integer bit shifts, distinguishes `+0.0` and `-0.0`) |
| 51 | `random-stream` | Reproducible randomness | `0x4D` | No (random stream commands) | Deterministic descriptor `random-stream(<alg>, key=..., counter=..., path=...)` |
| 52 | `polynomial` | Value model (`ErasedPolynomial`) | `0x4E` | No (library / erased polynomial) | Canonical `<domain_header>:<var>:<sparse_terms>` with explicit parent domain header and canonical term order |
| 53 | `assumption-scope` | Assumptions and sessions | `0x4F` | Yes (`assumptions { ... }`) | Canonical symbol-sorted scope `{x: ..., y: ...}` matching the assumptions field of an answer line (the Scope column of `docs/semantics.md`) |

### Reserved non-constructible slots (4 slots, tags `0xC0..=0xC3`)

| Slot | Kind name | Planned release | Wire tag | Input syntax | Release 0.3 behavior |
| --- | --- | --- | --- | --- | --- |
| 54 | `quantity` | 0.7 | `0xC0` | No | Non-constructible; wire decode fails with `FaultKind::Unsupported` |
| 55 | `date` | 0.7 | `0xC1` | No | Non-constructible; wire decode fails with `FaultKind::Unsupported` |
| 56 | `distribution` | 0.6 | `0xC2` | No | Non-constructible; wire decode fails with `FaultKind::Unsupported` |
| 57 | `geometry` | 0.7 | `0xC3` | No | Non-constructible; wire decode fails with `FaultKind::Unsupported` |

## Requirements disposition (`COL-R01` through `COL-R20`)

Every requirement identifier from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/collections/requirements.md`
is accounted for below without renumbering or reuse.

| Requirement | Summary | Release 0.3 status | Notes and disposition |
| --- | --- | --- | --- |
| `COL-R01` | Structural three-valued equality | Active (adapted) | Covers atoms, `text`, `list`, `tuple`, `record`, `map`; unifies `Boolean` into `Truth` and folds with `Truth::and`. Array equality deferred to 0.5; typed columns/tables to 0.6. |
| `COL-R02` | Well-formedness and construction | Active (adapted) | Enforces strictly ascending UTF-8 identifier keys for `record` and strictly ascending `MapKey` order (`0x00 Bool < 0x01 Integer < 0x02 Text`, rejecting `Truth::Unknown`) for `map`. Array shape invariant deferred to 0.5. |
| `COL-R03` | Element access | Active | Zero-based indexing for `text` (one-character string), `list`, and `tuple`; out-of-range and type mismatches report `FaultKind::Unsupported`. |
| `COL-R04` | Slices | Active | Half-open `[lo, hi)` slicing for `text`, `list`, and `tuple`; `hi > len` reports `FaultKind::Unsupported`, `lo > hi` reports `FaultKind::InvalidInterval`. |
| `COL-R05` | Length and concatenation | Active | Length for `text`, `list`, `tuple`, `record`, `map`; same-kind concatenation for `text`, `list`, `tuple`. |
| `COL-R06` | Record fields and map lookup | Active (adapted) | Present key/field returns its value; missing key/field fails with `FaultKind::Unsupported`. Map lookup uses `MapKey` and rejects `Truth::Unknown` with `FaultKind::Unsupported`. |
| `COL-R07` | Arrays and matrices | Deferred (release 0.5) | Multidimensional arrays and matrix-array conversion are not implemented in release 0.3. |
| `COL-R08` | Exact logical storage costs | Active (adapted) | Exact `(nodes, bytes)` `Storage` cached in $O(1)$ per `Value`. Array and typed-table cost formulas deferred to 0.5 and 0.6. |
| `COL-R09` | Check before allocating | Active (adapted) | Checks precomputed result `Storage` via `Context::check_storage` against the unified 9-field `Limits` (`max_nodes`, `max_storage_bytes`) including open frames and reserved temporaries. |
| `COL-R10` | Atomic assignment | Active (session layer) | Enforced by session environment assignment using the unified `max_nodes`/`max_storage_bytes` pool with replacement credit and atomic rollback on failure. |
| `COL-R11` | Charges of operations | Active | Every operation charges work monotonically through `Context::charge`, respects deadlines and cancellation, and never modifies `Limits`. |
| `COL-R12` | Loops | Active (execution layer) | Step-by-step charging, bounded frame costs, and uncatchable request failures in user-program loop execution. |
| `COL-R13` | Iterators and generators | Active (adapted) | Covers `CollectionCursor`, `Range`, `Count`, `Zip`, `Enumeration`, `Map`, and `Filter`. `filter` predicate returning `Truth::Unknown` settles to `Settled::State(MathState::Undecided)`; non-`Truth` fails with `FaultKind::Unsupported`. Clears the earlier deviation: iterators have a canonical wire encoding. |
| `COL-R14` | Materialization with a prediction | Active | Checks lower-bound forecast before stepping; known-infinite iterators fail with `ResourceLimit(LimitField::Nodes)` before step 0. Forecast is derived and recomputed on wire decode. |
| `COL-R15` | Explicit specialized conversion | Active | Explicitly converts finite indexed fields of specialized answers to a `list` in member order (with two-index rows as `tuple` elements); deferred answer kinds adopt this rule when introduced. |
| `COL-R16` | Typed column classes | Deferred (release 0.6) | Typed column values are planned for release 0.6. |
| `COL-R17` | Independent missingness and access | Deferred (release 0.6) | Packed LSB-first missingness bitmaps and missing-aware cell access are planned for release 0.6. |
| `COL-R18` | Ordered data tables and equality | Deferred (release 0.6) | Ordered data tables are planned for release 0.6. |
| `COL-R19` | Complete storage cost and admission | Deferred (release 0.6) | Typed column and data-table storage accounting is planned for release 0.6. |
| `COL-R20` | Public composition and failure order | Deferred (release 0.6) | Public data-table command and library operation family is planned for release 0.6. |

## Testing obligations (planned)

When the implementation modules land, their test suites must cover:

1. **Extensible kind registration.** Adding a test-only value kind via the
   descriptor table and isolated atom adapter without modifying a central enum;
   verifying all 53 constructible kinds are registered and all 4 reserved slots
   reject construction and decoding with `FaultKind::Unsupported`.
2. **Heterogeneous polynomials.** Storing `ErasedPolynomial` values over all
   five base scalar rings in one collection, exact downcasting, and
   `FaultKind::VariableMismatch` on cross-ring or unequal-parent operations.
3. **Unified `Truth` and `MapKey` order.** `equal(Truth::True, Truth::True) ==
   Truth::True`, `Truth::Unknown` rejected as a `MapKey` with
   `FaultKind::Unsupported`, `filter` settling `Truth::Unknown` to
   `Settled::State(MathState::Undecided)`, and reflexivity/antisymmetry/
   transitivity of `MapKey` ordering across `Bool < Integer < Text`.
4. **Limits, charges, and deep nesting.** Exact and one-below checks for
   `max_work`, `max_nodes`, `max_storage_bytes`, `max_depth` (at parse and
   encode boundaries only), cancellation at every charge point, and 2 MiB debug
   stack tests for 8,191-deep nested lists and 100,000-deep iterator chains.
5. **Canonical `binary64` display.** Exact 28-byte integer-formatted output for
   `+0.0`, `-0.0`, normal, and subnormal values, plus rejection of NaN and
   infinities.

## Extractability

The implemented value-model core modules follow the
[provable Rust subset](../../conventions/provable-subset.md) (explicit `while`
index loops with at most one loop per helper, no closures or iterator
combinators, no interior mutability, no `static mut`, and no `cfg` attributes
outside `#[cfg(test)]` modules) and are checked by the `subset` step of
`cargo xtask check` at tier A2 (specification checked; not part of the tier A3
coverage ratchet):

```paths
src/value.rs
src/value/kind.rs
src/value/polynomial.rs
```

- `src/value/atom.rs` is intentionally excluded from the `paths` block above
  and lies outside the provable subset because it isolates
  `Box<dyn AtomPayload>` and `core::any::{Any, TypeId}` downcasting, which the
  pinned Charon and Aeneas extraction pipeline does not translate.
- The `dyn`-free collection tree and text core (`Tree<Atom>`) is planned for
  tier A3 (implementation proved) and will join the `paths` block when
  implemented.

## Current deviations

None. The earlier deviation in
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/collections/contract.md`
stating that iterators have no stable encoding is explicitly cleared: iterators
have a canonical wire representation defined in
[stable value encoding and digests](../encoding/contract.md#composite-iterators-user-functions-and-programs).
