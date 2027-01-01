# Dependency extraction and pure-computation cache keys

This contract specifies two closely paired release 0.3 facilities:

1. **Static lexical-scope dependency extraction** (`kalyx::dependencies` and
   command `deps`), which computes the direct set of session binding names read
   by a compiled unit (`Term`, `CompiledExpr`, `CompiledFunction`,
   `CompiledProgram`, or `CompiledCall`) in exact alignment with
   capture-by-freeze closure semantics.
2. **Pure-computation cache keys** (`kalyx::encoding::compute_cache_key` and
   the public `kalyx::encoding` / `OPERATIONS` encoding entry points), which
   define the seven-class canonical preimage and SHA-256 key derivation for
   deterministic caching by external hosts.

The [architecture](../../architecture.md#later-foundations) places dependency
extraction and cache-key computation in the release 0.3 session and encoding
layers, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Carrier primitives, canonical binary value encodings, and the single
internal SHA-256 wrapper belong to
[stable value encoding and digests](../encoding/contract.md), value kinds and
`MapKey` UTF-8 ordering to
[value model and collection values](../value/contract.md), compiled AST shapes
and capture-by-freeze closures to
[user functions and programs](../program/contract.md), session bindings and
versions to [session environment](../session/contract.md), pure deterministic
random streams to
[reproducible random streams](../random-stream/contract.md), `Term::free_symbols`
to [terms](../terms/contract.md#conditions-formal-calls-and-free-symbols), and
request accounting to [context](../context/contract.md).

**Status.** Implemented for release 0.3. Static lexical-scope dependency
extraction (`kalyx::dependencies` in `src/dependencies.rs` and command `deps`
in `src/command/dependencies.rs`, built on the crate-internal free-name walk of
`src/program/free.rs` and `Term::free_symbols`) is implemented at tier A1, with
canonical binary wire encoding delegated to `kalyx::encoding::encode_value`
(tier A2). The library entries `encode_value`, `decode_value`, `value_digest`
and `compute_cache_key` of `kalyx::encoding` and the commands `encode-value`,
`decode-value` and `value-digest` are implemented: the key in
`src/encoding/cache_key.rs`, as [stated
below](#pure-computation-cache-key-specification), and the others as the
[encoding contract](../encoding/contract.md#public-entries) states.

## Scope

- **Included in release 0.3.**
  - Direct static lexical-scope dependency extraction over compiled units
    (`CompiledUnit`), producing UTF-8 sorted session binding names only (never
    session values) and canonical binary wire encoding as `list` (`0x45`) of
    `text` (`0x44`).
  - Library API
    `kalyx::dependencies::{CompiledUnit, DependencySet, free_read_names, extract_dependencies}`
    and dispatch-table command `deps`.
  - Pure-computation cache key specification (`"kalyx-cache-key-v1\0"` prefix
    plus seven ordered field classes hashed with SHA-256), `Ok(None)` for
    external file/device requests, and `RandomStream` (`0x4D`) canonical wire
    bytes included in the key.
  - Public external encoding and cache-key entry names in `kalyx::encoding`
    (`encode_value`, `decode_value`, `value_digest` and `compute_cache_key`)
    and in the single dispatch table (`encode-value`, `decode-value`,
    `value-digest`).
- **Excluded or deferred, with owners.**
  - Release 0.3 extracts direct name-level dependencies only.
  - Multi-hop dependency DAG assembly, dirty propagation, cache storage and
    eviction, reactive recomputation, multi-step transactions, and undo:
    external document and job hosts.
  - Purity checking/annotations (`pure fn`) and user-configurable settings
    context as dependencies: release 0.7.

## Static lexical-scope dependency extraction

### Input, output, canonical wire encoding, and accounting

- **Input (`CompiledUnit` only; never uncompiled source text).** Dependency
  extraction operates exclusively on already-compiled, span-free units:
  - `CompiledUnit::Term(&Term)`
  - `CompiledUnit::Expr(&CompiledExpr)`
  - `CompiledUnit::Function(&CompiledFunction)`
  - `CompiledUnit::Program(&CompiledProgram)` (and `CompiledUnit::Call(&CompiledCall)`)
  paired with a read-only set of bound session names
  `bound_names: &BTreeSet<String>`. Extraction reads **names only** and never
  reads or inspects session values.
- **Output (`DependencySet`) and canonical binary representation.**
  `DependencySet` holds a finite `BTreeSet<String>` of session binding names in
  strictly ascending UTF-8 byte order (`String::cmp`, identical to
  [MapKey `Text` order](../value/contract.md#map-key-total-order-mapkey)). Its
  canonical binary wire representation is a `list` (`0x45`) of `text` (`0x44`)
  values:
  ```text
  [0x01][0x45][count: base-255][0x44][len_1][utf8_1]...[0x44][len_k][utf8_k]
  ```
  An empty dependency set encodes as `[0x01, 0x45, 0xFF]`.
- **Traversal and resource accounting.** Extraction uses an explicit heap work
  stack (zero native recursion, safe on a 2 MiB debug stack), charges one unit
  of work for each node before it visits it, while polling cancellation and
  deadline, and checks the names that it found against `max_nodes` and
  `max_storage_bytes` before it copies them. On any limit excess or
  cancellation, it returns `Err` with no partial output. For a compiled unit,
  as implemented:
  - It visits each node of the
    [vector of the unit](../program/contract.md#span-free-compiled-ast) once,
    each parameter of a function in the unit, and the function or the call form
    that the unit holds itself. The words of a command and the one node that a
    program has beside its block, which
    [compiling](../syntax/contract.md#compiling) counts as well, are not
    visited and cost nothing. So `fn h(u, v) = u + w` costs 6 units: the
    function, its two parameters, the sum and its two operands.
  - The names together cost one node for each name and the bytes of its UTF-8
    text. The check has the scope `LimitScope::Value` and comes after the walk.
    Nothing stays reserved in the context, whether the walk succeeds or fails.
  - For `CompiledUnit::Term(&Term)`, extraction delegates to
    [`Term::free_symbols`](../terms/contract.md#conditions-formal-calls-and-free-symbols)
    (explicit heap stack, one work unit per `Visit`/`Unbind` step, one work unit
    plus byte comparisons per bound `substitute` symbol check, and bottom-up
    merge sort work), then runs the same filtering and storage admission below.
  - In `extract_dependencies`, each candidate free read name is charged one
    work unit (polling cancellation and deadline) while checking membership in
    `bound_names`. On the four compiled program units, filtering operates on
    borrowed `&str` slices before any `String` is copied, so unbound symbols
    never count against `max_nodes` or `max_storage_bytes`.
  - A `DependencySet` implements `StorageCost` as the sum over its retained
    names of `Storage::new(1, name.len())` (`Storage::ZERO` when empty), checked
    at `LimitScope::Value`; on the four compiled program units this admission
    check runs before copying the retained names (on `CompiledUnit::Term`,
    `Term::free_symbols` allocates the candidate names first, then filtering
    and `DependencySet` storage admission run).
  - For the `deps` command, an explicit `kind` role charges `text.len() + 1`
    work units before matching the keyword; inside a session with bindings,
    building the parser's `UserCallTable` charges one unit per session binding
    plus the UTF-8 byte lengths of bound user-function names, matching
    `program`, `fn`, and `call`
    ([session complexity](../session/contract.md#complexity)).
  - `DependencySet::encode(&self, context: &mut Context) -> Result<Vec<u8>>`
    charges `self.len()` work units, checks the `list`-of-`text` value storage
    (`Storage::new(1, 8)` plus `Storage::new(1, 8 + name.len())` per name at
    `LimitScope::Value`), constructs the canonical `Value` via checked `Text`
    and `List` constructors, and delegates to `kalyx::encoding::encode_value`,
    which checks depth, work, and `max_output_bytes` before committing output.
    On any limit excess, cancellation, or deadline expiry, no partial bytes are
    returned and `context.output_used()` and `context.retained()` remain
    unchanged.
  - A failure from the library API has no span, since a compiled unit has none.

### Formal direct-extraction rules

A name counts by what it is in the unit, not by its spelling. A symbol node is a
name even when it is spelled like a built-in head, such as `sin` or `list`
without parentheses. The constants `pi`, `i` and `undefined`, the truth literals
and the head of a built-in call are no symbol nodes. Where the
[units](../program/contract.md#span-free-compiled-ast) keep `true` or `false` as
a symbol, as in the value `true + 1` of an expression without literals, it is a
name like any other.

Define the lexical free-read function `FreeReads(node, L, V)`, where `L` and `V`
are the finite sets of the names that are hidden at the node. The names of `L`,
the local names, hide symbols and user functions. The names of `V`, the
variables that the `substitute`s around the node bind, hide symbols alone.

1. **Identifier / symbol `x`:** `empty` if `x` is in `L union V`; otherwise
   `{x}`.
2. **Literals and constants (numbers, strings, truth literals, `pi`, `i`,
   `undefined`):** `empty`.
3. **Collection literals (`list`, `tuple`, `record`, `map`):** record field
   labels and release 0.3 literal map keys (`Bool`, `Integer`, `Text`)
   contribute `empty`; take the union of `FreeReads(e, L, V)` over all element
   and value subexpressions `e`.
4. **Built-in call `h(e_1, ..., e_k)` (`h` a built-in head) and operator:** the
   head contributes no name; take the union of `FreeReads(e_i, L, V)` over the
   arguments or the operands. Four heads have rules of their own, which on a
   `Term` give what `Term::free_symbols` does:
   - `derivative(body, var, order)` ->
     `FreeReads(body, L, V) union FreeReads(order, L, V)`
     (skips argument slot 1 `var` without adding `var` to `L` or `V`, so
     occurrences of `var` inside `body` remain free);
   - `root(p, k)` and `croot(p, k)` -> the names of the user functions that `p`
     calls and that are not in `L`, together with `FreeReads(k, L, V)`. Every
     symbol in `p`, however deep, is a variable of the polynomial: it is not
     free there, and it hides no user function of the same name;
   - `substitute(body, v_1 = r_1, ..., v_k = r_k)` ->
     `FreeReads(body, L, V union {v_1, ..., v_k}) union union_i FreeReads(r_i, L, V)`.
     The replacements are simultaneous, so no `v_i` hides anything in an `r_j`.
     In `body` the `v_i` hide no user function: when the table of the reader
     holds a function `x` of one parameter, `substitute(x(1) + x, x = 2)` and
     `root(x(1) - x, 0)` both read `x`.
5. **User function call `Call { name: f, args: [a_1, ..., a_k] }` (direct
   dependency):**
   ```text
   FreeReads(Call(f, [a_1, ..., a_k]), L, V) = ({f} \ L) union union_i FreeReads(a_i, L, V)
   ```
   The rule is the same for a call `f(a_1, ..., a_k)` and for the call form
   `call f(a_1, ..., a_k)`, and a variable in `V` with the name `f` changes
   nothing for `f` itself. A local name `f` in `L` is excluded; otherwise `"f"`
   is recorded directly as a read dependency without transitively expanding
   `f`'s body.
6. **Condition, of a `piecewise` or of an `if` (`ProgCond`):** the union of
   `FreeReads(e, L, V)` over its operands `e`: both sides of a comparison, the
   operand of `not`, of `defined` and of a predicate such as `is_real`, and every
   operand of `and` and of `or`. A truth literal has none. An `if` that decides on
   a value reads what the value reads.
7. **Statement sequence `[s_1; ...; s_n]` (sequential lexical scope):**
   initialize `R = empty` and `L_c = L`, then process each statement in order
   (`V` is passed on as it is, and is empty, since no statement stands inside a
   `substitute`):
   - `Stmt::Expr(e)`: `R = R union FreeReads(e, L_c, V)`.
   - `Stmt::Let { name, value }`: first `R = R union FreeReads(value, L_c, V)`,
     then `L_c = L_c union {name}` (so the initializer reads outer bindings
     before `name` enters local scope).
   - `Stmt::LocalFn(fn_def)`: first `R = R union FreeReads(fn_def, L_c, V)`, then
     `L_c = L_c union {fn_def.name}`.
   - `Stmt::For { var, source, body }`: first
     `R = R union FreeReads(source, L_c, V)`, then
     `R = R union FreeReads(body, L_c union {var}, V)` (`var` is scoped strictly
     to `body` and never leaks after the loop).
   - `Stmt::Return(e)`: `R = R union FreeReads(e, L_c, V)`.
   - `Stmt::If { cond, then_body, else_body }`:
     `R = R union FreeReads(cond, L_c, V) union FreeReads(then_body, L_c, V) union FreeReads(else_body, L_c, V)`
     (local bindings inside either branch do not leak out of the branch).
8. **User function definition `CompiledFunction { name, params, body }`:**
   - Immediate (`FnBody::Immediate(expr)`):
     `FreeReads(expr, L union set(params), V)` (non-recursive; an occurrence of
     `name` in `expr` reads any outer binding).
   - Delayed (`FnBody::Delayed(program_body)`):
     `FreeReads(program_body, L union set(params) union {name}, V)`
     (self-recursive calls to `name` bind to the function itself rather than an
     outer binding).
9. **Command call `run c(o_1, ..., o_n)`:** the union of `FreeReads(o_i, L, V)`
   over the operands `o_i` that are values. The name `c` of the command, the word
   `run` before it and the operands that are words, a field name or a rounding
   mode, contribute no name. A function that is passed as a value, such as `inc`
   in `run iter-map(xs, inc)`, is a symbol there and follows rule 1.

### Session projection and capture-by-freeze alignment

```text
SessionDeps(unit, bound_names) = FreeReads(unit, empty, empty) intersect bound_names
```

For a request that a session runs, the units are the compiled expressions of its
operands (`CompiledUnit::Expr`) as they are written, not the terms that they
simplify to, and each operand that is the name of a stored value adds that name,
as [the session contract](../session/contract.md#bound-names-in-operands)
states. So `0*f` depends on `f`.

- **Equivalence with `Term::free_symbols`.** For every `Term` `t` and binding
  name set `S`, `SessionDeps(CompiledUnit::Term(t), S)` equals
  `Term::free_symbols(t) intersect S`.
- **Exact match with capture-by-freeze.** Because user functions freeze
  captured session values at definition time
  ([user functions and programs](../program/contract.md#capture-by-freeze-closure-semantics)),
  calling `call f(z)` depends directly on `"f"` and `"z"`, never transitively
  on names captured inside `f`'s definition. Rebinding a name captured by `f`
  does not alter `call f(z)`, whereas redefining `f` itself does. Direct
  extraction is therefore sound, exact, and completely deterministic even if
  `f`'s body changes across session versions.

### Library API and `deps` command

```rust
#[non_exhaustive]
pub enum CompiledUnit<'a> {
    Term(&'a Term),
    Expr(&'a CompiledExpr),
    Function(&'a CompiledFunction),
    Program(&'a CompiledProgram),
    Call(&'a CompiledCall),
}

pub fn free_read_names(
    unit: CompiledUnit<'_>,
    context: &mut Context,
) -> Result<DependencySet>;

pub fn extract_dependencies(
    unit: CompiledUnit<'_>,
    bound_names: &BTreeSet<String>,
    context: &mut Context,
) -> Result<DependencySet>;
```

- `DependencySet` implements `StorageCost` and exposes
  `names(&self) -> &BTreeSet<String>`, `is_empty(&self) -> bool`,
  `len(&self) -> usize`, and
  `encode(&self, context: &mut Context) -> Result<Vec<u8>>`, writing the
  canonical binary wire encoding (`list` `0x45` of `text` `0x44`, empty set
  `[0x01, 0x45, 0xFF]`).
- Command `deps` in `OPERATIONS`:
  - Takes optional role `kind` (default `"expr"`, validated by non-grammar
    `start_symbol` `"deps_kind"`): leading and trailing ASCII whitespace is
    trimmed and the keyword is matched case-sensitively against `expr`, `fn`,
    `program`, and `call`. Any other text (including empty text) fails with
    `FaultKind::Syntax` and a span pointing to the trimmed role text.
  - **Order of reading:** `deps` reads optional role `kind` first, then reads
    required `input` with the grammar selected by `kind` (`input` with the
    session's `UserCallTable` for `expr`, `fn_input` for `fn`, `program_input`
    for `program`, `call_input` for `call`), without substituting bound session
    values or evaluating user functions. Inside a session, it projects free
    read names against the session binding key set only (never reading values)
    and returns `Answer::List` holding the UTF-8 sorted `text` names.
  - **Extracting from `literal_input` operands:** `kind=expr` accepts only the
    `input` expression grammar, not `literal_input` forms such as `[a, b]` or
    `"s"` used by collection or encoding commands. To extract dependencies from
    a `literal_input` operand, wrap it in braces under `kind=program` (for
    example, `kind=program` with `{ [a, b] }`, which yields `list("a", "b")`
    when `a` and `b` are bound).
  - **Stateless execution:** Under stateless `execute` (empty `bound_names` and
    empty `UserCallTable`), `deps` is not in the session-only list; it still
    validates `kind` and parses `input` (failing with `FaultKind::Syntax` on
    unknown `kind`, syntax errors, or undefined bare calls such as `f(z)` under
    `kind=expr`), then projects against the empty binding set and returns
    `Answer::List` containing the empty list `list()`.

### Thirteen worked examples

The thirteen worked examples below freeze the behavioral baseline for dependency
extraction across expressions, literals, shadowing `let`, unused bindings,
function parameters, nested loops and branches, delayed recursion, direct
capture-by-freeze calls, local functions, and commands:

| No. | Scenario | Compiled input | Bound names `S` | `FreeReads(unit, empty, empty)` | `SessionDeps = FreeReads intersect S` | Rule applied |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Simple session reads | `Expr`: `a*x + b` | `{"a", "b", "c"}` | `{"a", "b", "x"}` | `["a", "b"]` | `a` and `b` are in `S`; `x` is a free symbol; unread `c` is excluded |
| 2 | Pure literals and built-in constants | `Program`: `{ [1 + 2, "hi", true, pi] }` | `{"a", "b", "pi"}` | `empty` | `[]` (wire `01 45 ff`) | Numbers, strings and truth literals yield no reads, and `pi` is a constant, not a symbol |
| 3 | Shadowing `let` RHS reads outer name | `Program`: `program { let a = a + 1; a * b }` | `{"a", "b"}` | `{"a", "b"}` | `["a", "b"]` | RHS `a + 1` is analyzed before `a` enters `L_c`, reading outer `a`; next statement reads local `a` and outer `b` |
| 4 | Pure local bind before read | `Program`: `program { let a = 10; a + 5 }` | `{"a", "b"}` | `empty` | `[]` (wire `01 45 ff`) | RHS `10` has no reads; `a` enters `L_c`; `a + 5` reads only local `a` |
| 5 | Unused local `let` whose RHS reads session | `Program`: `program { let unused = k + 1; 42 }` | `{"k", "m"}` | `{"k"}` | `["k"]` | RHS `k + 1` is still evaluated and reads `k`; local `unused` is excluded |
| 6 | User function parameter shadowing | `Function`: `fn f(x, y) = x^2 + y + a + sin(x)` | `{"a", "x", "y"}` | `{"a"}` | `["a"]` | Parameters `x`, `y` enter `L`; `sin` is the head of a built-in call; only `a` remains |
| 7 | Nested `for`/`if` and non-leaking loop var | `Program`: `program { let acc = init; for j in xs do { let t = j + step }; if j == 0 then { return acc } else { return fallback } }` | `{"fallback", "init", "j", "step", "xs"}` | `{"fallback", "init", "j", "step", "xs"}` | `["fallback", "init", "j", "step", "xs"]` | Loop `j` is local inside `do` while `step` reads outer; `j` does not leak, so `if j == 0` reads outer `j`; `acc` is local; `else` reads `fallback` |
| 8 | Delayed recursive `fn` excludes self-call | `Function`: `fn fac(n) := { if n == 0 then { return base } else { let p = call fac(n - 1); return n * p } }` | `{"base", "fac", "n"}` | `{"base"}` | `["base"]` | Delayed `fn` adds both parameter `n` and self-name `fac` to `L`, leaving only outer `base` |
| 9 | Direct user call and capture-by-freeze | `Call`: `call affine(z)` (session binds `a = 3`, `affine = fn affine(x) = a*x + 1`, `z = 5`) | `{"a", "affine", "z"}` | `{"affine", "z"}` | `["affine", "z"]` | Direct extraction records `"affine"` and argument `"z"`, not `"a"`; rebinding `a` cannot alter frozen closure `affine` |
| 10 | Local `fn` and external session call | `Program`: `program { fn helper(u) = u + k; let r = call helper(2); return call g(r) }` | `{"g", "helper", "k", "r"}` | `{"g", "k"}` | `["g", "k"]` | Local `helper` reads `k` then enters `L_c` (`call helper(2)` does not read outer `helper`); `call g(r)` deterministically records `"g"` |
| 11 | Command names and `run` | `Program`: `program { let n = run col-len(xs); run iter-range(0, n) }` | `{"col", "len", "n", "run", "xs"}` | `{"xs"}` | `["xs"]` | Neither `run` nor the names `col-len` and `iter-range` are reads; `n` is local |
| 12 | Field name with the spelling of a binding | `Function`: `fn read() := { run col-field(r, field) }` | `{"field", "r"}` | `{"r"}` | `["r"]` | The field name is a word of the command, not a value, so the binding `field` is not read |
| 13 | Functions passed to commands | `Program`: `program { fn dec(x) = x - k; let s = run iter-map(xs, inc); run iter-map(s, dec) }` | `{"dec", "inc", "k", "xs"}` | `{"inc", "k", "xs"}` | `["inc", "k", "xs"]` | `inc` is a symbol outside the program; `dec` is a local function whose body reads `k`; `s` is local |

## Pure-computation cache key specification

### Cryptographic primitive and prefix-free preimage

- **Hash algorithm and domain tag.** Cache keys are 32-byte SHA-256
  (FIPS 180-4) digests (`CacheKey([u8; 32])`) computed through kalyx's single
  internal SHA-256 wrapper `src/digest.rs` (`sha2 = "=0.11.1"`,
  `default-features = false`, software backend). The preimage begins with the
  fixed ASCII domain-separation prefix `"kalyx-cache-key-v1\0"`, followed in
  fixed order by the seven field classes below.
- **Prefix-free canonical wire primitives.** All variable-length fields use the
  canonical wire primitives of
  [stable value encoding and digests](../encoding/contract.md#carrier-primitives-and-version-byte):
  little-endian base-255 unsigned varints terminated by `0xFF`, base-255
  byte-length-prefixed raw UTF-8 strings, and `0x01`-prefixed canonical binary
  value encodings. Equal inputs therefore yield byte-identical preimages and
  keys across runs and hosts. The input and the operands are their texts as they
  are written, so `x + 1` and `1 + x` have two keys.
- **Boundary of responsibility.** `kalyx` specifies and computes cache keys and
  provides pinned contract vectors; cache storage, eviction policies,
  dependency graphs, and invalidation belong to external hosts.

### Seven field classes

| Class | Name | Exact subfields and canonical wire encoding | Determinism and invalidation invariant |
| --- | --- | --- | --- |
| 1 | **Engine version** | (a) `kalyx_semver`: compile-time `env!("CARGO_PKG_VERSION")` as canonical UTF-8 wire string; (b) `wire_format_version: u8` (`0x01`); (c) `cache_key_schema_version: u8` (`0x01`). | Pure compile-time constants with zero runtime `git`, clock, or host-triple dependence. Any package version change (including prerelease tags), wire format version bump, or cache-key schema bump invalidates old keys automatically. |
| 2 | **Source and resolved dependencies** | (a) `operation`: canonical UTF-8 string (`request.operation`); (b) `variable`: canonical UTF-8 string (`""` if unused); (c) `input`: 1-byte `input_kind_tag` (`0x00 = SourceText` + canonical UTF-8 string, or `0x01 = CompiledUnit` + the canonical encoding of one value of the kind `term`, `user-function` or `program`, with its version byte and its tag); (d) `operands`: base-255 count `k` + `k` pairs `(role, text)` in `request.operands` order (preserving repeatable-role order); (e) `dependencies`: base-255 count `m` + `m` pairs `(name, canonical_value_bytes)` in strictly ascending UTF-8 order by `name` (duplicate or unsorted names fail with `FaultKind::InvalidBinding`), covering every referenced session value including `list`, `map`, `iterator` (`0x49`), `user-function` (`0x4A`), `program` (`0x4B`), `binary64` (`0x4C`), and `random-stream` (`0x4D`). | Identical source/unit and resolved dependency values yield identical preimages regardless of construction order or node sharing; changing any operand, repeatable-role order, or dependency wire byte changes the key. |
| 3 | **Variable scope** | `bound_variables`: base-255 count `v` + `v` pairs `(var_name, binding_kind: u8)` in strictly ascending UTF-8 order by `var_name` (as in class 2), where `0x00 = FreeSymbolic` and `0x01 = SessionBound`. | Prevents cache collisions between an expression treating `x` as a free symbolic variable and one where `x` is bound/shadowed in a session. |
| 4 | **Domain and assumptions** | (a) `explicit_domain`: `0x00` (`None`) or `0x01` + canonical UTF-8 domain label; (b) `assumptions`: canonical binary `assumption-scope` (`0x4F`) encoding of merged session-scoped assumptions and request-level `scope` operand (empty scope encodes as canonical empty `0x4F`). | Adding, removing, or strengthening any assumption changes the canonical `0x4F` bytes and key; equivalent scopes written in different orders normalize to identical bytes. |
| 5 | **Exact or approximate mode** | `mode_tag: u8`: `0x00 = Exact` (no payload) for exact symbolic, algebraic, set, and exact random operations; `0x01 = Approximate` + canonical binary `precision` (`0x40`) encoding (`bits`, `rounding`, `abs_tol`, `rel_tol`, `initial_guard_bits`, `max_guard_bits`, `max_iterations`). | Strictly separates the operation `approx` from every other one, `program` and `call` with an `approx` in them included; any change in the settings of that operation, in precision bits, rounding mode, guard bits, tolerances, or iteration limit changes the `0x40` payload and key. |
| 6 | **Settings (exhaustive release 0.3 list: 0 items)** | `settings_count = 0` (base-255 `[0xFF]`, empty key-value list). **Active release 0.3 settings: none (0 items).** In release 0.3, `kalyx::command::Settings` has no fields (non-default settings fail at step 1 with `FaultKind::Unsupported`). No non-0.3 setting (such as angle units, branch-cut preferences, or display formatting) is included. `Request::settings_version` (host revision echo) and `Limits` (resource caps) are not mathematical settings and are excluded from the key. | Future releases introducing settings append tag-sorted entries with `settings_count > 0` (bumping `cache_key_schema_version` if needed). |
| 7 | **Call table or session anchor** | `env_anchor_tag: u8`: `0x00 = Stateless` (no session, empty `UserCallTable`); `0x01 = CallTableSnapshot` + base-255 count `c` + `c` triples `(fn_name, arity: base-255, fn_value_digest: [u8; 32])` in strictly ascending UTF-8 order by `fn_name` (as in class 2; where `fn_value_digest` is the SHA-256 digest of the `user-function` `0x4A` canonical binary encoding); `0x02 = SessionVersionAnchor` + `session_version: u64` (8-byte little-endian) + `call_table_present: u8` (`0x00` absent, or `0x01` followed by the `CallTableSnapshot` count and triples). | Any change to a referenced user function's definition, arity, or frozen captures changes its `0x4A` digest and key; advancing `session_version` changes `0x02` anchors. |

For a request that a session runs, the
[session contract](../session/contract.md#session-scoped-assumptions) states
which scope class 4 holds.

### Filling the input of a key

`compute_cache_key` reads no session and finds no dependency itself. The caller
describes the request by a `CacheKeyInput`, and two hosts that follow these rules
get one key for one request:

- **The request.** `CacheKeyInput::new(&request)` takes the operation, the
  variable, the input text and every operand with its role, in their order. The
  text of an operand stays as it is written, also that of `scope` and `precision`
  though their values are in classes 4 and 5: two spellings of one scope have two
  keys, which costs a computation and never gives a wrong result. The versions of
  the request are not in the key.
- **A compiled input.** `with_compiled_input` takes a value of the kind `term`,
  `user-function` or `program` in place of the text. A value of any other kind
  fails with `FaultKind::Unsupported`, also one of the 12 kinds of a single term
  shape, since one term would otherwise have two keys. A term was simplified when
  it was built: `0*f` is the term `0`, which has neither the name `f` nor the
  condition under which `f` has a value. A caller that must keep them passes the
  source text, and so does one whose input is no value: an expression that is not
  simplified, a `call`, or a definition that has not captured its values yet. The
  encoding of a `user-function` holds the values that it has captured, so they are
  not listed again, and their names do not stand among the variables. A `program`
  has captured none: the bindings that it reads and the functions that it calls are
  listed as for its text.
- **Dependencies.** The list holds the name and the value of every binding that
  the request reads: the names that the
  [session contract](../session/contract.md#bound-names-in-operands) states for
  its operands, the binding that the `name` of `session-get` names, and every
  binding of the session for `session-vars`. A binding too many costs a
  computation; a binding too few gives the result of another value. When in
  doubt, list all bindings.
- **Variables.** `bound_variables` lists the free names of the expressions of the
  request and the names that stand for whole operands: `SessionBound` for a name
  that has a binding, `FreeSymbolic` for any other. A binding that `session-get` or
  `session-vars` reads without such a name is a dependency alone. When all
  dependencies are listed, a variable too many or too few only costs a computation.
- **Called functions.** A name that the request calls as a user function stands in
  the call table alone, neither in the dependencies nor in the variables, though the
  [extraction](#formal-direct-extraction-rules) counts it as a free name.
- **Domain.** No operation of this release takes a domain, so a request has no
  label. A host can give one of its own.
- **Assumptions.** The scope is that of the session merged with the facts of the
  `scope` operand. When the two contradict each other there is no scope, and when
  the `precision` of an `approx` cannot be read there are no settings: such a
  request has no key and runs as it is.
- **Mode.** `approx` is `Approximate` with the settings that it uses, whether its
  `precision` is a number or the name of a binding; the
  [numerical contract](../numerical/contract.md#the-precision-and-the-scope-of-approx)
  states how a number becomes them. Every other operation is `Exact`, `round` and
  `ball` included, and so are `program` and `call`, also when an `approx` runs in them:
  the settings of that one are not in this field. Its `precision` is in the text of the
  request, in a binding that the request reads or in a function that it calls, which
  other fields hold. It is the same with every operation that [calls a user
  function in an operand](../session/contract.md#calls-in-operands) in which an `approx`
  runs.
- **Anchor.** `Stateless` is for a request without a session. A request of a
  session whose dependencies are all listed takes `CallTable` with the user
  functions that it calls, an empty table when it calls none, and every session
  can use its key. Otherwise it takes `SessionVersion`, and so does a request with a
  `scope` operand that [calls a user function in an
  operand](../session/contract.md#calls-in-operands), in a session that has
  assumptions. The function decides under the assumptions of the session alone, and
  the key holds only the scope in which they are merged with the facts of the request. In
  a session without assumptions such a request takes `CallTable`. The version of a session
  counts its own commits only, and two sessions at version 3 can have different
  bindings, so such a key serves the one session that it was computed for.

The names of the dependencies, of the variables and of the called functions are each
in strictly ascending order of their bytes; two equal names or another order fail
with `FaultKind::InvalidBinding`.

### What a key covers

- **The result, not the line.** Two requests with one key have the same value or
  state under the same `Limits` wherever both are within them, and the same `Fault`
  but for the case below. An `Outcome` and its line also hold the versions of the
  request, which the key leaves out.
- **Limits.** The limits are not in the key, but a result can depend on them, also one
  that succeeds: `precision` chooses its guard bits from `max_integer_bits`. A host uses
  a stored result only under the limits that gave it, or stores the limits beside the
  key. The settings of an `approx` whose `precision` is a number depend on
  `max_integer_bits` in the same way, and they are in the key, so it can have another
  key under other limits. An `approx` inside a `program`, a `call` or a function that an
  operand calls has its settings outside the key, so such a request has one key under all
  limits, though its result can differ between them.
- **A full session.** All bindings of a session count against `max_nodes` and
  `max_storage_bytes` of its requests, and the key holds only those that the request
  reads. So a stored result can exist where the request itself would fail with
  `ResourceLimit`. Near these limits a request with a `derivative` can also [fail with
  `FaultKind::OutsideDomain`](../session/contract.md#bound-names-in-operands) where it
  has an answer in a session with more room: a host does not store an `OutsideDomain`
  of a request that a session ran.
- **What is not stored.** `ResourceLimit`, `Cancelled`, `DeadlineExceeded`,
  `StaleEnvironment` and `Internal` are not results of the computation. A host
  compares the `context_version` of a request with its session before it looks for a
  stored result, since a stale request has the key of a valid one.
- **Requests that change a session.** `session-set`, `session-clear`, `assume` and
  `fn` commit when they run. A stored result commits nothing, so it does not replace
  them.
- **Engine version.** `kalyx::encoding::ENGINE_VERSION` is the one definition of class
  1, and `compute_cache_key` writes what it holds. Its methods `package`,
  `wire_format` and `key_schema` read the three parts. Two builds of one development
  version, such as `0.3.0-dev.1`, have the same engine version though their code
  differs: a host that changes between such builds drops its stored results.

### Charges and limits of a key

Each text of the input is compared with `max_input_bytes` on its own; the version of the
package is not. The bytes of the texts, the prefix, the two format versions, the tags,
the session version and the digests charge one unit each, and a length or a count
charges one unit, as every natural number of one machine word does in the
[encoding](../encoding/contract.md#carrier-primitives-and-version-byte). Each value is
encoded with the charges of `value_digest`. The copies of the scope and of the precision
are checked against `max_nodes` and `max_storage_bytes` and charge one unit per node and
byte, and one for the value that holds each. The preimage is never output and charges
none, but it must fit in the output that is left.

An input whose preimage does not fit the limits fails with `ResourceLimit`, and
`Ok(None)` is left to external dependencies. Encoding a list can take more work than
reading it, so a request that runs under some limits may have no key under them. With a
`max_nodes` of 16,384 and the other default limits a list of 4,545 ones is such a
dependency. The caller takes this as a result that cannot be stored, and runs the
request. It computes the key under a context of its own, since the work of the key would
otherwise count against the request.

### External I/O non-cacheability and `RandomStream` inclusion

- **External file or device requests return `Ok(None)`.** `CacheKeyInput`
  carries an explicit `io_dependency: ExternalDependency` (`None` vs
  `FileOrDevice`). Any request depending on external files, paths, host
  devices, hardware clocks, or external I/O MUST cause `compute_cache_key` to
  return `Ok(None)`. Although no release 0.3 operation performs file or device
  I/O, the type signature and negative contract vectors enforce this invariant
  from the start.
- **`RandomStream` (`0x4D`) included in the cache key.** All four reproducible
  random-stream operations (`rand-stream`, `rand-fork`, `rand-int`,
  `rand-permute`) are pure deterministic functions
  ([reproducible random streams](../random-stream/contract.md)). The canonical
  binary encoding of an input `RandomStream` (`0x4D`: algorithm code, 256-bit
  key, 64-bit block counter, and fork path) is included in field class 2
  (`dependencies`) and `compute_cache_key` returns `Ok(Some(key))`. Identical
  stream state and parameters produce the same key; advancing the counter or
  forking alters the `0x4D` bytes and yields a distinct key.

### Public encoding and cache-key entry names

External callers and command-line users access canonical value encoding,
content digests, and pure-computation cache keys through these public entry
names (all charging library functions take `context: &mut Context` last per
[convention 1](../../conventions/public-api.md#1-request-context-last)).
All are implemented, for all 53 value kinds of the registry:

- **Library entries (`kalyx::encoding`):**
  - `encode_value(value: &Value, context: &mut Context) -> Result<Vec<u8>>`
  - `decode_value(bytes: &[u8], context: &mut Context) -> Result<Value>`
  - `value_digest(value: &Value, context: &mut Context) -> Result<[u8; 32]>`
  - `compute_cache_key(input: &CacheKeyInput<'_>, context: &mut Context) -> Result<Option<CacheKey>>`,
    with `CacheKeyInput`, `CacheKey`, `VariableBinding`, `EvaluationMode`,
    `EnvironmentAnchor`, `CalledFunction`, `ExternalDependency`, `EngineVersion`
    and the constant `ENGINE_VERSION`
- **Dispatch-table commands (`OPERATIONS`):**
  - `encode-value`
  - `decode-value`
  - `value-digest`

These entries cover all 53 constructible value kinds of releases 0.1 through
0.3 (and reject the 4 reserved non-constructible slots `0xC0..=0xC3` with
`FaultKind::Unsupported`).

The engine version is read, and the input of a key is built, by these items of
`kalyx::encoding`. The four enums and `CalledFunction` are `#[non_exhaustive]`; the
fields of `EngineVersion`, `CacheKey` and `CacheKeyInput` are private.

```rust
pub const ENGINE_VERSION: EngineVersion

impl EngineVersion {
    pub const fn package(&self) -> &'static str // class 1 (a)
    pub const fn wire_format(&self) -> u8       // class 1 (b)
    pub const fn key_schema(&self) -> u8        // class 1 (c)
}

impl CacheKey {
    pub const fn as_bytes(&self) -> &[u8; 32]
}

pub struct CalledFunction<'a> {
    pub name: &'a str,
    pub arity: u64,
    pub digest: [u8; 32], // `value_digest` of the function
}

impl<'a> CalledFunction<'a> {
    pub const fn new(name: &'a str, arity: u64, digest: [u8; 32]) -> Self
}

pub enum VariableBinding {
    FreeSymbolic,
    SessionBound,
}

pub enum EvaluationMode<'a> {
    Exact,
    Approximate(&'a Precision),
}

pub enum EnvironmentAnchor<'a> {
    Stateless,
    CallTable(&'a [CalledFunction<'a>]),
    SessionVersion {
        version: u64,
        call_table: Option<&'a [CalledFunction<'a>]>,
    },
}

pub enum ExternalDependency {
    None,
    FileOrDevice,
}

impl<'a> CacheKeyInput<'a> {
    pub const fn new(request: &'a Request) -> Self
    pub const fn with_compiled_input(self, value: &'a Value) -> Self
    pub const fn with_dependencies(self, list: &'a [(&'a str, &'a Value)]) -> Self
    pub const fn with_bound_variables(self, list: &'a [(&'a str, VariableBinding)]) -> Self
    pub const fn with_explicit_domain(self, label: &'a str) -> Self
    pub const fn with_assumptions(self, scope: &'a Assumptions) -> Self
    pub const fn with_mode(self, mode: EvaluationMode<'a>) -> Self
    pub const fn with_anchor(self, anchor: EnvironmentAnchor<'a>) -> Self
    pub const fn with_io_dependency(self, dependency: ExternalDependency) -> Self
}
```

Without a `with_` method the input has no compiled input, no dependency, no variable,
no domain label, the empty scope, the mode `Exact`, the anchor `Stateless` and no
external dependency.

## Testing obligations

The rules of direct extraction on the compiled units are tested in
`src/program/free_tests.rs`:

- The thirteen worked examples in `the_examples_of_the_contract_have_their_free_names`,
  without their bound names, and the terms whose free symbols the Lean
  specification of terms checks, as input text, in
  `the_terms_of_the_specification_have_their_free_names`.
- The names of the operands of each kind of node in
  `every_node_gives_the_names_of_its_operands`; the kinds of names in
  `what_a_name_is_in_the_unit_decides_whether_it_is_free` and
  `the_head_of_a_built_in_call_is_no_name`; and what a scope hides, with its
  start and its end, in
  `a_local_name_hides_symbols_and_functions_in_its_scope` and
  `a_variable_hides_symbols_and_no_functions`.
- The order of the names in
  `names_are_distinct_and_in_the_order_of_their_bytes`.
- A unit that the compiler does not make, one that lacks the nodes that it names,
  fails with `Fault(Internal)` in
  `a_unit_without_the_nodes_that_it_names_is_an_internal_fault`.
- The charges, `max_work` and the cancellation at each charge in
  `the_walk_charges_one_unit_for_every_node_that_it_visits`, the limits of the
  names in `the_names_are_checked_against_the_limits_of_a_value`, and units of
  20,000 levels on a stack of 2 MiB in
  `deep_units_have_their_free_names_on_a_2_mib_stack`.
- In `seeded_10000_random_terms_have_their_free_symbols_as_free_names`, 10,000
  random terms: the display text of each, compiled as an expression, has the
  names of `Term::free_symbols`. In
  `seeded_2000_written_programs_have_the_free_names_of_the_rules`, 2,000 random
  units of the four kinds: the names and the charges are those of a second
  implementation in the test, which follows the rules by recursion.

The rules of the cache key are tested as follows; the
[encoding contract](../encoding/contract.md#testing-obligations) states the tests
of the other functions and of the commands:

- **Vectors.** [`vectors/cache_key.tsv`](../../../vectors/README.md#cache-keys) holds
  57 inputs with their preimages and keys, which were computed outside the library.
  They vary every field that a request of this release can have, and hold a request
  without a key and the lists of names that are refused. Their compiled inputs are
  terms, a function with the value that it has captured, and a program.
  `the_vectors_give_their_preimages_and_keys` in `src/encoding/cache_key_tests.rs`
  reproduces them under the engine versions that they name.
- **What the key holds.** In `tests/cache_key.rs`:
  `the_versions_of_a_request_and_the_limits_are_not_in_its_key`,
  `one_key_can_have_two_results_under_two_limits`,
  `the_settings_of_an_approximate_request_are_in_its_key`,
  `a_stale_request_has_the_key_of_a_valid_one`,
  `the_dependencies_of_the_session_operations_change_their_keys`,
  `a_call_in_an_operand_ties_a_key_with_a_scope_to_a_session_with_assumptions`,
  `a_rebound_list_of_roots_changes_the_key`,
  `the_state_of_a_random_stream_is_in_the_key`, by which streams in the same state
  give the same key and one more block or a fork another,
  `a_compiled_input_is_the_simplified_term` and
  `a_function_with_its_values_and_a_program_are_compiled_inputs`, and in
  `src/encoding/cache_key_tests.rs` `a_compiled_input_is_written_as_its_encoding`;
  for what has no key, `only_a_term_a_function_or_a_program_is_a_compiled_input`,
  `a_request_that_reads_a_file_has_no_key` and
  `a_dependency_above_the_limits_gives_no_key_and_the_request_runs`; and for the
  version, `the_engine_version_is_that_of_the_package` and, in
  `src/encoding/cache_key_tests.rs`, `a_preimage_begins_with_the_engine_version`.
- **Limits.** `a_key_observes_exact_limits_and_every_cancellation`,
  `a_key_charges_what_the_contract_states`, which adds the charges up by hand,
  `a_key_charges_no_output_and_bounds_its_preimage`,
  `a_preimage_fits_exactly_in_the_output_that_is_left` in
  `src/encoding/cache_key_tests.rs`, and
  `a_dependency_of_the_greatest_depth_passes_on_a_stack_of_two_mib`; 1,000 random
  inputs in `a_thousand_random_inputs_have_a_key_or_a_known_error`; and a key that
  depends on a value of each kind in the allocation check
  (`checks/allocation/src/encoding.rs`).

The public library API `kalyx::dependencies`, command `deps`, contract vectors,
property tests, and resource boundaries are tested in `tests/dependencies.rs`
and `checks/allocation/src/main.rs`:

- **Contract vectors.** [`vectors/dependency_extraction.tsv`](../../../vectors/README.md#dependency-extraction)
  holds 29 independently computed vectors (`E01`–`E29`), covering all 13 worked
  examples, 4 command-call inputs (`E11`, `E12`, `E13`, `E23`),
  `CompiledUnit::Term`, built-in-spelled symbols, `substitute`/`root` shadowing
  with same-named user functions, cancelling terms in `CompiledExpr`, immediate
  non-recursion, `if`-branch isolation, UTF-8 byte order, stateless empty
  projection, collection keys, and `{ [a, b] }`.
  `contract_vectors_replay_every_row_and_wire_encoding` replays every row and
  `vector_format_rejects_malformed_rows` verifies TSV and canonical-wire
  rejections.
- **Equivalence, direct calls, cancelling names, and `deps`.**
  `property_thousand_random_terms_match_free_symbols_intersection` checks
  `SessionDeps(CompiledUnit::Term(t), S) == Term::free_symbols(t) intersect S`
  and canonical encoding round-trips on 1,000 fixed-seed random terms;
  `stable_utf8_order_and_wire_encoding_match_encode_value`,
  `direct_user_function_calls_exclude_captured_names_and_respect_local_shadowing`,
  `session_dependent_parsing_includes_called_user_function_name`,
  `substitute_and_root_variables_do_not_hide_same_named_user_functions`, and
  `cancelling_names_whole_operands_and_conditions_invalidate_cache_keys_without_session_version`
  verify determinism, direct calls, and cache-key invalidation;
  `deps_command_replays_all_thirteen_worked_examples_and_exclusion_rules`,
  `deps_command_handles_all_kinds_invalid_kinds_reading_order_and_stateless_mode`,
  `deps_command_never_substitutes_or_evaluates_and_accepts_every_value_kind`,
  and `deps_command_cancelling_names_and_cache_key_dependencies` verify all 13
  worked examples through `deps`, the four `kind` modes, `{ [a, b] }` under
  `kind=program`, stateless `deps`, reading order, non-substitution, and
  `deps` cache-key dependencies.
- **Resource limits, cancellation, depth, and allocation.**
  `library_entry_points_respect_exact_limits_and_cancellation`,
  `dependency_set_encode_respects_all_limits_and_leaves_no_partial_output`,
  `fake_clock_deadline_stops_extraction_and_encoding_mid_flight`,
  `deep_nesting_passes_on_a_2_mib_thread_stack`,
  `deps_command_respects_exact_limits_cancellation_and_deadlines`,
  `deps_command_deep_nesting_passes_on_a_2_mib_thread_stack` (1,000-level
  `Program`, `Term`, and `Expr` on a 2 MiB stack),
  `session_set_wrapping_deps_rolls_back_on_limit_and_cancellation`,
  `seeded_500_random_deps_requests_never_panic_and_stay_within_bounds`, and
  `checks/allocation/src/main.rs` (`session_dependencies`, 0 B leakage across
  100 iterations).

Remaining planned test obligations:

1. **Cache keys of other compiled inputs.** Vectors of a compiled input of the kinds
   `user-function` and `program`, which `compute_cache_key` takes already.

## Extractability

Dependency extraction (`src/dependencies.rs` and `src/command/dependencies.rs`,
built on `src/program/free.rs` of
[user functions and programs](../program/contract.md#extractability)) is at tier
A1 (tested with a written contract and property-tested against the tier-A2
`Term::free_symbols` specification), with no upgrade to tier A3 planned. Its
canonical binary wire encoding delegates directly to
`kalyx::encoding::encode_value` (tier A2, listed in the module list of
[stable value encoding and digests](../encoding/contract.md#extractability)).
Because `kalyx::dependencies` has no proof targets of its own, this contract
has no `paths` block. Cache-key computation is at tier A1 too. Its file,
`src/encoding/cache_key.rs`, stands in the directory that the module list of
[stable value encoding and digests](../encoding/contract.md#extractability)
names, so the `subset` step reads it, but the tier-A2 specification there covers
only the value encodings that a key holds.

## Current deviations

None.
