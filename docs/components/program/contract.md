# User functions and programs

This contract specifies the planned compiled expression, user-defined function
(`user-function`, wire tag `0x4A`), and statement-block program (`program`,
wire tag `0x4B`) execution component for release 0.3 of kalyx. It fixes
capture-by-freeze closure semantics, program control-flow statements (`let`,
local `fn`, `for`, `if`, `return`), call-frame bounding against `max_frames`
without adding a nested error-frame category, canonical display and binary wire
encoding, and explicit deferrals out of release 0.3 ahead of the implementation
modules.

The [architecture](../../architecture.md#later-foundations) places user
functions and programs among the release 0.3 session-layer components at tier
A1 (tested with a written contract), and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Grammar productions, `UserCallTable`, built-in shadowing rules, and
the commands that a program may run belong to
[syntax](../syntax/contract.md#programs-and-user-functions), and so does the
span-free compiled AST skeleton, which is
[planned](../syntax/contract.md#planned-entry-points). Session
binding storage and atomic commits belong to
[session environment](../session/contract.md), value representation and
collection/iterator semantics to
[value model and collection values](../value/contract.md), canonical binary
encoding to
[stable value encoding and digests](../encoding/contract.md#composite-iterators-user-functions-and-programs),
direct static dependency extraction to
[dependency extraction and pure-computation cache keys](../dependencies/contract.md),
frame limits and accounting to [context](../context/contract.md), errors and
result states to [errors and result states](../errors/contract.md), and request
dispatch and fallback error-frame bounds to
[command entry](../command/contract.md).

**Status.** Planned for release 0.3; no Rust implementation module of this
component exists in this repository yet. The parser reads user functions,
programs and calls into syntax trees inside the crate, as the
[syntax contract](../syntax/contract.md#programs-and-user-functions) states;
nothing compiles or runs them yet.

## Scope

- **Included in release 0.3 (planned).**
  - Span-free compiled AST units (`CompiledExpr`, `CompiledFunction`,
    `CompiledProgram`, `CompiledCall`, `ProgramBody`, `Stmt`, `ProgExpr`,
    `ProgCond`) shared between parsing, evaluation, dependency extraction, and
    canonical wire encoding.
  - User-defined functions (`fn` command and local `fn` statements; value kind
    `user-function`, wire tag `0x4A`) in immediate (`=`) and delayed (`:=`)
    modes with capture-by-freeze closures.
  - Program blocks (`program { ... }` or `{ ... }`; value kind `program`, wire
    tag `0x4B`) with sequential frame-local `let`, local `fn`, `for`, tail-only
    `if ... then { ... } else { ... }`, and tail-only `return`.
  - User-function calls (`call` command, `call f(...)` expressions, and
    `UserCallTable` calls) bounded by `Limits::max_frames` via
    `Context::enter_frame` without adding a nested error-frame category.
  - Canonical display text and canonical binary wire encoding for
    `user-function` (`0x4A`) and `program` (`0x4B`).
- **Explicit deferrals out of release 0.3.**
  - **`member` (deferred to release 0.4).** Reflection over fields of
    specialized structured answers is not delivered in release 0.3; it is
    deferred to release 0.4 alongside matrices and decompositions (record field
    projection in release 0.3 uses `col-field`).
  - **`promote` (deferred to release 0.7).** Generic domain promotion is not
    delivered in release 0.3; it is deferred to release 0.7 (releases 0.2 and
    0.3 provide explicit domain constructors such as `fexpr`, `alg`, and
    `complex`).
  - **Purity annotations (`pure fn`) and settings-dependent evaluation:**
    deferred to release 0.7.
  - **Dot field-access syntax (`r.field`) and matrix/vector linear syntax:**
    excluded from release 0.3 per
    [syntax](../syntax/contract.md#explicit-non-acceptance-of-rfield-and-dot-disambiguation).

## Compiled units and user-defined functions

### Span-free compiled AST

Parsing through `kalyx::syntax::{parse_with_calls, parse_user_function, parse_program, parse_call}`
produces canonical span-free compiled units carrying no raw source text,
whitespace, or byte offsets:

- `CompiledExpr`: canonical expression tree with resolved built-in and
  `UserCallTable` call nodes.
- `CompiledFunction`: `(name, params, body)` where `body` is either
  `FnBody::Immediate(SyntaxExpr)` (`=`) or `FnBody::Delayed(ProgramBody)`
  (`:=`).
- `CompiledProgram`: `{ body: ProgramBody }`, where `ProgramBody` holds a
  non-empty `Vec<Stmt>`.
- `CompiledCall`: `{ name, args: Vec<ProgExpr> }` for explicit `call f(...)`
  invocation.

Because compiled units omit formatting and spans, two definitions or programs
with identical compiled ASTs compare equal and produce byte-identical canonical
wire encodings.

### Definition rules and built-in shadowing prohibitions

When defining a user function `fn NAME(p1, ..., pk)`:

- **Built-in shadowing prohibitions (five categories).** As specified in
  [syntax](../syntax/contract.md#names-of-functions-and-parameters), `NAME`
  must not collide with:
  1. reserved names (`pi`, `i`, `undefined`) -> `FaultKind::Unsupported`;
  2. the 11 registered mathematical functions (`sin`, `cos`, `tan`, `asin`,
     `acos`, `atan`, `exp`, `log`, `sqrt`, `rootn`, `abs`) ->
     `FaultKind::InvalidBinding`;
  3. the 5 special forms and algebraic heads (`piecewise`, `derivative`,
     `substitute`, `root`, `croot`) -> `FaultKind::InvalidBinding`;
  4. the 4 collection constructors (`list`, `tuple`, `record`, `map`) ->
     `FaultKind::InvalidBinding`;
  5. condition heads (`not`, `and`, `or`, `defined`, and the 9 property
     predicates `is_<property>`) and truth literals (`true`, `false`) ->
     `FaultKind::InvalidBinding`. Any other name that starts with `is_`, such
     as `is_prime`, is free.
- **Parameters.** Parameters must be distinct valid identifiers, never reserved
  names (`FaultKind::Unsupported`), and never equal to the function's own name
  (`FaultKind::InvalidBinding`).

### Capture-by-freeze closure semantics

- **Frozen value captures.** When a `user-function` value is created (whether
  at session level via `fn` or inside a program block via `Stmt::LocalFn`),
  every free name referenced by its body that is bound in the enclosing lexical
  or session scope -- excluding its parameters, body-local bindings, built-ins,
  and, for delayed functions, its own name for self-recursion -- is captured by
  value as an immutable snapshot stored in strictly ascending UTF-8 key order
  (`BTreeMap<String, Value>`).
- **Immutability across later rebindings.** Rebinding or removing a captured
  name in `Session` after the function is defined never changes the captured
  value, evaluation result, display text, or canonical binary encoding of the
  existing `user-function`. Only redefining the function binding itself changes
  subsequent calls to that name.
- **Immediate vs delayed recursion.**
  - An immediate function (`fn f(x) = expr`) is non-recursive: if `f` appears
    in `expr`, it refers to any outer binding of `f` in scope at definition
    time (captured by freeze if bound, or free symbol otherwise).
  - A delayed function (`fn f(x) := { ... }`) binds `f` to itself inside its
    block body, supporting bounded recursion up to `Limits::max_frames`.
- **Storage accounting.** A `user-function` with $k$ parameters costs
  $(1 + k, 8 + \ell)$, where $\ell$ is the number of bytes of its name and its
  parameters, and the cost of its body. Every captured `Value` contributes its
  cached `Storage` plus key bytes to the `user-function`'s cached `Storage`,
  checked via `Context::check_storage` before admission and session commit. A
  `program` costs $(1, 8)$ and the cost of its block. The cost of a body or a block
  is the sum of the costs of its nodes, which the
  [table of the syntax](../encoding/contract.md#syntax-of-functions-and-programs)
  states.
- **Depth accounting.** A `user-function` counts one level more toward
  `Limits::max_depth` than the deepest of its body and its captured values, so
  nested closure capture layers count, and a `program` has the depth of its block.
  In a body or a block every expression, condition, block and local `fn` is a level,
  and the other statements are none. The limit is enforced at the wire
  encoding/decoding boundary, whose contract has the
  [rule in full](../encoding/contract.md#receiving-checks-limits-and-error-mapping).

## Program blocks and control flow

A `ProgramBody` is a non-empty sequence of statements `[s_1; ...; s_n]`
executed sequentially in a fresh local frame using an explicit heap evaluation
stack (zero native recursion):

- **Frame-local `let NAME = expr`.** Evaluates `expr` in the current lexical
  scope first (so `let a = a + 1` reads any outer `a` before shadowing it),
  then binds `NAME` in the current frame only. Program-local `let` never
  mutates `Session` bindings or `Session::version()`, keeping a strict boundary
  from top-level REPL `let`. Reserved names fail with `FaultKind::Unsupported`.
- **Local `fn`.** Compiles and binds a frame-local `user-function` (capturing
  current frame and session bindings by freeze) visible to subsequent
  statements in the same block; never mutates `Session`.
- **`for VAR in SOURCE do { BODY }`.**
  - Evaluates `SOURCE` in the enclosing scope into an iterable collection or
    iterator (non-iterable values fail with `FaultKind::Unsupported`).
  - Binds `VAR` strictly inside `BODY`; `VAR` never leaks into statements after
    the loop.
  - Every iteration step charges work through `Context::charge`, polls
    cancellation and deadline, and checks retained frame/value storage
    (`COL-R12`).
  - Any request error (`Fault`, `ResourceLimit`, `Cancelled`,
    `DeadlineExceeded`) is uncatchable, aborts execution immediately, unwinds
    frames cleanly, and leaves `Session` unchanged.
- **Tail-only `if COND then { THEN } else { ELSE }`.**
  - Evaluates `COND` to a `Truth` value: `Truth::True` evaluates `THEN`,
    `Truth::False` evaluates `ELSE`, and `Truth::Unknown` settles cleanly to
    `Settled::State(MathState::Undecided)` (never an error). Any non-`Truth`
    condition result fails with `FaultKind::Unsupported`.
  - Both branches are isolated scopes: local bindings in `THEN` or `ELSE` never
    leak out of the branch.
- **Tail-only `return expr` and block result.** `return expr` evaluates `expr`
  and yields its value as the result of the enclosing program block or delayed
  function call. A block whose final statement is an expression yields that
  expression's value; a block whose final statement is a `let`, local `fn`, or
  `for` yields its defined settled result without mutating `Session`.

## Call frames, `max_frames`, and unchanged error-frame bound

- **Explicit frame bounding via `Context::enter_frame`.** Entering a program
  block or calling a user function opens a frame through
  `Context::enter_frame` ([context](../context/contract.md#frames-and-temporaries)),
  bounding call depth strictly by `Limits::max_frames` (default `32`) and
  accounting for frame-scoped storage against `max_nodes` and
  `max_storage_bytes`. Exiting a frame (on normal return, `Settled::State`, or
  `Err`) releases its frame mark and local storage cleanly.
- **Limit excess.** Exceeding `Limits::max_frames` fails with
  `ErrorKind::ResourceLimit` naming `LimitField::Frames` (`max_frames`) and
  leaves `Session` unchanged.
- **No new nested error-frame category ($d = 1$ unchanged).** Consistent with
  [command entry](../command/contract.md#the-fallback-line), user-function
  calls do **not** attach nested error frames to `Error::frames()`. Recursive
  user-function calls therefore cannot grow `error-at` locations with recursion
  depth, preserving the co-signed nested-frame bound $d = 1$ and the fallback
  line upper bound $B \le 65{,}536$.

## Canonical display and wire encoding

- **`user-function` (wire tag `0x4A`).**
  - Canonical display: signature `fn <name>(<params>)`, mode (`=` or `:=`),
    canonical body, and UTF-8 sorted frozen captures
    ([value-kind registry table](../value/contract.md#new-constructible-kinds-in-release-03-16-kinds-tags-0x400x4f)).
  - Canonical wire encoding: `(name, mode, parameter_list, canonical_body_ast,
    frozen_captures)` with `mode` in `{Immediate, Delayed}`, distinct valid
    identifiers in `parameter_list`, span-free canonical AST, and
    `frozen_captures` sorted in strictly ascending UTF-8 key order
    ([encoding](../encoding/contract.md#composite-iterators-user-functions-and-programs)).
    Duplicate parameters, unsorted or duplicate capture keys, or malformed AST
    nodes fail decoding with `FaultKind::InvalidEncoding`, and so does a name that
    the [definition rules](#definition-rules-and-built-in-shadowing-prohibitions)
    exclude. Decoding does not check which names are captured: a capture that the
    body does not read is accepted and changes nothing in a call.
- **`program` (wire tag `0x4B`).**
  - Canonical display: `program { <stmts> }` formatted canonically from the
    compiled AST.
  - Canonical wire encoding: canonical binary encoding of the span-free
    `ProgramBody` AST with no raw source text, spans, or whitespace
    ([encoding](../encoding/contract.md#composite-iterators-user-functions-and-programs)).

## Command interface (planned)

- **`fn` (`session only`, `mutating`).** Compiles a `fn_def` against the
  session's current `UserCallTable`, captures free session bindings by freeze,
  and binds the resulting `user-function` (`0x4A`) under its name in `Session`,
  committing atomically via step 9 and emitting a `committed` line (`kind =
  user-function`, `condition = -`, `assumptions = -`).
- **`call` (`session only`, read-only).** Parses a `call_form` (`call
  name(arg1, ...)`), looks up `name` in `Session`, checks argument arity, opens
  a frame via `Context::enter_frame`, evaluates the function body against its
  frozen captures and bound arguments, and returns its `Settled` result without
  mutating `Session`.
- **Program execution.** Evaluates a compiled `ProgramBody` inside a frame
  against a read-only snapshot of `Session` bindings and assumptions; mutating
  `Session` requires an explicit `session-set` / `Session::define` wrapper.

## Testing obligations (planned)

When the implementation modules land, their test suites must cover:

1. **Capture-by-freeze isolation.** Defining `fn f(x) = a*x + 1` with `a = 3`,
   rebinding `a = 99` or removing `a` in `Session`, and asserting `call f(2)`
   still evaluates to `7` and `f`'s canonical wire encoding and digest remain
   unchanged.
2. **Immediate vs delayed recursion and `max_frames`.** Delayed self-recursive
   functions succeeding at exact `max_frames` and failing at `max_frames - 1`
   with `ResourceLimit(LimitField::Frames)`; verifying `Error::frames()` adds
   no nested error-frame category ($d = 1$) and fits the fallback line bound
   $B \le 65{,}536$.
3. **Program control flow and lexical scoping.** Sequential `let` shadowing
   (including `let a = a + 1` reading outer `a` without mutating `Session`),
   local `fn` shadowing, `for` loop variable non-leakage and per-step work
   charging / cancellation, `if` branch isolation, `Truth::Unknown` settling to
   `Settled::State(MathState::Undecided)`, and non-`Truth` failing with
   `FaultKind::Unsupported`.
4. **Canonical wire round trip and explicit deferrals.** Canonical wire
   encode/decode round-trip and unique spelling tests for `user-function`
   (`0x4A`, including sorted captures) and `program` (`0x4B`), rejection of
   unsorted/duplicate captures with `FaultKind::InvalidEncoding`, and
   confirmation that `member` and `promote` are absent from the release 0.3
   dispatch table (failing with `FaultKind::Unsupported`).

## Extractability

No Rust module of this component is implemented yet, so this contract has no
`paths` block at this stage. Program and user-function evaluation is planned
for tier A1 (tested with a written contract; no A3 upgrade), while the
canonical binary encodings of `user-function` (`0x4A`) and `program` (`0x4B`)
are planned to be specified at tier A2 alongside
[stable value encoding and digests](../encoding/contract.md#extractability).

## Current deviations

None.
