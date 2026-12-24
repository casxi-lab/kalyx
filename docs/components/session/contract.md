# Session environment

This contract specifies the stateful session environment component for
release 0.3 of kalyx (`kalyx::session`). It fixes the `Session` public API,
optimistic version checking, atomic commit and pre-commit check order,
session-only dispatch-table operations, session-scoped assumptions, unified
session storage accounting, and the locked library dependency-closure boundary.

The [architecture](../../architecture.md#later-foundations) places the session
environment among the release 0.3 components at tier A1 (tested with a written
contract), and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Request execution order, step 2b verification, step 9 pre-commit
checks, `Outcome::committed_context_version()`, and the `committed` output line
are co-signed and normative in the
[command entry](../command/contract.md) and
[input syntax and semantics](../../semantics.md#output-lines). Request limits,
charges, deadlines, and cancellation belong to the
[context](../context/contract.md), errors and result states to
[errors and result states](../errors/contract.md), assumption scopes to
[assumption system](../assumptions/contract.md), stored values and `Storage`
costs to [value model and collection values](../value/contract.md), canonical
wire encoding to [stable value encoding and digests](../encoding/contract.md),
user functions and program blocks to
[user functions and programs](../program/contract.md), direct dependency
extraction and cache keys to
[dependency extraction and pure-computation cache keys](../dependencies/contract.md),
one-shot CLI option handling to
[command-line interface](../cli/contract.md), and interactive terminal line
handling to [standalone interactive REPL](../repl/contract.md).

**Status.** Implemented in part, at tier A1 (tested with a written contract), in
`src/session.rs` and `src/session/bindings.rs`, with the session operations in
`src/command/session.rs`, the conversions between an answer and a stored value
in `src/command/values.rs` and the reading of operands in
`src/command/operands.rs`. `Session` has all the methods of
[the interface](#interface); the operations `session-set`, `session-get`,
`session-vars` and `session-clear`, the `committed` line and the storage pool
are there, and a binding holds a value of any kind that an operation without a
session returns. The operations `assume`, `assumptions`, `fn`, `call` and
`series-coeff` and the session-scoped assumptions are planned for release 0.3.
The code is written anew for kalyx; the environment of the earlier
implementation served as a
[reference](../../../PORTING.md#read-as-a-reference-not-ported). The co-signed
`Session` execution signatures, step 2b and step 9 rules,
`Outcome::committed_context_version()`, and `committed` output line are fixed
in [command entry](../command/contract.md).

## Scope

- **Included in release 0.3.** The session-scoped assumptions, the operations
  `assume`, `assumptions`, `fn`, `call` and `series-coeff`, and the scan of the
  dependencies of the library are still planned, as
  [Current deviations](#current-deviations) states.
  - Stateful `kalyx::session::Session` storing named `kalyx::value::Value`
    bindings (in deterministic UTF-8 byte order via `BTreeMap`), session-scoped
    `Assumptions`, and a monotonic `u64` version counter starting at `0`.
  - Stateful execution through `Session::execute` and `Session::define`
    alongside unchanged stateless `kalyx::execute`, plus four strongly typed
    non-`Outcome` methods (`get`, `list_names`, `remove`, `clear`) taking
    `expected_version: u64` and `context: &mut Context` last.
  - Step 2b optimistic concurrency verification (`FaultKind::StaleEnvironment`),
    step 9 pre-commit checks in fixed order (version overflow to
    `FaultKind::Internal`, then unified session storage pool check via
    `Context::check_storage` at `LimitScope::Value`), atomic commit, and
    `Outcome::committed_context_version()` / `committed` output line emission.
  - Registration of the closed set of nine release 0.3 session-only operations
    in the single dispatch table (`session-set`, `session-get`, `session-vars`,
    `session-clear`, `assume`, `assumptions`, `fn`, `call`, `series-coeff`).
  - Unified `max_nodes` and `max_storage_bytes` storage accounting across
    session bindings, session-scoped assumptions, open frames, temporaries, and
    admitted values without hidden ratios or a tenth `Limits` field.
  - Host-supplied per-request `&mut Context` invariant (the library never
    creates a `Context`) and the library-only non-test dependency-closure
    boundary excluding the standalone REPL binary crate.
- **Excluded or deferred, with owners.**
  - Persistent environment snapshot encoding and decoding (wire format byte
    `0xE0`): release 1.0
    ([stable value encoding and digests](../encoding/contract.md#scope)).
  - Multi-step transactions, undo/history, dependency-graph invalidation, cache
    storage, and reactive recomputation: external document and job hosts.
  - Interactive `:cmd` meta-commands (`:get`, `:vars`, `:clear`, `:help`,
    `:quit`, `:exit`) and top-level `let NAME = ...` line syntax:
    [standalone interactive REPL](../repl/contract.md).
  - Program-local `let`, `for`, `if`, and user-function evaluation:
    [user functions and programs](../program/contract.md).

## Interface

The module `kalyx::session` holds the component. `session` is a public module in
`src/lib.rs` and `api/root-names.txt` (keeping the crate root minimal per
[convention 3](../../conventions/public-api.md#3-extensible-enums-and-records)),
and `Session` is its one public type.
Stateless `kalyx::execute(&Request, &mut Context) -> Outcome`,
`kalyx::command::serialize`, `Request`, `Operand`, `Settings`, and the existing
`Outcome` accessors remain unchanged.

```rust
impl Session {
    pub fn new() -> Self;
    pub fn version(&self) -> u64;
    pub fn len(&self) -> usize;
    pub fn is_empty(&self) -> bool;

    pub fn execute(&mut self, request: &Request, context: &mut Context) -> Outcome;
    pub fn define(
        &mut self,
        name: &str,
        request: &Request,
        context: &mut Context,
    ) -> Outcome;

    pub fn get(
        &self,
        name: &str,
        expected_version: u64,
        context: &mut Context,
    ) -> Result<Option<kalyx::value::Value>>;
    pub fn list_names(
        &self,
        expected_version: u64,
        context: &mut Context,
    ) -> Result<Vec<String>>;
    pub fn remove(
        &mut self,
        name: &str,
        expected_version: u64,
        context: &mut Context,
    ) -> Result<bool>;
    pub fn clear(
        &mut self,
        expected_version: u64,
        context: &mut Context,
    ) -> Result<usize>;
}
```

- **Zero-charge inspection methods.** `Session::new()` (and `Default`) creates
  an empty session with version `0`, no value bindings, and an empty
  `Assumptions` scope. `version(&self) -> u64`, `len(&self) -> usize` (count of
  value bindings), and `is_empty(&self) -> bool` charge nothing and cannot fail.
- **Per-request `Context` invariant.** Every method of `Session` that charges
  takes `context: &mut Context` as its final parameter
  ([convention 1](../../conventions/public-api.md#1-request-context-last)).
  `Session` stores no `Context`, `Limits` template, clock, or cancellation
  probe, and no library code ever constructs a `Context`. The host, one-shot
  CLI, or standalone REPL constructs a fresh `&mut Context` per request.
- **`Session::define`.** Delegates to `Session::execute` for the `session-set`
  request that binds `name` to the settled value of `request`, carrying the
  `operation`, `variable`, `input`, `operands`, `input_version`,
  `context_version`, `settings`, and `settings_version` of `request`, and
  returns the identical `Outcome`.
- **Typed non-`Outcome` methods (`get`, `list_names`, `remove`, `clear`).**
  - None produces an `Outcome` or a serialized output line.
  - Each first charges 1 work unit through `context` (polling cancellation and
    the deadline before checking `max_work`), then checks
    `expected_version == self.version()`. Any charge failure (`Cancelled`,
    `DeadlineExceeded`, or `ResourceLimit` naming `max_work`) is reported before
    version checking and leaves the session unchanged.
  - On version mismatch, each fails with `FaultKind::StaleEnvironment`, without
    a span and without a cause frame, with a fixed message that holds no
    version numbers, leaving the session unchanged.
  - `get` and `list_names` never commit and never advance `self.version()`.
    `list_names` returns bound names in strictly ascending UTF-8 byte order
    (`BTreeMap` order), and checks the storage of the list against `max_nodes`
    and `max_storage_bytes` before it allocates the list.
  - `remove` and `clear` commit as `session-clear` does: on a session whose
    version is `u64::MAX`, each fails with `FaultKind::Internal` (without a
    span or cause frame) and leaves the session unchanged; on success, each
    applies its removal atomically and advances `self.version()` by 1.

- **No other thread.** The values of a session are reference-counted, so
  `Session` is neither `Send` nor `Sync`: it stays on the thread that created
  it, and a host that computes elsewhere builds its session there. A
  `compile_fail` documentation test of `Session` shows it.

## Execution, versioning, and atomic commit

`Session::execute` follows the nine-step request order of
[the request and its order](../command/contract.md#the-request-and-its-order)
and stops at the first failure:

1. **Steps 1 and 2 (Settings and Operation).** Identical to stateless `execute`,
   except that `Session::execute` dispatches all operations in the single
   dispatch table including session-only operations. Calling any session-only
   operation through stateless `execute` fails at step 2 before any charge with
   `FaultKind::Unsupported` (no span, no cause frame, fixed message that does
   not name the operation).
2. **Step 2b (Session context version, `Session::execute` only).** Charges 1
   work unit (polling cancellation first, then deadline, then `max_work`), then
   verifies `request.context_version == session.version()`. A mismatch fails
   with `FaultKind::StaleEnvironment` (no span, no cause frame, fixed message
   holding no version numbers) and leaves bindings, assumptions, and version
   unchanged (`committed_context_version() == None`). Stateless `execute` skips
   step 2b and does not validate `request.context_version`.
3. **Steps 3 through 8.** Operand table checks, required roles, variable, byte
   sum, operand parsing, and operation execution proceed against a read-only
   view of the session's current bindings, `UserCallTable`, and session-scoped
   assumptions. No mutation is applied to `Session` during steps 3 through 8.
4. **Step 9 (Atomic commit, mutating operations only).** Entered only when a
   mutating operation ends step 8 in `Ok(Settled::Value(_))`. If step 8 ends in
   `Err(_)` or `Ok(Settled::State(_))`, `Session::execute` skips step 9, leaves
   session bindings, assumptions, and version unchanged, and returns with
   `committed_context_version() == None` (`Settled::State` serializes as a
   standard 5-field `state` line). Before mutating state, step 9 runs two
   non-charge pre-commit checks in fixed order, either of which leaves the
   session unchanged on failure:
   1. **Version overflow.** If `session.version() == u64::MAX`, fail with
      `FaultKind::Internal`, without a span and without a cause frame.
   2. **Session storage pool.** Check the post-commit retained `(nodes, bytes)`
      of all session bindings and session-scoped assumptions (crediting the
      replaced storage when overwriting an existing binding) against `max_nodes`
      and `max_storage_bytes` via `Context::check_storage` at
      `LimitScope::Value`. On excess, fail with `ErrorKind::ResourceLimit`
      naming `Field(max_nodes)` or `Field(max_storage_bytes)` at scope `Value`,
      without a span and without a cause frame.
   If both checks pass, `Session::execute` commits the updated bindings or
   assumptions atomically, increments `session.version()` by 1, and sets
   `Outcome::committed_context_version()` to
   `Some(request.context_version + 1)`.
5. **`committed` output line and commit-before-`serialize`.**
   `kalyx::command::serialize` writes a `committed` line if and only if
   `outcome.committed_context_version().is_some()`:
   - 9 fields for `term` (`kind = term`, `condition = -`, `assumptions = -`)
     and for every value kind whose `answer` line has 8 fields:
     `committed`, echoed `input_version`, echoed `context_version`, echoed
     `settings_version`, `committed_context_version`, `kind`, `text`,
     `condition`, `assumptions`;
   - 10 fields unconditionally for `real-ball` and `complex-ball`, appending
     field 10 with the display-only trailing decimal approximation specified in
     [output lines](../../semantics.md#output-lines).
   The commit completes inside `Session::execute` before `serialize` runs and
   is never undone if `serialize` fails under the request's context. Repeating
   the same request with the previous `context_version` then fails at step 2b
   with `FaultKind::StaleEnvironment` (unless the step 2b charge fails first).
6. **Determinism.** For the same request, limits, and session state (bindings,
   assumptions, and version), `Session::execute` charges identical work and
   produces the identical `Outcome` and `serialize` bytes across runs and hosts.
   Bindings are stored in `BTreeMap` (never hash containers).

## Session operations in the single dispatch table

All release 0.3 session-only operations use canonical lowercase ASCII hyphenated
names (`[a-z][a-z0-9-]*`) in the single dispatch table of `kalyx::command` and
are rejected at step 2 by stateless `execute` with `FaultKind::Unsupported`.
Interactive REPL shorthands (`:get`, `:vars`, `:clear`, `:help`, `:quit`,
`:exit`, and top-level `let NAME = ...`) are front-end syntax in `kalyx-repl`
and are never registered in the dispatch table.

| Operation | Class | Purpose | `committed` line fields 6 to 9 (and 10 if ball) |
| --- | --- | --- | --- |
| `session-set` | `session only`, `mutating` | Evaluate and bind a named value in `Session` (also invoked by `Session::define`); rejects reserved names (`pi`, `i`, `undefined`) with `FaultKind::Unsupported` and invalid identifiers with `FaultKind::InvalidBinding` | Value kind, display text, condition, and assumptions of the committed value (`term`, term display, `-`, `-` for `Answer::Term`; plus field 10 unconditionally for `real-ball` and `complex-ball`) |
| `session-clear` | `session only`, `mutating` | Remove one named binding or clear all session bindings | Kind `term`, decimal integer count of removed bindings, `-`, `-` |
| `assume` | `session only`, `mutating` | Update session-scoped assumptions (stored as canonical `assumption-scope`, wire tag `0x4F`); rejects contradictions with `FaultKind::ContradictoryAssumptions` | Kind `assumption-scope`, canonical scope display text (`-` if empty), `-`, `-` |
| `fn` | `session only`, `mutating` | Compile and bind a `user-function` (`0x4A`) in `Session` ([user functions and programs](../program/contract.md)) | Kind `user-function`, canonical user-function display text, `-`, `-` |
| `session-get` | `session only`, read-only | Look up a named value binding in `Session` | Non-mutating (never emits `committed`) |
| `session-vars` | `session only`, read-only | List bound names in UTF-8 ascending order as `list` of `text` | Non-mutating (never emits `committed`) |
| `assumptions` | `session only`, read-only | Return the current session-scoped `assumption-scope` | Non-mutating (never emits `committed`) |
| `call` | `session only`, read-only | Invoke a session-bound user function ([user functions and programs](../program/contract.md)) | Non-mutating (never emits `committed`) |
| `series-coeff` | `session only`, read-only | Return one coefficient of a series that a name of the session binds | Non-mutating (never emits `committed`) |

- **Session-scoped assumptions.** Session assumptions use the canonical
  `Assumptions` representation of
  [assumption system](../assumptions/contract.md) (value kind
  `assumption-scope`, wire tag `0x4F`). When a request supplies a per-request
  `scope` operand inside `Session::execute`, the effective scope merges the
  session assumptions with the request `scope` facts; any contradiction between
  them fails with `FaultKind::ContradictoryAssumptions` without mutating the
  session.

### Roles of the implemented operations

| Operation | Roles | Reads of the request beside its table |
| --- | --- | --- |
| `session-set` | `name`, required: the name to bind; `operation`, required: the name of the operation that computes the value; the roles of that operation | the input and the variable, each when that operation reads it |
| `session-get` | `name`, required | none |
| `session-vars` | none | none |
| `session-clear` | `name`, optional: without it every binding is removed | none |

- **What `session-set` runs.** `operation` names an operation of the dispatch
  table that needs no session. Any other name, a session-only operation
  included, fails with `FaultKind::Unsupported` at the operand index of the
  `operation` entry. The operation takes the variable, the input and its own
  roles from the `session-set` request, and an error in it has the entry frame
  `session-set`, the operation of the request, with the operand index in that
  request.
- **The order of the table.** Step 3 charges one unit for each entry in the
  order of the table before it compares the role. An entry before
  `operation` whose role is not `name` or `operation` is kept, and judged when
  `operation` is read, in the order of the table and before the entries that
  follow; an error in it names its own operand index. Step 4 requires `name`,
  then `operation`, then the required roles of the operation, one unit each:
  without `operation`, that is the error, whatever the kept entries are. So
  neither the result nor the charge of a request that succeeds depends on where
  the entries stand, except for the order of the entries of one repeatable role.
  When a request fails, the operand index in the error is the place of its entry
  in the table. Where step 3 rejects an entry, the order also decides which of
  several such entries is reported and how many are charged before that: with
  `operation` = `at`, the table `name`, `divisor`, `operation` fails at
  `divisor` after three entries, and `operation`, `divisor`, `name` after two.
- **Names.** `name` is the text of its entry, white space included. It is
  checked at the start of step 7, after the variable and the byte sum and before
  any operand is read: a reserved name fails with `FaultKind::Unsupported` and
  any other text that is no symbol name with `FaultKind::InvalidBinding`, at the
  operand index of the entry and without a span. The typed methods apply the
  same rule after the version, once the length of the name is within
  `max_input_bytes`. Each check charges the bytes of the name and one unit
  before it reads them.
- **An unbound name.** `session-get` fails with `FaultKind::UnknownSymbol` at
  the operand index of `name`; `Session::get` returns `Ok(None)`.
  `session-clear` of a name without a binding commits with the count 0, as
  `Session::remove` commits with `false`.
- **What `session-vars` returns.** A value of the kind `list` whose elements
  are the bound names, each of the kind `text`, in ascending UTF-8 byte order,
  and the empty list in a session without bindings. The operation reads neither
  the input nor the variable, whatever they hold, and rejects the first entry
  of a table with `FaultKind::Unsupported` at the operand index 1.

### Bound names in operands

An operand that is an expression, a condition or a function expression is read
to its end, and then each free symbol of it that the session binds is replaced by
its stored term, all at the same time. This happens at step 7, one operand
after the other, for every operation of the dispatch table, inside `session-set`
as well. For the input of `fexpr`, `f-refine`, `f-ask`, `f-diff`, `f-series`,
`f-subs` and `approx`, step 7 only reads the text: its names are replaced at
step 8, when the function value is built, after the other operands are read.

- A symbol of a stored term is not looked up again: after `a` is bound to
  `x + 1` and `x` to `2`, `a + x` is `x + 3`.
- A binding with the name of the variable of the request is replaced too: after
  `x` is bound to `2`, `diff` of `x^2` in `x` is the derivative of `4`, which
  is `0`.
- A text that names a symbol is not replaced: the variable of the request, the
  left side of a `binding`, the entries of `variables` and the symbols of a
  `scope`. The generator `a` of a number field in `field-element` and
  `field-value` and the variable inside `root(...)` and `croot(...)` belong to
  their operand and are not names of the session. The end points of a real set
  and the parts of a `field` operand are evaluated while they are read, so a
  name in them fails as it does outside a session.
- A function expression is built from its text first, so a part that cancels
  leaves its domain condition, and the stored terms then enter the term and the
  condition. The assumptions of a `scope` operand hold for the symbols that
  remain.
- An error of the replacement, such as `FaultKind::DivisionByZero`, has the
  entry frame of its operand and no span. A name bound to a value that is not
  an expression fails with `FaultKind::Unsupported`.

`src/command/operands.rs` is the one place of the command entry that reads the
text of an operand, and it takes the bindings from the checked operand table;
the user functions of a later change join there. Outside a session, and in one
without bindings, reading charges and returns what the parser does.

## Unified storage pool and dependency-closure boundary

- **Unified session storage pool.** `Limits` retains its exact nine fields with
  no tenth field and no separate binding-count cap or hidden proportional ratio
  ([value model](../value/contract.md#nine-field-limits-mapping-and-unified-session-pool)).
  Session bindings, session-scoped assumptions, open frames, reserved
  temporaries, and newly admitted values share `max_nodes` and
  `max_storage_bytes` directly through `Context::check_storage`. A binding
  accounts for the cached `Storage` of its value, which has at least 1 node,
  plus the UTF-8 bytes of its name. Session state counts against every request
  run through `Session::execute`, and step 9 verifies the post-commit total at
  `LimitScope::Value` before committing.
- **How a request holds the bindings.** After step 2b, `Session::execute`
  reserves the storage of all bindings in the context of the request
  (`Context::reserve`), as far as the limits have room, so every check of
  storage in steps 3 to 8 counts them with the new values. Step 9 gives the
  reservation back and then checks the total after the commit, in which a
  replaced or removed binding no longer counts, its name included. A session
  may hold more than the limits of a later request allow. That request then
  fails at its first check of storage, and `Session::execute` adds what the
  reservation left out to the amount of the error, so `Required` is the exact
  sum of the bindings and the new storage; a sum beyond `u64::MAX` is
  `Bound(u64::MAX)`. No check is added for it.
- **Clearing.** `session-clear` reserves only the bindings that it keeps, and
  nothing when these alone exceed the limits; step 9 then reports that. So a
  session that exceeds the limits of a request can still be cleared by it.
  The number of removed bindings, which the request returns, counts with what
  is reserved: when the bindings that stay fit and that number does not fit
  beside them, the request fails with `ErrorKind::ResourceLimit` at the operand
  index 0, and the amount is the exact sum. When nothing is reserved, that
  check counts the number alone, so under a `max_nodes` of 0 the amount is
  `Required(1)` and leaves out the bindings that stay. `remove` and `clear`
  check no storage. `session-clear`, with or without `name`, `remove` and
  `clear` remove bindings only: the planned session-scoped assumptions are not
  bindings, so they stay and still count against the storage, and the number of
  removed bindings counts bindings only.
- **Binding a value and reading it back.** A term and a list are
  reference-counted, so the answer of a request and the binding share them. No
  operation that `session-set` runs returns a list yet. The payload of every
  other kind is copied once when `session-set` binds it and once when
  `session-get` reads it back. So as long as the caller keeps the outcome of
  such a `session-set`, the answer in it and the copy of the session are both
  in memory, and the storage pool counts only the copy. The storage of the
  value is checked and its nodes and bytes are charged before each copy, so
  when a limit, cancellation or the deadline stops the charge nothing is
  copied, the bindings, the version and the retained storage stay as they were,
  and no part of a line is written. The copy of `session-get` is charged once:
  it is the one of the row "Reading a value back" under
  [Complexity](#complexity). `session-get` counts its copy with the
  bindings of the session, as every value of a request. `Session::get` returns
  the stored value itself, which is shared, and checks its storage alone, so it
  can read a value that `session-get` cannot under the same limits.
- **The list of names.** `session-vars` counts its list with the bindings of
  the session: one node and eight bytes for the list, and for each name one
  node, eight bytes and the bytes of the name. The storage of the whole list is
  checked before any of it is built. `list_names` returns no value of the value
  model, and counts one node and the bytes of each name.
- **Library dependency-closure boundary.** Both standard-library surface audits
  and disallowed-interface scans (OS threads, hash containers, `RandomState`,
  `SystemTime`, `thread_local!`, `catch_unwind`, and host `libm` transcendental
  functions) cover the **`kalyx` library crate's non-test code and its entire
  non-test dependency closure**, and explicitly **exclude the standalone
  interactive REPL binary crate** (`repl/Cargo.toml`), which is never linked
  into library hosts. Both `kalyx` and `kalyx-repl` enforce
  `#![forbid(unsafe_code)]`, and no signal-handling crate may ever enter the
  `kalyx` library non-test dependency closure.

### Complexity

$n$ is the number of bindings, $m$ the bytes of a name and $t$ the size of an
operand. A comparison of two names reads at most $m + 1$ bytes.

| Step | Work | Depends on $n$ |
| --- | --- | --- |
| `new`, `version`, `len`, `is_empty` | constant, uncharged | no |
| Step 2b, the version of a typed method | one unit | no |
| Holding the bindings, the checks of step 9 | constant for the total, which is kept with the bindings, and one lookup; uncharged | one lookup |
| Finding a name (`get`, `session-get`, each distinct free symbol of an operand) | $m + 1$ units | $O(\log n)$ comparisons |
| Replacing the names of an operand | the walk of its $t$ nodes, then `substitute_term` | only through the lookups |
| Binding a value | one unit; for a kind other than `term` and `list` also the nodes and bytes of the value, before its payload is copied | no |
| Reading a value back | `Session::get`, and `session-get` of a term or a list: one unit, since the value is shared and its storage is cached; `session-get` of another kind also the nodes and bytes of the value, before its payload is copied | no |
| `list_names` | $n$ and the bytes of all names | yes, the size of the result |
| `session-vars` | $n$, and a multiple of the storage of the list, for its texts and for the list | yes, the size of the result |
| `remove`, `session-clear` with `name` | one lookup and one removal | $O(\log n)$ comparisons |
| `clear`, `session-clear` without `name` | one unit; dropping the values was paid for when they were built | yes, the values dropped |

A read looks at no binding that it does not name and checks none of them again:
a value that was admitted under the limits of one request stays bound under the
limits of the next. The earlier implementation checked every binding again at
each read, which made a session quadratic in its size.

## Testing obligations

`src/session/tests.rs` holds the tests of the implemented part,
`src/command/values/tests.rs` the order of the check, the charge and the copy of
a payload, `tests/session.rs` the requests that a session runs one after another
through the public interface, `operands_are_read_in_one_place` and
`a_second_place_that_reads_operands_is_found` in `src/command/tests.rs` the
check that every operand is read in one place, and `checks/allocation/` the
check that a session leaves no memory behind. The test suites of the component
must cover, with the operations and value kinds that are still planned:

1. **Versioning and `StaleEnvironment`.** `Session::new()` starts at version
   `0`; every mutating commit advances version by 1 and sets
   `committed_context_version() == Some(context_version + 1)`; mismatched
   `context_version` in `Session::execute` and mismatched `expected_version` in
   `get`/`list_names`/`remove`/`clear` fail with `FaultKind::StaleEnvironment`
   (no span, no cause frame, no version numbers in message) while leaving
   session state unchanged; cancellation and `max_work = 0` at step 2b fail
   before `StaleEnvironment`.
2. **Step 9 pre-commit ordering and rollback.** At `version == u64::MAX`,
   mutating requests and `remove`/`clear` fail with `FaultKind::Internal`
   before storage checks and leave the session unchanged; post-commit
   `max_nodes` and `max_storage_bytes` excess fails at scope `Value` with
   atomic rollback (including exact replacement-credit accounting);
   `Settled::State` and step 8 `Err(_)` outcomes never commit.
3. **Commit-before-`serialize` and `committed` lines.** 9-field `committed`
   lines for `term` and 8-field `answer` kinds, 10-field `committed` lines for
   `real-ball` and `complex-ball`, and verification that a `serialize` failure
   under tight `max_output_bytes` does not roll back a completed commit.
4. **Stateless rejection and session-scoped assumptions.** Calling each of the
   nine session-only operations through stateless `execute` fails at step 2
   before any charge with `FaultKind::Unsupported` and a fixed message that
   does not name the operation; merging session assumptions with request
   `scope` operands detects contradictions and preserves rollback on failure.
5. **Determinism and `Context` hygiene.** Identical sequences under identical
   limits yield identical work and `serialize` bytes across runs; `list_names`
   and `session-vars` return strict UTF-8 ascending order; repository `guard`
   confirms zero `Context` creation inside library code and zero signal crates
   in the library non-test dependency closure.

## Extractability

The component is at tier A1 (tested with a written contract) with no upgrade to
tier A3 planned, so its files, `src/session.rs`, `src/session/bindings.rs`,
`src/command/session.rs` and `src/command/values.rs`, are no proof targets and
this contract has no `paths` block. The provable subset of Rust is not required
of them: the bindings are a `BTreeMap`, which a proof target would need a model
of.

## Current deviations

- Session-scoped assumptions and the session operations `assume`,
  `assumptions`, `fn`, `call` and `series-coeff` have no implementation yet, as
  the Status says; they are planned for release 0.3.
- The [repository guard](../../../CONTRIBUTING.md#guard) scans only the code of
  the package, for disallowed interfaces and for `std` paths that are not
  permitted, and checks the dependencies by the names of their packages. Of
  these, `sha2` and the packages that it needs were scanned
  [by hand](../encoding/contract.md#transitive-closure-verification). The scan
  of the whole non-test dependency closure, which the
  [boundary](#unified-storage-pool-and-dependency-closure-boundary) states, is
  planned for release 0.3.
