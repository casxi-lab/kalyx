# Session environment

This contract specifies the planned stateful session environment component for
release 0.3 of kalyx (`kalyx::session`). It fixes the `Session` public API,
optimistic version checking, atomic commit and pre-commit check order,
session-only dispatch-table operations, session-scoped assumptions, unified
session storage accounting, and the locked library dependency-closure boundary
ahead of the implementation modules.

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

**Status.** Planned for release 0.3; no Rust implementation module exists in
this repository yet. The co-signed `Session` execution signatures, step 2b and
step 9 rules, `Outcome::committed_context_version()`, and `committed` output
line are already fixed in [command entry](../command/contract.md).

## Scope

- **Included in release 0.3 (planned).**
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
  - Registration of the closed set of eight release 0.3 session-only operations
    in the single dispatch table (`session-set`, `session-get`, `session-vars`,
    `session-clear`, `assume`, `assumptions`, `fn`, `call`).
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

The module `kalyx::session` holds the component. When implemented, `session` is
added as a public module in `src/lib.rs` and `api/root-names.txt` (keeping the
crate root minimal per
[convention 3](../../conventions/public-api.md#3-extensible-enums-and-records)).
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
    (`BTreeMap` order), checking output/storage budgets before allocation.
  - `remove` and `clear` commit as `session-clear` does: on a session whose
    version is `u64::MAX`, each fails with `FaultKind::Internal` (without a
    span or cause frame) and leaves the session unchanged; on success, each
    applies its removal atomically and advances `self.version()` by 1.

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

- **Session-scoped assumptions.** Session assumptions use the canonical
  `Assumptions` representation of
  [assumption system](../assumptions/contract.md) (value kind
  `assumption-scope`, wire tag `0x4F`). When a request supplies a per-request
  `scope` operand inside `Session::execute`, the effective scope merges the
  session assumptions with the request `scope` facts; any contradiction between
  them fails with `FaultKind::ContradictoryAssumptions` without mutating the
  session.

## Unified storage pool and dependency-closure boundary

- **Unified session storage pool.** `Limits` retains its exact nine fields with
  no tenth field and no separate binding-count cap or hidden proportional ratio
  ([value model](../value/contract.md#nine-field-limits-mapping-and-unified-session-pool)).
  Session bindings, session-scoped assumptions, open frames, reserved
  temporaries, and newly admitted values share `max_nodes` and
  `max_storage_bytes` directly through `Context::check_storage`. Every binding
  accounts for at least 1 node plus its UTF-8 name byte length plus its value's
  cached `Storage`. Session state counts against every request run through
  `Session::execute`, and step 9 verifies the post-commit total at
  `LimitScope::Value` before committing.
- **Library dependency-closure boundary.** Both standard-library surface audits
  and disallowed-interface scans (OS threads, hash containers, `RandomState`,
  `SystemTime`, `thread_local!`, `catch_unwind`, and host `libm` transcendental
  functions) cover the **`kalyx` library crate's non-test code and its entire
  non-test dependency closure**, and explicitly **exclude the standalone
  interactive REPL binary crate** (`repl/Cargo.toml`), which is never linked
  into library hosts. Both `kalyx` and `kalyx-repl` enforce
  `#![forbid(unsafe_code)]`, and no signal-handling crate may ever enter the
  `kalyx` library non-test dependency closure.

## Testing obligations (planned)

When the implementation modules land, their test suites must cover:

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
   eight session-only operations through stateless `execute` fails at step 2
   before any charge with `FaultKind::Unsupported` and a fixed message that
   does not name the operation; merging session assumptions with request
   `scope` operands detects contradictions and preserves rollback on failure.
5. **Determinism and `Context` hygiene.** Identical sequences under identical
   limits yield identical work and `serialize` bytes across runs; `list_names`
   and `session-vars` return strict UTF-8 ascending order; repository `guard`
   confirms zero `Context` creation inside library code and zero signal crates
   in the library non-test dependency closure.

## Extractability

No Rust module of this component is implemented yet, so this contract has no
`paths` block at this stage. The session environment is planned for tier A1
(tested with a written contract) with no upgrade to tier A3 planned.

## Current deviations

None.
