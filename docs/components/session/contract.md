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
`src/command/operands.rs`, with the operands that are the name of a stored value
in `src/command/operands/stored.rs`, the terms that stand for stored values in
`src/command/operands/terms.rs`, the names in a `derivative` or a
`substitute` in `src/command/operands/places.rs` and the calls of user functions in
`src/command/operands/calls.rs`. `Session` has all the methods
of [the interface](#interface); the operations `session-set`, `session-get`,
`session-vars`, `session-clear`, `assume`, `assumptions`, `fn`, `call` and
`series-coeff`, the
session-scoped assumptions, the `committed` line and the storage pool are there,
and a binding holds a value of any kind that an operation returns. The code is
written anew for kalyx; the environment of the earlier implementation served as a
[reference](../../../PORTING.md#read-as-a-reference-not-ported). The co-signed
`Session` execution signatures, step 2b and step 9 rules,
`Outcome::committed_context_version()`, and `committed` output line are fixed in
[command entry](../command/contract.md).

## Scope

- **Included in release 0.3.** The scan of the dependencies of the library is
  still planned, as [Current deviations](#current-deviations) states.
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
and stops at the first failure or state:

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
   mutating operation ends step 8 in `Ok(Settled::Value(_))`. If step 7 or step 8
   ends in `Err(_)` or `Ok(Settled::State(_))`, `Session::execute` skips step 9, leaves
   session bindings, assumptions, and version unchanged, and returns with
   `committed_context_version() == None` (`Settled::State` serializes as a
   standard 5-field `state` line). Step 7 ends in a state only where a [call in an
   operand](#calls-in-operands) does. Before mutating state, step 9 runs two
   non-charge pre-commit checks in fixed order, either of which leaves the
   session unchanged on failure:
   1. **Version overflow.** If `session.version() == u64::MAX`, fail with
      `FaultKind::Internal`, without a span and without a cause frame.
   2. **Session storage pool.** Check the post-commit retained `(nodes, bytes)`
      of all session bindings and session-scoped assumptions (crediting a
      replaced or removed binding and replaced assumptions) against `max_nodes`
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
| `assumptions` | `session only`, read-only | Return the session-scoped `assumption-scope`, or, with the role `scope`, the merge of the scopes that the request writes, without the assumptions of the session | Non-mutating (never emits `committed`) |
| `call` | `session only`, read-only | Invoke a session-bound user function ([user functions and programs](../program/contract.md)) | Non-mutating (never emits `committed`) |
| `series-coeff` | `session only`, read-only | Return one coefficient of a series that a name of the session binds | Non-mutating (never emits `committed`) |

- **Session-scoped assumptions.** Session assumptions use the canonical
  `Assumptions` representation of
  [assumption system](../assumptions/contract.md) (value kind
  `assumption-scope`, wire tag `0x4F`). Inside `Session::execute` an operation
  that computes under a `scope` uses them, merged with the facts that the
  request writes, and a contradiction between the two fails with
  `FaultKind::ContradictoryAssumptions` without mutating the session, as
  [below](#session-scoped-assumptions) in full.

### Roles of the implemented operations

| Operation | Roles | Reads of the request beside its table |
| --- | --- | --- |
| `session-set` | `name`, required: the name to bind; `operation`, required: the name of the operation that computes the value; the roles of that operation | the input and the variable, each when that operation reads it |
| `session-get` | `name`, required | none |
| `session-vars` | none | none |
| `session-clear` | `name`, optional: without it every binding is removed | none |
| `assume` | `mode`, optional: `merge`, the default, or `replace` | the input: facts, `-` for no facts, or the name of a bound scope |
| `assumptions` | `scope`, any number: each facts, `-` for no facts, or the name of a bound scope | none |
| `fn` | none | the input: the definition of a user function, such as `fn f(x) = x + 1` |
| `call` | none | the input: a call of a user function, such as `call f(2)` |
| `series-coeff` | `power`, required: the exponent, an integer | the input: the name of a bound series |

- **What `session-set` runs.** `operation` names an operation of the dispatch
  table that needs no session, or one that needs a session, commits nothing and
  has no role `name` or `operation` of its own: `session-vars`, `assumptions`,
  `call` and `series-coeff`. Any other name, such as `session-get`, `assume`, `fn` or
  `session-set` itself, fails with `FaultKind::Unsupported` at the operand index
  of the `operation` entry. The operation takes the variable, the input and its
  own roles from the `session-set` request and sees the session as it is before
  the commit. An error in it has the entry frame `session-set`, the operation of
  the request, with the operand index in that request. `Session::define` is such
  a request, so it runs the same operations.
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
  `session-clear` of a name without a binding has the count 0 and commits if the
  checks of storage pass, while `Session::remove`, which makes none, commits with
  `false`.
- **What `session-vars` returns.** A value of the kind `list` whose elements are
  the bound names, each of the kind `text`, in ascending UTF-8 byte order, and
  the empty list in a session without bindings. The operation reads neither the
  input nor the variable, whatever they hold, and rejects the first entry of a
  table with `FaultKind::Unsupported` at the operand index 1. Run by
  `session-set`, it lists the names that are bound before the commit, so the
  name that the list is bound to is not one of them unless it was bound already.
- **What `assume` commits.** The facts of the input, written with the start
  symbol `scope_input`, change the assumptions of the session as `mode` says and
  as [session-scoped assumptions](#session-scoped-assumptions) states. The
  operation reads the input and then `mode`, which is `merge` or `replace` with
  or without ASCII whitespace around it; any other text fails with
  `FaultKind::Syntax` at its operand index, with a span. The change comes after
  both. The answer is a value of the kind `assumption-scope` with all the
  assumptions after the commit, not only the facts of the request. Without an
  entry `mode` the operand table is empty, and then the length of the input is
  checked against `max_input_bytes` before it is read, with the error that the
  parser gives for a text that is too long, also when the input is `-` or a
  name.
- **What `assumptions` returns.** A value of the kind `assumption-scope`:
  without the role `scope`, the assumptions of the session, and with it the
  merge of the scopes that the request writes. These are merged with each other
  only and not with the assumptions of the session, so the request shows what
  they say together, and `session-set` can bind a scope that does not depend on
  the session. Every entry is read, in the order of the table, before the first
  two are merged. A contradiction then has no span and the operand index of the
  entry that contradicts those before it; so an error in the text of a third
  entry comes before a contradiction between the first two. The operation reads
  neither the input nor the variable and commits nothing.
- **What `series-coeff` returns.** The coefficient of one power of a series that
  the session binds, as a value of the kind `function-value` with all the
  assumptions of the series. Its condition is that of the series, joined with
  `b != 0` for the base `b` of every negative power that another coefficient
  writes and this one does not, since the series has no value where `b` is 0 and
  the coefficient does not show it. After `s` is bound to the series of
  `x/z + x^2` in `x` with the `center` `0` and the `order` `4`, whose condition
  is `true`, the coefficient of the power 2 is `1` with the condition `z != 0`,
  and that of the power 1 is `z^(-1)` with the condition `true`. What is joined
  is not simplified under the assumptions of the series, so no request fails for
  it. The input is the name of the series, as [below](#bound-names-in-operands),
  and `power` an expression. A `power` that is no integer fails with
  `FaultKind::OutsideDomain`, and one whose absolute value exceeds the bound on
  the `order` of [`f-series`](../functions/contract.md#f-series) with
  `ErrorKind::ResourceLimit` naming `max_exponent`, both at the operand index of
  `power` and without a span. A power at or above the order of the series fails
  with `FaultKind::Unsupported`, since the series does not say what its
  coefficient is, and so does every power of a series that is not evaluated,
  both at the operand index 0. The coefficient of a lower power that has no term
  is 0, that of a negative power below the first term included. It shows no
  base, so its condition names those of all the coefficients: for `s` as above,
  the coefficient of the power 0 is `0` with the condition `z != 0`.

### Bound names in operands

An operand that is an expression, a condition or a function expression is read
to its end as a syntax tree. Then each name in it that the session binds stands
for its stored value at the place where it is written, all at the same time, and
only then is the operand built. So its value, its domain condition and the kind
of its error are those of the text with the stored values written out, except as
the rest of this section states; the text of the result may differ. This happens
at step 7, one operand after the other, for every operation of the dispatch
table, inside `session-set` as well. For the input of `fexpr`, `f-refine`,
`f-ask`, `f-diff`, `f-series`, `f-subs` and `approx`, step 7 only reads the
text: its names get their values at step 8, when the function value is built,
after the other operands are read and the scope is merged with the assumptions
of the session. `deps` compiles `input` under the session's user-function call
table without substituting stored values or evaluating calls, intersecting
direct free read names with the session binding key set only.

- A symbol of a stored value is not looked up again: after `a` is bound to
  `x + 1` and `x` to `2`, `a + x` is `x + 3`.
- A binding with the name of the variable of the request stands for its value
  too: after `x` is bound to `2`, `diff` of `x^2` in `x` is the derivative of
  `4`, which is `0`.
- **Conditions of a stored value.** The domain condition of a stored value
  belongs to the place of the name and holds also where the name cancels. After
  `f` is bound to the rational function `x + 1` with the condition
  `x - 1 != 0`, `at` of `0*f` at the `point` `1` fails with
  `FaultKind::OutsideDomain`. In a branch of a `piecewise` that is not decided,
  the condition is one of that branch alone. A branch that is not selected and a
  part that `or(true, ...)` or `and(false, ...)` absorbs leave none. The
  condition is the one that the value had when it was stored: reading it back
  and naming it in an operand do not compute it again.
- **Function values and values of other kinds.** A `function-value` enters with
  its condition beside its term, since in general no text says both;
  [below](#bound-names-in-operands) is what it is in a `derivative` or a
  `substitute`. The term can be simpler than the text that was stored, and the
  rules below are about the term. A value of another kind enters as the text
  that writes it, partial fractions as the one quotient that they add up to,
  with its poles in its negative powers, and the rules of [these
  poles](../terms/contract.md#negative-exponents-and-witnesses) hold as for a
  written text, as they do for the poles that the term of a `function-value`
  still has. A pole in a branch of a `piecewise` counts only where that branch
  is selected, also when the `piecewise` cancels: with `f` as above, `f-subs`
  of `0*piecewise(x > 0, 0, f)` at `x = 1` is `0`, and that of
  `0*piecewise(x > 0, f, 0)` fails with `FaultKind::OutsideDomain`. It is the
  same for the function value of `x + 1 + 0/(x - 1)` in the place of `f`. A
  pole beside a `piecewise` counts on its own, also when a branch or the
  condition holds it too: after `y` is bound to `x + 0/(x - 2)`, `approx` of
  `piecewise(defined(0*y), 10, 20) + y` at `x = 2` fails with
  `FaultKind::OutsideDomain`, since `y` has no value there. A condition that
  does not hold fails with `FaultKind::OutsideDomain`, also where the text
  written out fails with `FaultKind::DivisionByZero`. So does a substitution in
  a stored condition after which a part of the condition is [found to have no
  value](../functions/contract.md#fex-r13), also where another part decides it,
  but not inside `defined`, in a branch that is left out, or in one that the
  rules of `f-subs` allow to be without a value: after `v` is bound to the
  result of `f-subs` of `y` with `q = piecewise(y > 0, 1/(1 + 1/x), 2)`, whose
  condition names `1 + x^(-1) != 0` where `y > 0`, `f-subs` of `v` with `x = 0`
  fails, also with `scope=y: negative`. `approx` of `v` at `x = 0` and `y = -1`
  is -1.
- **`defined`.** `defined(k)` is true where the condition stored with `k` holds
  and its term is defined. For `k` bound to the function value of `0*log(x)`,
  whose term is `0` and whose condition is `x != 0`, `defined(k)` is true where
  `x` is not 0, while `defined(0*log(x))` is true everywhere. A `derivative` of
  order 1 or more that cancels keeps no domain either, unless it is a [scoped
  call](../terms/contract.md#negative-exponents-and-witnesses):
  `defined(0*derivative(abs(x), x, 1))` is true everywhere. The rules around a
  `piecewise` hold when a value is stored as well: for `h` bound to the function
  value of `0*piecewise(x > 2, 1/(x - 1), 7)`, `defined(h)` is true at `x = 1`,
  where the branch with the pole is not selected. Such a `defined` has a value
  itself, as a written one has, unless `approx` cannot decide the stored
  condition, which can be so when that keeps a `substitute` or a `derivative`.
  In a larger operand of `defined` the condition of a stored function value
  counts in the same way, in the branch of its name: that of a branch which the
  point does not select does not matter, also where it has no value. The
  condition of that `piecewise` then has to have a value. A function or such a
  `derivative` that is written beside it, also in the condition of another
  `piecewise`, or that the term of another value has, counts only while the term
  still has it: for this `k`, `defined(0*log(y) + k)` is true where `x` is not
  0, whatever `y` is. A function or a quotient around the name takes its term.
  When that is a number for which it has no value, it can fail where it is
  built: after `n` is bound to the function value of `5 + 0/(x - 1)`,
  `defined(asin(n))` fails with `FaultKind::OutsideDomain`, as
  `defined(asin(5))` does. A stored condition that `approx` cannot decide stays
  undecided where the `piecewise` around it cancels, as in the text written out:
  after `g` is bound to the function value of `substitute(1/(x - 1), x = 3)`,
  `approx` of `piecewise(defined(0*piecewise(defined(g), 1, 2)), 10, 20)` at
  `x = 1` is `MathState::Undecided`, since a cancelled `piecewise` that holds a
  negative power is kept whole.
- **Exponents.** A name in an exponent, in an order or in the index of a `root`
  or a `croot` stands for its value when that is a number: after `k` is bound
  to `2`, `x^k` is `x^2`, and `derivative(t^3, t, k)` has the order 2. The
  condition of a stored function value counts here too: after `g` is bound to
  the function value of `2 + 0/(x - 5)`, `fexpr` of `derivative(t^3, t, g)` is
  `derivative(t^3, t, 2)` with a condition that holds `-5 + x != 0`, while the
  order `2 + 0/(x - 5)` is no number and fails.
- **`derivative` and `substitute`.** In the first operand of these two a name
  stands for its value as at any other place, in the branch where it is written
  and in no other: after `n` is bound to `0`, `fexpr` of
  `derivative(piecewise(y > 0, x, 1/n), x, 1)` and `simplify` of
  `piecewise(defined(derivative(1/n, t, 0)), 3, 4)` fail with
  `FaultKind::DivisionByZero`, as the texts with `1/0` do. Such an operand has
  a term and no condition, so there the condition of a stored function value is
  a part of its term: each part `b != 0` of the condition is the summand
  `0*b^(-1)`, and every other part `c` the summand `0*piecewise(c, 1, 0)^(-1)`,
  but none that the term already shows. After `l` is bound to the function
  value of `0*log(x)`, `fexpr` of `derivative(l*t, t, 1)` is
  `derivative(0*x^(-1), t, 1)`. The condition of an exponent, an order or an
  index in such an operand is a part of the power, the `derivative` or the root
  in the same way. A `derivative` with an order whose value is 0, however it is
  written, is its first operand itself and is no such place. Nor is a `defined`
  that is written in such an operand, where the rules above hold as well: after
  `l` is bound to the function value of `log(x)`, `f-subs` of
  `substitute(piecewise(defined(0*l), 3, 4)*t, t = 2)` at `x = 0` is
  `substitute(4*t, t = 2)`.
- **Symbols that a call binds.** A symbol of a value is never the one that a
  `derivative` or a `substitute` around the name binds. Where it would be, the
  calls bind another one in the whole operand: the same name with `_` after it,
  as often as makes it none of the words of the operand and none of the symbols
  of the values; in a collection literal each element that is an expression is
  an operand by itself here. The variable of a `derivative` is also a symbol
  outside it. Where it is free in the first operand and no `substitute` around
  the call binds it, a `substitute` around the outermost such `derivative` gives
  the new symbol the value of the old one: after `y` is bound to `1/(x - 1)`,
  `simplify` of `derivative(x*y, x, 1)` is
  `substitute(derivative(x_*(-1 + x)^(-1), x_, 1), x_ = x)`, that of
  `derivative(t*y, x, 1)` is `derivative(t*(-1 + x)^(-1), x_, 1)`, that of
  `substitute(x*y, x = 3)` is `substitute(x_*(-1 + x)^(-1), x_ = 3)`, and that
  of `substitute(derivative(x*y, x, 1), x = 3)` has no third call. A variable
  that is itself the name of a value gets a `substitute` in the same way: after
  `x` is bound to `5`, `simplify` of `derivative(x^2, x, 1)` is
  `substitute(derivative(x^2, x, 1), x = 5)`. An operand that changes so is read
  a second time, as the text with these symbols, and then no error of building
  it has a span. The new `substitute` has the order of the `derivative` in its
  first operand too. There a branch that is `undefined` is an error, a
  `piecewise` with twice the same number is no number, and a part that cancels,
  such as `0*log(q)`, keeps no domain: after `y` is bound to `1/(x - 1)`,
  `fexpr` of `derivative(x*y, x, piecewise(q > 0, 1, undefined))` and of
  `derivative(x*y, x, piecewise(q > 0, 1, 1))` fail with
  `FaultKind::OutsideDomain`, while those of
  `derivative(t*y, t, piecewise(q > 0, 1, undefined))` and
  `derivative(t*y, t, piecewise(q > 0, 1, 1))` have an answer, and `f-subs` of
  `derivative(x*y, x, 2 + 0*log(q))` at `q = 0` has one, while that of
  `derivative(t*y, t, 2 + 0*log(q))` fails. The same is true of an order that
  the request itself writes in the first operand of a `substitute`, or of a
  `derivative` with an order other than 0. In that of a `derivative` of order 0
  only a `piecewise` with twice the same number is no number: `fexpr` of
  `derivative(t*derivative(x*y, x, piecewise(q > 0, 0, 0)), t, 0)` fails, as the
  text with the value does. A `derivative` with an order whose value is 0 binds
  nothing and changes nothing; of two that stand in each other, the outer one is
  looked at first. An order that cannot be read or built, or that exceeds a
  limit other than `max_work`, is not 0, and its error counts only when the
  building comes to it. After such a limit the request can fail with
  `FaultKind::OutsideDomain` where a larger limit gives an answer.
- **Answers that are still missing.** `approx` has no numerical rule for a
  `derivative` of order 1 or more, also where it cancels, unless it cancels in a
  `defined`, is in a branch that is not selected or is in a part of an `and` or
  an `or` that another part decides, and a condition around one can take much
  work. After `w` is bound to `1/(y - 1)/(x - y) - 1/(y - 1)/(x - y)`, `approx`
  of
  `piecewise(defined(0*piecewise(1/y*(0/(y - 1)) != 1, derivative(w, y, 1)*piecewise(y <= 1, 1/x, y - 1), 1/x) + y), 3, 4)`
  at `x = 0` and `y = i`, where this is 4, runs out of the default `max_work`,
  and with a larger one it is `MathState::Undecided`, as for the text written
  out.

These kinds can stand in an expression:

| Operand | Kinds of the value of a name |
| --- | --- |
| every expression and condition | `term`, `real-algebraic`, `complex-algebraic`, `rational-function`, `partial-fractions`, `factorization` and `squarefree` |
| the input of `fexpr`, `f-refine`, `f-ask`, `f-diff`, `f-series`, `f-subs` and `approx`, and an expression in a `binding` of the last two, but not an end point of a ball | these, and `function-value`, `multivariate-polynomial` and `field-element`, by its embedding |
| the input of `approx` and an expression in a `binding` of it, but not an end point of a ball | these, and `real-ball`, `complex-ball`, and `rounded-real`, by its exact rational value |
| the input of `mpoly`, `mdiv`, `mgcd`, `mfactor`, `mp-at`, `msubs` and `mdiff`, the `divisor` of `mdiv`, the `right` of `mgcd` and a `binding` of `msubs` | those of every expression, and `multivariate-polynomial` and `multivariate-factorization` |

A ball stands for one number that it encloses. All places of its name in one
text stand for the same number, so `B - B` is 0 for a ball `B`; in `input` and
in each `binding` it is a number of its own.

A name bound to a value of another kind fails with `FaultKind::Unsupported` when
the building comes to it: also where it cancels, as in `0*r` for a list of roots
`r`, and in every operand of `or(true, ...)`, but not in a branch of a
`piecewise` that is not selected.

These names are not looked up:

- the variable of the request, the left side of a `binding`, the entries of
  `variables` and the symbols in the facts of a `scope`;
- the variable of `derivative`, though the same name inside its first operand
  is, as stated above; the names on the left of the bindings of `substitute`,
  also inside its first operand; and the polynomial of `root(...)` and
  `croot(...)`;
- the generator `a` in the input of `field-element` and `field-value`, and every
  name in a larger text there;
- the end points of a real set and the parts of a `field` operand, which are
  evaluated while they are read, so a name in them fails as it does outside a
  session;
- the role `field` of `col-field`, which names a record field as an identifier
  and is never looked up as a session binding;
- the role `kind` of `deps` (a keyword) and its `input`, whose names are never
  substituted or evaluated (only checked for membership in the session binding
  key set, with user-function names and arities supplied to the parser).

Some operands also take, or only take, a stored value as a whole, such as a set,
which no expression has. In a session the whole text of such an operand may be
the name of a binding, with or without ASCII whitespace around it, and the
stored value then is the operand:

| Operand | Kind of the value | A name that has no such value |
| --- | --- | --- |
| the input of `refine` and `alg-root` | `roots`, in whatever variable | is an expression |
| the input of `complex-roots` and `complex-root` | `complex-roots`, in whatever variable | is an expression |
| the input of `simplify` | every kind but `term`, `rational-function`, `factorization` and `squarefree`; the value is returned as it is | is an expression |
| the input of `field-element` and `field-value` | `field-element` of the field of `field`; `a` is the generator | without a binding is an expression, with another value an error |
| the input of `interval`, `set`, `set-union`, `set-intersect`, `set-difference`, `set-complement` and `contains`, and the `right` of `set-union`, `set-intersect` and `set-difference` | `real-set`, or `relation` in whatever variable, which stands for its solution set | an error |
| the input of `rel-not`, `rel-and` and `rel-or`, and the `right` of the last two | `relation` in the variable of the request; `true` and `false` are truth values | an error |
| the `field` of `field-element` and `field-value` | `number-field` | an error |
| the `precision` of `approx` | `precision` | an error |
| the role `scope` of `fexpr`, `f-refine`, `ask`, `f-ask`, `f-diff`, `f-series`, `f-subs`, `approx` and `assumptions`, and the input of `assume` | `assumption-scope` | an error |
| the input of `series-coeff`, which can be nothing else | `series` | an error |
| the input and roles of `col-len`, `col-elem`, `col-slice`, `col-concat`, `col-lookup`, `col-contains`, `iter-range`, `iter-counter`, `iter-list`, `iter-map`, `iter-filter`, `iter-zip`, `iter-permutations`, `iter-combinations`, `iter-collect`, `iter-step`, `rand-fork`, `rand-int` and `rand-permute`, the input of `col-field`, `decode-value` and `rand-stream`, and each `source` operand of `iter-product` (which ignores `input`) | any bound value (the operation checks its kind in step 8); `true` and `false` are truth values | an error |
| the input of `literal`, `iter-repeat`, `encode-value` and `value-digest`, and the input and `right` of `col-equal` | any bound value; `true` and `false` are truth values | is a symbol term |

The operands of `mpoly` and of the operations like it, in the last row of the
table of kinds, are expressions also when they are one name. A
`multivariate-polynomial` or `multivariate-factorization` that is the whole
operand must have the variables and the order of the request; inside a larger
text, or in parentheses, it stands for its terms.

- **What counts as a name.** One symbol name that is not reserved; `(r)` is an
  expression and not a name. Any other text is read as it is outside a session,
  with the same result, spans and charges but for the names in an expression and
  the [calls of user functions](#calls-in-operands).
  For an operand read with `literal_input`, `true` and `false` are always truth
  values even when the session binds `true` or `false`. Inside a collection
  literal, a bare bound name (such as `r` in `list(r)`) copies its stored value
  whole with its kind, and the levels of that embedded stored value are not
  counted toward `max_depth`; a parenthesized name `(r)` — in `list((r))`,
  `[(r)]`, `((r))`, `record(a: (r))`, with whitespace around it, or at the top
  level as `literal (r)` — is read as an expression instead, so it accepts only
  a kind that can stand in an expression and fails with
  `FaultKind::Unsupported` for a collection.
  For the input of `series-coeff`, any other text is an error: a reserved name
  fails with `FaultKind::Unsupported`, and a text that is no symbol name, an
  empty one included, with `FaultKind::Syntax`, both with a span.
- **Errors of a whole name.** Where the table says "an error", a name without a
  binding fails with `FaultKind::UnknownSymbol`, as in `session-get`, and a
  value of another kind, an expression included, with `FaultKind::Unsupported`.
  For an operand read with `literal_input` whose row says "an error" (every
  `literal_input` operand of `col-len`, `col-elem`, `col-slice`, `col-concat`,
  `col-field`, `col-lookup`, `col-contains`, `iter-range`, `iter-counter`,
  `iter-list`, `iter-map`, `iter-filter`, `iter-zip`, `iter-permutations`, `iter-combinations`,
  `iter-collect`, `iter-step`, `decode-value`, `rand-stream`, `rand-fork`,
  `rand-int` and `rand-permute`, and each `source` operand of
  `iter-product`), this `FaultKind::UnknownSymbol`
  for a bare unbound symbol happens as soon as the operand is read in step 7,
  without a span, at that operand's index — in both `Session::execute` and
  stateless `execute` (where no symbol has a binding); a name bound to a value
  of a wrong kind (including a bound symbol term) succeeds step 7 and fails in
  step 8 with `FaultKind::Unsupported`, but for the input of `rand-permute`, which
  fails with [`FaultKind::OutsideDomain`](../random-stream/contract.md#the-operations-of-the-command-entry)
  when it is not a list. Where the table says "is a symbol term"
  (`literal`, `col-equal`, `iter-repeat`, `encode-value` and `value-digest`), an
  unbound bare symbol is kept as a symbol term.
  A value in another variable, monomial order or number field than the operand
  must have fails with `FaultKind::VariableMismatch`, and a relation that is not
  solved completely, where a set is read, with `FaultKind::Unsupported`. None of
  these errors has a span, since the text itself is right. Each is at the index
  of the operand, for `rel-not`, `rel-and` and `rel-or` inside the frame of
  `ineq`, as every error of reading a condition there. The message says whether
  the session holds no binding of the name, the operand does not take a value of
  this kind, or the relation is not solved completely.
- **Errors in an expression.** An error of reading the text, such as a syntax
  error, has its span wherever it is. An error of building the operand has the
  span of its part of the text, as outside a session, when no name with a stored
  value is written there and the operand is not read a second time for
  [the symbols that its calls bind](#bound-names-in-operands) or for
  [the calls of user functions](#calls-in-operands) in it. In a collection
  literal this rule is for the element with that name alone. Every other
  error of building it, a limit, cancellation and the deadline included, has the
  entry frame of the operand and no span. The first error in the order of the
  building is reported: in `1/0 + r`, for a list of roots `r`, the division by
  zero, and in `r + 1/0` the name.
- **Names in a branch that is not selected.** Before the operand is built, every
  name in it is looked up and its value written as an expression, in a branch
  that is not selected as well. A limit, cancellation or the deadline that ends
  this ends the request, before an error that stands earlier in the text.
  Any other error of a value is reported only when the building comes to it. In a
  collection literal this holds for each element that is an expression by itself:
  its names are looked up when the building comes to that element.
- **Assumptions of a stored value.** A stored function value brings the
  assumptions that it was computed under. The assumptions of the session and the
  facts of the `scope` operand are merged first, with a contradiction at the
  index of `scope`. Then those of the stored values that the building comes to
  join them, once the function value that names them is built: those of a
  `binding` with a contradiction at its index and those of `input` with one at
  the index 0. `approx` takes those of the bindings first, and `f-subs` those of
  `input`, from which it then drops the facts about the symbols that it
  replaces. A right side of `f-subs` with [a call](#calls-in-operands) brings the
  assumptions of the session as a stored value brings its own. Two stored values in one
  `binding` that contradict each other fail when that operand is read, so before the
  scope is merged, and so does a stored value that contradicts the session in a right
  side of `f-subs` with a call. Each contradiction is
  `FaultKind::ContradictoryAssumptions` without a span. `approx` checks all
  facts of a stored value, like those that the request writes: a fact about a
  symbol is checked against the number that a `binding` gives it.
- **Charges.** Looking up a name charges its bytes and one unit, once for each
  distinct name of a text that is read as an expression. The numbers of `abs`
  and `rel` and the end points of a ball are such texts, each by itself. The
  walk of the syntax tree charges nothing. Writing a value as an expression
  charges what building its terms does, also once for each distinct name, and
  the place of a name charges the one unit of a syntax node; in a function
  expression the place of a value that is no `function-value` also charges the
  walk that finds its domain, and a `defined` around a stored function value the
  terms that ask for its condition. In the first operand of a `derivative` or a
  `substitute` the place of a `function-value` charges that walk too, one
  comparison of the parts of its condition with those of the domain, in which
  each part is passed once, and the summands that it adds. When a `derivative`
  or a `substitute` around a name binds a symbol, a walk of its value for its
  symbols is charged as well, once for the name. An operand that is read a
  second time charges a walk of the values of all its names, one unit for each
  byte that is new, and the reading of the new text as that of every text. When
  a name with a value is in the first operand of any of these calls, every order
  in the operand that is neither a numeral nor a single symbol, or is the name
  of a value that can stand there and is no number, is read and built once more,
  to see whether it is 0, if a symbol is in the first operand of its
  `derivative`. The new text has to fit in `max_input_bytes`, `max_nodes` and
  `max_depth` by itself, though the request does not send it: a request can be
  too large for a limit that its own text keeps.
  What these charge can change between releases, and with it the amount that
  `Required` names when a request runs out of `max_work`: [work is not compared
  across releases](../command/contract.md#the-request-and-its-order).
  `approx` copies a ball, which checks its storage and charges its nodes and
  bytes, makes a complex ball of a real one, and then walks the values of the
  names of that text for their symbols and makes a symbol for each ball. Outside
  a session nothing is looked up, and in a session without bindings an operand
  that is read as an expression or with `literal_input` charges nothing for its
  names (the parser reads and charges the text), while one of the other rows
  with "an error" still charges for the name that it is, but for the input of
  `field-element` and `field-value`. In a text that is read with
  `literal_input` in a session with bindings, each expression is a text by
  itself, and a bare name that stands for a whole element of a collection
  literal that is no operand of an expression (or for the whole operand of an
  operation that takes every value when the name is not bound) is looked up and
  charges its bytes and one unit at each of its places, also when the session
  does not bind it; a bound element of a collection literal also checks and
  charges the nodes and bytes of its value (plus one unit, and for a collection
  its copy into the container) at each of its places, whatever its kind. The payload of a value that is a whole
  operand by the second table is copied, which checks its storage and charges
  its nodes and bytes; an operand read with `literal_input` instead checks the
  storage and shares the stored value for one unit, without copying its
  payload. When returning a whole bound value as the answer, `simplify` and
  `literal` share a `term` (in `literal`), `text`, `list`, `tuple`, `record`,
  `map`, `iterator`, `user-function` or `program` and copy a `truth` directly,
  each for that one unit alone, and for any
  other kind also copy its payload for the answer, charging its nodes and bytes
  — so on such a kind `simplify` and `literal` charge one unit more than an
  operation such as `set` that copies the payload directly from the binding. Of
  a relation that stands for a set only the solutions are, and of a list of
  roots that `complex-root` reads only the root that it selects. `refine`,
  `alg-root` and `series-coeff` read the stored list or series in place, but
  for the assumptions of a series, which the coefficient
  takes and which are copied in the same way. `series-coeff` also charges the
  reading of the coefficients for their negative powers, as [the
  table](#complexity) says. The input of `series-coeff` charges the bytes of its
  text without the whitespace around it and one unit even when it is no name.
  `approx` charges the whole text of its `precision` and of its `scope` and one
  unit before it looks at it, so for a name it makes both charges.
- **No facts.** `-`, with or without ASCII whitespace around it, is a scope
  without facts in the input of `assume` and in the `scope` of `assumptions` and
  of `approx`. The first two charge 2 units for it, the price of a name of one
  byte, and check its storage of one node and 8 bytes. The other operations
  leave `scope` out instead, and `-` there fails with `FaultKind::Syntax`.
- **Dependencies.** The bindings that a request depends on are the free names of
  its operands as they are written, before anything is simplified, with those of
  every comparison of a condition, and the names that stand for whole operands.
  So `0*f` depends on `f`, whose condition it keeps. `session-get` depends on
  the binding that its `name` names, and `session-vars` on all bindings, also
  inside `session-set`; `session-clear`, which counts what it removes, depends on
  the binding of its `name`, or on all bindings without one. `program`, `fn` and
  `call` depend on the free names of their text. `deps` depends on the free
  names of its text in the same way: ordinary bound names enter `dependencies`
  and are marked `SessionBound` in `bound_variables`, while unbound free names
  enter `bound_variables` as `FreeSymbolic`; in `call f(...)`, a called name `f`
  bound to a user function enters the call table, one bound to a non-function
  value enters `dependencies` as `SessionBound`, and an unbound one is marked
  `FreeSymbolic`. Thus under a `CallTable` anchor, rebinding an unrelated name
  leaves the cache key unchanged, whereas binding a previously unbound free name
  appearing in the text (or binding `f` in `call f(...)` to a non-function
  value) changes the key.
  The functions that a text or an
  [operand](#calls-in-operands) calls are among its free names. The
  [dependencies contract](../dependencies/contract.md#session-projection-and-capture-by-freeze-alignment)
  states how the free names of an expression are found.

`src/command/operands.rs` and its submodules are the one place of the command
entry that reads the text of an operand, and they take the bindings from the
checked operand table. Outside
a session reading charges and returns what the parser does, and so does reading
in a session without bindings, but for an operand that takes no expression and
is written as a name, or that is read with `literal_input`, is one symbol
without a binding and does not take every value.

### Calls in operands

An operand of a session can call the user functions that the session binds, as an
expression of a program can: after `fn` of `fn f(x) = x^2`, `eval` of `f(3) + 1` is
10. The [syntax](../syntax/contract.md#calls-of-user-functions) states how a call is
read, and the [program
contract](../program/contract.md#evaluation-of-expressions-commands-and-calls) what it
does. Outside a session no operand has a function to call.

- **Which operands.** Those that are read with `input`, `literal_input` or `binding`,
  the input of an operation like its roles. In a `binding` this is the text behind its
  `=`, and each end point of a ball there, which has no comma of its own, since a comma
  ends it: `x = [add(1, 2), 9]` is no ball. In the `precision` of `approx` written in
  full, the numbers behind `abs:` and `rel:` take a call as well. An operand of
  `session-set` is one of the operation that it runs. `program`, `fn` and `call` have
  texts of their own, in which calls stand as the
  [syntax](../syntax/contract.md#programs-and-user-functions) states; `deps`
  likewise compiles user-function calls in its `input` (under `expr`, `fn`,
  `program` or `call`) without evaluating them. Every other
  operand is read as outside a session, where a call is an error: in a condition, such as
  the input of `ineq`, in a set, a `field` and the input of `field-element` and
  `field-value` it is `FaultKind::Syntax` at the name of the function, and in a scope, a
  name, a word or a number of bits or of iterations, such as the input of `precision` and
  `ball`, it is the error that the operand has for any text which it does not take.
- **The value of a call.** In an expression it stands for what a [bound
  name](#bound-names-in-operands) with this value stands for, so it has to be of a kind
  that the operand takes. All that is not in a call means what it does without one. Its
  names stand for values of every kind that the operand takes, and a function value
  keeps every condition of it: where `log(x)` has no value, neither has `f(1) +
  0*log(x)`, nor `piecewise(y > 0, f(1), 0*log(x))` where `y > 0` does not hold. In an
  operand read with `literal_input` a call that is the whole operand, or a whole element
  of a collection literal, is its value, of whatever kind: with `fn pair(x) := { [x, x +
  1] }`, `col-len` of `pair(1)` is 2. Three things differ from a bound name:
  - The inputs that [take the name of a value as a whole](#bound-names-in-operands)
    without `literal_input` do not take a call so: for `refine`, `alg-root`,
    `complex-root`, `complex-roots` and `simplify` a call is an expression, and
    `simplify` of `pair(1)` fails with `FaultKind::Unsupported`.
  - In an operand of a polynomial ring, such as the input of `mpoly`, a call as a whole
    stands for its term, as a name in parentheses does: its value can have other
    variables or another monomial order than the request.
  - Each call gives a value of its own. In `approx`, the name `b` of a ball stands for
    one number, so `b - b` is 0, and with `fn id(x) := { x }` the calls in `id(b) - id(b)`
    give two balls.
- **The domain of an argument.** A call has the values of its arguments and gives a
  value, and no value but a function value has a condition. So what an argument, or the
  body of the function, loses of its domain when its value is found is lost in the
  operand: with `fn sq(x) = x^2`, `fexpr` of `sq(0*log(x))` is 0 with the condition
  `true`, and that of `(0*log(x))^2` is 0 with `x != 0`. It is the same with a name that
  `session-set` binds to the `literal` `0*log(x)`.
- **Calls in `piecewise`, `derivative`, `substitute`, `root` and `croot`.** They run as
  in an [expression of a
  program](../program/contract.md#evaluation-of-expressions-commands-and-calls), and the
  rules of the operand tell whether a condition is decided and whether an order is 0. Of
  a `piecewise` with a decided condition only the calls of the chosen branch run, and
  none of either branch when the condition has a fault, which is then that of the
  operand. A `derivative` or a `substitute` binds its variables in the calls of its first
  operand. A value with a symbol of that name could not be told from the variable there,
  so these fail with `FaultKind::Unsupported`, and another name of the variable avoids it:
  - a call of a function with such a symbol, or with a name in an argument that has such
    a value;
  - a condition or an order that decides which calls run, with a name that has such a
    value; and
  - a call whose result has the variable, in an expression in which a name elsewhere has
    such a value in the first operand of a `derivative` or a `substitute` that binds the
    same variable, or in the order of a `derivative` whose variable has a value itself.

  The symbols of some values are not known, as those of a function value, a multivariate
  polynomial and a ball. A call in such a first operand fails in the same way, whatever
  the variable is, if its function has captured one of these or a name in an argument has
  one. Outside the call the name can stand.
- **Parentheses.** An operand with a call is compiled as an expression of a program is,
  and keeps no parentheses around a value: `literal` of `(pair(1))` is the list, and so
  is `(l)` beside a call for a list `l`, while `(l)` in an operand without a call [is an
  expression](#bound-names-in-operands).
- **When a call runs.** Where the names of the operand get their values: when the
  operand is read, at step 7, or, for the input of `fexpr`, `f-refine`, `f-ask`,
  `f-diff`, `f-series`, `f-subs` and `approx`, when the function value is built, at step
  8. So an error of an operand that is read before comes first, and the error or the
  state of the call before those of an operand that is read after it. A call that ends
  in a state ends the request there: no operand after it is read.
- **Assumptions.** A function runs under the assumptions of the session, as `call`
  does. The facts of a `scope` that the request writes hold for the operation and not
  in the function. In the first operand of a `derivative` or a `substitute` the variable
  is another symbol than the one outside, so there an `if` of a function does not use
  [the facts about it](../program/contract.md#program-blocks-and-control-flow). With
  `t: positive` in the session and `fn a(x) := { if x > 0 then { x } else { 0 - x } }`,
  `simplify` of `a(t)` is `t`, and that of `substitute(a(t), t = 0 - 2)` ends in
  `Undecided`, as with a variable without a fact.

  An operation binds its variable, or the variables of its ring, in the same way: in its
  input and in its other operands that are polynomials in them, which are `right`,
  `divisor`, `inner` and the `binding` of `msubs`. So does `subs` in its input with the
  names before the `=` of its `binding`. With the same fact `subs` of `a(t)` with
  `binding=t = 0 - 2` ends in `Undecided`, and so does `roots` of `a(t) - 1` in the
  variable `t`. An operand that is a number has none of these symbols, so a call in it
  uses the facts: the `point` of `at`, an `order`, and the input of `minpoly` and of
  `complex-minpoly`. So does a call on the right side of a `binding` of `subs`.

  `f-subs` and `approx` check the facts about a name of their `binding` with its value,
  so a call in their input uses them: `f-subs` of `a(t)` is 2 with `binding=t = 2` and
  fails with `FaultKind::OutsideDomain` with `binding=t = 0 - 2`.

  A call on a right side of `f-subs` uses the facts of the session too. A right side with
  a call has the assumptions of the session, whether the call has used them or not, as a
  stored function value has those that it was computed under, and the answer names them,
  also those about a symbol that is replaced. With `t: positive`, `f-subs` of `w - t` with
  `binding=w = a(t)` and `binding=t = 1` is `-1 + t` under `t: positive`.
- **States.** A call that ends in a state ends the operation in that state. The session
  stays as it is then, also after `session-set` and `Session::define`.
- **Errors.** An error of reading the text has its span, as in every operand, and so
  has every limit, cancellation or deadline that stops the compiling of the
  expression. Every other error of an operand with a call, in the function, of its
  value or of any other part, has the entry frame of the operand and no span, since the
  text that is built is not the one that the request has. An operand without a call
  keeps the spans that it has in a session without functions.
- **Frames.** Each call takes one frame while it runs, and the operand takes none:
  `eval` of `f(1)` takes one, as `call f(1)` does.
- **Charges.** In a session that binds a user function, the text of each of these
  expressions and literals that has a `(`, whether it has a call or not, charges one unit
  for each binding and the bytes of the names of the functions. An operand is one such
  text, but the end points of a ball in a `binding`, and the numbers behind `abs:` and
  `rel:`, are one each. A text without a `(`, an operand of another kind, and every
  operand in a session that binds no function charge nothing for the functions.
  `program`, `fn`, `call` and `deps` charge this for their input in every session with a
  binding, whether or not the text has a `(` or the session binds a function. A text with
  a call also charges one unit for each node of the compiled
  expression when it is compiled and one when its calls begin to run; the steps to its
  calls and those of the functions, as the program contract states them; the reading and
  the building of each condition and each order that decides which calls run; the
  writing of the text in which a short new name stands for each call, by its steps and
  its bytes; and the reading of that text with the names in it. That text has to fit in
  `max_input_bytes`, `max_nodes` and `max_depth` [by
  itself](../program/contract.md#evaluation-of-expressions-commands-and-calls). In a
  session with assumptions, a text with a call in which the operation binds symbols also
  charges the bytes of each text that names them and one unit for it, one unit, and one
  for each symbol with a fact; the facts that are left have to fit in `max_nodes` and
  `max_storage_bytes`. In such a session a right side of `f-subs` with a call charges one
  unit and one for each symbol with a fact, and then [what a `binding` that brings facts
  charges](#complexity).

### Session-scoped assumptions

Beside its bindings a session holds one scope of assumptions: facts about
symbols, such as `x: positive`. A new session has none. The operations that
compute under a scope use these facts, so a host states them once instead of in
each request. A fact is about a symbol and not about a binding: a name may have
a fact and a value at the same time, and neither changes the other or is checked
against it.

- **Changing them.** Only `assume` changes the assumptions. With the `mode`
  `merge`, the default, the facts of its input are added to those of the
  session, and with `replace` they take the place of all of them. No request
  takes a single fact back: it replaces the assumptions by those that are to
  stay, and `-` with `replace` leaves none. A request that changes nothing
  commits all the same and advances the version. `session-clear`,
  `Session::remove` and `Session::clear` leave the assumptions as they are, and
  `Session::len` and `Session::is_empty` count bindings only.
- **Which requests use them.** `fexpr`, `f-refine`, `ask`, `f-ask`, `f-diff`,
  `f-series`, `f-subs` and `approx`, the operations that compute under the scope
  of a role `scope`, as requests of their own and inside `session-set`. In a
  session they compute under the *effective scope*, the merge of the assumptions
  of the session with the facts that the request writes. A stored function value
  that the request names brings assumptions of its own, which are merged after
  these two, as [above](#bound-names-in-operands), and so does a right side of `f-subs`
  with a call. A request that leaves
  `scope` out writes none, and neither does `-` in `approx`, whose `scope` is
  required, so both compute under the assumptions of the session alone. A
  request can add facts for itself and cannot leave out one of the session. Its
  result is that of a request that writes the effective scope, with the same
  condition and the same assumptions; `approx` is the one that checks less, as
  stated below. The operations without a role `scope`, such as `simplify` or
  `roots`, do not use the assumptions, and `assumptions` with the role `scope`
  is the exception stated [above](#roles-of-the-implemented-operations): it
  leaves those of the session out. `program`, `call`, `iter-collect` and `iter-step`
  have no role `scope` either: in the program, and in the functions that it or the
  iterator calls, an `if` decides its condition and an `approx` computes under the
  assumptions of the session, as the
  [program contract](../program/contract.md#evaluation-of-expressions-commands-and-calls)
  states. So they do in a function that an [operand](#calls-in-operands) of any
  operation calls, but for the facts about the symbols that are bound there.
- **When they are merged.** At the start of step 8, after the last operand is
  read and before the operation builds or computes its value. So a contradiction
  with the session comes after every error of the reading, those of the operands
  behind `scope` included, and before every error of the value of `input`, but
  for `ask`: it reads `input` first and as a term, not as a function value, so
  there `0^(-1)` fails with `FaultKind::DivisionByZero` before `property` and
  `scope` are read. A right side of `f-subs` with a call gets the assumptions of the
  session when it is read, so a stored value in it that contradicts them [fails
  there](#bound-names-in-operands), before the operands behind it are read. In a session with `x: positive` and with the `scope` `x:
  negative`, `f-diff` with the `order` `1 +` fails with `FaultKind::Syntax` at
  the operand of `order`, and `fexpr` of `0^(-1)` with
  `FaultKind::ContradictoryAssumptions` instead of `FaultKind::DivisionByZero`.
  A session without assumptions merges nothing, checks nothing and charges
  nothing for it.
- **Contradictions.** Facts that leave a symbol no value fail with
  `FaultKind::ContradictoryAssumptions`. Within one text they are an error of
  that text and have its span. A text that contradicts the assumptions of the
  session is right in itself, so that error has no span. Its entry frame has the
  index of the operand that states the facts: that of the `scope` entry, and 0
  for `assume`. The limits, cancellation and the deadline end a merge at the
  same index, or at 0 when the request writes no `scope`. After any failure the
  assumptions, the bindings, the version and the retained storage are what they
  were.
- **What `approx` checks.** `approx` compares the facts of its scope with
  numbers, so it needs a value for each symbol that it checks a fact of. It
  checks the facts of the effective scope about
  - a symbol that the `scope` of the request states a fact about,
  - a symbol that the assumptions of a stored function value state a fact about,
    when the building comes to the name of that value, and
  - a name that a `binding` of the request gives a value,

  and leaves out the other facts of the session, which would only ask for values
  that the request does not have. So in a session with `x: negative` and
  `y: positive`, `approx` of `x` with the `binding` `x = 2` fails with
  `FaultKind::OutsideDomain`, and `approx` of `sqrt(2)` is what it is without
  assumptions. In a session that binds `x` to `2`, `approx` of `x` checks no
  fact about `x`, since the request gives it no value. A symbol without a value
  is an error only where the evaluation comes to it: with `y: positive` in the
  session, `approx` of `piecewise(x > 0, x, y)` with the `binding` `x = 2` is 2,
  and that of `x + y` fails with `FaultKind::UnknownSymbol`. When the request
  itself writes `y: positive`, both fail so. A fact that is checked comes before
  the evaluation: with `a: positive` and `x: negative`, `approx` of `a + x` with
  the `binding` `x = 2` fails with `FaultKind::OutsideDomain`. The facts only
  decide whether there is a value: they do not change it, and its line does not
  show them.
- **Stored values keep their scope.** A value that `session-set` binds keeps the
  assumptions that its operation gave it under the effective scope of that
  request. A later change of the assumptions of the session neither computes the
  value again nor changes its assumptions, so `session-get` shows it with the
  facts that it depends on, even after the session has given them up.
- **In the cache key.** For a request that a session runs, field class 4 of the
  [cache key](../dependencies/contract.md#seven-field-classes) holds the
  canonical `assumption-scope` (`0x4F`) encoding of one scope: the assumptions
  of the session merged with the facts of the `scope` operand of the request. A
  stored scope that the operand names enters by its value and not by its name.
  When the merged scope has no facts, the field is the encoding of the empty
  scope. Equal scopes give equal bytes, in whatever order their facts were
  assumed or written, and a change of the merged scope changes the key. The
  assumptions of a stored function value are part of that value, so they enter
  the key with the dependencies in field class 2. The field does not tell the facts
  of the session from those of the `scope`, and a function that an operand calls
  knows only the former. So such a request has the version of the session in its
  [anchor](../dependencies/contract.md#filling-the-input-of-a-key) when it writes a
  `scope` and the session assumes something.

## Unified storage pool and dependency-closure boundary

- **Unified session storage pool.** `Limits` retains its exact nine fields with
  no tenth field and no separate binding-count cap or hidden proportional ratio
  ([value model](../value/contract.md#nine-field-limits-mapping-and-unified-session-pool)).
  Session bindings, session-scoped assumptions, open frames, reserved
  temporaries, and newly admitted values share `max_nodes` and
  `max_storage_bytes` directly through `Context::check_storage`. A binding
  accounts for the cached `Storage` of its value, which has at least 1 node,
  plus the UTF-8 bytes of its name. The session-scoped assumptions account for
  their
  [own `Storage`](../assumptions/contract.md#storage-cost-and-work-charging),
  and for nothing at all while they hold no fact, so a session that never uses
  them has the storage of its bindings. Session state counts against every
  request run through `Session::execute`, and step 9 verifies the post-commit
  total at `LimitScope::Value` before committing.
- **How a request holds the session.** After step 2b, `Session::execute`
  reserves the storage of all bindings and of the assumptions in the context of
  the request (`Context::reserve`), as far as the limits have room, so every
  check of storage in steps 3 to 8 counts them with the new values. Step 9 gives
  the reservation back and then checks the total after the commit, in which a
  replaced or removed binding no longer counts, its name included, nor do
  replaced assumptions. A session may hold more than the limits of a later
  request allow. That request then fails at its first check that would add a
  node, for `max_nodes`, or a byte, for `max_storage_bytes`, as
  [Table 2](../command/contract.md#table-2-the-limits-and-who-enforces-them)
  states with its exceptions, and
  `Session::execute` adds what the reservation left out to the amount of the
  error, so `Required` is the exact sum of what the session holds and the new
  storage; a sum beyond `u64::MAX` is `Bound(u64::MAX)`. No check is added for
  it.
- **Changing the assumptions.** `assume` holds the old and the new assumptions
  at the same time until its commit, as `session-set` holds the old value of a
  name that it binds again. In a full session a request that replaces the
  assumptions by fewer facts can therefore end with `ErrorKind::ResourceLimit`,
  at the operand index 0. The check of step 9 counts no more than the checks
  before it, so `assume` never fails there for its storage.
- **Clearing.** `session-clear` reserves only what stays, the bindings that it
  keeps and the assumptions, and nothing when these alone exceed the limits;
  step 9 then reports that. So a session whose bindings exceed the limits of a
  request can still be cleared by it. The number of removed bindings, which the
  request returns, counts with what is reserved: when what stays fits and that
  number does not fit beside it, the request fails with
  `ErrorKind::ResourceLimit` at the operand index 0, and the amount is the exact
  sum. When nothing is reserved, that check counts the number alone, so under a
  `max_nodes` of 0 the amount is `Required(1)` and leaves out what stays.
  `remove` and `clear` check no storage. `session-clear`, with or without
  `name`, `remove` and `clear` remove bindings only: the session-scoped
  assumptions are not bindings, so they stay and still count against the
  storage, and the number of removed bindings counts bindings only.
- **Binding a value and reading it back.** A `term`, the collection values
  (`text`, `list`, `tuple`, `record` and `map`), an `iterator`, a
  `user-function` and a `program` are reference-counted, so the answer of a request and the binding share them, and
  a `truth` value is copied
  directly; binding or reading back any of these charges one unit without
  copying a payload. The payload of every other kind is copied once when
  `session-set` binds it and once when `session-get` reads it back. So as long
  as the caller keeps the outcome of such a `session-set`, the answer in it and
  the copy of the session are both in memory, and the storage pool counts only
  the copy. The storage of
  the value is checked and its nodes and bytes are charged before each copy, so
  when a limit, cancellation or the deadline stops the charge nothing is copied,
  the bindings, the version and the retained storage stay as they were, and no
  part of a line is written. The copy of `session-get` is charged once: it is
  the one of the row "Reading a value back" under [Complexity](#complexity).
  `session-get` counts its copy with the bindings and the assumptions of the
  session, as every value of a request. `Session::get` returns the stored value
  itself, which is shared, and checks its storage alone, so it can read a value
  that `session-get` cannot under the same limits. A scope, a set, a relation, a
  number field, an element of one, a precision and a list of complex roots are
  copied in the same way when their name stands for an operand, and so is the
  value that `simplify` or `literal` returns, unless its kind is one of those
  that are shared, and a ball for each text of `approx` that names it. Of a
  relation that stands for a set only the solutions are copied, and of
  a list of roots `complex-root` copies only the root that it selects. `refine`,
  `alg-root` and `series-coeff` read the stored list or series in place. A scope
  is also copied when `assumptions` returns the assumptions of the session, when
  `series-coeff` gives those of a series to its coefficient, and when `assume`
  keeps one copy for the session and gives one in its answer.
- **The list of names.** `session-vars` counts its list with the bindings
  and the assumptions of the session: one node and eight bytes for the list, and for each name one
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
  `kalyx` library non-test dependency closure. The
  [export of the standard library interfaces](../../../CONTRIBUTING.md#standard-library-interfaces)
  reads this closure, and the guard step the code of the library.

### Complexity

$n$ is the number of bindings, $m$ the bytes of a name and $t$ the size of an
operand. A comparison of two names reads at most $m + 1$ bytes. The copy of a
scope charges its nodes and bytes, and a merge of two scopes one unit and one
for each distinct symbol of the two.

| Step | Work | Depends on $n$ |
| --- | --- | --- |
| `new`, `version`, `len`, `is_empty` | constant, uncharged | no |
| Step 2b, the version of a typed method | one unit | no |
| Holding the bindings and the assumptions, the checks of step 9 | constant for the total, which is kept with the bindings, one lookup, for `assume` the symbols of both scopes, and for `clear` and `session-clear` without `name` those of the assumptions; uncharged | one lookup |
| Finding a name (`get`, `session-get`, each distinct name in an operand that is an expression, an operand that is written as a name, each place of a bare name in a collection literal) | $m + 1$ units | $O(\log n)$ comparisons |
| Giving the names of an operand their values | writing each stored value as a term, one unit for each place of a name, and building the operand; in a function expression the place of a value that is no `function-value` also costs the walk that finds its domain, a `defined` around a stored function value builds the terms that ask for its condition, and in the first operand of a `derivative` or a `substitute` the place of a `function-value` costs the walk that finds its domain, one pass over the parts of its condition and of this domain, and the summands of those that are new; in `approx`, for each text that names a ball, a copy of each of its balls and a walk of the values of its names for their symbols; the walk of the $t$ nodes that finds the names is not charged. When a `derivative` or a `substitute` around a name binds a symbol, also one walk of its value; when such a call binds another symbol instead, also a walk of the values of all names, the bytes that are new in the text, and reading it a second time; and when the first operand of some `derivative` or `substitute` holds a name with a value, reading and building each order in the operand that is neither a numeral nor a single symbol, or is the name of a value that can stand there and is no number, and whose `derivative` has a symbol in its first operand, once more for each `derivative` in whose order it is | only through the lookups |
| The assumptions of stored function values | one merge for each of these values that the building of a text comes to; for `approx` one more for each `binding` that brings facts; for `f-subs`, when a `binding` brings facts, also leaving out the facts about the replaced symbols and one merge for each `binding`. A right side of `f-subs` with [a call](#calls-in-operands) brings those of the session, if it has any, for one merge | no |
| Binding a value | one unit; for a kind other than `term`, `truth`, `text`, `list`, `tuple`, `record`, `map`, `iterator`, `user-function` and `program` also the nodes and bytes of the value, before its payload is copied | no |
| Reading a value back | `Session::get`, and `session-get` of a `term`, `truth`, `text`, `list`, `tuple`, `record`, `map`, `iterator`, `user-function` or `program`: one unit, since the value is shared (or, for `truth`, copied directly) and its storage is cached; `session-get` of another kind also the nodes and bytes of the value, before its payload is copied | no |
| `list_names` | $n$ and the bytes of all names | yes, the size of the result |
| `session-vars` | $n$, and a multiple of the storage of the list, for its texts and for the list | yes, the size of the result |
| The functions of the session, which `program`, `fn`, `call` and `deps` need to read their input, and every operation in a session with a function to read an operand that [can hold a call](#calls-in-operands) and has a `(` | $n$ and the bytes of the names of the functions, for each such text | yes |
| `remove`, `session-clear` with `name` | one lookup and one removal | $O(\log n)$ comparisons |
| `clear`, `session-clear` without `name` | one unit; dropping the values was paid for when they were built | yes, the values dropped |
| The effective scope of a request | nothing in a session without assumptions; otherwise one merge, and for `approx` also one unit and one for each symbol of the merged scope, and one unit for the function value with the facts that are left | no |
| `assume` | reading the input, the bytes of a `mode` that is given with one unit, one merge unless the session has no assumptions or `mode` is `replace`, and one copy of the new scope | no |
| `assumptions` | without `scope` one copy of the assumptions; with it the reading of every entry and one merge for each entry after the first | no |
| `series-coeff` | finding the name, reading `power`, one unit for the coefficient, which a binary search finds, the reading of all coefficients for the bases of their negative powers, with their sorting and comparison and the condition that names them, one copy of the assumptions of the series, and one unit for the function value; without a term of that power also one for the term 0. The reading grows with the size of the series, so taking all its coefficients one after another reads each of them every time; in the measured series, one coefficient took at most the work of the `f-series` that gave the series | $O(\log n)$ comparisons |

A read looks at no binding that it does not name, but for `session-vars` and the
texts that need the functions of the session, and checks none of them
again: a value that was admitted under the limits of one request stays bound under the
limits of the next. The earlier implementation checked every binding again at
each read, which made a session quadratic in its size.

## Testing obligations

`src/session/tests.rs` holds the tests of the implemented part,
`src/command/operands/stored/tests.rs` those of the operands that are the name
of a stored value, `src/command/values/tests.rs` the order of the check, the
charge and the copy of a payload, `tests/session.rs` the requests that a session
runs one after another through the public interface,
`operands_are_read_in_one_place` and
`a_second_place_that_reads_operands_is_found` in `src/command/tests.rs` the
check that every operand is read in one place, and `checks/allocation/` the
check that a session leaves no memory behind. In `tests/command.rs`,
`an_empty_session_runs_every_stateless_operation_at_one_unit_more` runs every
operation without a session in a session without bindings and assumptions, which
gives the result of the stateless entry for one unit more. In
`tests/session.rs`, `seeded_10240_requests_follow_a_model_of_the_assumptions`
compares random requests about the assumptions with an independent model,
`seeded_10240_requests_follow_a_model_of_the_stored_names` does so for requests
that name stored values, and
`names_in_random_expressions_are_their_written_values` and
`names_in_the_first_operand_of_a_call_are_their_written_values` compare random
expressions that hold names with the same expressions written out, the second
one expressions whose names stand in a `derivative` or a `substitute`. The rows
of `tests/fixtures/names_in_calls.tsv`, which `tests/names_in_calls.rs` runs,
are requests of that kind for every kind of value, those that no expression has
included, with the texts written out and the values at some points. The rows of
`tests/fixtures/domain_conditions.tsv` that store a value first, which
`tests/domain_conditions.rs` runs, are requests of `series-coeff` and operands
in which a stored value has a pole or leaves a part without a value.
`requests_of_earlier_forms_are_unchanged` compares requests of the forms that
hold no stored value with their recorded lines, but for the messages of the
errors, and with their recorded work, and
`published_simplify_requests_read_the_same_in_a_session` compares the requests
of `simplify` in `vectors/library.tsv` with and without a session.
`tests/calls_in_operands.rs` has the calls in operands,
`tests/calls_in_operands_random.rs` 7,000 random operands with calls from a fixed seed,
each against the one with the values of the calls, and
`tests/programs_random.rs` 6,000 random requests from a fixed seed in a session with
functions, each of them run twice: 3,000 programs, 2,000 definitions and calls, and
1,000 iterators with functions. The test
suites of the component must cover, where the
[program contract](../program/contract.md#testing-obligations) has the tests of `fn`
and `call`:

1. **Versioning and `StaleEnvironment`.** `Session::new()` starts at version
   `0`; every mutating commit advances version by 1 and sets
   `committed_context_version() == Some(context_version + 1)`; mismatched
   `context_version` in `Session::execute` and mismatched `expected_version` in
   `get`/`list_names`/`remove`/`clear` fail with `FaultKind::StaleEnvironment`
   (no span, no cause frame, no version numbers in message) while leaving
   session state unchanged; cancellation and `max_work = 0` at step 2b fail
   before `StaleEnvironment`.
2. **Step 9 pre-commit ordering and rollback.** At `version == u64::MAX`,
   mutating requests and `remove`/`clear` fail with `FaultKind::Internal` before
   storage checks and leave the session unchanged; post-commit `max_nodes` and
   `max_storage_bytes` excess fails at scope `Value` with atomic rollback
   (including exact replacement-credit accounting); `Settled::State` and `Err(_)`
   outcomes of step 7 and step 8 never commit. A failure of `assume` at any charge and at
   any limit leaves the assumptions, the bindings, the version and the retained
   storage as they were.
3. **Commit-before-`serialize` and `committed` lines.** 9-field `committed`
   lines for `term` and 8-field `answer` kinds, 10-field `committed` lines for
   `real-ball` and `complex-ball`, and verification that a `serialize` failure
   under tight `max_output_bytes` does not roll back a completed commit.
4. **Stateless rejection and session-scoped assumptions.** Calling each of the
   nine session-only operations through stateless `execute` fails at step 2
   before any charge with `FaultKind::Unsupported` and a fixed message that does
   not name the operation; merging session assumptions with request `scope`
   operands detects contradictions and preserves rollback on failure. `assume`
   adds, replaces and removes facts and commits when nothing changes; the
   removal of bindings leaves the assumptions; each of the operations that
   compute under a `scope` gives the same result for the assumptions of the
   session as for the same facts written in the request; a contradiction with
   the session comes after the errors of the operands and before those of the
   value of `input`, which `ask` builds while it reads its operands; `approx`
   checks the facts about the symbols that
   [the section above](#session-scoped-assumptions) lists and no others; a
   stored value keeps its scope; assumptions without a fact count no storage,
   and a session without assumptions changes neither the result nor the work of
   an operation that computes under a scope.
5. **Determinism and `Context` hygiene.** Identical sequences under identical
   limits yield identical work and `serialize` bytes across runs; `list_names`
   and `session-vars` return strict UTF-8 ascending order; repository `guard`
   confirms zero `Context` creation inside library code and zero signal crates
   in the library non-test dependency closure.
6. **Names for whole operands.** Each operand of the table under
   [bound names in operands](#bound-names-in-operands) reads the stored value of
   the right kind, fails with `FaultKind::UnknownSymbol` for a name without a
   binding and with `FaultKind::Unsupported` for a value of another kind, both
   at its operand index and without a span, or reads such a name as an
   expression or symbol term where it takes one, and is read by the parser
   outside a session with the same result and work as before, except that an
   operand read with `literal_input` that does not take every value still fails
   with `FaultKind::UnknownSymbol` without a span for one symbol without a
   binding. A value in another variable,
   monomial order or number field than the operand must have fails with
   `FaultKind::VariableMismatch`, a relation that stands for a set may be in any
   variable, and one that is not solved completely is no set. The coefficients
   of `series-coeff` include a negative power, a missing term, a power at the
   order, a series that is not evaluated and, in a series with poles of its
   parameters, a coefficient that writes such a pole and one that does not.
7. **What `session-set` runs.** `session-vars`, `assumptions`, `call` and
   `series-coeff` are run and their values stored, also through `Session::define`; every
   session-only operation that commits, and `session-get`, fails at the operand
   of `operation`.
8. **Names inside expressions.** A request in a session has the value, the
   domain condition and the kind of error of the request with the stored values
   written out, for expressions, conditions and function expressions, with the
   exceptions that the section states. A name that cancels keeps its condition;
   a name in a branch of an undecided `piecewise` puts its condition on that
   branch alone, and a `defined` asks only the branch that is taken. All this
   holds in the first operand of a `derivative` or a `substitute` too, for the
   values of every kind that the operand takes, where no call binds a symbol of
   a value. An error of building the operand at a part of the text that holds a
   name with a stored value, or anywhere in an operand that is read a second
   time, has no span; and random requests are compared with those that write
   the values out. A stored function value brings its assumptions, whose
   contradictions are at the operand that names it, and a ball stands for one
   number in each text of `approx`, whatever other symbols the request holds.
9. **Calls in operands.** Every role and the input of every operation is read with a
   call in it, and exactly the operands that the
   [section](#calls-in-operands) names take one. With a function that returns its
   argument, a call of it with a name gives in each of them the result of the name
   alone, for a value of every kind, but for the five inputs and the operands of another
   ring that the section names. All that is outside the calls keeps its names and its
   domain, in every place of a `piecewise`, a `derivative` and a `substitute`, and random
   operands with calls are compared with those that have the values of the calls.
   The calls run where the names get their values; an error after that has the index
   of the operand and no span; a state ends the operation and commits nothing; a
   function decides under the assumptions of the session and not under those of the
   request; an operand without a call charges the names of the functions at most, and
   nothing without a `(` or without a function in the session; each call takes one
   frame; and 100,000 calls inside each other run on a stack of 512 KiB.

## Extractability

The component is at tier A1 (tested with a written contract) with no upgrade to
tier A3 planned, so its files, `src/session.rs`, `src/session/bindings.rs`,
`src/command/session.rs` and `src/command/values.rs`, are no proof targets and
this contract has no `paths` block. The provable subset of Rust is not required
of them: the bindings are a `BTreeMap`, which a proof target would need a model
of.

## Current deviations

- The [boundary](#unified-storage-pool-and-dependency-closure-boundary)
  keeps the transcendental functions of the host `libm` out of the
  dependency closure, but `num-bigint` and `num-integer`, whose `std`
  features are on, call `log2`, `ln`, `exp` and `cbrt`: to size the buffer
  of a conversion between radices, and for the first guess of an integer
  root, which exact integer steps then correct. With values near the true
  ones, no result depends on them, only the memory reserved and the number of
  steps; a function that returns zero or NaN can make a root panic.
  `num-traits` forwards every transcendental function of `f64` and `f32` in
  its `Float` implementations, none of which the library reaches.
