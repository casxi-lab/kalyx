# Command entry

**Co-signed.** krepi, whose job service runs the command entry, co-signed
this contract for:

- release 0.1 on 2026-11-07;
- release 0.2 on 2026-11-11 (the operand table of a request, its answer and
  the cause frames of its errors, the `answer` and `error-at` lines, and the
  rules below that they change);
- release 0.3 on 2026-12-18 (the `answer` lines of the value kinds
  `real-ball` and `complex-ball`: field 6 with its guarantee, bits,
  working_bits and method suffix, and the trailing decimal approximation in
  field 9; and the rules below that they change);
- release 0.3 on 2026-12-19 (stateful session execution through
  `kalyx::session::Session` and `Session::execute`, step 2b verification
  of `context_version` with `FaultKind::StaleEnvironment`, step 9 commit
  checks including version overflow to `FaultKind::Internal` and session
  storage pool checks, `Outcome::committed_context_version()`, the
  `committed` output line kind and its field-10 decimal approximation for
  `real-ball` and `complex-ball`, the Table 1 `Line` column update and
  commit-before-`serialize` rule, the first-charge table row for
  `Session::execute`, the `Determinism` rule for `Session::execute`, the
  unified exit code table of argument mode, line mode and the REPL,
  session-only and mutating operations, and clarifications to Table 2, the
  buffer estimate, nested frames for user functions, and
  `real-ball`/`complex-ball` wording; and the rules below that they change);
- release 0.3 on 2026-12-23 (corrections of the text that change no
  behavior: the operations that read `variable`; steps 3 to 8 of the order
  of a request, the order of reading and the rule for a missing operand, by
  which an empty input fails for every operation that reads `input` and is
  no error for one that does not; the text that a caller can get beside
  `serialize`, the errors without a frame and the example of a nested
  frame; the charge of the variable, the components that state the other
  charges, and the fields that the estimate of a line leaves out; what the
  tests of the command entry check of a message; the messages, the reading
  of conditions and the categories of `session-set` in the fallback line;
  the requests that fail before their first charge point; the limits that
  no larger value lifts, in Table 1; in Table 2 the rows `max_input_bytes`,
  `max_nodes`, `max_storage_bytes`, `max_frames`, with the frames that
  operations open, and the request fields, and the paragraph after the
  table; and the rules and the defect of the earlier implementation below
  that repeat them);
- release 0.3 on 2026-12-24 (the rule for a correction of a charge or of a
  check against a limit, in the constraints below, and the sentences that refer
  to it; the planned read-only operation `series-coeff` in the closed set of
  session-only operations; and corrections of the text that change no behavior:
  how the text of an operand is read; the operations that read `variable`,
  listed one by one; that frames change neither the work nor the line bytes of
  a request; that the conditions after Table 1 are those of its mapping; the
  order of the checks when `serialize` charges a line; the cases in which a
  line is missing because writing it observes a cancellation or a passed
  deadline, in Table 1, in the unified exit code table and in the rules below
  that repeat them, and, in those rules, because the display of a value fails;
  the checks of step 9 in the requirement on the order of a request; the
  conditions on the limits and on the session under which the same request
  charges the same work; and the cases that CMD-R18 runs);
- release 0.3 on 2026-12-27 (results of released operations that change,
  because a part of an expression that cancels now keeps whole every
  `piecewise` that holds a negative power, every `substitute` whose first
  operand holds one, and every `derivative` whose first operand holds one of
  these two; among them, as a class of their own, results that were right in
  release 0.2 and are wrong now, also where the right result was an error, at
  points where the witness of release 0.2 made up by accident for a domain that
  neither release keeps, or kept `f-diff` from a rule whose condition is too
  strong there; the results of `f-subs`,
  `subs`, `f-series` and `f-ask` that a planned second change of the same
  release changes, from its merge on, also where nothing cancels, among them the
  condition of `f-ask`, and of `f-series` where no coefficient shows the power,
  for an input that keeps a negative power; and
  what stays as it was: a cancelled call of a registered function, and a
  cancelled `derivative` of order 1 or more that holds neither of the two
  other calls, keep no domain, and the answers that the first change takes
  away are not given back in this release; all as listed in
  [changed results of released operations](#changed-results-of-released-operations));
- release 0.3 on 2026-12-28 (the second change as it is in the library, where
  the item before this one does not say it or says something else: `subs` has an
  answer where a part inside `defined` divides by 0 or a branch that such a
  `defined` leaves out fails, and reports the error of another part, also
  `OutsideDomain` or `ResourceLimit`, where it reported `DivisionByZero`; a call
  outside its domain that release 0.2 wrote, such as `asin(pi)`, makes `defined`
  false; some new answers of `subs` and `f-subs` are wrong, also where the error
  of release 0.2 was not right either, and some right answers of release 0.2
  become wrong or lose their value, where a cancelled part keeps no domain;
  `f-subs` fails where the `scope` makes the condition of a bound value `false`
  at its pole, also where the input does not hold the symbol or asks for it only
  inside `defined`, and its condition also names a pole that the result shows;
  an answer of `f-subs` can fail with `OutsideDomain`, or run out of a limit,
  when a second substitution is made in it; `f-ask`, `f-series` and, for a bound
  value, `f-subs` do not name a division below an `and` or an `or`; the
  condition of `f-ask`, of a series without coefficients and, for a bound value,
  of `f-subs` leaves out a point where a lost domain makes the value take
  another branch; the places in which a condition without a truth value stays,
  and the answers that a value of `FunctionValue::new` loses by it; what becomes
  of a branch without a value in the first operand of a `substitute` or a
  `derivative` and beside a condition that holds a `piecewise` inside such a
  call or `defined`, and of a base or an argument that a `piecewise` hides, with
  answers that have a value nowhere; the few answers of `f-subs` that the first
  change takes away and that are given back; the answers of `f-subs`, `f-ask`,
  `f-series` and, rarely, `subs` that run out of a default limit, right ones
  among them, and the numbers of layers, which were those of a prototype; and a
  weaker promise about the bytes of the lines of released operations);
- release 0.3 on 2026-12-30 (the characters of the fields of an `answer`
  and a `committed` line: the text is no longer always printable ASCII, how a
  display writes a string in it, and that the escapes of a message do not
  apply to it; the bytes at which a reader ends a line and a field; the
  requests that fail before their first charge point: an input of `eval` that
  release 0.1 failed without a charge and that is now charged first, a
  malformed string at the start of an input whose start symbol has string
  literals, and a row of its own for an operation that reads neither the
  variable nor `input` and has no required role; and, in the order of a
  request and in the rule below that repeats it, that such an operation,
  unless it is session-only, goes from step 2 to step 8 when `execute` runs
  it with an empty operand table);
- release 0.3 on 2026-12-31 (corrections of the text that change no
  behavior of a released request: what `input` can hold; in the order of a
  request, what checks the length of `input`, and, there and in the rule below
  that repeats it, that the parser charges the tokens that release 0.1 does
  not have; that `()` is incomplete only where the start symbol has no tuples,
  and the span of a string without its closing quote; in the order of reading,
  a stored relation, a stored precision and a symbol without a binding; in the
  fallback line, that an error of reading an operand can have no span, and the
  frame of an error at a stored relation; since which release an input of
  `eval` that release 0.1 failed without a charge is charged first; in Table 2
  the rows `max_input_bytes` and `max_depth`; that tests of the command entry
  also compare the messages of two errors; in the output lines, what escapes a
  control character, and that the line of a collection or an iterator shows no
  condition and no assumptions of the values in it; in the value kinds, to
  which the field of the text now refers for its exceptions, when the text of
  a collection or an iterator gives the value back; and, in the session
  contract, that step 9 credits a removed binding and replaced assumptions
  too);
- release 0.3 on 2027-01-01 (additions to the text that change no behavior:
  in Table 2, in the rows `max_nodes` and `max_storage_bytes`, where a request
  fails on a session that exceeds a limit by itself, and, in the row `max_work`,
  the charges of the typed methods of `Session`; which checks of step 9 and of
  storage these methods make; that removing nothing is by itself no error of
  `session-clear`; and where `Value` is defined); and
- release 0.3 on 2027-01-01, after the item before this one (a third change of
  results of released operations, of `f-diff` alone and also where nothing
  cancels: requests that run out of a default limit earlier, with any `order`
  from 1 on, also without a `scope`, and also small ones, as one `piecewise`
  with three comparisons and the `order` 1 and one request without a
  `piecewise`; the largest losses were found where a `piecewise` stands in the
  condition of another one, as in an example that has no answer from 5 layers on
  instead of 8, where it stands in a branch, as in one from 3 layers on instead
  of 4, where a condition joins many operands, as in one from 9 operands on
  instead of 15, where quotients stand in one another in an operand, as in one
  from 9 on instead of 26, where several `piecewise` are added, as in one from
  13 on instead of 20, and with a higher `order`, as in one from the order 4 on
  instead of 12, and in one from 2 on instead of 3, also in sums and products of
  two short `piecewise`, as in one from 7 on instead of 8; others run out later;
  by this change and the first one together, a nesting that is multiplied by 0,
  as in one from 4 layers on instead of 8, and of 5 before this change; these
  are examples that were found by trying and no bound, so that other requests,
  also of other kinds, can lose more; the value and the condition that are
  written differently, also for an input without an `and` or an `or`, so that no
  rule says which lines of `f-diff` keep their bytes; values that give no number
  for a point where the value of release 0.2 gave the right one, above all with
  an `order` of 2 or more; requests that read an answer of `f-diff` and run out
  of a default limit, since it is longer; answers that said that there is no
  derivative and give it now, and errors `OutsideDomain` that are answers now,
  where one operand of an `and` or an `or` decides it and another one has no
  truth value; answers with a condition that held nowhere and that are
  `OutsideDomain` now; answers that were right in release 0.2 and are wrong now,
  at points beside which the input has no value; and, in the text about the
  first change, that the condition of `f-diff` no longer loses its truth value
  where it was true, the numbers of layers of `f-diff` and one number of units
  of `max_work`; all as listed in
  [changed results of released operations](#changed-results-of-released-operations)); and
- release 0.3 on 2027-01-01 (an addition to the text: that step 7 of the
  order of a request can end in the state of a call of a user function in an
  operand, which ends the request as the state of step 8 does; and that the
  order of reading decides whether an error or such a state comes first).

A change to any part of this list is reviewed
as a change of a contract, co-signed by krepi and approved by the owner:

- **The shapes and the order.** The fields of `Request` and `Operand`; the
  accessors of `Outcome` (including `committed_context_version()`); the
  `kalyx::session::Session` execution interface; the classes of a result, a
  value, a state or an error (`Ok(Settled::Value(_))`,
  `Ok(Settled::State(_))` and `Err(_)`); the
  [order of a request](#the-request-and-its-order).
- **The lines.** The set of the six kinds of [output lines](#output-lines)
  (`value`, `state`, `error`, `answer`, `error-at` and `committed`), the
  fields of each kind and the form of the location.
- **The job.** The classes of
  [Table 1](#table-1-outcomes-and-the-terminal-states-of-a-job), the
  division of
  [Table 2](#table-2-the-limits-and-who-enforces-them), the rule for
  [a job of several requests](#a-job-of-several-requests) and the
  [fallback step](#the-fallback-line), with its first argument, that no
  message and no `Parameter(name)` holds text of the caller and that
  parameter names come from a fixed list, its conditions (i) and (ii), the
  sources of frame names, the list of nested categories with their names,
  the bound $d$, and $B \le$ 65,536; a longer message, a new and longer
  name of an error kind, a new name in the list of parameter names and the
  current values of $K$, $Q$ and $M$ are not in the list.
- **The answer vectors.** The results of the 58 lines of `vectors/r02.tsv`
  and their fields within [the promise](#the-answer-vectors-across-releases).
- **The common rules of a line.** One line for each request; fields
  separated by a tab and the line ended by a line feed; the escaping;
  versions in decimal; no partial line; the output charged for a line is
  its length; the same outcome gives the same bytes under every context,
  which the fallback step needs. The estimate of the size of a line before
  it is written does not change these rules.
- **The names of the entry and the host.** The signatures of
  `execute(&Request, &mut Context) -> Outcome`,
  `kalyx::session::Session::execute(&mut self, &Request, &mut Context) -> Outcome`
  and `serialize(&Outcome, &mut Context) -> Result<Vec<u8>>`, and that the
  library never creates a context; the accessors of `Outcome`
  (`input_version()`, `context_version()`, `settings_version()`,
  `committed_context_version()`, `result()` and `into_result()`) and
  `Error::kind()`; and that none of the public names that a host uses is
  removed, renamed or given another signature: `Request::new`,
  `with_input_version`, `with_context_version` and `with_settings_version`,
  `execute`, `kalyx::command::serialize`, `kalyx::session::Session`,
  `Session::new`, `Session::version`, `Session::execute`, `Session::define`,
  `Session::get`, `Session::list_names`, `Session::remove`, `Session::clear`,
  `Context::new`, `with_observers`, `with_deadline` and `with_timeout`,
  `Limits` and its setters, `CancelFlag`, `MonotonicClock`, `Clock` and
  `CancelProbe`. The functions `publish` and `run_job` of the documentation
  of `execute`, which [the deadline and cancellation](#the-deadline-and-cancellation)
  shows as well, keep their text and pass as a documentation test; they
  use most of these names, which is the mechanical evidence that the names
  still compile.
- **[Determinism](#determinism)**, with its rule for the order of the
  operand table.
- **`vectors/r02.tsv`**: its path, its seven columns, `id`, `operation`,
  `variable`, `input`, `result`, `answer` and `limits`, and the content of
  its 58 cases.
- **The deadline and cancellation.** At every charge point, cancellation is
  polled first, then the deadline, then the work, which
  [cancellation first](#cancellation-first) relies on; the work charged
  after a deadline passes is at most $\max(4032, L)$ units and one running
  primitive operation, with $L$ as the
  [context](../context/contract.md#reading-the-clock) defines it; the
  requests that fail before their first charge point, as
  [the deadline and cancellation](#the-deadline-and-cancellation) lists
  them; the meaning of `Context::new`, `with_observers`, `with_deadline`
  and `with_timeout`, and that the copies of a `MonotonicClock` share its
  origin; and the nine fields of `Limits` with the defaults of
  `Limits::new()`: `max_work` 100,000, `max_input_bytes` 65,536,
  `max_output_bytes` 65,536, `max_depth` 128, `max_nodes` 8,192,
  `max_storage_bytes` 262,144, `max_integer_bits` 4,096, `max_exponent`
  4,096 and `max_frames` 32.
- **The kinds.** The variants of `ErrorKind` outside `Fault`, the variants
  of `Settled`, and that the `class()` of a new `FaultKind` is only `Input`
  or `Internal`.
- **The exit codes.** The [unified exit code table](#unified-exit-codes) of
  argument mode, line mode and the REPL. (krepi calls the library entry
  directly and does not depend on process exit codes; the table is
  co-signed here as the single exit-code contract of the command-line
  front ends.)

After the release `v0.3.0`, a change to any part of this list, in any
release, is co-signed before the tag that krepi locks is made, and a change
of release 0.3 before `v0.3.0` is co-signed before `v0.3.0` is made. kalyx
does not know which tag krepi will lock, so the rule applies to the first
tag that holds the change.

**Changes without co-signature.** These changes need no co-signature of
krepi, under the constraints that follow them. The review of a change of a
contract is the closer review that a change of a public interface at a
boundary of the library gets, such as a change of this contract, of the
error kinds, of the charges of the context or of the parser; the review of
an ordinary change is the review of a tested change that leaves those
interfaces as they are, apart from the changes that the first item below
lists:

- With the review of an ordinary change, without the owner's approval: a
  new operation, which adds a row to the
  [operation index](#the-dispatch-table) and a section to the contract of
  its component; a change of the signature or the result of an operation
  that release 0.2 adds and that no tag has released yet; and a new value
  kind with its variant of `Answer` whose `answer` line has 8 fields (and
  so whose `committed` line has 9). Adding a value kind whose `answer` line
  has a number of fields other than 8 changes the line structure and is
  co-signed. A change of the signature
  or the result of `eval`, `expand` or `diff` is not among them.
- With the review of a change of a contract: a new start symbol or a new
  spelling of the parser, and a new `FaultKind` whose `class()` is `Input`
  or `Internal`, which falls into the existing classes of Table 1.
  A correction of a charge or of a check against a limit has this review as
  well, when the last constraint leaves it without co-signature.
- A checkpoint that a later operation adds is a charge point or comes after
  the first charge point of its request, as
  [Table 2](#table-2-the-limits-and-who-enforces-them) states.
- While the conditions of the [fallback step](#the-fallback-line) hold, no
  text of the caller in a message or a `Parameter(name)`, parameter names
  from the fixed list, conditions (i) and (ii), the sources of frame names
  and $B \le$ 65,536, a longer message, a new and longer name of an error
  kind, a new name in the list of parameter names, and the new current
  values of $K$, $Q$ and $M$ in this contract are reviewed as the change
  that they belong to and are not co-signed. The list of nested categories,
  with their names, and $d$ are fixed: a new nested category or another
  $d$ changes the fallback step and is co-signed. The change that delivers
  the operation of a listed category adds the examples of that category and
  adds the operation to the generator of the random requests, as the
  fallback step states, and adds no category.

The constraints, in which the bytes of a line leave out the message field
of an error line, since the wording of a message is not part of the
interface:

- None of these changes changes the results of the 58 lines of
  `vectors/r02.tsv` or their fields within
  [the promise](#the-answer-vectors-across-releases): a new `FaultKind`
  could change the kind field of an error line, and a new spelling the
  reading of an input.
- None changes the result or the line bytes of an input that a released
  version accepts, a request that ends in a value or a state.
- A change with the review of an ordinary change also keeps the result and
  the line bytes of every released request, a request whose operation name
  a released version has. A request that a released version fails with
  `Unsupported` for its unknown operation is not a released request, and
  may get a value or another error once the operation is added: the
  operation `simplify` with the variable `x` and the input `1` fails with
  `Unsupported` in `v0.1.0`. The message of an unknown operation lists the
  operations of its release and changes with the dispatch table.
  `vectors/r02.tsv` holds no such request.
- A correction of a charge, or of a check against a limit, is outside the two
  constraints before this one in one respect: a request may run out of a
  limit earlier or later than before. A request runs out of a limit when its
  outcome is `ResourceLimit`, or when it has a value or a state and
  `serialize` fails with `ResourceLimit` under the context of the request. A
  correction makes a charge or a check agree with a rule that a contract or a
  convention of the last released version states, and the change names this
  rule. Only what the corrected charge or check itself causes is meant:
  another effect of the same change, such as more steps of an algorithm,
  stays under the constraints before this one. Requests are compared with the
  last released version under the same limits and, through
  `Session::execute`, on a session with the same bindings, assumptions and
  version, for all corrections since then together. When a request loses
  something by this comparison under the default limits, the corrections that
  make it need more of the limit are the ones that are co-signed.
  - A correction is co-signed when, under the default limits, a released
    request runs out of a limit and so loses what it had: its value or state,
    the line of its value or state, or its fault. A lost value or state counts
    even when its line could not be written before.
  - Every other correction is not co-signed, apart from the effects that the
    last point lists. Under the default limits, released requests then only
    get further than before, or run out of a limit at another step, so that
    the error line differs in the fields that describe the limit and the
    place, and may be an `error-at` line instead of an `error` line or the
    reverse. Under other limits, smaller or larger, they may also lose what
    they had.
  - For every correction, co-signed or not, the release notes state the
    operations, the limit, the direction, and how much more of that limit a
    request may need at most, as a bound or a formula. They also state how
    the affected requests were searched for, and what was not searched. krepi
    gets this text before the release is tagged. If a released request is
    found later to have lost what it had under the default limits, kalyx
    reports it to krepi, and the correction is co-signed then.
  - Another default value of a limit, higher or lower, and another price or
    another formula than a contract of the last released version states are no
    corrections and are co-signed. So is any other change of the result or of
    the line bytes of a released request, such as another value, another fault
    or other bytes in the line of a value or a state. Three things are not
    such a change: the work charged, the charge point at which a cancellation
    or a deadline is observed, and whether the line of a fault fits under the
    context of its request, since its [fallback line](#the-fallback-line) has
    the same bytes. The first constraint, on the 58 lines of
    `vectors/r02.tsv`, holds for a correction too.

A change that changes any of them is co-signed, apart from a correction that
the last constraint leaves without co-signature. An input that a released
version fails, and that a new spelling of the grammar gives a value or
another error, is not either: the grammar only grows.

This contract states the command entry of kalyx: the request that a caller
gives it, with its operand table, and the order in which its parts are
checked; the one dispatch table of the operations, with the index of their
signatures and results; the outcome that it returns, with its answer and
the cause frames of its errors; and the line bytes that it writes for an
outcome, the only output format of the library; how a request is charged
and bounded, its deadline and cancellation, and how its outcome maps to the
states of a job of krepi, the casξ operating system; how argument mode and
line mode write the operand table of a request, and the process exit codes;
the list of the public names of the crate root and the allocation check. It
applies to the module `src/command.rs` with its submodules in
`src/command/`, to `Session` in `src/session.rs` as far as this contract
states it, to `src/main.rs` as far as this contract states the operand table
and the exit codes, to `api/root-names.txt` and to the allocation check in
`checks/allocation/`.
What each operation reads, its steps, its result and the order of its
errors are stated in the contract of its component, which the
[operation index](#the-dispatch-table) links. The
[architecture](../../architecture.md#requests-and-results) places the
component among the components of release 0.1 and states the rules of its
requests and results, and the
[public API conventions](../../conventions/public-api.md) state the rules
that every public interface follows. The limits, the charges, the deadline
and cancellation belong to the [context](../context/contract.md), the
errors, their cause frames and result states to the
[errors and result states](../errors/contract.md), the input syntax to the
[parser](../syntax/contract.md), the terms and the evaluation of `eval` to
the [term core](../terms/contract.md) and the expansion and
differentiation of `expand` and `diff` to the
[polynomials](../polynomials/contract.md). The bytes of the output lines
and the table of value kinds are stated in
[the input syntax and semantics](../../semantics.md#output-lines).

**Status.** Implemented in `src/command.rs` and `src/command/`, with `Session`
in `src/session.rs` and `src/session/`, at tier A1 (tested with a written
contract). The command entry is written anew for kalyx after the design rules
of the architecture, with the earlier implementation as a reference. No code of
it is taken over but the name and the three-outcome match of `step_record` in
`src/command/iterator.rs`; the cases of four of its tests are taken over too,
as the rows of `tests/collection_commands.rs` and `tests/iterator_commands.rs`
in [PORTING](../../../PORTING.md) say. Its first callers are the command-line
program, `src/main.rs`, and the calculator job of krepi, built from a pinned
commit of the library.

The dispatch table holds 108 operations, and its
[index](#the-dispatch-table) gives the roles and the result of each:

- 71 operations read roles of the operand table. 59 of them require at least
  one role; `count-roots`, `fexpr`, `f-refine`, `f-diff`, `f-subs`,
  `session-clear`, `assume`, `assumptions`, `iter-counter`, `iter-product`,
  `rand-stream` and `deps` read only roles that a request may leave out. The other 37 operations read no
  role, so every entry of their table is an unknown role.
- 15 operations return only terms, written as `value` lines, and so does
  `simplify` outside a session. In a session, `simplify` returns a term or, for
  an input that is the
  [name of a stored value](../session/contract.md#bound-names-in-operands), a
  value of another kind. `session-set` returns the value of the operation that
  it runs, and `session-get` the bound value, each a term or a value of another
  kind. `col-elem`, `col-field`, `col-lookup`, `literal`, `decode-value`, `program`
  and `call` return a term or a value of another kind, whichever the value that they
  give is. The other 83 return values of other kinds, written as `answer` lines.
  The value of a request that commits, of whatever kind, is written as a
  `committed` line instead. `factor`, `apart`, `approx`, `program`, `call`,
  `iter-collect` and `iter-step` may also return a state, written as a `state` line,
  and so may `session-set` when it runs one of them. In a session so may every
  operation with an operand that [calls a user
  function](../session/contract.md#calls-in-operands).
- `alg-at`, `contains`, `field-value`, `rel-and`, `rel-or` and `rel-not`
  enter a nested category of [the fallback line](#the-fallback-line), and so
  does `session-set` when it runs one of them.
- `session-set`, `session-get`, `session-vars`, `session-clear`, `assume`,
  `assumptions`, `series-coeff`, `fn` and `call` run only through
  `Session::execute`.

[Current deviations](#current-deviations) states what of this contract the code
does not do yet.

## Scope

- **Included.** The request, with its operation, variable, input, operand
  table, versions and settings; the entries `execute` and
  `Session::execute`, step 2b context-version verification with
  `FaultKind::StaleEnvironment`, the two checks of step 9 before a commit
  (the version, then the session storage pool), and the order of the checks
  of a request; the dispatch table with the signatures of its operations, the
  operation index, and the closed set of session-only and mutating
  operations; the outcome, which
  echoes the versions of its request, reports
  `committed_context_version()` on atomic session commits, and holds its
  answer, state or error, with the entry frame of an error; `serialize`,
  which writes an outcome as one line of one of six kinds (including
  `committed`); the mapping of outcomes to the terminal states of a job,
  the rule for a job of several requests and the fallback step for the
  line of a failed request, with the list of nested categories and the bound
  of the fallback line, and the division of the limits between kalyx and
  the host; how argument mode and line mode write the
  [operand table](#the-operand-table-in-argument-mode-and-line-mode) of a
  request; the [unified exit code table](#unified-exit-codes) of argument
  mode, line mode and the REPL; the list of the public names of the crate
  root with its test; and the allocation check of repeated requests.
- **Excluded, with their owners.**
  - What each operation reads, its steps, its result and the order of its
    errors: the contract of its component, which its row of the
    [operation index](#the-dispatch-table) links, such as the
    [term core](../terms/contract.md#evaluation-of-a-request) for `eval` and
    the
    [polynomials](../polynomials/contract.md#expansion-and-differentiation-of-a-request)
    for `expand` and `diff`.
  - The parsing of arguments, the standard streams, the reading of lines and
    REPL line handling: the command-line program, `src/main.rs`, and the
    standalone REPL executable, which build requests, call `execute` or
    `Session::execute` and `serialize`, and choose their process exit code by
    the [unified exit code table](#unified-exit-codes)
    ([the command-line program](../../semantics.md#the-command-line-program)
    and [its contract](../cli/contract.md)).
  - The operations that the dispatch table does not hold yet, with the roles
    of their signatures and how the text of each role is read: the releases
    that add them.
  - Session binding storage, session-scoped assumptions, user-function
    evaluation, nested commands and the individual session operations: the
    session and program layer, release 0.3 (whose entry signature, step 2b
    context-version check, `StaleEnvironment` fault, step 9 commit checks,
    commit semantics and `committed` output line are governed by this
    contract).
  - Streaming entries with a progress receiver
    ([convention 13](../../conventions/public-api.md#13-request-inputs-and-progress)):
    with their first streaming operation.
  - The job service of krepi: its states and their transitions, its worker,
    its resource scope, which bounds real memory, CPU time and the time of a
    job, the forced stop of a job after a grace period, and the race of
    completion and cancellation, which krepi's Job contract fixes.
  - Reading input text, canonical forms, display text, expansion and
    differentiation: the [parser](../syntax/contract.md), the
    [term core](../terms/contract.md) and the
    [polynomials](../polynomials/contract.md).

## Interface

The module `kalyx::command` holds the component, and the crate root
re-exports `Request`, `Outcome` and `execute`. `Operand`, `Answer`,
`DivremAnswer`, `GcdexAnswer`, `QueryAnswer`, `MultivariatePolynomialAnswer`,
`RealBallAnswer`, `ComplexBallAnswer`, `Settings` and `serialize` are
reached through `kalyx::command` and are not in the crate root. So are the
types `OperationMeta`, `RoleMeta` and `RolePresence` and the functions
`operations` and `operation`, which read the dispatch table; the
[metadata API](../cli/contract.md#read-only-dispatch-table-metadata-api)
states what they give. `CauseFrame`, the record of a cause frame, belongs to
the [errors](../errors/contract.md), whose public items the crate root
re-exports.

- `Request`, a `#[non_exhaustive]` record with `Clone`, `Debug`, `PartialEq`
  and `Eq` and these public fields, built by
  `Request::new(operation, variable, input)` with an empty operand table,
  the versions 0 and the default settings, and changed with
  `with_operand(role, text)`, which appends an entry to the table,
  `with_input_version`, `with_context_version`, `with_settings` and
  `with_settings_version`, each `#[must_use]`:

  | Field | Type | Meaning |
  | --- | --- | --- |
  | `operation` | `String` | the name of the operation, looked up in the dispatch table |
  | `variable` | `String` | the variable of `expand`, `diff`, `divrem`, `gcd`, `gcdex`, `resultant`, `discriminant`, `compose`, `squarefree`, `roots`, `count-roots`, `refine`, `factor`, `apart`, `mdiff`, `f-diff`, `rat-diff`, `f-series`, `alg-root`, `minpoly`, `alg-at`, `at`, `complex-roots`, `complex-root`, `complex-minpoly`, `complex-at`, `ineq`, `rel-and`, `rel-or`, `rel-not`, and `number-field`, and of `session-set` when the operation that it runs reads it; every other operation does not read it |
  | `input` | `String` | the input text, the operand of index 0: a text in the [input syntax](../../semantics.md); for `precision` and `ball`, a number of bits; for `assume`, also `-`, which stands for no facts; or, in a session, the name of a binding, for an operation that takes its [stored value as a whole](../session/contract.md#bound-names-in-operands); `series-coeff` takes only such a name |
  | `operands` | `Vec<Operand>` | the operand table: the entry `operands[k-1]` is the operand of index $k \ge 1$ |
  | `input_version` | `u64` | the version of the input, such as the revision of a cell; echoed |
  | `context_version` | `u64` | the version of the computation context of the input, such as a document or a session; echoed on every outcome; unchecked by stateless `execute`, and verified against `Session::version()` at step 2b by `Session::execute` (failing with `FaultKind::StaleEnvironment` on mismatch) |
  | `settings` | `Settings` | the settings of the request (in release 0.3, `Settings` has no fields and stays an explicit default-only request field) |
  | `settings_version` | `u64` | the version of the settings, such as their revision in a document; echoed (stays an explicit request field in release 0.3) |

- `Operand`, a `#[non_exhaustive]` record with `Clone`, `Debug`,
  `PartialEq` and `Eq`, as `Request` has, and no `Default`, with the public
  fields `role: String` and `text: String`, built by
  `Operand::new(role: &str, text: &str)`. Code outside the library cannot
  write `Request { .. }` or `Operand { .. }`; the `compile_fail`
  documentation tests of both check this (`E0639`).
- `Settings`, a `#[non_exhaustive]` record with no field in this release, with
  `Settings::new()`, `Default`, `Clone`, `Debug`, `PartialEq` and `Eq`. Code
  outside the library cannot write `Settings {}`, so the default is its only
  value; the `compile_fail` documentation test of `Settings` checks this
  (`E0639`).
- `Answer`, a `#[non_exhaustive]` enum with `Clone` and `Debug` and one
  variant for each kind of value that an operation returns: `Answer::Term`
  of a `Term`, `Answer::Divrem` of a `DivremAnswer`, `Answer::Gcdex` of a
  `GcdexAnswer`, `Answer::Squarefree` of a
  `kalyx::algebra::SquarefreeDecomposition`, `Answer::Roots` of a
  `kalyx::real_roots::RealRoots`, `Answer::RootCount` of a
  `kalyx::real_roots::RootCount`, `Answer::FunctionValue` of a
  `kalyx::functions::FunctionValue`, `Answer::Factorization` of a
  `kalyx::algebra::Factorization`, `Answer::PartialFractions` of a
  `kalyx::algebra::PartialFractions`, `Answer::RationalFunction` of a
  `kalyx::algebra::RationalFunction`, `Answer::Query` of a `QueryAnswer`,
  `Answer::MultivariateRing` of a
  `kalyx::multivariate::MultivariateRing<Rationals>`,
  `Answer::MultivariatePolynomial` of a `MultivariatePolynomialAnswer`,
  `Answer::MultivariateDivision` of a
  `kalyx::algebra::MultivariateDivision`,
  `Answer::MultivariateFactorization` of a
  `kalyx::algebra::MultivariateFactorization`, `Answer::Series` of a
  `kalyx::functions::SeriesExpansion`, `Answer::RealAlgebraic` of a
  `kalyx::real_roots::RealAlgebraic`, `Answer::ComplexAlgebraic` of a
  `kalyx::real_roots::ComplexAlgebraic`, `Answer::ComplexRoots` of a
  `kalyx::real_roots::ComplexRoots`, `Answer::RealSet` of a
  `kalyx::real_sets::RealSet`, `Answer::RealRelation` of a
  `kalyx::real_sets::RealRelation`, `Answer::NumberField` of a
  `kalyx::coefficient::NumberField`, `Answer::FieldElement` of a
  `kalyx::real_roots::FieldElement`, `Answer::Precision` of a
  `kalyx::numerical::Precision`, `Answer::RealBall` of a `RealBallAnswer`,
  `Answer::ComplexBall` of a `ComplexBallAnswer`, `Answer::RoundedReal` of
  a `kalyx::numerical::RoundedReal`, `Answer::List` of a
  `kalyx::value::Value` of the kind `list`, `Answer::AssumptionScope` of a
  `kalyx::assumptions::Assumptions`, `Answer::Truth` of a `kalyx::Truth`,
  `Answer::Text` of a `kalyx::value::Value` of the kind `text`, `Answer::Tuple`
  of a `kalyx::value::Value` of the kind `tuple`, `Answer::Record` of a
  `kalyx::value::Value` of the kind `record`, `Answer::Map` of a
  `kalyx::value::Value` of the kind `map`, `Answer::Iterator` of a
  `kalyx::value::Value` of the kind `iterator`, `Answer::UserFunction` of a
  `kalyx::value::Value` of the kind `user-function`, `Answer::Program` of a
  `kalyx::value::Value` of the kind `program`, `Answer::Evidence` of a
  `kalyx::Evidence`, `Answer::Binary64Value` of a `kalyx::value::Binary64Value`,
  `Answer::RandomStream` of a `kalyx::random::RandomStream`, and
  `Answer::Polynomial` of a `kalyx::value::ErasedPolynomial`.
- `QueryAnswer`, with private fields (`compile_fail,E0451`), `Clone` and
  `Debug`, built only by `execute` or `Session::execute` (`ask`, `f-ask`,
  `complex-equal`, and `contains`),
  carrying the `Truth` and `Evidence` pair (`evidence.truth() == truth`),
  optional domain condition (`None` for `ask`, `complex-equal`, and `contains`,
  `Some(&Term)` for `f-ask`, where the
  [contract of `f-ask`](../functions/contract.md#f-ask) says what it holds), and
  `Assumptions` scope, with zero-charge accessors `truth()`,
  `evidence()`, `condition()`, and `scope()`, plus
  `format_display(&self, context: &mut Context) -> Result<String>`.
- `MultivariatePolynomialAnswer`, with private fields (`compile_fail,E0451`),
  `Clone` and `Debug` (no `PartialEq`, `Eq`, `Ord`, or `Hash`), built only by
  `execute` or `Session::execute` (`mpoly`, `mgcd`, `msubs`, and `mdiff`),
  pairing a
  `kalyx::multivariate::MultivariateRing<Rationals>` with its
  `kalyx::multivariate::MultivariatePolynomial<Rationals>`, with zero-charge
  accessors `ring()` and `polynomial()`, plus
  `format_display(&self, context: &mut Context) -> Result<String>`.
- `Outcome`, with private fields, built only by `execute` and
  `Session::execute` (including `Session::define`, which delegates to
  `Session::execute` for `session-set` and produces an identical `Outcome`),
  with the zero-charge accessors `input_version()`, `context_version()`,
  `settings_version()`, `committed_context_version() -> Option<u64>`,
  `result()`, which returns `&Result<Settled<Answer>>`, and
  `into_result()`; `Clone` and `Debug`, and `#[must_use]`.
  `committed_context_version()` returns `Some(new_version)` (always
  `request.context_version + 1`) if and only if a mutating request executed
  through `Session::execute` (including `Session::define`) ended in
  `Ok(Settled::Value(_))` and committed atomically; it returns `None` for
  every stateless `execute` request, every read-only session request, every
  mutating session request settling to `Ok(Settled::State(_))` (which does
  not commit, leaves session bindings, assumptions and version unchanged,
  and writes a standard 5-field `state` line), and every `Err(_)` outcome.
- `execute(request: &Request, context: &mut Context) -> Outcome`.
- `serialize(outcome: &Outcome, context: &mut Context) -> Result<Vec<u8>>`.
- `kalyx::session::Session`, built by `Session::new()` with version `0` and
  no bindings, with `Session::version(&self) -> u64` (zero charge),
  `Session::execute(&mut self, request: &Request, context: &mut Context) -> Outcome`,
  `Session::define(&mut self, name: &str, request: &Request, context: &mut Context) -> Outcome`
  (gives the outcome of `Session::execute` on the `session-set` request
  that binds `name` to the result of `request`, carrying the operation,
  variable, input, operands, versions and settings of `request`), and four
  typed non-`Outcome` methods:
  - `Session::get(&self, name: &str, expected_version: u64, context: &mut Context) -> Result<Option<kalyx::value::Value>>`,
  - `Session::list_names(&self, expected_version: u64, context: &mut Context) -> Result<Vec<String>>`,
  - `Session::remove(&mut self, name: &str, expected_version: u64, context: &mut Context) -> Result<bool>`, and
  - `Session::clear(&mut self, expected_version: u64, context: &mut Context) -> Result<usize>`.

  None of these four methods produces an `Outcome` or an output line; each
  first charges one work unit (polling cancellation and the deadline first)
  and checks `expected_version == self.version()`, failing with
  `Fault(StaleEnvironment)` (without a span or cause frame, with a fixed
  message that holds no version numbers, leaving the session unchanged) on
  mismatch. `remove` and `clear` commit as `session-clear` does: on success
  each advances the version by one; on failure, or on a session whose
  version is `u64::MAX`, each leaves the session unchanged (the latter with
  `Fault(Internal)`). Of the two checks of step 9 they make only that of the
  version, so they work on a session of any size. `get` and `list_names` never
  commit, and check the storage of what they give back alone. The
  [value model](../value/contract.md#extensible-value-kind-registry) defines the
  `Value` that `get` gives back. Every method of
  `Session` that charges takes `context: &mut Context` last, and none
  creates a context. In step 9, a mutating request that ends step 8 in
  `Ok(Settled::Value(_))` on a session whose version is `u64::MAX` fails
  with `Fault(Internal)` before commit, without a span and without a cause
  frame, and leaves the session unchanged.

`execute` and `Session::execute` return an `Outcome` and not a `Result`, so
that the versions of a request come back with every result and every error;
the outcome holds the `Result<Settled<Answer>>` of
[convention 2](../../conventions/public-api.md#2-errors-separate-from-result-states).
`execute`, `Session::execute`, `serialize` and every charging method of
`Session` take the context last
([convention 1](../../conventions/public-api.md#1-request-context-last)), and
none creates one. The component uses public interfaces of the other
components, such as `parse`, `PolynomialRing` over `Rationals`, the
accessors and `display` of `Term`, `charge` and `charge_output` of the
context, the accessors `limits()` and `output_used()` of the context and
`Limits::get`, which the estimate of the size of a line reads, and the
accessors of `Error` and `LimitExceeded`. It also uses crate-internal ones,
such as `CauseFrame::new` and `Error::with_outer_frame` of the errors, which
build and add the entry frame of an error, the check of the context for an
amount that may not fit in a `u64`, which checks the byte sum of the
operands, `read_tree` of the syntax, `check_name` of the terms and
`format_multivariate_ring` of the algebra.

## Rules

### The request and its order

A request names its operands by index: 0 is `input`, and an index
$k \ge 1$ is the entry `operands[k-1]` of the operand table. Each operation
declares its signature in the contract of its component: the roles of the
table that it reads, whether each is required, optional with a stated
default or repeatable, and how its text is
[read](../cli/contract.md#read-only-dispatch-table-metadata-api): with a start
symbol of the input syntax, or by the command entry itself.
`operation` and `variable` stay typed fields. `execute` and
`Session::execute` check a request in this fixed order and stop at the
first failure or state, which the outcome holds:

1. **Settings.** Settings other than the default fail with
   `Fault(Unsupported)`, without a span and before any charge. The check
   compares the whole record with its default, so a setting that a later
   release adds is checked without a change of the entry; a value that a
   release supports is accepted from that release on.
2. **Operation.** The name is looked up in the dispatch table, byte for byte:
   no trimming, no case folding and no prefix match. A name that the table
   does not hold, the empty name included, or, for `execute`, the name of a
   session-only operation, fails with `Fault(Unsupported)`, without a span
   and before any charge. The message of a session-only operation rejected
   through `execute` is a fixed text that does not name the operation. An
   unknown operation never falls back to another operation.

   **2b. Session context version (`Session::execute` only).** The entry
   charges one work unit (polling cancellation and the deadline first),
   then checks `request.context_version == session.version()`. Every
   failure of that charge (`Cancelled`, `DeadlineExceeded`, or
   `ResourceLimit` naming `max_work`) is reported before
   `StaleEnvironment` and leaves the session unchanged. A mismatch fails
   with `Fault(StaleEnvironment)`, without a span and without a cause
   frame, with a fixed message that holds no version numbers, and leaves
   the session bindings, assumptions and version unchanged
   (`committed_context_version() == None`). Stateless `execute` skips
   step 2b.
3. **The operand table**, entry by entry in the order of the table: each
   entry first charges one work unit, then its role is looked up in the
   signature. A role that the signature does not read fails with
   `Fault(Unsupported)`, and a second entry of a role that is not
   repeatable with `Fault(Syntax)`; both have no span, and their location
   is the index of the entry, written in an `error-at` line. The table of
   `session-set` also holds the roles of the operation that its entry
   `operation` names. That name is looked up when its entry is reached: a
   name that `session-set` does not run fails with `Fault(Unsupported)` at
   the index of the entry, and an entry before it with a role other than
   `name` and `operation` is charged in its place and judged only then, as
   [its contract](../session/contract.md#roles-of-the-implemented-operations)
   states.
4. **The required roles** of the table in the signature, not `input`, one
   by one in the order of the signature: each first charges one work unit,
   then the table must hold it. A required role that the table does not
   hold fails with `Fault(Syntax)`, without a span and without a location,
   and its message names the role of the signature. An operation without a
   required role, such as `eval`, charges nothing in this step. For
   `session-set` the order is `name`, `operation`, then the required roles
   of the operation that it runs, so a table that holds `name` and no
   `operation` fails for the missing `operation`, whatever the entries are
   that step 3 left unjudged. An empty `input` is not checked here: an
   operation that reads `input` reports it in step 7, as in release 0.1,
   with the empty span at the end of the input.
5. **The variable**, for an operation that reads it, as in release 0.1:
   first checked by the rule of symbol names, which charges nothing, then
   charged one unit and one for each of its bytes, by the ring or, in an
   operation that builds no ring in the variable, such as `f-diff`, by the
   operation.
6. **The byte sum.** When the operand table is not empty, the entry checks
   the byte sum of every text operand, `input` and each entry of the table,
   against `max_input_bytes`. The check is not a charge point. A sum beyond
   the limit fails with `ResourceLimit` naming `Field(max_input_bytes)`,
   with the span `-`, without a location and with the amount
   `Required(sum)`. The sum is added with checked addition, not saturating
   addition: a sum beyond `u64::MAX` is reported as `Bound(u64::MAX)` and
   fails under every value of `max_input_bytes`, `u64::MAX` included, as the
   context reports every amount beyond a `u64`. With an empty table the
   entry does not take this step: what reads `input`, the parser or the
   operation, checks it before it reads it, as in release 0.1, with an error
   that is field for field that of
   release 0.1, the span of the whole source and `Required(length)`, at the
   same time, so `expand` and `diff` charge their ring before the bytes of
   the input are checked. With an empty table, nothing checks the length of
   the input of an operation that does not read it, such as `session-clear`
   without `name`.
7. **The operands** are read, `input` first and then the roles in the order
   of the signature, unless the operation takes another order, as
   [the order of reading](#the-order-of-reading) states; an error carries
   the index of its operand. This step ends in a state only where a call of a
   user function [in an operand](../session/contract.md#calls-in-operands) does.
8. **The operation itself.** Some operations take a part of this step before
   they have read every operand, as that section states.
9. **Commit (`Session::execute`, mutating operations only).** After step 8
   ends in `Ok(Settled::Value(_))` (an `Err(_)` or `Ok(Settled::State(_))`
   from step 7 or step 8 returns directly without entering step 9 and leaves
   the session unchanged), the entry runs two pre-commit checks in fixed order,
   neither of which is a charge point and either of which leaves the session
   bindings, assumptions and version unchanged on failure
   (`committed_context_version() == None`): first, **version overflow** --
   if `session.version() == u64::MAX`, the request fails with
   `Fault(Internal)`, without a span and without a cause frame; second,
   **session storage pool** -- the entry checks the post-commit retained
   nodes and logical storage bytes of the session's bindings and
   session-scoped assumptions against `max_nodes` and `max_storage_bytes`
   with `check_storage` at scope `Value` (failing with `ResourceLimit`
   naming `Field(max_nodes)` or `Field(max_storage_bytes)` at scope `Value`,
   without a span and without a cause frame, on excess). If both checks
   pass, the entry commits the new bindings or assumptions atomically,
   advances `session.version()` by one and sets
   `committed_context_version()` to `Some(request.context_version + 1)`.

An operation without an operand never falls back to another operation, and
an entry of a role that the signature does not read is always an unknown
role. A request run through `execute` with an empty operand table whose
signature has no required role of the table, every case of
`vectors/r02.tsv` and every request of the three operations of release 0.1
among them, takes the steps of release 0.1 in their order with their
charges, except that since release 0.2 the parser also charges a token that
release 0.1 does not have, such as `=`, that a session-only operation fails at
step 2, and that any other operation that reads neither the variable nor
`input` goes from step 2 to step 8. Whether the whole work of
such a request is that of release 0.1 once the parser looks up a table of
calls is not part of this rule: work is not compared across releases, and
the replay of the answer vectors does not compare it; what a changed charge
does to the outcome of a released request is stated under
[Changes without co-signature](#command-entry).

The settings, the operation and the variable are request fields, not text of
an operand, so their errors have no span. The entry reads the operation name
at most up to the length of the longest name of the table, and a role at
most up to the length of the longest role of the signature, so both checks
are bounded whatever the length of the name.

### A missing operand

- **Empty input.** An input that is empty or holds only whitespace has no
  operand. It fails with `Fault(Syntax)` and the empty span at the end of
  the input, for every operation that reads `input`, whose reader finds the
  end of the input where an operand starts. A failure of an earlier step,
  such as that of a malformed variable, comes first, and so does a failure
  of what the operation reads or checks before `input` in step 7, such as
  `variables` of `mpoly` or, for `mdiff`, a variable that is not in its
  ring. An operation that does not read `input`, such as `poly-ring`, whose
  row in the [operation index](#the-dispatch-table) says so, ignores the
  text of the field, so an empty one is no error; when the operand table is
  not empty, the byte sum of step 6 still counts the bytes of that text.
  `session-set` reads `input` only when the operation that it runs reads it,
  and otherwise ignores it too.
- **A required role.** A required role of the table that the table does not
  hold fails at step 4, with `Fault(Syntax)`, without a span and without a
  location.
- **Other cases.** An operand that the parser reads and that is incomplete,
  such as `1 +`, `(1` or, where the start symbol has no tuples, `()`, fails
  with `Fault(Syntax)` by the rules of the parser, with the span of the token
  where an operand is missing or the empty span at the end. Where the start
  symbol has string literals, one that lacks only its closing quote fails with
  `Fault(Syntax)` and the span from its opening quote to the end. An empty
  operation name is an unknown operation,
  and an empty variable of `expand` or `diff` fails as a malformed variable;
  `eval` does not read the variable, so an empty one changes nothing.
- **No fallback.** The operation and its operands are separate fields of the
  request, so an operation without an operand never becomes an operand
  itself, a missing operand never falls back to another operation, and an
  unknown operation never falls back to another operation. This corrects a
  [defect](#defects-of-the-earlier-implementation) of the earlier
  implementation.

### The order of reading

Step 7 reads `input`, the operand 0, and then the roles of the table in the
order of the signature, and step 8 follows. The order decides which error a
request with several errors has, and whether an error or the state of a call
[in an operand](../session/contract.md#calls-in-operands) comes first.
These operations take another order, and
`session-set` takes steps 5 to 8 in the order of the operation that it runs:

- **The name of a binding.** `session-set`, `session-get` and
  `session-clear` check the text of `name` at the start of step 7, before
  any operand is read, as
  [their contract](../session/contract.md#roles-of-the-implemented-operations)
  states.
- **The ring before the input.** `mpoly`, `mdiv`, `mgcd`, `mfactor`,
  `mp-at`, `msubs` and `mdiff` read `variables` and `monomial_order` and
  build the ring before they read `input`, and `mdiff` then looks for its
  variable in the ring, also before `input`, as
  [their contract](../algebra/contract.md#command-entry-operations) states.
- **A part of step 8 before the next operand.** `mdiv`, `mgcd`, `mp-at` and
  `msubs` expand `input` in the ring before they read the operands after it,
  as that contract states, and `rel-and` and `rel-or` solve the condition of
  `input`, or take the stored relation that it names, before they read
  `right`, as the contract of
  [real sets](../real-sets/contract.md#command-interface) states. So `mgcd`
  of `sin(x)` with `right` of `(1` fails with `NotPolynomial` at the operand
  0, and `gcd` of the same two operands with `Syntax` at the operand 1.
- **A check of an operand before the next operand.** These operations check
  an operand further as soon as they have read it, as listed here, and check
  the rest of its value in step 8, with an error at the operand 0:
  - `mdiv` expands each `divisor` in the ring, `mp-at` checks that each
    `value` is a number, and `msubs` checks that the name of each `binding`
    is in the ring and expands its expression there.
  - `f-series` checks that `center` has no free symbol, and `f-diff` and
    `f-series` check that `order` is a nonnegative integer within its limit.
  - `approx` checks the whole of `precision`, its limits included, or, of a
    stored precision, `bits + max_guard_bits` against `max_integer_bits`
    again. It builds each ball in a `binding`: the end points are numbers, the
    lower one is not above the upper one, and rounding them to the bits of
    `precision` stays within the limits, such as `max_integer_bits`. An
    expression in a `binding` is built as it is read, so `x = 1/0` fails at
    the operand of that `binding`; whether its symbols have values waits for
    step 8.
  - `round` checks that `input` is a number, and `precision` and `ball` that
    each tolerance and each bound is one. They leave to step 8 whether
    `bits`, which they read as a `u32`, is positive and within
    `max_integer_bits`, whether `initial_guard_bits` is above
    `max_guard_bits`, whether a tolerance is negative and whether a lower
    bound is above its upper one.

  So `precision` of `0` with `rounding` of `bad` fails with `Syntax` at the
  operand 1, and with `rounding` of `nearest` with `OutsideDomain` at the
  operand 0, but `approx` of `1` with `precision` of `0` and `scope` of
  `bad` fails with `OutsideDomain` at the operand 1.
- **The value of the input after the roles.** `fexpr`, `f-refine`, `f-ask`,
  `f-diff`, `f-series`, `f-subs` and `approx` read `input` in its place only
  as a syntax tree, and build its value in step 8. So an error of that
  value, such as a division by zero, and the state of a call in it come after
  the errors of the roles:
  `fexpr` of `0^(-1)` with `scope` of `x: foo` fails with `Syntax` at the
  operand 1, and without `scope` with `DivisionByZero` at the operand 0.
- **The optional roles together.** `precision` and `ball` check, after they
  read `input` and before they read a role, that the optional roles of the
  request are one of the sets that
  [their contract](../numerical/contract.md#command-interface) allows.
  Another set fails with `Fault(Syntax)`, without a span and without a
  location, as a missing role does.
- **Conditions of a nested category.** `rel-and`, `rel-or` and `rel-not`
  read each condition inside `ineq`, so an error of the reading has the
  frame of that category, as [the fallback line](#the-fallback-line) states.
- **A symbol without a binding.** An operand that is read with
  `literal_input`, and whose whole text is one symbol without a binding, fails
  with `Fault(UnknownSymbol)`, without a span, as soon as it is read. An
  operand that takes every value, such as those of `literal` and `col-equal`,
  takes the symbol instead. `execute` has no session, so no symbol has a
  binding there. So `col-concat` of `missing` with `right` of `1 +` fails with
  `UnknownSymbol` at the operand 0, and `col-equal` of the same two operands
  with `Syntax` at the operand 1.

When an operation that a later release adds takes another order, the
contract of its component states it.

### The dispatch table

The table names each operation once, by its name, and a `match` on the
operation that the name gives runs it. An operation is registered only by
its name in this one table: no other place of the library registers an
operation, every lookup by a name, that of `kalyx::command::operation`
included, reads this table or the metadata built from it, and no request
reaches an operation that the table does not hold. The
[syntax contract](../syntax/contract.md#commands-that-a-program-may-run) also
lists operations by name: the commands that a program may run. That list states
how a program writes their operands, and it registers nothing: a program runs
the operation that this table holds under the same name, and a command without
one cannot run. The message of an unknown
operation lists the operations of the table. The operation index below has
one row for each operation of the table, in its order: the name, the
contract of its component, its signature, which gives its roles and so its
number of operands, the `Answer` that it returns and the version
in which it first appears. What the operation reads, its steps, its result
and the order of its errors are stated in the contract that the row links,
and the test `the_dispatch_table_holds_all_operations` in
`src/command/tests.rs` checks that the names of the index and of the
message of an unknown operation are those of the table.

| Operation | Contract | Signature | Result | Since |
| --- | --- | --- | --- | --- |
| `eval` | [term core](../terms/contract.md#evaluation-of-a-request) | roles of the table: none; `input`, required, read with the start symbol `input` | `Answer::Term` | `v0.1.0` |
| `expand` | [polynomials](../polynomials/contract.md#expansion-and-differentiation-of-a-request) | roles of the table: none; `input`, required, read with the start symbol `input`; the typed field `variable` | `Answer::Term` | `v0.1.0` |
| `diff` | [polynomials](../polynomials/contract.md#expansion-and-differentiation-of-a-request) | roles of the table: none; `input`, required, read with the start symbol `input`; the typed field `variable` | `Answer::Term` | `v0.1.0` |
| `divrem` | [rational univariate algebra](../algebra/contract.md#alg-r01) | role `divisor`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::Divrem` | `v0.2.0` |
| `gcd` | [rational univariate algebra](../algebra/contract.md#alg-r02) | role `right`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::Term` | `v0.2.0` |
| `gcdex` | [rational univariate algebra](../algebra/contract.md#alg-r03) | role `right`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::Gcdex` | `v0.2.0` |
| `resultant` | [rational univariate algebra](../algebra/contract.md#alg-r04) | role `right`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::Term` | `v0.2.0` |
| `discriminant` | [rational univariate algebra](../algebra/contract.md#alg-r05) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::Term` | `v0.2.0` |
| `compose` | [rational univariate algebra](../algebra/contract.md#alg-r06) | role `inner`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::Term` | `v0.2.0` |
| `squarefree` | [rational univariate algebra](../algebra/contract.md#alg-r07) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::Squarefree` | `v0.2.0` |
| `roots` | [real root isolation](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::Roots` | `v0.2.0` |
| `count-roots` | [real root isolation](../real-roots/contract.md#command-interface) | roles `lower` and `upper`, optional (defaulting to unbounded), read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::RootCount` | `v0.2.0` |
| `refine` | [real root isolation](../real-roots/contract.md#command-interface) | role `width`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::Roots` | `v0.2.0` |
| `fexpr` | [function values](../functions/contract.md#command-interface) | role `scope`, optional (defaulting to the empty scope, and in a session to the assumptions of the session), read with `scope_input`; `input`, required, read with `input` | `Answer::FunctionValue` | `v0.2.0` |
| `simplify` | [function values](../functions/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input` | `Answer::Term`; in a session, for an input that is the name of a stored value, also the `Answer` of that value | `v0.2.0` |
| `factor` | [rational univariate algebra](../algebra/contract.md#alg-r08) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::Factorization` | `v0.2.0` |
| `apart` | [rational univariate algebra](../algebra/contract.md#alg-r10) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::PartialFractions` | `v0.2.0` |
| `f-refine` | [function values](../functions/contract.md#command-interface) | role `scope`, optional (defaulting to the empty scope, and in a session to the assumptions of the session), read with `scope_input`; `input`, required, read with `input` | `Answer::FunctionValue` | `v0.2.0` |
| `ask` | [function values](../functions/contract.md#command-interface) | role `property`, required, read as a `Property` keyword; role `scope`, optional (defaulting to the empty scope, and in a session to the assumptions of the session), read with `scope_input`; `input`, required, read with `input` | `Answer::Query` | `v0.2.0` |
| `f-ask` | [function values](../functions/contract.md#command-interface) | role `property`, required, read as a `Property` keyword; role `scope`, optional (defaulting to the empty scope, and in a session to the assumptions of the session), read with `scope_input`; `input`, required, read with `input` | `Answer::Query` | `v0.2.0` |
| `poly-ring` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles `variables` (comma-separated symbol names) and `monomial_order` (`lex`, `grlex`, or `grevlex`), required; `input` and `variable` ignored | `Answer::MultivariateRing` | `v0.2.0` |
| `mpoly` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles `variables` and `monomial_order`, required; `input`, required, read with `input` | `Answer::MultivariatePolynomial` | `v0.2.0` |
| `mdiv` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles `variables` and `monomial_order`, required; role `divisor`, repeatable, read with `input`; `input`, required, read with `input` | `Answer::MultivariateDivision` | `v0.2.0` |
| `mgcd` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles `variables`, `monomial_order`, and `right` (read with `input`), required; `input`, required, read with `input` | `Answer::MultivariatePolynomial` | `v0.2.0` |
| `mfactor` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles `variables` and `monomial_order`, required; `input`, required, read with `input` | `Answer::MultivariateFactorization` | `v0.2.0` |
| `mp-at` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles `variables` and `monomial_order`, required; role `value`, repeatable, read with `input`; `input`, required, read with `input` | `Answer::Term` | `v0.2.0` |
| `msubs` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles `variables` and `monomial_order`, required; role `binding`, repeatable (`name = expr`); `input`, required, read with `input` | `Answer::MultivariatePolynomial` | `v0.2.0` |
| `mdiff` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles `variables` and `monomial_order`, required; `input`, required, read with `input`; the typed field `variable` | `Answer::MultivariatePolynomial` | `v0.2.0` |
| `f-diff` | [function values](../functions/contract.md#command-interface) | role `scope`, optional (defaulting to the empty scope, and in a session to the assumptions of the session), read with `scope_input`; role `order`, optional (defaulting to `1`), read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::FunctionValue` | `v0.2.0` |
| `rat-diff` | [rational polynomial algebra](../algebra/contract.md#command-entry-operations) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::RationalFunction` | `v0.2.0` |
| `f-series` | [function values](../functions/contract.md#command-interface) | role `scope`, optional (defaulting to the empty scope, and in a session to the assumptions of the session), read with `scope_input`; role `center`, required, read with `input`; role `order`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::Series` | `v0.2.0` |
| `alg` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input` | `Answer::RealAlgebraic` | `v0.2.0` |
| `alg-root` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | role `index`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::RealAlgebraic` | `v0.2.0` |
| `radical` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | role `degree`, required, read with `input`; `input`, required, read with `input` | `Answer::RealAlgebraic` | `v0.2.0` |
| `alg-compare` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | role `right`, required, read with `input`; `input`, required, read with `input` | `Answer::Term` | `v0.2.0` |
| `minpoly` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::Term` | `v0.2.0` |
| `alg-at` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | role `point`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::RealAlgebraic` | `v0.2.0` |
| `f-subs` | [function values](../functions/contract.md#command-interface) | role `scope`, optional (defaulting to the empty scope, and in a session to the assumptions of the session), read with `scope_input`; role `binding`, repeatable (`0+`, `name = expr`); `input`, required, read with `input` | `Answer::FunctionValue` | `v0.2.0` |
| `subs` | [function values](../functions/contract.md#command-interface) | role `binding`, required repeatable (`>= 1`, `name = expr`); `input`, required, read with `input` | `Answer::Term` | `v0.2.0` |
| `at` | [function values](../functions/contract.md#command-interface) | role `point`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::Term` | `v0.2.0` |
| `complex` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input` | `Answer::ComplexAlgebraic` | `v0.2.0` |
| `complex-roots` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::ComplexRoots` | `v0.2.0` |
| `complex-root` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | role `index`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::ComplexAlgebraic` | `v0.2.0` |
| `conjugate` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input` | `Answer::ComplexAlgebraic` | `v0.2.0` |
| `norm2` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input` | `Answer::RealAlgebraic` | `v0.2.0` |
| `principal-root` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | role `degree`, required, read with `input`; `input`, required, read with `input` | `Answer::ComplexAlgebraic` | `v0.2.0` |
| `complex-minpoly` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input`; the typed field `variable` | `Answer::Term` | `v0.2.0` |
| `complex-at` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | role `point`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::ComplexAlgebraic` | `v0.2.0` |
| `complex-equal` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | role `right`, required, read with `input`; `input`, required, read with `input` | `Answer::Query` | `v0.2.0` |
| `complex-real` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input` | `Answer::RealAlgebraic` | `v0.2.0` |
| `complex-imag` | [real root isolation and algebraic numbers](../real-roots/contract.md#command-interface) | roles of the table: none; `input`, required, read with `input` | `Answer::RealAlgebraic` | `v0.2.0` |
| `ineq` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | roles of the table: none; `input`, required, read with `condition_input`; the typed field `variable` | `Answer::RealRelation` | `v0.2.0` |
| `interval` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | roles of the table: none; `input`, required, read with `set_input` | `Answer::RealSet` | `v0.2.0` |
| `set` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | roles of the table: none; `input`, required, read with `set_input` | `Answer::RealSet` | `v0.2.0` |
| `set-union` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | role `right`, required, read with `set_input`; `input`, required, read with `set_input` | `Answer::RealSet` | `v0.2.0` |
| `set-intersect` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | role `right`, required, read with `set_input`; `input`, required, read with `set_input` | `Answer::RealSet` | `v0.2.0` |
| `set-difference` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | role `right`, required, read with `set_input`; `input`, required, read with `set_input` | `Answer::RealSet` | `v0.2.0` |
| `set-complement` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | roles of the table: none; `input`, required, read with `set_input` | `Answer::RealSet` | `v0.2.0` |
| `contains` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | role `point`, required, read with `input`; `input`, required, read with `set_input` | `Answer::Query` | `v0.2.0` |
| `rel-and` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | role `right`, required, read with `condition_input`; `input`, required, read with `condition_input`; the typed field `variable` | `Answer::RealRelation` | `v0.2.0` |
| `rel-or` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | role `right`, required, read with `condition_input`; `input`, required, read with `condition_input`; the typed field `variable` | `Answer::RealRelation` | `v0.2.0` |
| `rel-not` | [real sets and univariate rational inequalities](../real-sets/contract.md#command-interface) | roles of the table: none; `input`, required, read with `condition_input`; the typed field `variable` | `Answer::RealRelation` | `v0.2.0` |
| `number-field` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | role `embedding`, required, read with `input`; `input`, required, read with `input`; the typed field `variable` | `Answer::NumberField` | `v0.2.0` |
| `field-element` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | role `field`, required, read with `field_input`; `input`, required, read with `input` | `Answer::FieldElement` | `v0.2.0` |
| `field-value` | [real root isolation and real algebraic numbers](../real-roots/contract.md#command-interface) | role `field`, required, read with `field_input`; `input`, required, read with `input` | `Answer::ComplexAlgebraic` | `v0.2.0` |
| `precision` | [numerical kernel and evaluation framework](../numerical/contract.md#command-interface) | role `rounding`, required (`nearest`, `down`, `up`, `zero`, or `away`); optional paired roles `abs_tolerance` and `rel_tolerance` (read with `input`), `initial_guard_bits` and `max_guard_bits`, and `max_iterations` (arities 2, 4, 6, 7); `input`, required (`bits`) | `Answer::Precision` | `v0.3.0` |
| `ball` | [numerical kernel and evaluation framework](../numerical/contract.md#command-interface) | roles `real_lower` and `real_upper`, required, read with `input`; optional paired roles `imag_lower` and `imag_upper`, read with `input` (arities 3, 5); `input`, required (`bits`) | `Answer::RealBall` or `Answer::ComplexBall` | `v0.3.0` |
| `round` | [numerical kernel and evaluation framework](../numerical/contract.md#command-interface) | role `bits`, required; role `rounding`, required (`nearest`, `down`, `up`, `zero`, or `away`); `input`, required, read with `input` (arity 3) | `Answer::RoundedReal` | `v0.3.0` |
| `approx` | [numerical kernel and evaluation framework](../numerical/contract.md#command-interface) | role `precision`, required (`bits` or `precision` display grammar); role `scope`, required (`-` or `scope_input`, in a session merged with the assumptions of the session); role `binding`, repeatable (`NAME = EXPR` or ball literal); `input`, required, read with `input` (arity >= 3) | `Answer::RealBall`, `Answer::ComplexBall`, or `Settled::State` | `v0.3.0` |
| `session-set` | [session environment](../session/contract.md#session-operations-in-the-single-dispatch-table) | role `name`, required, a symbol name; role `operation`, required, the name of an operation that needs no session, or of one that needs a session, commits nothing and has no role `name` or `operation`; the roles of that operation; `input`, required, read as that operation reads it, and ignored when that operation does not read it; the typed field `variable`, for an operation that reads it; `session only`, `mutating` | the result of the operation that it runs, an `Answer` or `Settled::State` | `v0.3.0` |
| `session-get` | [session environment](../session/contract.md#session-operations-in-the-single-dispatch-table) | role `name`, required, a symbol name; `session only` | the `Answer` of the bound value | `v0.3.0` |
| `session-vars` | [session environment](../session/contract.md#session-operations-in-the-single-dispatch-table) | roles of the table: none; `session only` | `Answer::List` | `v0.3.0` |
| `session-clear` | [session environment](../session/contract.md#session-operations-in-the-single-dispatch-table) | role `name`, optional, a symbol name; `session only`, `mutating` | `Answer::Term` | `v0.3.0` |
| `assume` | [session environment](../session/contract.md#session-operations-in-the-single-dispatch-table) | role `mode`, optional (`merge` or `replace`, defaulting to `merge`); `input`, required, read with `scope_input`, or `-` for no facts, or the name of a bound scope; `session only`, `mutating` | `Answer::AssumptionScope` | `v0.3.0` |
| `assumptions` | [session environment](../session/contract.md#session-operations-in-the-single-dispatch-table) | role `scope`, repeatable (`0+`), read with `scope_input`, or `-` for no facts, or the name of a bound scope; `session only` | `Answer::AssumptionScope` | `v0.3.0` |
| `series-coeff` | [session environment](../session/contract.md#session-operations-in-the-single-dispatch-table) | role `power`, required, read with `input`; `input`, required, the name of a bound series; `session only` | `Answer::FunctionValue` | `v0.3.0` |
| `col-len` | [value model](../value/contract.md#collection-commands) | roles of the table: none; `input`, required, read with `literal_input` | `Answer::Term` | `v0.3.0` |
| `col-elem` | [value model](../value/contract.md#collection-commands) | role `position`, required, read with `literal_input`; `input`, required, read with `literal_input` | the `Answer` of the element | `v0.3.0` |
| `col-slice` | [value model](../value/contract.md#collection-commands) | roles `start` and `end`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Text`, `Answer::List`, or `Answer::Tuple` | `v0.3.0` |
| `col-concat` | [value model](../value/contract.md#collection-commands) | role `right`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Text`, `Answer::List`, or `Answer::Tuple` | `v0.3.0` |
| `col-equal` | [value model](../value/contract.md#collection-commands) | role `right`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Truth` | `v0.3.0` |
| `col-field` | [value model](../value/contract.md#collection-commands) | role `field`, required, read as an `identifier`; `input`, required, read with `literal_input` | the `Answer` of the field value | `v0.3.0` |
| `col-lookup` | [value model](../value/contract.md#collection-commands) | role `key`, required, read with `literal_input`; `input`, required, read with `literal_input` | the `Answer` of the entry value | `v0.3.0` |
| `col-contains` | [value model](../value/contract.md#collection-commands) | role `key`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Truth` | `v0.3.0` |
| `literal` | [value model](../value/contract.md#collection-commands) | roles of the table: none; `input`, required, read with `literal_input` | the `Answer` of the value | `v0.3.0` |
| `iter-range` | [value model](../value/contract.md#iterator-commands) | role `end`, required, read with `literal_input`; role `step`, optional (defaulting to `1`), read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-counter` | [value model](../value/contract.md#iterator-commands) | role `step`, optional (defaulting to `1`), read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-repeat` | [value model](../value/contract.md#iterator-commands) | roles of the table: none; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-list` | [value model](../value/contract.md#iterator-commands) | roles of the table: none; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-map` | [value model](../value/contract.md#iterator-commands) | role `function`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-filter` | [value model](../value/contract.md#iterator-commands) | role `function`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-zip` | [value model](../value/contract.md#iterator-commands) | role `right`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-product` | [value model](../value/contract.md#iterator-commands) | role `source`, repeatable (`0+`), read with `literal_input`; `input` and `variable` ignored | `Answer::Iterator` | `v0.3.0` |
| `iter-permutations` | [value model](../value/contract.md#iterator-commands) | role `count`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-combinations` | [value model](../value/contract.md#iterator-commands) | role `count`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Iterator` | `v0.3.0` |
| `iter-collect` | [value model](../value/contract.md#iterator-commands) | roles of the table: none; `input`, required, read with `literal_input` | `Answer::List`, or `Settled::State` | `v0.3.0` |
| `iter-step` | [value model](../value/contract.md#iterator-commands) | roles of the table: none; `input`, required, read with `literal_input` | `Answer::Record`, or `Settled::State` | `v0.3.0` |
| `encode-value` | [value encoding](../encoding/contract.md#the-operations-of-the-command-entry) | roles of the table: none; `input`, required, read with `literal_input` | `Answer::Text` | `v0.3.0` |
| `decode-value` | [value encoding](../encoding/contract.md#the-operations-of-the-command-entry) | roles of the table: none; `input`, required, read with `literal_input` | the `Answer` of the value | `v0.3.0` |
| `value-digest` | [value encoding](../encoding/contract.md#the-operations-of-the-command-entry) | roles of the table: none; `input`, required, read with `literal_input` | `Answer::Text` | `v0.3.0` |
| `program` | [user functions and programs](../program/contract.md#command-interface) | roles of the table: none; `input`, required, read with `program_input` | the `Answer` of the result, or `Settled::State` | `v0.3.0` |
| `fn` | [user functions and programs](../program/contract.md#command-interface) | roles of the table: none; `input`, required, read with `fn_input`; `session only`, `mutating` | `Answer::UserFunction` | `v0.3.0` |
| `call` | [user functions and programs](../program/contract.md#command-interface) | roles of the table: none; `input`, required, read with `call_input`; `session only` | the `Answer` of the result, or `Settled::State` | `v0.3.0` |
| `rand-stream` | [random streams](../random-stream/contract.md#the-operations-of-the-command-entry) | role `algorithm`, optional (defaulting to `chacha20`), read with `random_algorithm`; `input`, required, read with `literal_input` | `Answer::RandomStream` | `v0.3.0` |
| `rand-fork` | [random streams](../random-stream/contract.md#the-operations-of-the-command-entry) | role `label`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::RandomStream` | `v0.3.0` |
| `rand-int` | [random streams](../random-stream/contract.md#the-operations-of-the-command-entry) | roles `low` and `high`, required, and `count`, optional (defaulting to `1`), read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Record` | `v0.3.0` |
| `rand-permute` | [random streams](../random-stream/contract.md#the-operations-of-the-command-entry) | role `stream`, required, read with `literal_input`; `input`, required, read with `literal_input` | `Answer::Record` | `v0.3.0` |
| `deps` | [dependency extraction](../dependencies/contract.md#library-api-and-deps-command) | role `kind`, optional (defaulting to `expr`), read with `deps_kind`; `input`, required, read with `input`, `fn_input`, `program_input` or `call_input` by `kind` | `Answer::List` | `v0.3.0` |

**Session-only and mutating operations (release 0.3).** Every release 0.3
session-only operation is registered in the single dispatch table and added
as a row to the operation index above (tagged `session only`, and `mutating`
where applicable) in the change that implements it. Only mutating operations
run through `Session::execute` (including `Session::define`, which delegates
to `Session::execute` for `session-set`) and the methods `remove` and
`clear` can commit; only the former give
`committed_context_version() == Some(request.context_version + 1)` and a
`committed` line; non-mutating operations never commit. The closed set of
release 0.3 session-only operations is:

- **Mutating (`session only`, `mutating`):**
  - `session-set` (including `Session::define`): commits the bound value;
    fields 6 to 9 of its `committed` line carry the value kind, display
    text, condition and assumptions of the committed value (`kind = term`,
    display text of the term, `-`, `-` for `Answer::Term`; plus field 10
    unconditionally for `real-ball` and `complex-ball`).
  - `session-clear`: commits removing one named binding or all session
    bindings; fields 6 to 9 of its `committed` line carry kind `term`,
    text equal to the decimal integer count of removed bindings, condition
    `-` and assumptions `-`. Removing nothing is by itself no error: for a
    valid name that has no binding, and in a session without bindings, the
    count is 0, and the commit advances the version like any other.
  - `assume`: commits updated session-scoped assumptions; fields 6 to 9 of
    its `committed` line carry kind `assumption-scope`, text equal to the
    canonical scope display text (`-` if empty), condition `-` and
    assumptions `-`.
  - `fn`: commits a compiled user function binding; fields 6 to 9 of its
    `committed` line carry kind `user-function`, text equal to the
    canonical user-function display text, condition `-` and assumptions `-`.
- **Read-only (`session only`, non-mutating):** `session-get`,
  `session-vars`, `assumptions`, `call` and `series-coeff`. Calling any
  session-only operation through stateless `execute` fails at step 2 with
  `Fault(Unsupported)` before any charge.

Operations of this release return `Settled::Value` of an `Answer::Term`,
`Answer::Divrem`, `Answer::Gcdex`, `Answer::Squarefree`, `Answer::Roots`,
`Answer::RootCount`, `Answer::FunctionValue`, `Answer::Factorization`,
`Answer::PartialFractions`, `Answer::RationalFunction`, `Answer::Query`,
`Answer::MultivariateRing`, `Answer::MultivariatePolynomial`,
`Answer::MultivariateDivision`, `Answer::MultivariateFactorization`,
`Answer::Series`, `Answer::RealAlgebraic`, `Answer::ComplexAlgebraic`,
`Answer::ComplexRoots`, `Answer::RealSet`, `Answer::RealRelation`,
`Answer::NumberField`, `Answer::FieldElement`, `Answer::Precision`,
`Answer::RealBall`, `Answer::ComplexBall`, `Answer::RoundedReal`,
`Answer::List`, `Answer::AssumptionScope`, `Answer::Truth`, `Answer::Text`,
`Answer::Tuple`, `Answer::Record`, `Answer::Map`, `Answer::Iterator`,
`Answer::UserFunction`, `Answer::Program`, `Answer::Evidence`,
`Answer::Binary64Value`, `Answer::RandomStream` or `Answer::Polynomial`;
`factor` and `apart` may also return `Settled::State(MathState::NotApplicable)`
when complete factorization legitimately abandons a bounded verification method,
and `approx` may return `Settled::State` with `MathState::NotConverged`,
`MathState::Undecided`, `MathState::IterationLimit`, or
`MathState::NotApplicable` (emitted as a 5-field `state` line) when certified
enclosure evaluation does not converge; `program` and `call` return
`MathState::Undecided` when the condition of an `if` is undecided, and the state in
which a command that they run ends; `iter-collect` and `iter-step`, and `program` and
`call` with a `for` over an iterator, return `MathState::Undecided` when the function
of an `iter-filter` gives `Truth::Unknown`, and the state in which a call of a
function of the iterator ends; `session-set` returns the state in which the operation
that it runs ends; and every operation returns the state in which a call of a user
function [in one of its operands](../session/contract.md#calls-in-operands) ends.
`execute` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
for the exponent 0: `eval` and `expand` read their input with `parse`, so
`eval` of `0^0` is 1 and `expand` of `x^0` is 1, which only the
documentation states, and neither the outcome nor its line names the
convention.

### The outcome

- The outcome echoes the input version, the context version and the
  settings version of its request, with every result: a value, a state, a
  fault and a request failure.
- `Outcome` is a structure with private fields, built only by `execute` and
  `Session::execute` (including `Session::define`, which delegates to
  `Session::execute` for `session-set`), and the signatures of `execute`
  and `serialize` and of the three accessors of the versions are those of
  release 0.1; `committed_context_version()` is an additional zero-charge
  accessor returning `Option<u64>`. `result()` returns
  `&Result<Settled<Answer>>`, and `into_result()` returns
  `Result<Settled<Answer>>`; release 0.1 returned `Settled<Term>`.
  `Answer` has one variant for each kind of value that an operation
  returns, and `Answer::Term` is the variant of release 0.1, the result of
  every case of `vectors/r02.tsv`.
- It holds a structured result, `Ok(Settled::Value(answer))` or
  `Ok(Settled::State(state))`, or the `Error` that ended the request, with
  its kind, its span into an operand, its cause frames and, for
  `ResourceLimit`, its `LimitExceeded`. It holds no process exit code and no
  line: a program chooses its exit code from the outcome, and its line comes
  only from `serialize`. The types of the answers also have public methods
  that return the text of one value and charge the context that they take,
  such as `Term::display` and `QueryAnswer::format_display`, and the
  `Display` of `Precision` and of `RoundedReal` gives the text of their
  value without a context.
- `ErrorKind` is that of release 0.1: `ResourceLimit`, `Cancelled`,
  `DeadlineExceeded` and `Fault(FaultKind)`. A fault kind that release 0.2
  adds, such as `OutsideDomain`, is a new variant of `FaultKind`, within
  `Fault(_)`, whose `class()` is `Input`; the `class()` of every new
  `FaultKind` is `Input` or `Internal`, as
  [Table 1](#table-1-outcomes-and-the-terminal-states-of-a-job) states.
- `Error` keeps `kind()`, `message()` and `exceeded()`, and `frames()`
  returns its [cause frames](../errors/contract.md#cause-frames) as
  `&[CauseFrame]`, outer first, each the name of an operation or of a
  nested category and the index of an operand. The name `CauseFrame` keeps
  apart from `kalyx::context::Frame`, the token of `enter_frame`.
  - The command entry adds the first frame, the entry frame: the operation
    of the request and the index of the operand in which the error arose,
    at an entry of the table (step 3), at the reading of an operand
    (step 7), or in the operation itself (step 8), whose errors `eval`,
    `expand` and `diff` give the index 0 of their input. A request failure
    at a charge has the frame of the step that charged, and none at steps
    2b, 4 and 5 or where `mdiff` looks for its variable in the ring. An
    error that concerns no operand, of the settings, the operation name, the
    context version (including step 2b charges and `StaleEnvironment`),
    version overflow or the session storage pool before commit, a missing
    role, a set of optional roles that the operation does not take, the byte
    sum or the variable, has no frame, and neither has an error of a library
    function that is called directly.
  - The frames after it are nested frames, whose names and number
    [the fallback line](#the-fallback-line) bounds. For example, `alg-at`
    attaches the nested `algebraic-evaluation` frame when rational-function
    evaluation fails.
  - Frames are records on the error only: adding one does not go through
    `enter_frame`, charges nothing and does not count against `max_frames`,
    so frames change neither the work nor the line bytes of a request of
    release 0.1.
  - `span()` keeps its signature and counts bytes of the text of the
    operand that the innermost frame names; with no frame, or with only
    the entry frame of the index 0, that is the input, as in release 0.1, so
    frames change no span of a request of release 0.1.
- The context version is echoed; stateless `execute` does not check it, and
  `Session::execute` checks it at step 2b.

Code that matches only `Ok(_)`, `Err(e)` and `e.kind()` with a wildcard arm
compiles against `v0.1.0` and against this version, and is to compile
against `v0.3.0`; code that names `Term` or `Settled<Term>` as the result
does not compile against this version. krepi's worker names neither:

```rust
match outcome.result() {
    Ok(_) => { /* completed: publish the line */ }
    Err(e) => match e.kind() {
        ErrorKind::Cancelled => { /* cancelled */ }
        ErrorKind::DeadlineExceeded => { /* resource_exhausted */ }
        _ => { /* failed: ResourceLimit and every Fault */ }
    },
}
```

### Output lines

`serialize` writes an outcome as one line of bytes, in the format that
[the output lines](../../semantics.md#output-lines) state. These rules are
common to every line: a line is UTF-8 text, its fields separated by one tab
and the line ended by one line feed; its first field names its kind, and
its kind fixes its number of fields, except that an `answer` line's number
of fields is fixed jointly by the line kind and field 5 (the kind of the
value), and a `committed` line's number of fields is fixed jointly by the
line kind and field 6 (the kind of the value): `real-ball` and
`complex-ball` `answer` lines always have 9 fields (appending the
display-only trailing decimal approximation as field 9, for both `ball` and
`approx` results), and every other non-term value kind has 8 fields; a
`committed` line has one field more than the `answer` line of its value
kind would have (the committed context version in field 5), and 9 fields
for `term`: so 9 for every value kind whose `answer` line has 8 fields, and
10 for `real-ball` and `complex-ball`; versions are decimal `u64` numbers;
the escaping of messages and parameter names is that of release 0.1; every
byte is charged as output, so the output charged for a line is its length,
and a failure leaves no partial line; one request has one line; and the
same outcome gives the same bytes under every context. A line has one of
six kinds:

| Kind | Release 0.1 | Release 0.2 | Release 0.3 |
| --- | --- | --- | --- |
| `value` | 5 fields: the kind, the three versions and the display text of the term | the same, for `Answer::Term` only | the same |
| `state` | 5 fields: the kind, the three versions and the name of the state | the same | the same |
| `error` | 11 fields: the kind, the three versions, the error kind, the span, the limit, the scope, the allowed value, the amount and the message | the same fields in the same order with the same bytes, for an error without a location or with the location of the index 0 and no nested frame | the same format: the fields, their order and how each is written |
| `answer` | none | 8 fields: the kind, the three versions, the kind of the value, its text, its condition and its assumptions, for every kind of value but a term | 8 fields for every non-term value kind other than `real-ball` and `complex-ball` (for every value kind of release 0.2, in the format of release 0.2: the fields, their order and how each is written); 9 fields unconditionally for `real-ball` and `complex-ball` (whether from `ball` or `approx`), where field 6 carries the rational-endpoint enclosure together with `; guarantee: <guarantee_keyword>; bits: <b>; working_bits: <w>; method: <method>` and field 9 carries the display-only, non-readable-back trailing decimal approximation (`<mid> +/- <rad>` for `real-ball`, `(<mid_re> +/- <rad_re>, <mid_im> +/- <rad_im>)` for `complex-ball` unconditionally even when the imaginary part is `[0, 0]`) |
| `error-at` | none | 12 fields: `error-at`, then fields 2 to 11 with the meaning and the bytes of those of an `error` line, and the location, for every other error | the same |
| `committed` | none | none | 9 fields for `term` (`kind = term`, `condition = -`, `assumptions = -`) and for every value kind whose `answer` line has 8 fields: `committed`, the three echoed request versions (`input_version`, `context_version`, `settings_version`), `committed_context_version` (decimal `u64`, always `context_version + 1`), the kind of the committed value, its text, its condition and its assumptions; 10 fields unconditionally for `real-ball` and `complex-ball`, appending field 10 with the same display-only trailing decimal approximation as field 9 of an `answer` line. The line of the outcome is a `committed` line if and only if `outcome.committed_context_version().is_some()` (never for stateless `execute`, never for read-only session requests, never for `Settled::State`, and never for `Err` outcomes); under the context of its request such a line can still fail and leave no line, as the commit-before-`serialize` rule below states. |

For every line written by a released request, apart from the lines of the
requests that a [correction of a charge or a check](#command-entry) makes run
out of a limit earlier or later and those that the changes listed in
[changed results of released operations](#changed-results-of-released-operations)
affect, the number of fields, field order and bytes of each released kind do not
change; new information comes as a new kind of line or as a trailing field
added to a value kind that no tagged release has written yet, and that value
kind always carries the trailing field thereafter. For the second of the listed
changes, no rule says which lines of `f-subs` and `subs` keep their bytes; in
`f-ask` and `f-series` it can change only the condition, unless a limit is
reached. For the third, no rule says which lines of `f-diff` keep their bytes:
the value, the condition or both can change, also where the input holds no `and`
and no `or`. An `answer` line's number of fields is fixed
jointly by the line kind and field 5 (the value kind), and a `committed`
line's number of fields is fixed jointly by the line kind and field 6 (the
value kind). The fixed rounding rules of field 9 of an `answer` line and
field 10 of a `committed` line (`ties-to-even` for the midpoint and
rounding toward $+\infty$ to 2 significant digits for the radius,
independent of `Precision::rounding`) are an explicit exception to
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions).
Regardless of `Limits`, a line that `serialize` writes under the context of
its request (an `answer` line with field 9 or a `committed` line with field
10 included) is at most the `max_output_bytes` that the request has left; a
longer line fails and returns no bytes, with `ResourceLimit` naming
`max_output_bytes` unless another failure comes first. Mutating requests
whose outcome is an `Err` never commit (`committed_context_version() == None`)
and write standard `error` or `error-at` lines bounded by the unchanged
fallback bound $B$. A mutating request whose outcome is `Settled::State`
does not commit (`committed_context_version() == None`) and writes a
standard 5-field `state` line. A request commits inside `Session::execute`,
before `serialize`, and its commit is not undone when its `committed` line
fails under the request's context: the job follows the `serialize` row of
Table 1 with no line for it, and the session holds the version that
`committed_context_version()` returns. Repeating that request with the same
`context_version` then fails at step 2b, with `StaleEnvironment` unless the
charge of that step fails first. A fallback line is at most $B$. The fields
of an
`answer` line and a `committed` line, the location of an `error-at` line
and its grammar, and the base of the span are stated with the bytes of
every field in [the output lines](../../semantics.md#output-lines).
`serialize` is the only output format of the library
([convention 10](../../conventions/public-api.md#10-bounded-output)): the
command-line program writes its results only through it. The text of one
value that a method of its type returns, as [the outcome](#the-outcome)
states, is no line, and `Display` is never the way in which results reach
callers.

### Charging and bounded output

- **`execute` and `Session::execute`** charge the context as their steps
  charge it: one unit at step 2b for `Session::execute` before comparing
  `context_version`, one unit for each entry of the operand table and one
  for each required role of the signature, one unit and one per byte of the
  variable for an operation that reads it, and the charges of the parser,
  the term core, the polynomials and the other components as their contracts
  state. Neither charges output.
- **`serialize`** charges every byte that it writes with `charge_output`,
  which first polls cancellation, then observes the deadline, then checks
  the request's cumulative `max_output_bytes`, then charges one work unit
  per byte. It writes the line field by field: each
  field with the tab before it is charged and then appended, the display
  text of a value charges its own steps, one unit each, and its pieces, and
  the line feed is charged last. For `real-ball` and `complex-ball` `answer`
  lines (field 9) and `committed` lines (field 10), each integer operation
  that computes the trailing decimal approximation charges `max_work` as
  the exact numbers charge it (polling cancellation and deadline at each
  charge point), and the bytes of that trailing field are charged with
  `charge_output`. So the output charged for a line is exactly its length,
  and every field is a charge point.
- **The estimate.** Before it writes a line, `serialize` estimates its size
  from the fields that it knows, every field but the display text of a
  value, the condition and the assumptions of a kind of value that can have
  them, and the trailing decimal approximation of a `real-ball` or
  `complex-ball` line (field 9 on `answer` lines, field 10 on `committed`
  lines, which is computed step by step), and reserves that much of its
  buffer, at most the output that the request has left. The estimate only
  reserves: the charges and their charge points are those of the fields, so
  an estimate never makes a line that fits fail.
- **No partial output.** The line is returned only when every charge has
  succeeded. A failure returns the error and no bytes; what was charged for
  the fields before it stays charged, as every charge does.
- **Cumulative output.** `max_output_bytes` bounds all the output of the
  request: every line that is written under its context and every display
  of a term.
- **A failed line.** When `serialize` fails, the outcome has no line under
  that context. The error is a request failure of the same request,
  `ResourceLimit` naming `max_output_bytes` or `max_work`, `Cancelled` or
  `DeadlineExceeded`, or an error of the display of a value, such as
  `ResourceLimit` naming `max_integer_bits` of the context. Written under
  the context of the request, it is one of the errors of the request, which
  decide the terminal state of a job as
  [a job of several requests](#a-job-of-several-requests) states.
- **Which outcomes have no line under their own context.** An outcome that
  ended with `Cancelled` or `DeadlineExceeded` never has a line under the
  context of its request: `serialize` polls the same probe, which keeps
  reporting the cancellation, and observes the same expiry, which is final,
  so it fails with the same error. Any other outcome has no line there in
  these cases: the work or the output that the request has left is less than
  its line needs; writing the line observes a cancellation or a passed
  deadline, as for a request that fails before its first charge point under
  a cancelled flag or after the deadline
  ([the deadline and cancellation](#the-deadline-and-cancellation)); or the
  display of its value fails, as **A failed line** above states. A failed
  charge does not change the work charged so far, so an
  outcome of `ResourceLimit` on `max_work` has its line when the work left
  is enough: `diff` in a variable of 300 letters `a` with the input `x`,
  under `max_work = 200`, fails at the charge of 301 units for its
  variable with nothing charged, and its error line of 98 bytes is written
  under the context of the request. A fault may have no line: `eval` of
  `0*(1/0)` under `max_work = 24` charges all 24 units before its
  `DivisionByZero`, and its line fails there with `ResourceLimit` naming
  `max_work`.

### The answer vectors across releases

`vectors/r02.tsv` uses only `eval`, `expand` and `diff`, 31, 21 and 6
cases, and its lines are `value` and `error` lines: 49 values and 9 errors.
The promise of this release for these 58 lines is that their results, the
kinds of their lines, their numbers of fields and every field but the
message are those that `v0.1.0` writes. The messages are not in it: their
wording is not part of the interface, as
[the output lines](../../semantics.md#output-lines) state, and no test of
the command entry compares a message of the library with a fixed text, as
the ninth [testing obligation](#testing-obligations) states. The evidence is
[the replay of the answer vectors](#cmd-r14), which compares canonical
forms, error kinds and limit fields. Display text and spans are not
compared byte for byte across releases: the display rules of the term core
and the span rules of the parser keep them, with their own tests, and the
grammar only grows, so they read every input of release 0.1 as that
release did. The checks of line bytes compare lines of the same commit: the
replay through the entry compares each line written under the context of
its request with the same line under wide limits, and the replay through the
command line compares its lines with those of the entry, byte for byte.

### Changed results of released operations

This section lists how the results of the 65 operations of release 0.2 differ in
release 0.3, under the default limits, by three changes. The *first change* is
about parts of an expression that cancel; everything down to "The second change"
is about it alone, but for what is marked there as belonging to the second or
the third change. The *second change* is about the points where a part has no
value: how a substitution treats them inside `defined`, inside a formal call and
in the branches of some `piecewise`, and which of them a condition names. The
paragraph "The second change" at the end lists it. It changes `f-subs`, `subs`,
`f-series` and `f-ask`, **also where nothing cancels**. An `f-ask` of `1/x` with
`property=real` and `scope=x: real` tells release 0.3 from release 0.2 and from
the builds between them that have the first change only: the condition of the
answer is `x != 0` in release 0.3 and `true` in the others. The *third change*
is about the points where an operand of an `and` or an `or` has no truth value,
in the conditions that `f-diff` writes. The paragraph "The third change" lists
it. It changes `f-diff` alone, **also where nothing cancels**. An `f-diff` in
`y` of `piecewise(or(y < 1, 1/x != 1), y, 5)` without a `scope` tells release
0.3 from release 0.2 and from the builds between them without this change:
`x != 0` is an operand of the condition of the answer in the others and not in
release 0.3.

The 58 lines of [`vectors/r02.tsv`](#the-answer-vectors-across-releases) keep
their bytes. The first change also keeps the bytes of every request in which
nothing cancels or that holds no scoped call, as the rule below defines it. This
has to be so also after the operation has rewritten the input: `f-subs` and
`subs` write the bound values in, and every operation on function values can
make a part cancel itself, since it computes the parts of the input, and some of
them also use the `scope`. `f-refine` does so in
`(sqrt(x^2) - x)*piecewise(y > 1, 1/y, 2)` with `scope=x: positive`, and
`fexpr`, `f-refine`, `f-ask`, `f-diff`, `f-series` and `f-subs` do in
`piecewise(z > 0, 0, 0)*piecewise(x > 1, 1/x, 1)`, whose first factor is 0 in
both branches: the condition held $x \ne 0$ and holds it only for $x \gt 1$ now.
`f-diff` can also write a scoped call itself, since it splits a derivative by
the condition under which a rule holds: `f-diff` in `x` of
`sqrt(x)*piecewise(x > t, 1, 2)*log(y)` with `scope=x: nonnegative, t: negative`
has the same value as before and $y \ne 0$ a second time in its condition, and
needs 1,673 units of `max_work` instead of 1,573 (1,672 without the third
change). The message of an error is not
part of the interface and is not listed, and neither is what [a correction of a
charge](#command-entry) changes. In the requests below, the
operands are written as in the [argument
mode](#the-operand-table-in-argument-mode-and-line-mode), and "in `x`" gives the
variable. An operand of `f-subs` or `subs` such as `binding=x = v` asks for the
input at the point where `x` is the value of `v`; where `v` has no value, the
request has none.

**The rule.** A part cancels when it is multiplied by 0, raised to the power 0,
or removed by its own negative in a sum. The canonical form then keeps a witness
of the points where the part has no value. In release 0.2 the witness held the
bases of all negative powers of the part. Now it holds a *scoped call* as a
whole: a `piecewise` that holds a negative power in its condition or in a
branch, a `substitute` whose first operand holds one, or a `derivative` whose
first operand holds, at any depth, a call of these two kinds. A negative power
of `pi`, `i` or an algebraic number that is one constant, such as `1/pi`, does
not count; one of any other expression without a symbol counts, such as
`1/sqrt(2)` or `1/(1 + pi)`. A negative power that only a bound value holds does
not make that `substitute` a scoped call, but it counts for a `piecewise` around
it: `0*piecewise(x > 0, substitute(y, y = 1/x), 1)` keeps the `piecewise`. A
negative power that cancels outside a scoped call keeps a witness of its own now
also where a scoped call beside it holds the same base. The
[terms contract](../terms/contract.md#negative-exponents-and-witnesses) states
the rule in full.

**Classes.** A request that holds a scoped call and a part that cancels can
change in these ways. An operation is in a row when one of the compared requests
showed it. By the third change, `f-diff` changes also without such a part, by C1
(`OutsideDomain`), C5, C6 (from `OutsideDomain` and from `ResourceLimit`), C8,
C9, C10 and C11.

| Class | Operations |
| --- | --- |
| C1. An answer becomes an error of another kind than `ResourceLimit` | 39 operations. `NotPolynomial`: `apart`, `rat-diff`, `alg-at`, `at`, `complex-at`. `UnknownSymbol`: `eval`, `f-series`, `ineq`, `rel-and`, `rel-or`, `rel-not`. `OutsideDomain`: `fexpr`, `f-refine`, `f-ask`, `f-diff`, `f-series`, `f-subs`, `subs`, `alg`, `radical`, `alg-compare`, `minpoly`, `alg-at`, `complex`, `conjugate`, `norm2`, `principal-root`, `complex-minpoly`, `complex-at`, `complex-equal`, `complex-real`, `complex-imag`, `interval`, `set`, `set-union`, `set-intersect`, `set-difference`, `set-complement`, `contains`, `number-field`, `field-element`, `field-value`. `DivisionByZero`: `subs` |
| C2. A relation with `completeness=complete` becomes `unsolved` or `partial`, or one with `partial` becomes `unsolved` | `ineq`, `rel-and`, `rel-or`, `rel-not` |
| C3. A series with coefficients becomes `unevaluated` | `f-series`, when its `center` holds the call |
| C4. An answer that was `proved` or `refuted` becomes `unknown` | `ask`, when the pole of the cancelled part also stands beside it |
| C5. An answer becomes `ResourceLimit` | 41 operations: the 39 of C1, `simplify` and `ask` |
| C6. An error becomes an answer | from `UnknownSymbol`: `eval`; from `OutsideDomain`: `f-refine`, `f-diff`, `f-series`, `f-subs`; from `DivisionByZero`: `fexpr`, `f-refine`, `f-ask`, `f-diff`, `f-series`, `f-subs`, `subs`; from `ResourceLimit`: `eval`, `fexpr`, `simplify`, `f-refine`, `ask`, `f-ask`, `f-diff`, `f-series`, `f-subs`, `subs` |
| C7. An error becomes an open answer: an `unsolved` or `partial` relation, or an `unevaluated` series | from `UnknownSymbol` or `ResourceLimit`: `ineq`, `rel-and`, `rel-or`, `rel-not`; from `UnknownSymbol` or `OutsideDomain`: `f-series` |
| C8. An error keeps being an error, of another kind, among them `ResourceLimit`, or with other fields | every operation except `poly-ring` |
| C9. An answer that was wrong at some point is right there | the *13 operations* `eval`, `fexpr`, `simplify`, `f-refine`, `f-ask`, `f-diff`, `f-series`, `f-subs`, `subs`, `ineq`, `rel-and`, `rel-or`, `rel-not`; for the last four, in the `residual` of a relation that was and stays `unsolved` or `partial` |
| C10. **A result that was right at some point is wrong there**; the result in release 0.2 can also be an error | the same 13 operations; for the last four, in a `residual`, also in one that C2 brings |
| C11. The value, the condition or the `residual` is written differently and means the same as in release 0.2; where release 0.2 is wrong, release 0.3 is wrong in the same way | the same 13 operations |

C8 is the only class for the 23 operations `expand`, `diff`, `divrem`, `gcd`,
`gcdex`, `resultant`, `discriminant`, `compose`, `squarefree`, `roots`,
`count-roots`, `refine`, `factor`, `mpoly`, `mdiv`, `mgcd`, `mfactor`, `mp-at`,
`msubs`, `mdiff`, `alg-root`, `complex-roots`, `complex-root`. The results of
`poly-ring` do not change, and those of `ask` change only by C4, C5, C6 and C8.
No operation of release 0.2 showed an answer that becomes the state `Undecided`.

**What a caller has to check.**

- A comparison of the text of a value, a condition or a `residual`, and a cache
  that such a text is the key of (C11).
- A result of `simplify`, `eval` or `subs` that is given to `at`, `alg`, `ineq`
  or another operation of C1: it can hold a kept call now, which these
  operations refuse or do not decide (C1, C2). The way out is to leave the
  cancelled part out of the input and to check separately where it has no value.
- An input of an operation on function values in which a branch of a cancelled
  `piecewise` has no value anywhere, such as `log(sin(0/x))`: it fails as a whole
  now, as it does where the call is not cancelled (C1).
- Code that takes `completeness=complete`, or coefficients of a series, for
  granted (C2, C3).
- Cancelled calls under the default limits, above all nested ones and those in
  `f-diff` with an `order` of 2 or more (C5): a larger `max_work`, `max_nodes` or
  `max_depth` can give the answer.
- An `f-diff` under the default limits, with any `order` from 1 on: a request
  that had an answer can fail with `ResourceLimit`. That was found most often
  for nested conditions, for many operands, for operands with functions such as
  `log` or `acos`, and for an `order` of 2 or more, but also for one `piecewise`
  with two or three comparisons, and without any `piecewise`. A larger
  `max_work`, for some also a larger `max_nodes`, `max_output_bytes` or
  `max_storage_bytes`, can give the answer, and a deadline has to leave time for
  more work (the third change).
- An error `OutsideDomain` of `f-diff` that is taken for a sign that the input
  has no value or no derivative: it can be an answer now, and the reverse (the
  third change).
- The value and the condition of `f-diff` where they are compared as text or are
  part of the key of a cache, also where nothing cancels. The builds of release
  0.3 before this change and after it have the same development version, so that
  a cache of their answers has to tell them apart by the commit (the third
  change).
- A condition of `f-diff` that holds, where it is taken for a sign that the
  input has a value beside the point (C10 and the third change).
- A value of `f-diff` from which a number is computed, by `f-subs` or `approx`:
  it can give none for a point where the value of release 0.2, or of a build
  before this change, gave the right one, above all with an `order` of 2 or
  more, rarely with the `order` 1 (the third change).
- A request that reads an answer of `f-diff`, by the text of its value or by a
  name in a session: it can run out of a default limit where it had an answer,
  since the answer of `f-diff` is longer, also where the `f-diff` itself stays
  far below the limits (the third change).
- The condition of `f-ask`, `f-series` and `f-subs` where it is compared as text
  or is part of the key of a cache, also for an input in which nothing cancels
  (the second change).
- A value with a pole, such as `1/t`, that is bound in `f-subs`: the result has
  no value at the pole, also where the input reads the symbol only inside
  `defined` or not at all, and the request fails where the condition simplifies
  to `false` under the `scope` (the second change).
- An error `DivisionByZero` or `OutsideDomain` of `subs`, or `OutsideDomain` of
  `f-subs`, that is taken for a sign that the input has no value: inside
  `defined`, in a branch that such a `defined` leaves out, and for `f-subs` in
  some branches of, or around, a `piecewise` that stays undecided, this is no
  error now (the second change).
- An answer of `f-subs` in which a second substitution is made: its condition
  names the poles of the values that were bound, so the second request fails
  with `OutsideDomain` where this makes the condition `false`, as with `t = 0`
  in the answer for `z` with `x = 1/t`. The answer can also hold a condition
  that release 0.2 decided, or a term without a value, and the second request
  can run out of `max_nodes` or fail with `OutsideDomain`. Larger limits help
  against the first only. All bindings in one request are cheaper; they mostly
  give the answer where the limit was the reason, but not where a condition that
  stays holds a pole (the second change).

| Class | Request | Release 0.2 | Release 0.3 |
| --- | --- | --- | --- |
| C1 | `at` in `x` of `x + 0*piecewise(x > 1, 1, 1/x)`, `point=3` | `3` | `NotPolynomial` |
| C1 | `alg` of `3 + 0*piecewise(2 > 1, 1, 1/sqrt(2))` | `3` | `OutsideDomain` |
| C1 | `eval` of `3 + 0*piecewise(z > 1, 1, 1/sqrt(2))` | `3 + 0*sqrt(2)^(-1)` | `UnknownSymbol`: the kept call holds `z` |
| C1 | `subs` of `0*piecewise(x > 1, 1/x, log(t))`, `binding=t = 0` | `0*x^(-1)` | `OutsideDomain`: the substitution reaches `log(0)` inside the kept call, as it does in both releases where the call is not cancelled |
| C1 | `subs` of `0/t + substitute(1/t, t = x)`, `binding=t = 0` | `substitute(t^(-1), t = x)`, although the request divides by 0 | `DivisionByZero` |
| C1 | `f-refine` of `y + 0/x + piecewise(y > 1, 1/x, 1)`, `scope=x: zero` | `y + piecewise(y > 1, x^(-1), 1)`, although the request divides by 0 | `OutsideDomain`: the `scope` decides the pole beside the call. `f-diff` and `f-series` do the same |
| C1 | `fexpr` of `0*piecewise(y > 0, 1, log(sin(0/x)))` | `0` with a condition that holds at $x = 1$, $y = 1$ | `OutsideDomain`: the parts of the kept call are computed now, and `sin(0/x)` is 0 where it has a value. `piecewise(y > 0, 1, log(sin(0/x)))`, where nothing cancels, fails so in both releases. `f-ask` and the other operations on function values do the same |
| C2 | `ineq` in `x` of `x + 0*piecewise(x > 1, 1, 1/x) > 0` | `completeness=complete; solutions=Ioi(0); ...` | `completeness=unsolved; ...; residual=x + 0*piecewise(x > 1, 1, x^(-1)) > 0` |
| C2 | `ineq` in `x` of `or(x - 0*piecewise(x > 1, 1/x, 1) >= 1, sin(x) > 0)` | `completeness=partial; solutions=Ici(1); ...; residual=sin(x) > 0` | `completeness=unsolved; solutions=union(); ...; residual=or(sin(x) > 0, x + 0*piecewise(x > 1, x^(-1), 1) >= 1)` |
| C2 | `rel-and` in `x` of `x + 0*piecewise(x > 1, 1, 1/x) > 0`, `right=x < 3` | `completeness=complete; solutions=Ioo(0, 3); ...` | `completeness=partial; solutions=union(); ...; residual=x + 0*piecewise(x > 1, 1, x^(-1)) > 0`: as in release 0.2, the residual of a `partial` relation leaves out the side that was solved, here `x < 3` |
| C3 | `f-series` in `x` of `x^2`, `center=1 + 0*piecewise(2 > 1, 1, 1/sqrt(2))`, `order=2` | `...; coefficients: [0: 1, 1: 2]; ...` | `...; unevaluated)` |
| C4 | `ask` of `1/x + 0*piecewise(x > 1, 1/x, 1)`, `property=nonzero`, `scope=x: real` | `true; evidence: proved` | `unknown; evidence: unknown`: the kept call is a second term, about which nothing is known |
| C5 | `f-subs` of `piecewise(or(0*piecewise(t > 0, 1, 1/t) > 0, y > 0), 3, 4)`, `binding=x = 0` | `piecewise(y > 0, 3, 4)` with a condition | `ResourceLimit`, `max_nodes` |
| C5 | `f-diff` in `y` of `0*piecewise(y <= 0, z/z, 1/x)`, `order=3`, `scope=y: real` | `0` with the condition `and(x != 0, z != 0)` | `ResourceLimit`, `max_nodes`: each step computes the conditions of the branches again |
| C6 | `f-subs` of `x + 0*piecewise(x == 0, 1, 1/x)`, `binding=x = 0` | `OutsideDomain` | `0` |
| C6 | `f-refine` of `y + 0*piecewise(y > 1, 1/x, 1)`, `scope=x: zero` | `OutsideDomain` | `y` with the condition `not(y > 1)` |
| C6 | `eval` of `3 + 0*substitute(1/t, t = 2)` | `UnknownSymbol` | `3 + 0*substitute(t^(-1), t = 2)` |
| C6 | `fexpr` of `0*substitute(piecewise(t > 0, 1, 1/sin(0/x)), t = y)` | `DivisionByZero`, although the text is 0 at $x = 1$, $y = 1$ | `0` with the condition `defined(substitute(piecewise(t > 0, 1, sin(0*x^(-1))^(-1)), t = y))`. The other operations on function values do the same |
| C7 | `ineq` in `x` of `x + 0*substitute(1/t, t = 2) >= 1` | `UnknownSymbol` | `completeness=unsolved; ...` |
| C7 | `f-series` in `y` of `abs(y) + 0*piecewise(z > 1, 1/x, 1)`, `center=0`, `order=2`, `scope=x: zero` | `OutsideDomain` | `...; unevaluated)` with the condition `not(z > 1)` |
| C8 | `expand` in `x` of `3 + 0*substitute(1/t, t = 2)` | `UnknownSymbol` | `NotPolynomial` |
| C9 | `f-subs` of `x + 0/(x - 1) + piecewise(x > 0, 1, 1/(x - 1))`, `binding=x = 1` | `2`, although the request divides by 0 | `OutsideDomain` |
| C9 | `fexpr` of `x + 0*substitute(1/t, t = x)` | `x` with the condition `and(t != 0, defined(substitute(t^(-1), t = x)))` | `x` with the condition `defined(substitute(t^(-1), t = x))` |
| C9 | `eval` of `3 + 0*piecewise(1 > 2, 1/(log(4) - 2*log(2)), 5)`, where $\log 4 - 2 \log 2$ is 0 and no constructor sees it | `3 + 0*(log(2) - 1/2*log(4))^(-1)`, which has no value | `3 + 0*piecewise(1 > 2, -1/2*(log(2) - 1/2*log(4))^(-1), 5)`, which is 3 |
| C9 | `ineq` in `x` of `defined(0*piecewise(x > 1, 1/x, 5))` | `completeness=unsolved; ...; residual=defined(0*x^(-1))`, which is false at $x = 0$ | `completeness=unsolved; ...; residual=defined(0*piecewise(x > 1, x^(-1), 5))`, which is true there |
| C11 | `simplify` of `1/x + 0*piecewise(x > 1, 1, 1/x)` | `x^(-1)` | `0*piecewise(x > 1, 1, x^(-1)) + x^(-1)` |

**Results that were right and are wrong now (C10).** There are five causes. Four
things have no condition in release 0.2 and have none now:

- the domain of a cancelled call of a registered function;
- the existence of a cancelled `derivative` of order 1 or more that is not a
  scoped call;
- the truth value that the condition of a cancelled `piecewise` without a
  negative power needs;
- in `f-diff`, whether the input is defined near the point and not only at it,
  where a step falls back to a formal `derivative`
  ([FEX-R11](../functions/contract.md#fex-r11)).

The [terms contract](../terms/contract.md#negative-exponents-and-witnesses)
states the first three. In release 0.2, a pole in a branch that is not selected
could make the result undefined at such a point, or make the request fail there,
and so make up for the loss. It no longer does. The fourth cause shows also
where nothing cancels, by the third change: a condition of `f-diff` that did not
hold at such a point made up for the loss, and holds there now.

The fifth cause makes a condition too strong. `f-diff` works by the rules for
sums, products and powers, and its condition asks for the derivative of every
factor, also where only the whole product has one
([FEX-R11](../functions/contract.md#fex-r11)): in both releases, the condition of
`f-diff` in `x` of `x*abs(x)` does not hold at $x = 0$, where the derivative is 0.
In release 0.2 a pole of the cancelled part beside such a product could keep
`f-diff` from using the rules, and the formal `derivative` of the whole, which it
gave instead, was right there.

| Cause | Request | Release 0.2 | Release 0.3 | Meaning of the request |
| --- | --- | --- | --- | --- |
| function | `f-subs` of `piecewise(defined(0*log(piecewise(x > 1, 1/x, x))), 3, 4)`, `binding=x = 0` | `4` | `piecewise(defined(0), 3, 4)`, which is 3 | 4, since $\log 0$ has no value |
| function | `simplify` of `0*log(piecewise(x > 1, 1/x, x))` | `0*x^(-1)`, without a value at $x = 0$ | `0*piecewise(x > 1, x^(-1), x)`, which is 0 at $x = 0$ | no value at $x = 0$ |
| function | `eval` of `3 + 0*log(piecewise(1 > 2, 1/(log(4) - 2*log(2)), 0))` | `3 + 0*(log(2) - 1/2*log(4))^(-1)`, which has no value | `3 + 0*piecewise(1 > 2, -1/2*(log(2) - 1/2*log(4))^(-1), 0)`, which is 3 | no value, since $\log 0$ has none |
| function | `f-ask` of `substitute(0*log(piecewise(t > 1, 1/t, t)), t = x)`, `property=zero`, `scope=x: real` | `unknown`, with a condition that does not hold at $x = 0$ | `unknown`, with a condition that holds there | no value at $x = 0$ |
| function, after an error | `f-subs` of `derivative(0*piecewise(x > 1, 1/x, log(t)) + y, y, 1)`, `binding=x = 0` | `OutsideDomain`, which is right at $t = 0$ | `derivative(y, y, 1)`, which is 1 at $t = 0$ | no value at $t = 0$ |
| derivative | `f-subs` of `piecewise(defined(0*piecewise(x > 1, 1/t, derivative(abs(t), t, 1))), 3, 4)`, `binding=x = 0` | `piecewise(defined(0*t^(-1)), 3, 4)`, which is 4 at $t = 0$ | `piecewise(defined(0), 3, 4)`, which is 3 | 4 at $t = 0$, where `abs(t)` has no derivative |
| derivative | `simplify` of `0*(derivative(abs(t), t, 1) + piecewise(x > 1, 1/t, 1))` | `0*t^(-1)`, without a value at $t = 0$ | `0*piecewise(x > 1, t^(-1), 1)`, which is 0 at $t = 0$, $x = 0$ | no value at $t = 0$ |
| condition | `f-subs` of `piecewise(defined(0*piecewise(x <= 1, piecewise(y > 0, 2, y), 2/(x - 1))), 3, 4)`, `binding=x = 1`, `binding=y = i` | `4` | `piecewise(defined(0), 3, 4)`, which is 3 | 4, since $i \gt 0$ has no truth value |
| function | `ineq` in `x` of `x + 0*log(piecewise(x > 1, 1/x, x)) >= 0` | `completeness=complete; solutions=Ioi(0); ...`, without $x = 0$ | `completeness=unsolved; ...; residual=x + 0*piecewise(x > 1, x^(-1), x) >= 0`, which is true at $x = 0$ | no truth value at $x = 0$ |
| function | `f-series` in `x` of `x^2`, `center=1 + 0*log(piecewise(1 > 2, 1/(log(4) - 2*log(2)), 0))`, `order=2` | coefficients, with the condition `log(2) - 1/2*log(4) != 0`, which is false | `unevaluated`, with the condition `true` | no value, since the center holds $\log 0$ |
| near the point | `f-diff` in `t` of `0*piecewise(t < 0, 1/x, 0)` | a condition with $x \ne 0$ | a condition that holds at $t = 0$ and $x = 0$ | no derivative at $t = 0$ where $x = 0$, since the input is undefined for $t \lt 0$ |
| near the point, by the third change | `f-diff` in `y` of `piecewise(and(y < 2, 1/x != 1), y, y)` | a condition without a truth value at $x = 0$, $y = 2$ | 1 there, with a condition that holds | no derivative at $y = 2$ where $x = 0$, since the input is undefined for $y \lt 2$ |
| derivative of a factor | `f-diff` in `x` of `x*abs(x) + 0*piecewise(z > 0, 1, 1/sqrt(x + 1))` | `derivative(x*abs(x), x, 1)` with a condition that holds at $x = 0$, $z = 1$ | a condition that does not hold there, since it asks for `defined(derivative(abs(x), x, 1))` where $z \gt 0$ | 0 at $x = 0$, $z = 1$ |

In `eval`, `simplify`, `subs` and the four operations on relations, whose
results have no condition, the first three causes show wherever the part
cancels. In the other six operations, the condition of the result holds the
domain of the part, so these causes show only where that condition does not
reach: inside `defined`, in the first operand of a `substitute` or of a
`derivative`, or in the `center` of `f-series`. `f-subs` of
`0*log(piecewise(x > 1, 1/x, x))` with `x = 0` fails with `OutsideDomain` in
both releases. The fourth and the fifth cause are in `f-diff` alone and need no
such place. Every compared request of this class has one of these five causes.

The condition of `f-series` is about its variable near `center` and not at it,
so it is read there ([FEX-R12](../functions/contract.md#fex-r12)). An answer of
`subs` cannot say that a bound value has no value, so the points where one has
none are not compared for `subs`.

**Requests that run out of a limit (C5).** A witness that keeps a whole call
keeps everything inside it, and the operations on function values compute its
domain again in every layer when such calls are nested. With $q_0 = x^{-1}$ and
$q_{n+1} = \mathrm{piecewise}(q_n \gt n, (x - n - 1)^{-1}, (y - n)^{-1})$, and
with $r_n$ for the same calls with the condition
$(r_n \gt n \lor y \gt n) \land x \gt n$ in place of $q_n \gt n$, the table
gives the least $n$ at which the request runs out of a default limit. "For the
line" means that the operation has an answer and `serialize`, which charges the
same `Context`, fails with `ResourceLimit` when it writes the line:

| Request | $0 \cdot q_n$ | Limit | Release 0.2 from | $0 \cdot r_n$ | Limit | Release 0.2 from |
| --- | --- | --- | --- | --- | --- | --- |
| `f-refine`, `scope=x: positive` | 5 | `max_work` | 6 | 3 | `max_nodes` | 3 |
| `f-subs`, `binding=y = 1/2` | 5 | `max_work`, for the line | 7 | 2 | `max_nodes` | 3 |
| `fexpr` | 16 | `max_work`, for the line | 17 | 4 | `max_nodes` | 5 |
| `f-ask`, `property=real`, `scope=x: real` | 16 | `max_work`, for the line | 17 | 4 | `max_nodes` | 5 |
| `f-diff` in `x` | 14 | `max_work`, for the line | 15 | 4 | `max_nodes` | 5 |
| `f-diff` in `y` | 14 | `max_work`, for the line | 15 | 3 | `max_work` | 5 |
| `f-series` in `x`, `center=1/2`, `order=2` | 15 | `max_nodes` | 16 | 4 | `max_nodes` | 4 |

Of the nestings that were tried, an answer is lost at the earliest with 1 layer
for `f-diff` with the `order` 3 and its variable declared real, 2 for
`f-refine`, `f-subs` and the other requests of `f-diff` with an `order` of 2 or
3, 3 for `f-series` and for `f-diff` with the `order` 1, and 4 for `fexpr` and
`f-ask`, in conditions that hold `and`, and for the first of these also in
others. The numbers of `f-diff` in `y` for $r_n$, without a `scope`, are those
of this change and of the third one together: without the third one they are 4
layers, and 3 with an `order` of 2 or 3. The third change names requests of
`f-diff` that run out with fewer layers or with none. For `f-diff`, `f-refine`
and `f-subs` one cancelled call without any nesting can be enough. The `f-diff`
request of C5 above needs 616 units of `max_work` in release 0.2 and fails now
since the condition of its third step would have more than 8,192 nodes. The
`f-subs` request there, where the cancelled call stands in the condition of
another call, has 80 bytes, needs 3,259 units in release 0.2, and would have a
condition of 11,855 nodes now. The other operations of C5 run out with 21 layers
at the earliest, of `max_depth`, or, for `subs`, also of `max_work`: `eval` with
layers that hold `and` around `or` had answers up to 31 layers and has none from
21 on. In all operations a request that failed with another error can fail with
`ResourceLimit` instead (C8): with the calls $r_n$, `f-subs` from 2 layers on,
`f-diff` from 3 on (in `x` with `x: real` in the `scope`; without the third
change, from 4 on), and `f-refine` from 4 on. `f-subs` and `subs` also run out
without any nesting where the bound value makes a part of the kept call too
large, since they compute it now: `subs` of `0*piecewise(x > 1, 1/x, t^4000)`
with `t = x^2` was `0*x^(-1)` and fails with `ResourceLimit` of `max_exponent`.
These numbers are the earliest that were found and not a bound. In the other
direction, some nestings that ran out of a limit in release 0.2 have an answer
now (C6).

**The second change: substitution, `f-series` and `f-ask`.** It changes results
of `f-subs`, `subs`, `f-series` and `f-ask` and of no other operation of release
0.2:

- A part inside `defined` that has no value after a substitution makes `defined`
  false. `f-subs` of `piecewise(defined(piecewise(y != 2, 1/x, 5)), 3, 4)` with
  `x = 0` was `piecewise(defined(piecewise(y != 2, 0, 5)), 3, 4)` in release
  0.2, which is 3 at $y = 1$, where the request means 4. Now it is
  `piecewise(defined(piecewise(y != 2, acos(exp(1))^(-1), 5)), 3, 4)`, which is
  4 there: the part is written as a term that has no value anywhere, and which
  term that is, is not a convention. The same holds for the calls outside their
  domain that release 0.2 wrote: `asin` and `acos` of `q*pi` with
  $\lvert q \rvert \ge 1/3$, `asin`, `acos` and `atan` of a non-real algebraic
  number that is written as one constant `croot(p, k)`, or of a rational
  multiple of one, and `rootn` with a degree that is a kept zero, such as `0/y`.
  (`1 + i` and `croot(x^2 + x + 1, 1)`, which is written `-1/2 + i*sqrt(3/4)`,
  are sums and not one constant.) `f-subs` of
  `piecewise(defined(asin(x) - asin(z)), 3, 4)` with `x = pi` and `z = pi` is 4
  in both releases, but that of
  `piecewise(defined(piecewise(y > 0, asin(x) - asin(z), 5)), 3, 4)` was
  `piecewise(defined(piecewise(y > 0, 0, 5)), 3, 4)` in release 0.2, which is 3
  for $y \gt 0$, where the request means 4. A call such as `asin(1 + pi)`,
  `asin(8*pi/25)` or `asin(exp(1))`, which the library does not find to be
  outside its domain, stays as in release 0.2, and with `1 + pi` in place of
  `pi` this answer is still 3. [FEX-R13](../functions/contract.md#fex-r13) says
  what is found; what this list says of a part without a value holds where this
  is found. `subs` does the same, so a division by 0 inside `defined` is no
  longer an error of `subs`: `subs` of `piecewise(defined(1/x), 3, 4)` with
  `x = 0` failed with `DivisionByZero` and is `4` now, as it is with `f-subs` in
  both releases. Outside `defined` it still fails where the part is built. A
  branch that such a `defined` leaves out is not built: `subs` of
  `piecewise(defined(1/x), 1/x, 2)` with `x = 0` was `DivisionByZero` and is
  `2`. An `OutsideDomain` of such a branch goes in the same way: `subs` of
  `piecewise(defined(asin(x)), log(z), 5)` with `x = pi` and `z = 0` was
  `OutsideDomain` and is `5`. The other kinds of errors fail inside `defined` as
  well. Where another part of the input fails too, the error of that part is
  reported now in place of `DivisionByZero`: `OutsideDomain` for `subs` of
  `piecewise(defined(1/x), 3, 4) + 1/log(x)` with `x = 0`, or `ResourceLimit`
  where that part runs out of a limit. The domain of a cancelled function is
  lost here too, so an answer that `subs` gives now in place of `DivisionByZero`
  can be wrong: that of
  `piecewise(defined(0*log(piecewise(x > 1, 1/x, x))), 3, 4)` with `x = 0` is 3,
  where the request means 4. It can be wrong also where the error was right:
  `subs` of `piecewise(defined(1/t), 5, 0*log(t))` with `t = 0` was
  `DivisionByZero` and is `0`, although `log(0)` has no value. An answer that
  was right can become wrong for the same reason, or lose its value (the result
  has no value, or its condition does not hold, also at every point), in
  `f-subs` and in `subs`, where release 0.2 made a second error that made up for
  the lost domain. In one such case the lost domain selects a branch that has no
  value and that release 0.2 gave one: `f-subs` of
  `piecewise(defined(piecewise(defined(0*log(u)), 1/t, 5)), 3, 4)` with `t = 0`
  was `piecewise(defined(piecewise(defined(0), 0, 5)), 3, 4)`, which is 3, and
  is `piecewise(defined(piecewise(defined(0), acos(exp(1))^(-1), 5)), 3, 4)`
  now, which is 4. At $u = 0$ the request means 3, since `log(0)` has no value.
  At every other $u$ it means 4, and the answer of release 0.2 was the wrong
  one. In another one a comparison beside the lost domain has no truth value and
  had one in release 0.2, and then its answer can be right at every point: that
  of
  `piecewise(defined(piecewise(and(1/u == 0, defined(0*log(u))), 1, 2)), 3, 4)`
  with `z = 1` was `piecewise(defined(2), 3, 4)`, which is 3, as the request at
  every $u$, and is
  `piecewise(defined(piecewise(and(u^(-1) == 0, defined(0)), 1, 2)), 3, 4)` now,
  which is 4 at $u = 0$. The second error can also be another one that this
  change corrects, such as the use of a fact of `scope` about a bound symbol
  (below): `f-subs` of
  `piecewise(defined(substitute(piecewise(x > 0, 1/z, 0*log(u)), x = y)), 3, 4)`
  with `scope=x: positive, u: zero`, `binding=z = 0` and `binding=y = -1` was
  `4`, which is right, and is 3 now. An answer loses its value in `f-subs` of
  `piecewise(defined(piecewise(defined(0*log(t)), 1/t, 5)), x, undefined)` with
  `t = 0`, which means $x$: it was `x` with the condition
  `defined(piecewise(defined(0), 0, 5))`, which holds, and has the condition
  `defined(piecewise(defined(0), acos(exp(1))^(-1), 5))` now, which holds
  nowhere.
- Inside `defined` and in the first operand of a `substitute` or of a
  `derivative`, `f-subs` writes a truth value for a condition only where the
  condition has this truth value at every point that the `scope` allows, but for
  a part that cancels in it and leaves no domain, as "What stays as it was"
  lists them. `f-subs` of `substitute(piecewise(1/t == 0, 1, 2) + w, w = 1)`
  with `z = 1` was `substitute(2 + w, w = 1)` in release 0.2, with a condition
  that holds at $t = 0$, where the request divides by 0. Now it is
  `substitute(w + piecewise(t^(-1) == 0, 1, 2), w = 1)`. In the same way
  `1/t != 0` is not written as `t != 0` there. At every other place the
  condition of the result says where the condition has no truth value, and it is
  decided by the same rules as in release 0.2: `f-subs` of
  `piecewise(1/t == 0, 1, 2)` with `z = 1` is `2` with the condition `t != 0` in
  both releases. Such a result still changes where a condition inside one of
  these places stays that release 0.2 decided. A condition in a value that a
  `substitute` outside these places binds is decided in the text, but it stays
  in the condition of the result, which holds `defined` of the whole call:
  `f-subs` of `substitute(x, x = piecewise(1/u == 0, 1, 2))` with `z = 1` is
  `substitute(x, x = 2)` in both, and its condition now also holds
  `defined(substitute(x, x = piecewise(u^(-1) == 0, 1, 2)))`, which makes it
  longer and means the same. In the library, `FunctionValue::substitute` keeps
  such a condition in the whole term of a value that `FunctionValue::new` made,
  whose condition need not cover the term. So it can lose an answer there, also
  where the given condition covers the term: with the condition `u != 0`, the
  value of `piecewise(1/u == 0, 1/t, x)` gave `x` for `t = 0` in release 0.2,
  which is right, and fails with `OutsideDomain` now. A decoded value counts as
  such a value; one that `FunctionValue::from_term` or `FunctionValue::parse`
  made does not. A comparison or a property predicate that still has a
  `piecewise`, a `substitute` or a `derivative` in an operand is not decided by
  itself in these places, also where the `scope` gives the operand a value
  everywhere; another part of an `and` or an `or` around it can decide the
  whole. `subs` decides no comparison and no property predicate in either.
- In `f-subs`, a fact of `scope` about a symbol decides no condition in the
  first operand of a `substitute` that binds this symbol, or of a `derivative`
  by it. `f-subs` of `substitute(piecewise(x > 0, 1, 2), x = y)` with
  `scope=x: positive` and `binding=y = -1` was `substitute(1, x = -1)` in
  release 0.2, where the request means 2, and is
  `substitute(piecewise(x > 0, 1, 2), x = -1)` now. A branch that release 0.2
  left out by such a fact, or by a truth value of the kind above, is computed
  now, and a limit that it runs out of fails the request: `f-subs` of
  `derivative(piecewise(x > 0, x, t^4000), x, 1)` with `scope=x: positive` and
  `binding=t = 2^4000` was `derivative(x, x, 1)` and is `ResourceLimit`.
- In `f-subs`, a branch that has no value no longer fails the request in the
  first operand of a `substitute`, or of a `derivative` of order 1 or more,
  where the condition of its `piecewise` stays undecided. The branch is written
  as such a term without a value. `f-subs` of
  `derivative(piecewise(y > 0, x, 1/t), x, 1)` with `binding=t = 0` was
  `OutsideDomain` in release 0.2 and is
  `derivative(piecewise(y > 0, x, acos(exp(1))^(-1)), x, 1)` now, which is 1
  where $y \gt 0$ and has no value elsewhere. So a request of the kind above
  keeps an answer: the same with `x > 0` in place of `y > 0` and
  `scope=x: positive` was `derivative(x, x, 1)` and is
  `derivative(piecewise(x > 0, x, acos(exp(1))^(-1)), x, 1)`. As in release 0.2,
  the request fails where both branches are found to have no value, where the
  condition is decided and the branch that it selects has none, and where an
  operand of the condition has none, unless the `piecewise`, or in the last case
  the operand, stands inside a `defined`. In none of these cases does it fail
  where the `piecewise` stands in a branch of another one that can be left out
  itself. That branch then has no value, unless another part of an `and` or an
  `or` can decide the condition: `f-subs` of
  `derivative(piecewise(w > 0, x, piecewise(1 > 0, 1/t, 2)), x, 1)` with
  `binding=t = 0` was `OutsideDomain` and is
  `derivative(piecewise(w > 0, x, acos(exp(1))^(-1)), x, 1)`. Nor does it fail
  there, as in release 0.2, where the bindings are not written into the call but
  stand around it in a `substitute`; the domain of a value that the call itself
  binds, such as `log(t)`, still stands in the condition and can fail the
  request, as in release 0.2. The answer can have no value at any point that the
  `scope` allows, where the input has none: `f-subs` of
  `derivative(piecewise(0/u == 0, 1/t, x), x, 1)` with `scope=u: zero` and
  `binding=t = 0` was `derivative(x, x, 1)` in release 0.2, which is 1, and is
  `derivative(piecewise(0*u^(-1) == 0, acos(exp(1))^(-1), x), x, 1)` now. A
  cancelled function loses its domain as everywhere else, so such an answer can
  be wrong where that happens: `f-subs` of
  `derivative(piecewise(y > 0, 0*log(u), 1/t), x, 1)` with `binding=t = 0` was
  `OutsideDomain` and is
  `derivative(piecewise(y > 0, 0, acos(exp(1))^(-1)), x, 1)` now, which is 0 at
  $u = 0$ and $y = 1$, where the request has no value. A `piecewise` that stays
  now can also hide a base that is 0, or an argument outside a domain, that
  release 0.2 found after it had chosen the branch. Then the request has an
  answer although no branch is without a value: `f-subs` of
  `derivative(x/piecewise(1/u == 0, 1, t), x, 1)` with `binding=t = 0` was
  `OutsideDomain` and is `derivative(x*piecewise(u^(-1) == 0, 1, 0)^(-1), x, 1)`
  now, which has a value nowhere, as the request. The old error can also have
  been wrong: `substitute(1/piecewise(x > 0, t, 1), x = -1)` with
  `scope=x: positive` and `binding=t = 0` means 1, was `OutsideDomain` and is
  `substitute(piecewise(x > 0, 0, 1)^(-1), x = -1)` now, which is 1. The same
  rule holds outside these operands for a `piecewise` whose condition still
  holds another `piecewise` inside a `defined`, a `substitute` (its bound values
  included) or a `derivative` after the substitution, and for every `piecewise`
  in the branches of such a one, since its condition can stay undecided now
  where release 0.2 decided it: `f-subs` of
  `piecewise(defined(piecewise(1/u == 0, 1, 1/t)), 1/t, 0)` with `binding=t = 0`
  was `0` and is
  `piecewise(defined(piecewise(u^(-1) == 0, 1, acos(exp(1))^(-1))), acos(exp(1))^(-1), 0)`
  now, which is 0 as well. With `piecewise(y > 0, 1/t, 5)` for the second `1/t`
  and `7` for the `0` it was `7` and still is 7 at every `u`. With `y > 0` in
  place of `1/u == 0` the first of these requests was `OutsideDomain` and has an
  answer now, which has no value for $y \gt 0$, as the request. As in release
  0.2, the request still fails where the condition of the value names an operand
  without a value in that branch, or one with such a branch that this rule does
  not allow in the operand itself, as it does with `log(x/t)` or
  `log(piecewise(y > 0, 1/t, 5))` for the second `1/t`. At every other place
  outside `defined`, and in `subs` in these operands too, such a branch fails
  the request as in release 0.2: `f-subs` of `piecewise(y > 0, x, 1/t)` and
  `subs` of `derivative(piecewise(y > 0, x, 1/t), x, 1)` with `binding=t = 0`.
- Where `f-series` has coefficients, its condition holds the poles of the
  parameters that no coefficient shows. For every negative power in the
  expression that it expands whose base does not hold the variable, the
  condition says that the base is not 0, unless a coefficient holds a negative
  power of the same base. A power of a constant that the rule above does not
  count is left out, and the `scope` does not simplify this part. Such a pole
  can stand in a term that the order cuts off: for `x^2/y` with `center=0` and
  `order=1` the condition was `true` in release 0.2 and is `y != 0` now. Or it
  stands beside a factor that has no coefficient, because it is 0 or because its
  coefficients cancel: the series in `x` of `(x*(x + 1) - x^2 - x)/y + x` and of
  `(sin(x)^2 + cos(x)^2 - 1)/y + x` with `center=0` and `order=6` are `x` in
  both releases, with the condition `true` in release 0.2 and `y != 0` now. A
  pole that a coefficient shows under another base is named as well, which says
  nothing new: `x/(y^2 + y) - x^3/y` with `order=2` has the coefficient
  `(y + y^2)^(-1)` and gets `y != 0`. **This changes the condition of released
  results also where nothing cancels**; no other part of the answer changes. In
  a fixed set of 13,131 requests of `f-series`, no condition of a series with
  coefficients changes; that says little, since only 99 of them have a pole of a
  parameter in a coefficient.
- The condition of `f-subs` holds the poles of every bound value, wherever the
  symbol stands and also when it is no longer in the result, as it does in
  release 0.2 for a value such as `log(t)`. Which poles these are is the rule of
  `f-ask` below: a power below an `and` or an `or` in the value, or inside
  `defined`, is not named, so with `x = piecewise(or(z > 0, 1/t > 0), 1, 2)` the
  condition does not hold `t != 0`. `f-subs` of `0*x` with `x = 1/t` had the
  condition `true` in release 0.2 and has `t != 0` now. **This changes the
  condition of released results also where nothing cancels**, and also where the
  result shows the pole: `f-subs` of `x` with `x = 1/t` is `t^(-1)` in both
  releases, with the condition `t != 0` now. It is so as well where the input
  reads the symbol only inside `defined`: `f-subs` of
  `piecewise(defined(x), 3, 4)` with `x = 1/t` is
  `piecewise(defined(t^(-1)), 3, 4)` in both, with a condition that held at
  $t = 0$, where the text is 4, and that holds `t != 0` now. A caller who wants
  the 4 has to write `1/t` for `x` in the input. The `scope` simplifies this
  condition as every other of `f-subs`, so an answer becomes `OutsideDomain`
  where the condition simplifies to `false`: `f-subs` of `0*x` with `x = 1/t`
  and `scope=t: zero` was `0` with the condition `true` and fails now, as it
  does in both releases with `x = log(t)`. With `x = 1/sin(t)` it is `0` with
  the condition `sin(t) != 0`, which this `scope` does not decide. `subs`, whose
  result has no condition, does not report the poles of a bound value: with
  `x = 1/t` its result for `0*x` is `0`. In a fixed set of 39,393 requests of
  `f-subs` and `subs`, no result changes; that says little, since all of them
  bind `1` or `y`.
- The condition of `f-ask` also says that the base of every negative power that
  stays in the input is not 0, by branch where the power stands in a
  `piecewise`. A power inside a `substitute`, a `derivative` or `defined` is
  left out, since the condition holds the domain of such a call already, and so
  is a power of a constant that the rule above does not count. A power below an
  `and` or an `or` is left out as well: for the condition `c` of each
  `piecewise` that stays outside such a call, the condition of the answer holds
  that `c` or `not(c)` is true, which is not so where `c` has no truth value.
  `f-ask` of `1/x` with `property=real` and `scope=x: real` is
  `true; evidence: proved` with the condition `true` in release 0.2 and `x != 0`
  now, and that of `piecewise(and(1/x > 0, x < 3), 1, 2)` keeps its line byte
  for byte. **This changes the condition of released results also where nothing
  cancels**, for every input that keeps such a power, but for one below an `and`
  or an `or`. A power outside every branch changes nothing either where `b != 0`
  stands already in the whole condition for its base `b`. For a power in a
  branch the condition stays only where the part that is added is word for word
  a part of it already, as for `piecewise(x != 0, 1/x, 0)`. Otherwise it gets
  longer, also where it says nothing new: that of
  `piecewise(x == 0, 1, sin(x)/x)` was `or(x == 0, not(x == 0))` and gets
  `or(x == 0, and(x != 0, not(x == 0)))` beside it, and that of
  `log(y) + piecewise(x > 0, 1/y, 2)` holds `y != 0` twice. The truth value, the
  evidence and the scope of the answer stay, and an input that keeps no such
  power keeps its line byte for byte: `f-ask` of `log(x)` has the condition
  `x != 0` in both releases. In a fixed set of 13,131 requests of `f-ask`, the
  condition of 528 changes. Where a cancelled call or `piecewise` leaves no
  domain inside `defined`, the value can take another branch than the input, and
  the condition then says nothing about a point where the input has a value: for
  `piecewise(defined(0*log(x)), 1/x, 5)` the condition was
  `or(defined(0), not(defined(0)))` in release 0.2, and now it is false at
  $x = 0$, where the input is 5. No answer becomes wrong by this. The same holds
  for the condition of an `unevaluated` series and, for a bound value, of
  `f-subs`: that of `y` with `x = piecewise(defined(0*log(t)), 1/t, 5)` is false
  at $t = 0$ now, where the bound value is 5.
- Where the answer of `f-series` is `unevaluated`, its condition says the same
  as that of `f-ask` about the negative powers that stay in the input, by the
  same rule. In `y` with `center=0` and `order=1`, `abs(y)/x` had the condition
  `true` in release 0.2 and has `x != 0` now, and `abs(y)/y` has `y != 0`. The
  `scope` does not simplify this part: with `scope=x: zero`, `abs(y)/x` stays
  `unevaluated` with the condition `x != 0`. No such answer becomes
  `OutsideDomain`. **This, too, changes released results where nothing
  cancels**; no other part of the answer changes, and an error keeps its line
  byte for byte. In the same set of 13,131 requests of `f-series`, the condition
  of 47 changes, all of them `unevaluated`.

An answer of `f-ask`, `f-series` or `f-subs` can also become `ResourceLimit`,
since its condition is longer now or since `f-ask` and `f-series` read the
expression, and `f-series` the coefficients, once more, even where the condition
stays the same: `f-ask` of the sum of `piecewise(and(1/x > k, y > k), k, z)` for
`k` from 1 on runs out of `max_work` from 148 terms on, instead of 151 in
release 0.2, without the writing of the line (with it, from 129 on in both). The
table gives the least number of layers from which a nested request runs out of a
default limit, in release 0.2 and now, with the writing of the line included.
The layer `q` inside the first one is `1/x`, and `i` counts the layers from 0;
the last two rows count the terms and the factors, with `k` from 1 on. `f-ask`
has `property=real` and `scope=x: real, y: real`. The nest is expanded in `z`
with `center=0` and `order=1`, for `unevaluated` after a multiplication by
`abs(z)`. For `f-subs` it is the value that is bound to `x` in the input `x`,
with `t` in place of its own `x`:

| Layer | `f-ask` | `f-series`, `unevaluated` | `f-series`, coefficients | `f-subs` |
| --- | --- | --- | --- | --- |
| `exp(1/(q - 1))`, or `abs` for `exp` | 43, 25 | 42, 24 | 43, 35 | 43, 23 |
| `sqrt(1/(q - 1))` | 43, 24 | 42, 23 | 43, 34 | 43, 22 |
| `1/(exp(q) + y)` | 43, 21 | 42, 20 | 43, 31 | 43, 20 |
| `1/(q + 1)` | over 60, 32 | over 60, 31 | over 60, 53 | over 60, 30 |
| `tan(1/(q - 1))` | 18, 16 | 17, 16 | 18, 17 | 17, 15 |
| `asin(1/(q - 1))` | 13, 12 | 4, 4 | 4, 4 | 4, 4 |
| `log(1/(q - 1))` | 19, 17 | 4, 4 | 4, 4 | 4, 4 |
| `piecewise(q > i, 1/(x - i - 1), 1/(y - i))` | 18, 16 | 17, 15 | no coefficients | 15, 13 |
| `piecewise(not(q > i), 1/(x - i - 1), 2)` | 18, 14 | 16, 13 | no coefficients | 15, 12 |
| `piecewise(and(q > i, 1/(x - i) > y), 1/(x - i - 1), 2)`, or `or` for `and` | 8, 8 | 7, 7 | no coefficients | 7, 7 |
| a sum of terms `1/(x - k)` | 321, 207 | 224, 158 | 209, 162 | 205, 129 |
| a product of factors `1/(x - k)` | 277, 193 | 163, 129 | 176, 139 | 174, 129 |

In both releases, the conditions of the row with the `and` about double with
each layer, and those of `f-series` for `log` and `asin` grow faster still.

A division below an `and` or an `or` does not lengthen a condition: with the
layers `and(or(q, 1/(x - i - 1) > y), 1/(y - i - 1) > x)` or
`not(or(q, 1/(x - i - 1) > y))` around `x > 0`, in the condition of one
`piecewise`, the four requests above have an answer with 60 layers in both
releases, and the conditions are the same. With a function that has a domain,
such as `log(x - i - 1)` in place of `1/(x - i - 1)`, each layer of the first
kind makes the condition about four times as long, in both releases alike:
`f-ask` runs out from 5 layers on and `f-series` from 4 on, and with layers of
the second kind from 9 and 8 on.

Where the order cuts the nest off, or where it stands beside a factor that is 0,
`f-series` names all its poles: `z^2` times the nest plus `z`, and
`z*(z + 1) - z^2 - z` times the nest plus `z`, run out from 22 to 29 layers on
for the first three rows of the table, instead of 25 to 37.

The other changes of `f-subs`, those inside `defined` and in the first operand
of a `substitute` or of a `derivative`, change the work where conditions stand
there. A condition that release 0.2 replaced by a truth value and that stays now
costs what an undecided one costs there, and the branches that release 0.2 left
out by a fact about a bound symbol are built. On the other hand, the domain of a
nest is no longer computed for every condition in it. The table gives the least
number of layers as above, for layers around `x` in the first operand of
`derivative(q, x, 1)`:

| Layer | Request | Release 0.2 | Release 0.3 |
| --- | --- | --- | --- |
| `piecewise(1/log(1/q) != 0, x*(i + 2), 1/(y - i))` | `binding=z = 1` | 3 | 9 |
| `piecewise(1/q != 0, x*(i + 2), 1/(y - i))` | `binding=z = 1` | 5 | 15 |
| `piecewise(1/q == 0, x*(i + 2), 1/(y - i))` | `binding=z = 1` | 17 | 15 |
| `piecewise(q > 0, x*(i + 2), 1/(y - i))` | `scope=x: positive`, `binding=y = 1/2` | 20 | 16 |

In the first operand of `substitute(q, x = t)` the numbers are the same, and
inside `defined` release 0.3 runs out from 11, 17, 17 and 20 layers on. A
condition outside these places can stay undecided as well, because one inside
them does: with the layer
`piecewise(piecewise(defined(piecewise(1/u == 0, 1, 1/t)), q, 2) == 2, x, 1/(t + i + 1))`
around `x` and `binding=t = 0`, `f-subs` runs out from 3 layers on, instead of
20 in release 0.2. One layer is enough where the other branch has a condition of
its own: `f-subs` of
`piecewise(piecewise(defined(piecewise(1/u == 0, 1, 1/t)), 1, 2) == 1, 1/t, piecewise(1/w == 0, 0, y))`
with `binding=t = 0` is `y` in release 0.2 and needs more than the default
`max_nodes` now. An answer that is lost can have been right: `f-subs` of
`derivative(piecewise(x > 0, x, t^3), x, 1)` with `scope=x: positive` and
`binding=t = 2^2000` was `derivative(x, x, 1)`, and is a `ResourceLimit` of
`max_integer_bits` now. Most such requests have an answer with a few times the
default limits, but some need far more: `f-subs` of
`piecewise(y > 0, piecewise(is_positive(piecewise(and(defined(piecewise(and(1/u == 0, y > 0), 1, 1/t)), defined(x)), 1, -1)), x/t, piecewise(1/w == 0, 0/u, x)), q)`
with `binding=t = 0` and `binding=q = 2` took 6,632 units of work in release
0.2, and now takes 5,914,929 and more than 128 times the default `max_nodes`. An
answer that keeps such a condition can also run out when a second substitution
is made in it, even of a symbol that it does not hold: in a session, `f-subs` of
`piecewise(derivative(piecewise(1/u == 0, 2, x), x, 1) - derivative(x, x, 1) == 0, log(w), 1/t)`
with `binding=t = 0` has an answer, and `binding=u = 2` in that answer does not,
while both bindings in one request give `log(w)`. The second substitution can
also fail with `OutsideDomain`, under every limit, where it had an answer. The
term `acos(exp(1))^(-1)` that the first answer holds is not found to have no
value when it is read again: the answer to `f-subs` of
`piecewise(defined(piecewise(1/u == 0, 1, 1/t)), 1/w, 5)` with `binding=t = 0`
fails with `binding=u = 1` and `binding=w = 0`, while all three bindings in one
request give `5`, as in release 0.2. Or a condition that stays holds a pole that
release 0.2 had removed: the answer to `f-subs` of
`substitute(piecewise(or(1/u == 0, y > 0), s, 5), s = 2)` with `binding=z = 1`
fails with `binding=u = 0` and `binding=y = 1`, as all three bindings in one
request do in both releases. More is lost where release 0.2 replaced a whole
nest by one branch and the nest stays now: with the layers
`substitute(q, x = t)` and `piecewise(exp(q) == 0, i, 0/(x - i))` in turn around
`x` and `binding=z = 1`, a request runs out with 4 layers and with every larger
even number of layers that was tried, up to 30, and release 0.2 has an answer
for all of them. One layer is enough below an `and` or an `or`: `f-subs` of
`piecewise(and(0*substitute(piecewise(1/x == 0, 2, 1), x = t) == 0, t == 0), 1, 2)`
with `z = 1` has an answer in release 0.2 and needs more than the default
`max_nodes` now; the same request with `1/x == y`, which no release decides, in
place of `1/x == 0` does so by the first change already. `subs` decides no
comparison and loses no answer to this. It can lose one where it writes
`acos(exp(1))^(-1)` for the shorter `asin(pi)`: with `x = pi`, the sum of
`piecewise(defined(piecewise(y > k, asin(x), k)), k, z)` for `k` from 1 on runs
out from 151 terms on, instead of 161 in release 0.2, with the writing of the
line included. These numbers, too, are the earliest that were found and not a
bound.

The poles of the bound values also count where there are many of them: with
`x0 = piecewise(y > 0, 1/t0, 1)`, `x1 = piecewise(y > 1, 1/t1, 1)` and so on,
`f-subs` of `x0 + x1 + ...` runs out from 65 bindings on, instead of 97 in
release 0.2, with the writing of the line included.

Larger limits give these answers back. Of 633 nested requests of `f-subs` that
have an answer in release 0.2 and lose it to this change, 559 have one again
with `max_work` 200,000 and `max_nodes` 16,384, twice the defaults, and all of
them with `max_work` 5,000,000, `max_nodes` 350,000, `max_storage_bytes`
3,000,000 and `max_output_bytes` 700,000.

**The third change: the conditions of `f-diff`.** It changes results of `f-diff`
and, for the same input, of no other operation of release 0.2. A request that
reads an answer of `f-diff` reads the changed one.

*Requests that run out of a limit (C5, C6 and C8).* The conditions of some
answers are longer, and their requests run out of a default limit earlier, also
with an `order` of 1, without a `scope` and without any nesting. The table gives
examples of the kinds of requests for which the largest losses were found by
trying some thousands of requests. They are no bound: another request of these
kinds can lose more, and there can be other kinds. The requests are for `f-diff`
in `y`. The numbers are the least $n$ without an answer, and in parentheses the
least one with the writing of the line included, which was measured for the
build before this change and not for release 0.2. `q` is written for the layer
$q_{n-1}$ below, where $q_0$ is `y`, and `p` for $p_n = 1/(p_{n-1} - n)$, where
$p_0$ is `y`. The limit is mostly `max_work`:

| Kind | Request | `order`, `scope` | Release 0.2 (build before) | Release 0.3 |
| --- | --- | --- | --- | --- |
| Layers in a condition | `piecewise(or(q < n, 1/(x - n) != 1), y, n)` | 1 | 8 (7) | 6 (6) |
| | the same | 2 | 7 (6) | 6 (5) |
| | `piecewise(and(q > x, 1/(x - n) < t), y, n)` | 1 | 8 (7) | 5 (5) |
| | `piecewise(or(q < 1/x, 1/x <= n, not(1/(x - n) >= t)), y, y)` | 2 | 8 (8) | 4 (4) |
| | `piecewise(not(and(q != t, 1/(x^2 - n) <= 1/t)), y, y + n)` | 3, `y: positive` | 6 (6) | 1 (1) |
| Layers in a branch | `piecewise(or(y < n, 1/(x - n) != 1), q, y)` | 1 | 16 (13) | 14 (12) |
| | `piecewise(or(x < n, 1/(y^2 - n) != 1), q, n)` | 2 | 4 (4) | 3 (3) |
| | `piecewise(and(y != n, 1/(y + n) != 1), n, q)` | 2 | 5 (5) | 4 (4) |
| | `piecewise(or(y < n, 1/(x - n) < 1), n, q)` | 3 | 62 (55) | 41 (35) |
| $n$ operands of a condition | `piecewise(or(y < 1, 1/(y - 1) != 1, ..., 1/(y - n) != 1), y, 5)` | 1, `y: real` | 62 (48) | 46 (36) |
| | the same with `x < 1` in place of `y < 1` | 1 | 63 (48) | 46 (36) |
| | the same | 2 | 12 (9) | 8 (6) |
| | `piecewise(or(x < 1, 1/(y - 1) == x, ..., 1/(y - n) == x), y^2, 5)` | 2 | 15 (10) | 9 (8) |
| | `piecewise(and(y > 1, 1/(x - 1) < t, ..., 1/(x - n) < t), y^2, 5)` | 2, `y: real` | 16 (11) | 9 (7) |
| | `piecewise(and(y > 1, 1/(x*y - 1) != 1, ..., 1/(x*y - n) != 1), y, 5)` | 2, `y: real` | 8 (5) | 5 (4) |
| $n$ quotients in an operand | `piecewise(or(y < 1, p < 1), y, 5)` | 1, `y: real` | 59 (59) | 28 (24) |
| | `piecewise(and(y > 1, p != 1), y, 5)` | 2, `y: real` | 26 (26) | 9 (7) |
| | `piecewise(p <= 1, y, 5)` | 2, `y: real` | 19 (13) | 13 (10) |
| | `piecewise(or(y <= 1, 1/(y - 1) + ... + 1/(y - n) <= 1), y, 5)` | 2, `y: real` | 16 (13) | 9 (6) |
| $n$ summands | the sum of `piecewise(and(y > k, 1/(x - k) < t), y^2, k)` for $k$ from 1 to $n$ | 1 | 31 (25) | 23 (19) |
| | the same | 2 | 20 (17) | 13 (12) |
| The order $n$ | `piecewise(1/(y - 1) < 1, 2, 2)` | `y: real` | 5 (4) | 4 (4) |
| | `piecewise(y/y <= 1, 1, 1)` | `y: real` | 6 (5) | 4 (4) |
| | `piecewise(and(x > 1, acos(1/y) > 0), y, 2)` | `y: real` | 3 (2) | 2 (2) |
| | `piecewise(and(x > 1, 1/y > 1), x, 1)` | `y: real` | 4 (3) | 3 (3) |
| | `piecewise(and(1/x != 1, 1/(y - 1) != 1), 1, 1)` | | 5 (4) | 4 (4) |
| | `piecewise(and(x < 1, 1/(y + 1) != 0, or(1/y != 1, y > 0)), undefined, 1)` | | 12 (11) | 4 (4) |
| | `piecewise(and(x > 0, y/x < 1), 1, 0)` | `x: real, y: real` | 4 (3) | 3 (3) |
| | `piecewise(and(y > 0, x > 0), 1, 0) + piecewise(or(y > 0, y < x), 1, 0)` | `y: real` | 8 (7) | 7 (7) |
| | `piecewise(or(y > 0, x > 0), 1, 0)*piecewise(or(y < 1, y < x), y, 0)` | `y: real` | 8 (7) | 7 (7) |

The last three rows are everyday requests: they have no pole or one only, and
run out with a higher `order`. Sums and products of two such `piecewise` lose
more answers than they get. That was measured for the 861 sums and the 861
products of each two of 42 short `piecewise` with one `and` or one `or` of two
comparisons without a pole, for `f-diff` in `x`, without a `scope` and with
`x: real`, with each `order` from 1 to 12 and computing only. Of 27,857 requests
with an answer in release 0.2, 341 have none now, all with an `order` from 6 to
9, and 2 others get one. Single functions of everyday kinds, such as absolute
values, tax brackets, splines and densities, rarely lose an answer: of 4,178
requests for 242 of them with an answer in release 0.2, measured in the same
way, one has none now, with the `order` 3, and 137 others get one.

Small requests with an `order` of 1 or 2 can lose their answer, too: many of
them have a function such as `log` or `acos` in an operand, or a comparison such
as `1/y == 0`, which is false wherever it has a truth value. These examples have
an answer in release 0.2 and none now; the numbers are the units of `max_work`
that they need, where the default limit is 100,000:

| Request | `order`, `scope` | Release 0.2 | Build before this change | Release 0.3 |
| --- | --- | --- | --- | --- |
| `piecewise(and(1/x <= 1, or(1/y == 0, acos(z) != 0)), y, 5)` | 1 | 43,248 | 43,248 | 120,392 |
| `piecewise(or(or(not(log(x) < 2), log(1/y) < x), log(x) < 1), y^2, x)` | 1 | 59,611 | 59,611 | 112,188 |
| `acos(asin(acos(y)) + asin(1/x))` | 1, `y: real` | 50,666 | 50,666 | 106,848 |
| `piecewise(and(log(1/y) != 1, log(x) < x), y, 2)` | 2, `y: real` | 47,107 | 47,107 | 106,541 |
| `0*piecewise(or(1/x < 1, 1/(x*y) != 0), 1, x)` | 2 | 12,251 | 80,453 | 123,443 |

Another kind is a nesting that is multiplied by 0. There the first change makes
the witness keep the whole nesting, and the two changes add up. For
$0 \cdot q_n$, the least $n$ without an answer is, computing only:

| $q_n$ | `f-diff` in | `order` | Release 0.2 | Build before this change | Release 0.3 |
| --- | --- | --- | --- | --- | --- |
| `piecewise(or(q < 1/x, 1/(x - n) < t), y, n)` | `y` | 1 | 8 | 5 | 4 |
| `piecewise(or(q > n - 1, y > n - 1), 1/(x - n), 1/(y - n + 1))` with $q_0 = x^{-1}$ | `x` | 1 | 8 | 6 | 4 |
| the same | `x` | 2 | 7 | 5 | 3 |
| `piecewise(and(q > n - 1, x > n - 1), 1/(x - n), 1/(y - n + 1))` with $q_0 = x^{-1}$ | `y` | 1 | 8 | 6 | 4 |
| the same | `y` | 2 | 6 | 5 | 3 |

A request that reads an answer of `f-diff`, by the text of its value or by a
name in a session, can lose its answer, too, where the `f-diff` still has one,
since the answer is longer. `f-diff` in `y` of
`piecewise(or(log(x) < 1, 1/y == 0), y, 5)` with the `order` 2 needs 39,172
units of `max_work` instead of 20,735. `f-ask` of the text of its value with
`property=real` needs 18,015 units in release 0.2. Now it fails when it reads
this text, which needs 11,877 nodes, where the default `max_nodes` is 8,192. In
a session, `f-subs` with `x = 3` of the answer of `f-diff` in `y` for
`piecewise(or(1/y != 1, log(y) != 1), y^2, x)` with the `order` 1 and
`scope=y: real` needs 52,134 units in the build before this change and runs out
of `max_nodes` now. Both have an answer with `max_nodes` 16,384.

Other requests run out later. Without its `scope`, the first request with $n$
operands has no answer from $n = 85$ (77) on instead of 65 (56), and
`piecewise(1/y != 1, y, x)` with `scope=y: real` has none from the order 6 (6)
on instead of 4 (4).

Of 23,100 random requests with an `order` of 1 to 3, most of whose operands are
rational functions, 58 that have an answer in release 0.2 run out of a default
limit now, and 154 that ran out have an answer: 30 and 3 of the 20,843 with an
`order` of 1 or 2, and 28 and 151 of the 2,257 with the `order` 3. With the
writing of the line included, the numbers against the build before this change
are 55 and 191: 43 and 4, and 12 and 187. With functions in the operands, more
answers are lost. That was measured with random requests that are one
`piecewise` with two to four comparisons, 6,000 for each `order` and for each of
two kinds of operands, computing only. Where all operands are rational
functions, 0, 12 and 61 of them lose their answer with the `order` 1, 2 and 3,
and 0, 0 and 386 get one. Where most operands hold `log`, `sqrt`, `acos`, `abs`
or `exp`, 74, 145 and 117 lose it, and 0, 25 and 200 get one. Larger limits give
the answers of the 23,100 requests back: 34 of the 58 with `max_work` 200,000
and 47 with `max_nodes` 16,384 as well, both twice the defaults, and all of them
with `max_work` 1,000,000, `max_nodes` 65,536 and `max_output_bytes` 524,288.
These last limits give back all answers that the other random requests lose,
too. Among the 23,100, the work of the requests with an answer in both releases
grew by a factor of 1.10 on the whole and of up to 62 for one of them, and one
that runs out now would need 109 times the work that it needed in release 0.2.
The work can also grow faster than before with the number of quotients in one
another, with any `order`: for $n = 4$, 8 and 16, the request with `p != 1`
above needs 33,445, 91,016 and 390,163 units instead of 15,139, 17,739 and
22,953, and with the `order` 1 it needs 3,601, 8,146 and 29,301 instead of
2,111, 2,535 and 3,397.

*Answers that were wrong and are right now (C9).* Where a rule of
differentiation holds only at some points, `f-diff` writes a guard into the
value and into the condition of the answer
([FEX-R11](../functions/contract.md#fex-r11)). In release 0.2 the guard took
over operands of an `and` or an `or` as they are. Where one operand decided the
whole and another one had no truth value, the guard could have none; then the
condition did not hold, and the answer said that there is no derivative. Now the
guard has a truth value wherever the input has a value, and it is left out where
both sides of it would be the formal `derivative` of the whole, as in the first
three of these requests:

| Request | Point | Release 0.2 | Release 0.3 |
| --- | --- | --- | --- |
| `f-diff` in `y` of `piecewise(or(y < 1, 1/x != 1), y, 5)` | $x = 0$, $y = -1$ | no derivative | 1 |
| `f-diff` in `y` of `piecewise(and(y > 1, 1/x != 1), y, 5)` | $x = 0$, $y = -1$ | no derivative | 0 |
| `f-diff` in `y` of `piecewise(or(y < 1, z < 1), y, 5)` | $y = -1$, $z = i$, where $i \lt 1$ has no truth value | no derivative | 1 |
| `f-diff` in `y` of `piecewise(or(y < 1, 1/y != 1), y, 5)`, `scope=y: real` | $y = 0$ | no derivative | 1 |

An answer that asks for the derivative of a factor that has none stays as it is:
see the fifth cause above.

*An error `OutsideDomain` that becomes an answer (C6), and the reverse (C1).*
Where the `scope` puts every point of a request on such a pole, release 0.2
could fail as a whole where release 0.3 has an answer: `f-diff` in `y` of
`piecewise(or(y < 1, 1/x != 1), y, 5)` with `scope=x: zero` is 1 at $y = -1$. An
answer with a condition that holds nowhere can be `OutsideDomain` now: `f-diff`
in `y` of `piecewise(or(y > 1, 1/x != y), 1/x, 1/x)` with `scope=x: zero`, an
input that has no value anywhere.

*Answers that were right and are wrong now (C10).* They are of the fourth cause
alone: the input has a value at the point and none beside it, on one side or on
both, so that it has no derivative there. The condition of release 0.2 did not
hold there, and that of release 0.3 does. The row "near the point, by the third
change" in the table of C10 is an example.

*Answers that are written differently (C11).* The value, the condition or both
can be longer or shorter, and give the same derivative at all points but those
of C9 and C10. Where the input has no derivative, a condition that had no truth
value is often false now, and one that was false can have no truth value;
neither gives an answer. A different text needs no `and` and no `or` in the
input, since the operation writes such conditions itself, above all for an
`order` of 2 or more and where the `scope` says that the variable is real. The
table gives the number of answers that this change writes differently, for 1,008
inputs that are one `piecewise` with one comparison or predicate, and for 990
inputs without a `piecewise`, among them `log(log(1/y))`:

| `scope` | One comparison, `order` 1, 2, 3 | No `piecewise`, `order` 1, 2, 3 |
| --- | --- | --- |
| none | 0, 0, 90 | 0, 0, 0 |
| `y: real` | 0, 60, 172 | 1, 15, 68 |
| `y: positive` | 0, 15, 155 | 0, 0, 26 |
| `y: real, x: real` | 0, 153, 249 | 1, 81, 393 |

*Values that give no number now.* A value that means the same can give no number
for a point where the value of release 0.2, or of the build before this change,
gave the right one. This happens above all with an `order` of 2 or more and
rarely with the `order` 1. Three ways were found:

- The value holds a formal `derivative`, of the result of an earlier step or,
  with the `order` 1, of the input, and `f-subs` gives no number from it.
  Release 0.2 had written the derivative out, or `f-subs` decided there that
  another branch holds. For `f-diff` in `y` of
  `piecewise(or(x/y != 0, x > 2), y, 5)` with the `order` 3 and `scope=y: real`,
  `f-subs` of the value with `x = -1` and `y = 3` gives 0 in release 0.2. Now it
  gives a `substitute` of a `derivative`, with a condition that asks whether
  this is defined.
- The value holds an operand of the input that the value of release 0.2 did not
  hold, and this operand has no value at the point. Then `f-subs` of the value
  fails with `OutsideDomain`, as `f-subs` of the input does there, although the
  input has a value and a derivative at the point. For `f-diff` in `y` of
  `piecewise(and(1/y != 0, 1/x > 2, or(1/y != 1, 1/x == 0)), undefined, y)` with
  the `order` 1, `scope=y: real`, $x = 3$ and $y = 0$, `f-subs` of the value
  gives 1 in release 0.2 and fails now. `approx` of the value still gives 1,
  since it reads an `and` or an `or` that another operand decides.
- `approx` of the value is `Undecided` where it gave a number in the build
  before this change, since it does not decide an operand that the value holds
  now or has to compute a formal `derivative`. For `f-diff` in `y` of
  `piecewise(or(x/x == 1, y < 1), x, undefined)` with the `order` 1, $x = 3$ and
  $y = -1$, it gave 0 and does not decide `x/x == 1` now; `f-subs` of the value
  gives 0 as before.

A value that is longer can also run out of a limit when it is read, as said
above. The table counts points, up to four for each of 18,500 of the 23,100
random requests above, those without a complex number at their points, where
`f-diff` has an answer before and after this change and the input has a
derivative. The first number is that of the points for which the build before
this change gave a number, all of them right; then come those that have none
now, by the three ways and by a limit, and those that have one only now:

| Read by | `order` | Before | `derivative` | `OutsideDomain` | `Undecided` | A limit | Only now |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `f-subs` | 1 | 21,257 | 1 | 12 | 0 | 0 | 13 |
| | 2 | 5,637 | 8 | 0 | 0 | 5 | 0 |
| | 3 | 1,566 | 15 | 0 | 0 | 0 | 2 |
| `approx` | 1 | 22,380 | 0 | 0 | 9 | 5 | 2 |
| | 2 | 5,766 | 0 | 0 | 7 | 17 | 0 |
| | 3 | 1,584 | 0 | 0 | 15 | 3 | 2 |

Against release 0.2, by all changes together, `f-subs` gives no number now for
22 of 21,266, 21 of 5,645 and 21 of 1,574 such points, and a number only now for
13, 0 and 0. In 9,000 other random requests, in which the condition of an inner
`piecewise` repeats parts of that of an outer one, `approx` with the `order` 1
lost 67 of 4,156 numbers to a limit and got 29 others. For 100 functions of
everyday kinds with each `order` from 1 to 6, no number was lost by either way.
Short requests with poles lose more with a higher `order`: of 792 with the
`order` 3 that are one `piecewise` with two comparisons, `f-subs` at one point
gave a number for 124 in release 0.2, and for 24 of these it gives a formal
`derivative` now; of the 157 of them that had no answer in release 0.2, 148 have
one, whose value gives a formal `derivative` at this point, too.

**What stays as it was.** These hold in release 0.2 and in release 0.3:

- A cancelled call of a registered function keeps no domain: `f-refine` of
  `piecewise(defined(0*log(x)), 3, 4)` is `piecewise(defined(0), 3, 4)`, which
  is 3 also at $x = 0$.
- A cancelled `derivative` of order 1 or more that holds no scoped call keeps no
  domain of its own: `f-refine` of
  `piecewise(defined(0*derivative(abs(x), x, 1)), 3, 4)` is
  `piecewise(defined(0), 3, 4)`. Nor does a cancelled `piecewise` or
  `substitute` without a negative power. What is lost with such a `substitute`
  is only what a call, a `derivative` or a `piecewise` inside it loses, so it is
  no further cause of a wrong result.

The answers that C1, C2 and C3 take away are not given back in release 0.3, also
where the cancelled part has a value at every point, so that the kept witness
changes nothing: `alg` of `3 + 0*piecewise(2 > 1, 1, 1/sqrt(2))` fails. `subs`
writes the bound values into a kept call and the operations on function values
compute its parts, so they can fail there; `f-refine` of this input is `3` with
the condition `true`. The other operations of release 0.2 do not compute
the parts of a kept call. The second change gives a few answers of `f-subs` back
where a kept `piecewise` in the first operand of a `substitute` or of a
`derivative` has a branch without a value: `f-subs` of
`derivative(0*piecewise(x > 1, 1/x, log(t)) + y, y, 1)` with `binding=t = 0` has
an answer in release 0.3, as in release 0.2.

### The fallback line

A host writes the line of each request that ran in a prescribed step:

1. It writes the line under the context of the request.
2. When that fails and the outcome is an `Err`, of any kind, faults
   included, it writes the line again under
   `Context::new(Limits::new(), CancelFlag::new())`, with a fresh flag and
   no deadline, and the job publishes that line.

An outcome of `Settled::Value` or `Settled::State` is never written again:
under another context its line would escape the request's
`max_output_bytes` and `max_integer_bits`, so it has no line. The fallback
line is only published; the terminal state of the job still follows the
errors of the request, the failure of the line under the request's context
included, as [a job of several requests](#a-job-of-several-requests)
states. The same outcome gives the same bytes under every context, so the
bytes that the job publishes do not depend on where the line was written.

The step is sound because the length of an error line is bounded by
constants of the library, whatever the input and the limits that the caller
sets:

1. **No text of the caller.** An error line holds no display text, and
   neither its message nor the `Parameter(name)` of a `ResourceLimit` holds
   any text that the caller gave: the operation name, the variable, a role
   or the text of an operand. Text is pointed at only by the span and the
   location; an unknown role whose message named the role would make the
   line as long as the role. The messages of the library are fixed texts,
   to which `ResourceLimit` adds only the name of a limit, a missing role
   the name of the role in the signature, and three messages of `Internal`
   in `src/command/numerical.rs` the name of the operation. The last three
   report a table that does not match its signature, which no request
   reaches. A parameter name can come from a caller, since
   `Context::check_parameter(name, allowed, value)` is public, and inside
   the library a parameter limit can also be built directly with the
   crate-internal `LimitExceeded::new` and `Error::resource_limit`. So
   every place of the library that builds a `LimitId::Parameter`, through
   `check_parameter` or directly, takes its name from one fixed list of
   parameter names of the form `[a-z][a-z0-9_]*`, which this section keeps
   and review checks. The list is empty: no code of the library outside its
   tests builds a `LimitId::Parameter` yet, and the parameter limits of a
   host's own calls of `check_parameter` never reach an outcome of kalyx.
2. **A bound $d$ on the nested frames.** $d$ is the most nested frames that
   an error has, the frames after its entry frame and so the number of `>`
   in its location; it is fixed with the list of nested categories below.
   It is not taken from `max_frames`, which the caller sets for the context
   of the request to any `u64`, while the fallback line is written under
   `Limits::new()`. Two conditions make $d$ independent of the input and of
   the limits:
   1. no nested category occurs twice along one chain of an error, so $d$
      is at most the number of nested categories;
   2. nesting in the syntax adds no frame: nesting inside one operand, of
      parentheses, calls and the arguments of connectives, is shown only by
      the span, and a frame is added only where an operation enters a nested
      category through a fixed step of the library.

   User functions of release 0.3 bound call recursion with `enter_frame`
   against `max_frames` and add no nested error-frame category, so they do
   not break the first condition and $d$ stays 1; a later change that made
   error-frame nesting follow the input recursively would break the first
   condition, so that the location could grow without a bound that a limit
   controls, and would change the fallback step and require co-signature.
3. **Frame names from the library.** The name of a nested frame is the name
   of an operation of the dispatch table when its step is that operation,
   and otherwise a name from the fixed list of category names. A frame name
   is never a binding name, a variable, a role of the request or the name of
   a user function. A category name is never the name of an operation, and
   a later operation never takes a category name. Every frame name has the
   form `[a-z][a-z0-9-]*`, as every operation name has, and the index of a
   frame is written in decimal, as a version is. So a location shows no text
   of the caller. The list of nested categories, with the operations that
   enter them and the names of their frames:

   | Nested category | Entered from | Frame name |
   | --- | --- | --- |
   | A relation decided by `ineq` | `rel-and`, `rel-or`, `rel-not` | `ineq`, the name of the operation |
   | The evaluation at an algebraic number | `alg-at` | `algebraic-evaluation` |
   | The complex embedding of a number field | `field-value` | `complex-embedding` |
   | The test of membership in a set | `contains` | `membership` |

   The operations of all four categories (`alg-at`,
   `rel-and`/`rel-or`/`rel-not`, `contains`, and `field-value`) belong to
   release 0.2 and are registered in the dispatch table of this release.
   `session-set` enters the category of the operation that it runs, with its
   own name in the entry frame. An error in the reading of an operand and an
   error in the value of a binding are not categories: the entry frame names
   their operand by its index, and the span, where the error has one, points
   into it, so a category for them would name the same operand twice. The
   conditions of `rel-and`, `rel-or` and `rel-not` are read as a part of
   `ineq`, so an error of that reading has the frame of this category, as in
   the location `0>ineq#0`, also when the operand names a stored relation,
   which is not solved again. With these four categories, none of which
   enters another, $d = 1$.
4. **The bound of a line.** An `error-at` line has at most
   $B = 181 + K + Q + M + 20 + d \cdot (N + 22)$ bytes, and an `error` line
   fewer. 181 is the first field `error-at`, 8 bytes; the three versions, of
   at most 20 digits each, 60; the span, at most $20 + 2 + 20 = 42$; the
   scope, at most 9, `Temporary`; the allowed value, at most 20; the amount,
   at most 30, `Required(`, 20 digits and `)`; and the 11 tabs and the line
   feed, 12. $K$ is the longest name of an error kind; $Q$ the longest
   limit field, the larger of `Field(max_storage_bytes)`, 24 bytes, and
   `Parameter(`, the longest parameter name of the list and `)`; $M$ the
   longest escaped message of the library; and $20 + d \cdot (N + 22)$ the
   location, an index of at most 20 digits, then for each nested frame `>`,
   a frame name of at most $N$ bytes, `#` and an index of at most 20
   digits. Since every message is a fixed text with at most a name of the
   library added, $K$, $Q$ and $M$ are constants of the library. Their
   current values are $K = 24$, `ContradictoryAssumptions`; $Q = 24$,
   `Field(max_storage_bytes)`, since the list of parameter names is empty;
   $M = 1180$, the message of an unknown operation; $d = 1$;
   and $N = 20$, `algebraic-evaluation`, the longest frame name. So
   $B = 1471$, and $B \le$ 65,536, the default `max_output_bytes`. An error
   line holds no display text and the fallback line charges one work unit
   per byte, so a line of at most $B \le$ 65,536 bytes also fits the default
   `max_work` of 100,000 units, and under a fresh flag without a deadline
   its writing reports neither `Cancelled` nor `DeadlineExceeded`. A line of
   a value, a state or an answer is at most the `max_output_bytes` of the
   context of its request, and a fallback line is at most $B$. A later change
   may lengthen a message, add a longer
   name of an error kind or add a name to the list of parameter names, and
   update the current values of $K$, $Q$ and $M$ here, as long as every
   condition of the fallback step still holds: no text of the caller, the
   conditions (i) and (ii), the sources of frame names and $B \le$ 65,536.
   The frame names and $d$ are fixed with the list of nested categories,
   and a new category is co-signed.
5. **Evidence.** The deepest chain of an error has exactly $d$ nested
   frames; a deeply nested input, such as 1,000 levels of parentheses or
   1,000 levels of conditions under a raised `max_depth`, has at most $d$
   nested frames; the random requests check that every `Err` outcome has a
   line under `Context::new(Limits::new(), CancelFlag::new())` and at most
   $d$ nested frames; and every place of the library that builds a
   `LimitId::Parameter` takes its name from the list, which review checks.
   The operations of the four nested categories are registered, with the
   examples of each category, and the generator of the random requests covers
   them. A change that adds an operation entering a listed category adds its
   examples and adds the operation to the generator, which would otherwise
   check nothing for it; until then [Current deviations](#current-deviations)
   lists what is missing. These deviations are cleared before the tag `v0.3.0`
   is made, and those that are left then are named in the notice of that tag
   to krepi.

### Determinism

Through `execute`, the same request under the same limits charges the same
work and gives the same outcome in every run, on every host, and the same
outcome gives the same line bytes. Through `Session::execute`, the same
holds for the same request under the same limits on a session with the same
bindings, assumptions and version; once such a request passes step 2, its
first charge point is the one-unit charge of step 2b. Stateless `execute`
neither reads nor changes a session. Neither the
outcome nor the line depends on pointer identity, on whether terms share
nodes, on addresses, on hash order or on time; the numbers of a line are
written in decimal, and the display text of a term depends only on the term
([convention 8](../../conventions/public-api.md#8-determinism)). The
trailing decimal approximation of a `real-ball` or `complex-ball` line
(field 9 on `answer` lines, field 10 on `committed` lines) is computed
solely from the `Outcome` (deriving its decimal digit count $d(b)$ from the
`bits:` value $b$ written in the text field, never from `Context` or
`Limits`). No floating-point value determines any byte of field 9 or field
10: it is computed with integer and rational arithmetic, without platform
floating-point formatting; `num-bigint`, which kalyx builds without its
feature `std`, uses no floating-point arithmetic in the decimal conversion
either. A result
depends on the order of the operand table only through the indices of the
operands and through the order of the entries of one repeatable role. Only
the outcome of cancellation and of a deadline depends on the injected probe
and clock. The line of a `DeadlineExceeded` outcome depends on the charge
point where the deadline was observed, so byte-identical lines on different
hosts for an outcome of a deadline need an injected clock; requests that are
compared across hosts run without a deadline that can pass, or on such a
clock.

### The deadline and cancellation

- **The entry accepts a deadline and cancellation.** They come with the
  context, which the caller creates for each request with its budget, its
  deadline and its cancellation probe: `Context::new(limits, flag)` with the
  monotonic clock and a `CancelFlag`, or
  `Context::with_observers(limits, clock, probe)` with any clock and any
  probe, then `with_deadline(at)` or `with_timeout(nanos)`. The library never
  creates a context, and the settings and versions of the request are not
  part of it.
- **Inside a request** the checks are cooperative. Every charge point polls
  the cancellation probe first, then observes the deadline on the schedule
  of the context, then checks the work: a cancellation that the probe reports
  is observed at the next charge point, and the work charged after the
  deadline passes is at most $\max(4032, L)$ units plus one primitive
  operation that is running, as the
  [context](../context/contract.md#reading-the-clock) states. A primitive
  operation, such as a multiplication of large integers, an allocation or
  the formatting of a number, is not interrupted.
- **Between requests** the host checks cancellation, then the deadline of
  the job: a worker that runs several requests checks its flag between two
  of them and does not start the next one once it is cancelled or the
  deadline of the job has passed. A request whose context holds a cancelled
  flag fails at its first charge point with `Cancelled`, before any charged
  work. A request that fails before its first charge point returns that
  error and not `Cancelled`, which is why the host checks cancellation
  between two requests itself. Which requests those are depends on the
  request:

  The first five rows below apply to stateless `execute`, and the sixth row
  applies to `Session::execute`. The first two rows are those of an empty
  operand table, a signature without a required role of the table, and an
  operation that reads `input`. Every case of `vectors/r02.tsv` and every
  request of the three operations of release 0.1 that `execute` runs with an
  empty operand table is in one of these two rows, and its first charge point
  and the failures before it are those of release 0.1, except that an input of
  `eval` whose first token is `,`, `=`, `==`, `!=`, `<`, `<=`, `>` or `>=`,
  which release 0.1 failed without a charge, is since release 0.2 charged for
  that token before it fails. The third row is that of the same table and
  signature and an operation that reads neither the variable nor `input`; no
  request of release 0.1 is in it:

  | Request | First charge point | Fails before it with its own error |
  | --- | --- | --- |
  | An empty operand table, a signature without a required role of the table, and an operation that reads the variable, such as `expand` and `diff` | the charge of the variable in step 5 | settings other than the default, an unknown operation, and a malformed or reserved variable, read once by the rule of symbol names before its charge; every failure of the parser, that of an input over `max_input_bytes` and that of an empty input included, comes after this charge, so cancellation comes first |
  | An empty operand table, a signature without a required role of the table, and an operation that does not read the variable and reads `input`, such as `eval` | the first token of the input, or its end when it is empty, which the parser reads and then charges | settings other than the default, an unknown operation, an input over `max_input_bytes` and a `max_depth` of 0, also for an empty input, both of which the parser checks before it reads the input and neither of which is a charge point, an input whose first character after the whitespace starts no token, such as `@`, and, for an operation that reads `input` with a start symbol that has string literals, such as `literal_input`, an input whose first token is a malformed [string literal](../../semantics.md#extended-scope-masks-literals-strings-and-programs), such as `"a`, which the parser checks as a whole before it charges it; otherwise an empty input fails after the parser charges its end, so cancellation comes first |
  | An empty operand table, a signature without a required role of the table, and an operation that reads neither the variable nor `input` | the first charge of the operation in step 8 | only settings other than the default and an unknown operation |
  | A nonempty operand table | its first entry | only settings other than the default and an unknown operation |
  | An empty operand table and a signature with a required role of the table | the first charge of step 4 | only settings other than the default and an unknown operation |
  | Every request through `Session::execute` | the charge of step 2b | only settings other than the default and an unknown operation |

  For stateless `execute`, a session-only operation also fails at step 2
  with `Fault(Unsupported)`, without a span and before any charge. An entry
  of the table charges one unit before its role is looked up, and
  a required role one unit before the table is searched for it, so an
  error of a role and a missing role come after a charge point, and under
  a cancelled flag the request fails with `Cancelled` there: the operand
  table and the required roles add no entry to the list of requests that
  fail before their first charge point.

  The outcome of a request that fails before its first charge point holds
  its own error, also under a cancelled flag or after the deadline. Its line
  then fails under the context of the request, at the first charge of
  `serialize`, with `Cancelled` or `DeadlineExceeded`, which is one of the
  errors of the request, as
  [a job of several requests](#a-job-of-several-requests) states. So the job
  still stops and ends `cancelled` or `resource_exhausted`, not `failed`,
  and publishes the fallback line of the request's own error.
- **The deadline of a job** belongs to the job, not to one request. A
  deadline is a reading of the clock of the context, and `Context::new`
  creates a `MonotonicClock` whose origin is the creation of the context, so
  `with_deadline(at)` on such a context is a deadline of that request only.
  A host that runs several requests converts the deadline of the job to the
  clock of their contexts, in one of two ways: it shares one clock among the
  requests, with
  `Context::with_observers(limits, Box::new(job_clock), Box::new(flag.clone()))`
  and then `with_deadline(job_deadline)`, where `MonotonicClock` is `Copy`
  and its copies share their origin; or it gives each request
  `with_timeout(remaining)`, the time left until the deadline of the job.
- **What the host enforces.** The context bounds work and logical sizes, not
  memory, CPU time or the time of a primitive. A host that needs a hard stop
  runs requests in a process that it can stop as a whole, as krepi stops a
  job by force after its grace period; such a request ends without an
  outcome.

A host that runs the requests of a job one after another can do so as
follows, where `clock` is the clock of the job, `deadline` the deadline of
the job as a reading of that clock, and `flag` the cancellation flag of the
job, which the host may set from any thread. The function implements the
[fallback step](#the-fallback-line) and, as far as an example can, the rule
for [a job of several requests](#a-job-of-several-requests): it stops at a
cancellation or a passed deadline seen between two requests or reported by
a request, and goes on after a fault or a `ResourceLimit`; a forced stop and
the race of completion and cancellation belong to krepi. The documentation
of `execute` holds these functions as a tested example:

```rust
use kalyx::command::serialize;
use kalyx::context::{CancelFlag, Clock, MonotonicClock};
use kalyx::{Context, ErrorKind, Limits, Outcome, Request, execute};

/// The terminal states of a job.
#[derive(Debug, PartialEq, Eq)]
enum JobState {
    Completed,
    Failed,
    Cancelled,
    ResourceExhausted,
}

/// The line that the job publishes for `outcome`, if any, and the errors
/// of its request: the error of the outcome, and the error of `serialize`
/// when the line fails under `context`, the context of the request.
fn publish(outcome: &Outcome, context: &mut Context) -> (Option<Vec<u8>>, Vec<ErrorKind>) {
    let mut errors = Vec::new();
    if let Err(error) = outcome.result() {
        errors.push(error.kind());
    }
    let line = match serialize(outcome, context) {
        Ok(line) => Some(line),
        Err(error) => {
            errors.push(error.kind());
            match outcome.result() {
                // The fallback step, for an error of any kind: a fresh
                // flag and no deadline.
                Err(_) => {
                    let mut fresh = Context::new(Limits::new(), CancelFlag::new());
                    serialize(outcome, &mut fresh).ok()
                }
                // A value or a state is never written again.
                Ok(_) => None,
            }
        }
    };
    (line, errors)
}

/// Runs `requests` one after another on `clock`, the clock of the job,
/// until `deadline`, a reading of that clock, or until `flag` is set, and
/// returns the lines that the job publishes and its terminal state.
fn run_job(
    requests: &[Request],
    mut clock: MonotonicClock,
    deadline: u64,
    flag: &CancelFlag,
) -> (Vec<Vec<u8>>, JobState) {
    let mut lines = Vec::new();
    let mut failed = false;
    for request in requests {
        // Between two requests, the host checks cancellation, then the
        // deadline of the job, itself.
        if flag.is_cancelled() {
            return (lines, JobState::Cancelled);
        }
        if clock.now() >= deadline {
            return (lines, JobState::ResourceExhausted);
        }
        // One context per request: its budget, a copy of the clock of the
        // job, which keeps its origin, the deadline of the job and the
        // flag of the job.
        let mut context =
            Context::with_observers(Limits::new(), Box::new(clock), Box::new(flag.clone()))
                .with_deadline(deadline);
        let outcome = execute(request, &mut context);
        let (line, errors) = publish(&outcome, &mut context);
        lines.extend(line);
        let cancelled = errors.contains(&ErrorKind::Cancelled);
        if cancelled || errors.contains(&ErrorKind::DeadlineExceeded) {
            // The job stops; once its cancellation is requested, it ends
            // cancelled, whatever stopped it.
            let state = if cancelled || flag.is_cancelled() {
                JobState::Cancelled
            } else {
                JobState::ResourceExhausted
            };
            return (lines, state);
        }
        // A fault or a `ResourceLimit` fails the job and does not stop it.
        failed |= !errors.is_empty();
    }
    let state = if failed { JobState::Failed } else { JobState::Completed };
    (lines, state)
}
```

### Table 1: outcomes and the terminal states of a job

krepi's job service is planned with the states `queued`, `running` and
`cancel_requested` and the terminal states `completed`, `failed`,
`cancelled` and `resource_exhausted`. The outcome of a request maps to them
by its class, as follows; the job publishes the line of the outcome, when it
has one, with its state. "None under the request's context" means that the
line fails under the context of the request; the job then publishes the
[fallback line](#the-fallback-line) of the error.

| Outcome | Line | Terminal state of the job |
| --- | --- | --- |
| `Ok(Settled::Value(answer))`, of any variant of `Answer` | `committed` when `committed_context_version().is_some()`; otherwise `value` for a term, `answer` for every other kind of value | `completed`, with the line |
| `Ok(Settled::State(state))`, such as `IterationLimit` | `state` | `completed`, with the state attached: the line names it |
| `Err` of kind `Fault(_)`, of any fault kind, those that later releases add included (including `FaultKind::StaleEnvironment`, whose `class()` is `Input`): invalid or unsupported input, a domain error or an internal defect | `error` or `error-at`; none under the request's context when the work or the output that the request has left is less than the line needs, or when writing the line observes a cancellation or a passed deadline, which then decides the terminal state, as [a job of several requests](#a-job-of-several-requests) states | `failed`, with the line |
| `Err` of kind `ResourceLimit` | `error` or `error-at`, with the limit; none under the request's context when the work or the output that the request has left is less than the line needs, or when writing the line observes a cancellation or a passed deadline, which then decides the terminal state, as [a job of several requests](#a-job-of-several-requests) states | `failed`, with the line: the limit is a limit of the request, not the resource scope of the job, and it never stops the job; a larger value of the named field or parameter lifts it, unless it is a fixed bound of the library, as **Fixed bounds** below states, or the amount does not fit in a `u64` |
| `Err` of kind `Cancelled` | none under the request's context | `cancelled`, after `cancel_requested`: the request stopped at the charge point where the probe of its context reported the cancellation |
| `Err` of kind `DeadlineExceeded` | none under the request's context | `resource_exhausted`, as for a job whose time is exhausted; `cancelled` for a job that has entered `cancel_requested`, as [cancellation first](#cancellation-first) states |
| `serialize` fails under the request's context | the fallback line for an `Err`; none for a value or a state (for a committed request, the commit inside `Session::execute` is not undone) | the error of `serialize` is an error of the request, as [a job of several requests](#a-job-of-several-requests) states |

The seven rows are those of release 0.1: the first row takes every answer
where release 0.1 had a term, and the line of a row takes the `answer`,
`committed` and `error-at` lines. An answer whose completeness is partial or unsolved, such as an
incomplete list of roots, is still `Ok(Settled::Value(_))`, and its job
ends `completed`: the terminal state says whether the request finished,
not whether its answer is complete. A new variant of `Answer` or of
`MathState`, and a new `FaultKind` whose `class()` is `Input` or `Internal`,
fall into an existing row. The mapping of Table 1 changes, and is co-signed
again, exactly when one of these holds:

- a variant of `ErrorKind` outside `Fault` is added, a kind whose `class()`
  is `Context`;
- a variant of `Settled` is added;
- an existing class maps to another terminal state, such as a resource limit
  that stops the job;
- a new `FaultKind` has a `class()` other than `Input` or `Internal`; the
  [errors](../errors/contract.md) never give a fault the class `Context`.

So an exhaustion meant to end a job `resource_exhausted`, such as an
exhaustion of memory, cannot be added as a `FaultKind`.

- **Fixed bounds.** Some fixed bounds of the library are reported as a
  `ResourceLimit` that names a field, and no value of the field lifts them:
  the allowed value of such an error is the bound and not the value of the
  field. An exponent, a degree and the index of a root have the bound of a
  machine width beside `max_exponent`, and the order of
  [`f-series`](../functions/contract.md#f-series) a smaller one. The caps on
  the primes of [`gcd`](../algebra/contract.md#alg-r02),
  [`factor`](../algebra/contract.md#alg-r08) and
  [`mgcd`](../algebra/contract.md#alg-r12) name `max_work`. The bits of a
  precision and its maximum of guard bits are together at most $2^{32} - 1$
  in `precision` and `approx`, and the bit widths and shifts of the
  [numerical kernel](../numerical/contract.md#core-rules), which `ball`,
  `round` and `approx` use, have bounds of a machine width; both name
  `max_integer_bits`.
- **No other states.** A request never ends in `queued`, `running` or
  `cancel_requested`, which belong to the job service, and kalyx itself
  never reports `resource_exhausted` except for a passed deadline: that
  state is also the state of a job whose CPU budget is exhausted, and the
  terminal states of the other exhaustions of its resource scope are fixed
  by krepi's Job contract.
- **Cancelled requests in krepi.** krepi's worker, as first planned, runs
  one request at a time on one thread and does not poll the job service
  during a request, so the probe of a request does not report a
  cancellation that arrives in its middle: the worker handles it at the
  next request boundary, or krepi stops the job by force after its grace
  period. There the `Cancelled` row is reached only by the tests of kalyx.
- **Forced stop.** A job that krepi stops by force ends without an outcome.
  A job stopped after `cancel_requested` and its grace period is
  `cancelled`, marked as forced. A job without a cancel request that is
  stopped by force because its deadline passed, after the grace period, or
  because its CPU budget ran out is `resource_exhausted`, marked as forced,
  and one that has entered `cancel_requested` is `cancelled`, as
  [cancellation first](#cancellation-first) states, so that a passed
  deadline gives the same terminal state whether kalyx observes it or krepi
  stops the job.

#### Cancellation first

krepi's Job contract fixes this rule, and this contract cites it: a job
that has entered `cancel_requested` always ends `cancelled`, whether it
stopped at a request boundary, at a `DeadlineExceeded` that kalyx reported,
or by force, in which case it is marked as forced. The deadline decides the
terminal state only of a job without a cancel request. The rule takes
precedence over the `DeadlineExceeded` row of Table 1, and it agrees with
the order of every charge point, which polls cancellation before it
observes the deadline. Whether a cancel request or the report of a stop
comes first is decided by the race rule of krepi's Job contract.

#### A job of several requests

Table 1 maps the outcome of one request, and that mapping stays as it is. A
job that runs several requests, as in the example above, follows this rule:

- **Lines.** The job publishes the line of every request that ran and has
  one, the [fallback line](#the-fallback-line) included, and ends in one
  terminal state.
- **The errors of a request** are the error of its outcome and, when its
  line fails under the request's own context, the error of `serialize`.
- **Stop.** The job stops, and no further request starts, when one of
  these happens:
  - the host sees cancellation between two requests: `cancelled`;
  - the host sees between two requests that the deadline of the job has
    passed: `resource_exhausted`;
  - the errors of a request include `Cancelled`: `cancelled`; otherwise,
    when they include `DeadlineExceeded`: `resource_exhausted`;
  - krepi stops the job by force: the state of the
    [forced stop](#table-1-outcomes-and-the-terminal-states-of-a-job).

  A job that has entered `cancel_requested` when it stops ends `cancelled`,
  as [cancellation first](#cancellation-first) states. The terminal state
  of a stop takes precedence over every earlier fault and `ResourceLimit`.
- **Without a stop** the job is `failed` when the errors of some request
  include a fault or a `ResourceLimit`, and `completed` otherwise, with the
  state lines attached. A `ResourceLimit` never stops the job: it is a
  limit of its request, whose own context and limits the next request does
  not share.
- **Completion and cancellation.** When every request has run, the race of
  completion and a cancel request is decided by krepi's Job contract.

### Table 2: the limits and who enforces them

The nine fields of `Limits` are limits of the request, enforced by the
checkpoints of kalyx through the context; a value beyond one fails with
`ResourceLimit` naming the field. The host enforces what the context does not
bound. The checkpoints are named by their kind; the contract of each
component states its own checkpoints, and a later operation that adds
checkpoints of a kind named here does not change the table. A checkpoint
that a later operation adds is a charge point, or comes after the first
charge point of its request: a check that is no charge point and could come
before the first one, as the byte sum of the operands would if it came
before the charges of the table, changes the list of the requests that fail
before their first charge point, which
[the deadline and cancellation](#the-deadline-and-cancellation) states and
which is co-signed.

| Limit | Enforced by | Checkpoints in this release |
| --- | --- | --- |
| `max_work` | kalyx | every charge: session context-version verification (step 2b, one unit), the typed methods of `Session` (one unit for the same check in each of the four, then the name that `get` and `remove` take, one unit for the value that `get` gives back, and the names that `list_names` gives back), each entry of the operand table and each required role of a signature, the steps of the parser, the term core, the polynomials and the display of a term, every integer operation (such as `floor_log10`, powers of 10, midpoint scaling and `ties-to-even` rounding, and radius scaling and upward rounding, real part before imaginary part) computing the trailing decimal approximation of a `real-ball` or `complex-ball` line (field 9 on `answer` lines, field 10 on `committed` lines), and every output byte |
| `max_input_bytes` | kalyx | with an empty operand table, the reader of the input, the parser or the operation, before it reads the input; with a nonempty table, the byte sum of every text operand, the input and each entry, which the entry checks before it reads the first operand and which is not a charge point; with an empty table, nothing checks the input of an operation that does not read it, such as `session-clear` without `name` |
| `max_output_bytes` | kalyx | `charge_output`: every field of a line and every piece of display text |
| `max_depth` | kalyx | every level of nesting of a text that the parser reads and of a term when it is built, in a literal together with the collections written around it, or when an operation checks it: the parser at every level of the input, the term core at every node, the building of a literal at every term that it builds, the expansion and some other operations at their entry or in their steps; a collection or an iterator that an operation builds can otherwise be nested deeper, within `max_nodes`, `max_storage_bytes` and `max_work`, as the [value model](../value/contract.md#depth-enforcement-and-explicit-stack-traversals) states |
| `max_nodes` | kalyx | `check_storage` at scope `Value`: the syntax nodes of the parser, every new term and every polynomial; the bindings and session-scoped assumptions that the session holds count against the limits of every request run through `Session::execute`, together with what the request adds, but in `session-clear` only what it keeps counts, and before step 9 not even that when it alone exceeds the limits; an excess is checked in step 9 before commit with `check_storage` at scope `Value` (no `LimitScope` is added; stateless `execute` has no session pool). What the session holds can exceed this limit by itself. Then, in every operation but `session-clear`, the first check that would add a node fails the request. The error has the scope and the cause frames of that check, and its span if it has one. Its amount is the sum of what the session holds, what the request retains then and what the check would add, as `Required`, or `Bound(u64::MAX)` when this does not fit in a `u64`. A request without such a check does not fail for this limit |
| `max_storage_bytes` | kalyx: a logical quantity, computed from bit lengths and names by the formula of each value kind, and not the memory that a value occupies | `check_storage` at scope `Value`: every new term and every polynomial; the bindings and session-scoped assumptions that the session holds count against the limits of every request run through `Session::execute`, together with what the request adds, but in `session-clear` only what it keeps counts, and before step 9 not even that when it alone exceeds the limits; an excess is checked in step 9 before commit with `check_storage` at scope `Value` (no `LimitScope` is added; stateless `execute` has no session pool). What the session holds can exceed this limit by itself. Then what the row `max_nodes` states for that case holds for the first check that would add a byte, apart from a check made only to see whether an order of a `derivative` [is 0](../session/contract.md#bound-names-in-operands), whose failure ends no request |
| `max_integer_bits` | kalyx | every number that a literal, an operation of the exact numbers or the display of a number gives or reads (the endpoints and `bits` of a `real-ball` or `complex-ball` are checked on construction; the scratch integers of the trailing decimal approximation (field 9 on `answer` lines, field 10 on `committed` lines) are not checked against `max_integer_bits`; each integer operation of that trailing field charges `max_work` as the exact numbers charge it, and its bytes are charged with `charge_output`) |
| `max_exponent` | kalyx | every exponent, degree and order: the exponents of the input and of the term core, and the degree of every polynomial |
| `max_frames` | kalyx | `enter_frame`; an operation may open frames, in its own steps or in the reading of its operands, such as for a modular greatest common divisor of polynomials, on which factoring, the isolation of roots, algebraic numbers and the literals `root(p, k)`, `croot(p, k)` and `field(p, k)` rest, or for the recursion of the multivariate algorithms, as the contract of the component that opens a frame states; a step that would open one more frame while `max_frames` frames are open fails the request with `ResourceLimit` naming that field, unless cancellation, the deadline or `max_work` fails that step first; user-function calls of release 0.3 open frames bounded by `max_frames` without adding a nested error-frame category, and the cause frames of an error are records that do not count |
| Real memory: the heap and the stack of the worker | krepi's resource scope | the allocations of the job; the logical sizes of kalyx bound what a request retains, not the bytes it allocates; a session that the host keeps between requests is memory of the host |
| CPU time | krepi's resource scope | the budget of the job: this CPU budget is the total budget of the job, and its exhaustion ends the job `resource_exhausted`. A host that derives `max_work` from it still gets `failed` for the `ResourceLimit` of a request, by Table 1 |
| The deadline | both: kalyx observes it at its charge points, within the overrun bound; krepi sets the deadline of the job, which the host converts to the clock of the context of every request, checks it between two requests and stops a job by force after its grace period (as `resource_exhausted`, or `cancelled` after a cancel request) | every charge point of the request |
| Cancellation | both: kalyx observes it at the next charge point; krepi checks it between two requests and stops a job by force after its grace period | every charge point of the request |
| The request fields `operation` and `variable` and the operand table | kalyx and the host: kalyx compares the operation on at most the bytes of its longest name, charges one unit for each entry of the table before it compares its role on at most the bytes of the longest role of the signature, charges one unit for each required role of the signature before it looks for it, and reads the variable once by the rule of symbol names before charging one unit and one per byte; the host bounds the size of a request that it accepts | the charge of each entry and of each required role, and the charge of the variable, after it is read |

The bounds that the operations of release 0.2 bring fall into these fields:
the order of a derivative or of a series, the degree of `rootn` and the
index of a root into `max_exponent`; the number of operands and the check of
required roles into `max_work`; scopes into `max_storage_bytes`; and the
frames that the operations open into `max_frames`, while the cause frames of
an error, those of a nested operation included, are records and do not count
against it.

### The operand table in argument mode and line mode

The command-line program reads the operand table of a request from text in
two forms. In both, each `ROLE=TEXT` gives one entry of the table, in the
order written, and a repeatable role is written once for each of its
entries.

- **Argument mode.** Each option `--operand ROLE=TEXT`, written before the
  operation as every option is, is split at its first `=`, and `TEXT` is
  taken as it is.
- **Line mode.** The fields of a line are separated by tabs: the operation,
  the variable, the input, the limits and, fifth, `OPERANDS`; a field before
  `OPERANDS` that the request does not need is left empty. `OPERANDS` holds
  entries separated by `;`, each split at its first `=`. In `TEXT`, `\\`,
  `\;`, `\t`, `\n` and `\r` stand for a backslash, a `;`, a tab, a line feed
  and a carriage return. An empty or a missing field gives an empty table.

The same operation, variable, input and entries, when both modes accept
them, give the same `Request` in both, so under the same limits and without
a deadline the result line is the same byte for byte. Every operation of the
dispatch table can be written in both modes; a request of a session-only one
fails at step 2 of [the request and its order](#the-request-and-its-order),
since both run it through `execute`. The
[line format](../../semantics.md#the-command-line-program) and the
[command-line contract](../cli/contract.md#line-mode-and-the-optional-fifth-field-operands)
state the grammar, the malformed lines and the diagnostics.

### Unified exit codes

The command-line program (`src/main.rs`) and the standalone interactive REPL
executable share one four-tier process exit code table across argument mode,
line mode and the REPL. krepi calls the library entry directly and does not
depend on process exit codes; this section is the single authoritative exit
code table referenced by
[the command-line program](../../semantics.md#the-command-line-program).

| Exit code | Constant | Argument mode (`kalyx [OPTS] OP ...`) | Line mode (`kalyx`) | Interactive REPL (`kalyx repl` / `kalyx-repl`) |
| --- | --- | --- | --- | --- |
| `0` | `SUCCESS` | Request ended in `Settled::Value` or `Settled::State` and its line was written; or `--version` / `--help` succeeded. | Every input line (including 0 lines) ended in `Settled::Value` or `Settled::State` and its line was written. | Session exited cleanly (`:quit`, `:exit`, or EOF) with every executed request ending in `Settled::Value` or `Settled::State` and its line written (Ctrl-C at an idle prompt clears input without failing a request). |
| `1` | `REQUEST_FAILED` | Request ended in `Err(_)` (`Fault`, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`), or its value or state has no line under the limits or the deadline of the request. | At least one line ended in `Err(_)` or its value or state has no line under the limits of the request (and no line had status `2` or `3`). | At least one executed request ended in `Err(_)` -- including an in-flight request cancelled by Ctrl-C (`ErrorKind::Cancelled`, session continues with environment unchanged) -- or its value or state has no line under the limits or the deadline of the request, or because writing the line observes a Ctrl-C (and no line had status `2` or `3`). |
| `2` | `USAGE` | Invalid arguments or options, conflicting options (`--work` with `--limits work=`/`max_work=`; `--var` with positional `VARIABLE`), missing required operand (positional `INPUT` when required by the signature, or any role marked `required` in the signature) on a recognized command (an operation in the single dispatch table; in release 0.2 omitting a required role with `INPUT` present was sent as a request and failed at step 4 with status `1`), an unrecognized operation with 0 or more than 2 positional operands, invalid `--limits`/`--work`/`--deadline`, or non-UTF-8 argument. | At least one line was not a valid request (non-UTF-8, more than 5 tab fields -- or more than 4 in release 0.2 -- or invalid `LIMITS` or `OPERANDS` fifth field), and no stream error occurred. (Fewer than 4 tab fields on a valid UTF-8 line remains a request as in release 0.2.) | At least one line was a REPL usage error (missing required operand -- `INPUT` when required, or any `required` role -- on a recognized command, malformed `let` or option syntax, or unknown `:meta` command), and no stream error occurred. |
| `3` | `STREAM_FAILED` | Reading standard input or writing/flushing standard output failed, or `kalyx repl` failed to locate or execute `kalyx-repl`. Stops at once. | Reading standard input or writing/flushing standard output failed. Stops at once. | Reading standard input or writing/flushing standard output failed. Stops at once. |

In line mode and the REPL, the process exit code is the highest status
observed across processed lines (`0 < 1 < 2 < 3`), stopping at once with
`3` on any stream failure.

### The names of the crate root

`api/root-names.txt` lists the public names of the crate root, one per line
in byte order: the public modules, the context and its limits, the errors
and result states with `CauseFrame`, the shared result types, `parse`, and
`Request`, `Outcome` and `execute`. The other public items of
`kalyx::command`, such as `Operand`, `Answer`, `Settings`, `serialize` and
`operations`, are reached through that module and are not in the list.
The test
`the_crate_root_has_exactly_the_listed_public_names` in
`tests/root_names.rs` derives the public names of the crate root from the
source of `src/lib.rs`, every top-level item with the visibility `pub` and
every name that a `pub use` brings in, and fails when they differ from the
list, so a public name is added to the crate root, removed or renamed only
together with the list
([convention 3](../../conventions/public-api.md#3-extensible-enums-and-records)).
The scan rejects a glob re-export, whose names it cannot list. A macro
exported with `#[macro_export]` lands in the crate root from whichever
module defines it, so the test `no_file_under_src_exports_a_macro` reads
every Rust file under `src/` and fails when one of them exports a macro. A
public name that a macro of `src/lib.rs` generates is not seen, and review
keeps such macros out of the crate root.

### The allocation check

A request leaves no memory behind: run 100 times, every case of the answer
vectors, a request with an operand table, and the number-field, numerical,
value-model and session cases return the live bytes of the process to their
baseline after every run.

- **The check.** `checks/allocation/` is a Rust package of its own, a
  workspace outside the kalyx package that depends on it by path, since the
  package forbids `unsafe` code in every target and a global allocator needs
  it. Its program installs a counting `#[global_allocator]` that forwards to
  the system allocator and counts the bytes of the blocks that it hands out
  and takes back. It embeds `vectors/r02.tsv` when it is built and reads its
  58 cases with the limits of each, and builds their requests, with one
  more case of a request with an operand table: `eval` of `1` with the entry of
  the role `scope` and the text `x: real`, a role that `eval` does not read, so
  that the request fails with `Unsupported` with the entry frame of the index 1
  and publishes an `error-at` line. It also builds cases of the number fields,
  the numerical operations, the numerical kernel and the value model, and eleven
  sequences of requests, each run in a new session with a context for every
  request: one that assigns, replaces and reads values, lists their names,
  exceeds a limit and clears them, one whose `committed` line does not fit its
  limits, one whose first commit does not, one that adds to and replaces the
  assumptions of the session and reads them, one whose change of the
  assumptions does not fit its limits, one whose requests name stored
  values as whole operands and inside expressions, one that binds and queries
  collection and literal values by bound name, exceeds `max_nodes` while a
  `col-concat` builds its list and `max_work` at the last charge before the
  commit, the unit for binding the finished list, and clears them, one that
  binds iterators from the eight constructors without a function, steps a range
  and a zip, materializes finite iterators, refuses infinite ones, exceeds
  `max_work` in the middle of an `iter-collect` and again at the unit for binding
  its finished list, and clears them, and then binds functions and iterators of
  `iter-map` and `iter-filter`, steps and materializes these, ends one
  `iter-collect` in an error, one in a state and one at `max_work`, and clears
  them too, one that makes and forks random streams,
  samples integers and a permutation from them, asks for an empty range, exceeds
  `max_work` between two blocks, and clears its bindings, one that defines
  functions, builds a chain of functions that each
  hold the one before and a chain of maps in loops, runs calls and programs, also
  from the operands of other operations, runs each of these with eight smaller
  values of `max_work` as well, ends definitions, calls and programs in errors, at the
  limits of the frames and of the storage, and in a state, and clears its bindings, and
  one that lists the direct dependencies of an expression, a definition, a program and a
  call with `deps`, asks for an unknown kind and exceeds `max_work`, and clears its
  bindings, after the library entries have extracted and encoded those of an expression
  and a program. It then tests its own
  measurement and allocates the room in which it records the runs, and the live
  bytes after that are the baseline. Each case then runs 100 times. A run of a
  case with one request creates a context with the limits of the case, executes
  the request, publishes the line of its outcome as a host does, by the
  [fallback step](#the-fallback-line) for an error whose line does not fit the
  context of its request, and drops them. A run of any other case takes steps
  of its own, and a summary of its results, or the lines of its session, stands
  for the line. Every run must leave the live
  bytes at the baseline, 0 bytes above it, end with the result kind of its
  case and publish a line, the same line as the first run of its case. The
  program prints nothing before the last run, since the first print keeps a
  buffer for the rest of the process, and exits with 1 when a run fails.
  The program also runs cases of the value encoding, which are not requests; the
  [encoding contract](../encoding/contract.md#testing-obligations) states them and the
  bound on the memory that the decoder may use.
- **The resource profile.** Run with `profile`, the same program measures
  the heap peak and the native stack of every case of the vector file and of
  deep inputs at several values of `max_depth`, the stack in child processes
  without `unsafe` code; the [resource profile](../../resource-profile.md)
  records the figures, the host and the method. The profile is run by hand
  and is not a step of `cargo xtask check`.
- **`unsafe` code.** The allocator wrapper, an `unsafe impl GlobalAlloc` with
  two unsafe blocks that call the system allocator, is the only `unsafe` code
  of the crate. Its manifest denies `unsafe` code and undocumented unsafe
  blocks; the wrapper allows the first with its reason, and each unsafe
  block and the implementation state why they are sound.
- **How it runs.** The step `kalyx-allocation` of `cargo xtask check`
  format-checks the crate, lints it with Clippy with warnings as errors,
  runs its tests and then runs it, each with its lock file. The tests show
  that the verdict rejects a run that leaves bytes behind, also when every
  run leaves the same amount, a run with another result kind than its case,
  a run without a line and a run whose line differs from the first, that
  the program reads the 58 cases with their limits, and that the case with
  an operand table fails at its entry and publishes its `error-at` line.
  The guard does not scan the crate, which is not code of the package, but
  scans every other file under `checks/`; it checks that the lock file of
  the crate holds only the package, the check crate and the packages of
  `guard/crates.txt`, and reports a crate under `checks/` that is not the
  check crate, as [CONTRIBUTING](../../../CONTRIBUTING.md#guard) states.

## Requirements

The command layer of the earlier implementation had no requirement
identifiers, so the requirements of this component are numbered here,
`CMD-R01` to `CMD-R18`, a prefix that no other component uses; a number is
never changed or reused. Tests are in `tests/command.rs` unless the entry
names `src/command/tests.rs`, `src/session/tests.rs`, `src/error.rs`,
`tests/root_names.rs`, `tests/host_fixtures.rs`,
`tests/random_requests.rs`, `tests/cli.rs`, `tests/session.rs`,
`tests/collection_commands.rs`, `tests/iterator_commands.rs`, a
documentation test, the allocation check or `xtask`.

### CMD-R01

**The request and its outcome.** A request carries its operation, variable,
input, operand table, input version, context version, settings and
settings version; `execute` takes it with the context and returns an
outcome that echoes the three versions and holds an answer, a state or an
error, never an exit code.

- **Implemented here.** `Request`, `Operand`, `Answer`, `Outcome` and
  `execute` in `src/command.rs`.
- **Evidence.** `the_outcome_echoes_the_versions_of_its_request`, for a
  value, a fault, an unknown operation and a cancelled request, with the
  versions 0 and `u64::MAX`; the `compile_fail` documentation tests of
  `Request` and `Operand`, which show that code outside the library builds
  them only with their constructors; and the documentation tests of
  `Request::with_operand` and `Answer`.

### CMD-R02

**The order of checks.** A request is checked in
[the order of a request](#the-request-and-its-order): the settings, the
operation, step 2b context-version verification (`Session::execute` only),
the entries of the operand table, the required roles, the variable, the
byte sum, the operands and the operation itself in
[the order of reading](#the-order-of-reading), and, for a mutating operation
that gives a value in `Session::execute`, the version overflow and then the
session storage pool of step 9. The first failure or state ends the request.
A request run through `execute` with an empty table and a signature
without a required role of the table takes the steps of release 0.1 with
their charges, except that the parser also charges a token that release 0.1
does not have, that a session-only operation fails at step 2, and that any
other operation that reads neither the variable nor `input` goes from step 2
to step 8.

- **Implemented here.** `result_of` in `src/command.rs`, `run` and the
  operations in `src/command/dispatch.rs`, `src/command/multivariate.rs`,
  `src/command/numerical.rs`, `src/command/collection.rs`,
  `src/command/iterator.rs`, `src/command/encoding.rs`,
  `src/command/random.rs` and `src/command/program.rs`, `check_set_table`
  in `src/command/session.rs`, and `check_table`, `start` and `read` in
  `src/command/operands.rs`; steps 2b and 9 in `src/session.rs`.
- **Evidence.** `operands_are_read_in_the_order_of_the_signature` in
  `src/command/tests.rs`, which also checks the order of the entries, the
  required roles, the byte sum and the reading;
  `a_missing_operation_is_reported_before_the_roles_it_would_read` in
  `src/session/tests.rs`, for the table of `session-set`;
  `an_unknown_role_is_unsupported_at_its_index`, whose table comes before a
  malformed variable; and, for the steps of release 0.1 and their charges,
  `one_context_accumulates_the_work_of_every_step`,
  `the_charge_of_the_variable_fails_as_a_resource_limit` and
  `an_outcome_has_no_line_under_its_own_context_when_too_little_is_left`,
  which fix the work of requests without a table; and in
  `src/session/tests.rs`, for step 2,
  `stateless_execute_refuses_session_operations`; for step 2b,
  `an_old_context_version_is_stale`, `a_future_context_version_is_stale` and
  `the_charge_of_the_version_check_fails_first`; and for step 9,
  `a_version_at_the_maximum_fails_as_internal_before_storage`, with the order of
  its two checks, and `assignment_storage_is_exact_at_max_storage_bytes`; and,
  for a state of step 7, `a_call_that_ends_in_a_state_ends_the_operation` in
  `tests/calls_in_operands.rs`.

### CMD-R03

**The operand table.** Each entry of the table charges one unit and is
looked up in the signature: an unknown role fails with `Unsupported` and a
second entry of a role that is not repeatable with `Syntax`, both at the
index of the entry; the entries of the table of `session-set` are judged as
step 3 of [the order of a request](#the-request-and-its-order) states; with
a nonempty table, the byte sum of the text operands is checked against
`max_input_bytes` with checked addition.

- **Implemented here.** `check_table`, `check_input_bytes` and
  `check_byte_sum` in `src/command/operands.rs`, and `check_set_table` in
  `src/command/session.rs`.
- **Evidence.** Negative: `an_unknown_role_is_unsupported_at_its_index`,
  for every operation, and in `src/command/tests.rs`
  `a_role_that_cannot_repeat_is_a_syntax_error_at_its_second_index`,
  `the_byte_sum_of_the_operands_is_checked_against_max_input_bytes` and
  `an_overflowing_byte_sum_is_reported_as_the_u64_bound`. Positive: the
  roles of a signature of those tests that the table takes, repeatable ones
  more than once, and the byte sum at the limit. Both for the table of
  `session-set`: `session_set_does_not_depend_on_the_order_of_the_table` in
  `src/session/tests.rs`.

### CMD-R04

**The dispatch table and the operation index.** The operations of the
dispatch table are registered by name in one table and do what the contracts of
the [operation index](#the-dispatch-table) state; an unknown operation fails
with `Unsupported` before any work.

- **Implemented here.** The table in `src/command/dispatch.rs`, and the
  operations in that file, in `src/command/multivariate.rs`, in
  `src/command/numerical.rs`, in `src/command/collection.rs`, in
  `src/command/iterator.rs`, in `src/command/encoding.rs`, in
  `src/command/random.rs`, in `src/command/program.rs`, in
  `src/command/dependencies.rs` and, with the
  conversions of `src/command/values.rs`, in `src/command/session.rs`.
- **Evidence.** Positive: `eval_gives_the_exact_number_of_the_input`,
  `expand_gives_the_polynomial_of_the_input_as_a_term`,
  `diff_gives_the_derivative_by_the_variable`, and
  `command_entry_positive_and_negative_examples_for_f_diff_and_rat_diff`.
  Negative: `an_unknown_operation_is_unsupported_before_any_work`. Also
  `one_context_accumulates_the_work_of_every_step`, which checks that the
  steps of an operation and its line charge one context,
  `representative_f_diff_and_rat_diff_inputs_obey_exact_limits_and_cancellation`
  and `deep_f_diff_and_rat_diff_commands_pass_on_a_2_mib_stack` in
  `tests/command.rs`, `function_derivatives_slice_replays_3144_rows_without_pending`
  in `tests/slices.rs`,
  `the_dispatch_table_holds_all_operations` in `src/command/tests.rs`
  (which checks the table, the operation index, and the message of an unknown
  operation), `f_diff_command_entry_exercises_registry_derivative_slots` in
  `src/command/tests.rs` (which checks registry derivative-slot dispatch and
  `f-diff`/`rat-diff` request validation),
  `f_series_command_entry_exercises_registry_expansion_and_pole_slots` in
  `src/command/tests.rs` (which checks registry expansion/pole-slot dispatch and
  `f-series` request validation),
  `command_entry_positive_examples_for_all_six_real_algebraic_commands`,
  `command_entry_negative_examples_for_all_six_real_algebraic_commands`,
  `all_11_complex_commands_have_positive_and_negative_cases`, and
  `all_eleven_real_set_commands_positive_and_negative_cases` in
  `tests/command.rs`; and, for the seven session operations, in
  `src/session/tests.rs` `typed_values_are_stored_at_their_own_cost`,
  `session_set_wraps_no_operation_that_commits_or_shares_its_roles`,
  `session_set_stores_the_value_of_a_read_only_session_operation`,
  `session_get_reads_one_binding`, `session_get_refuses_an_unbound_name`,
  `session_vars_lists_names_in_byte_order`, `session_vars_reads_no_role`,
  `session_clear_removes_one_binding`,
  `session_clear_refuses_an_invalid_name`,
  `assume_merges_replaces_and_clears`,
  `the_errors_of_assume_have_their_frames_and_spans`,
  `assumptions_gives_the_session_or_the_written_scopes`,
  `the_errors_of_assumptions_name_their_entry`,
  `a_coefficient_is_that_of_a_power_below_the_order` and
  `the_input_of_series_coeff_is_one_name`; and, for `program` and the other two session
  operations, `fn` and `call`, in `tests/programs.rs`
  `a_definition_commits_the_function_under_its_name`,
  `a_definition_runs_nothing_and_a_call_has_the_error`,
  `a_program_reads_the_session_and_changes_nothing_of_it` and
  `only_a_program_runs_without_a_session`; and, for `deps`, in
  `tests/dependencies.rs`
  `deps_command_replays_all_thirteen_worked_examples_and_exclusion_rules`,
  `deps_command_handles_all_kinds_invalid_kinds_reading_order_and_stateless_mode`,
  `deps_command_never_substitutes_or_evaluates_and_accepts_every_value_kind`,
  `deps_command_respects_exact_limits_cancellation_and_deadlines`,
  `session_set_wrapping_deps_rolls_back_on_limit_and_cancellation` and
  `seeded_500_random_deps_requests_never_panic_and_stay_within_bounds`.

### CMD-R05

**Settings.** Settings other than the default fail with `Unsupported`; the
default is accepted with every settings version.

- **Implemented here.** `Settings` and `check_default` in `src/command.rs`.
- **Evidence.** Negative: `a_settings_record_other_than_its_default_is_unsupported`
  in `src/command/tests.rs`, which runs the check of the entry on a settings
  record with a field, since the settings of this release have none.
  Positive: `the_default_settings_are_the_only_settings_and_are_accepted`,
  and the `compile_fail` documentation test of `Settings`, which shows that
  code outside the library builds no other value.

### CMD-R06

**A missing operand.** An input that is empty or holds only whitespace fails
with `Syntax` and the empty span at its end, for every operation that reads
`input`; a required role that the table does not hold fails with `Syntax`
without a location; and no operation gives a value without an operand that
it requires or falls back to another operation.

- **Implemented here.** The readers of the text of an operand in
  `src/command/operands.rs` and, for the input of `precision` and `ball`,
  `parse_u32_operand` in `src/command/numerical.rs`; and step 4 in
  `check_required` in `src/command/operands.rs`.
- **Evidence.** `a_missing_operand_is_a_syntax_error_at_the_end_of_the_input`
  and `an_operation_without_an_operand_never_falls_back_to_a_result`, the
  defect of the earlier implementation, both for every operation that reads
  `input` and needs no session, and the second also without the roles that an
  operation requires; `an_operation_that_reads_no_input_takes_none` in
  `tests/cli.rs`,
  for `poly-ring` and `iter-product`; and
  `a_missing_required_role_is_a_syntax_error_without_a_location` in
  `src/command/tests.rs`, with a signature of that test.

### CMD-R07

**Output lines.** Every outcome is written as one line of one of the six
kinds, in the format of [the output lines](../../semantics.md#output-lines),
and the table of value kinds has a row for every variant of `Answer`.

- **Implemented here.** `src/command/line.rs`.
- **Evidence.** `error_lines_carry_the_kind_the_span_and_the_limit` and
  `the_examples_of_the_output_lines_hold`, and in `src/command/tests.rs`
  `a_state_is_written_as_a_state_line`,
  `an_answer_line_has_its_eight_fields`,
  `an_error_at_line_has_its_twelve_fields`,
  `the_examples_of_answers_and_locations_hold`,
  `a_parameter_limit_is_written_with_its_escaped_name`,
  `messages_are_escaped`, `every_kind_has_its_name`,
  `every_limit_field_scope_and_amount_has_its_text` and
  `the_table_of_value_kinds_has_a_row_for_every_answer_variant_and_term_shape`;
  the shape of every line of the property test and of the replay of the
  vectors; and `the_display_of_a_value_is_charged_to_the_context_of_the_line`,
  which checks the work and `max_integer_bits` of the display under the
  context of the line; and, for the `committed` line, in `src/session/tests.rs`
  `a_committed_term_has_nine_fields`, `a_committed_ball_has_ten_fields` and
  `typed_values_are_stored_at_their_own_cost`, which compares the fields after
  the versions with those of the `answer` line of the same value for every kind
  but `term` and `list` (including `truth`, `text`, `tuple`, `record`, `map`,
  `iterator`, `user-function`, `program`, `evidence`, `binary64`,
  `random-stream` and `polynomial`).

### CMD-R08

**Bounded output.** A line charges exactly its bytes as output; one that does
not fit `max_output_bytes` or `max_work` fails with `ResourceLimit` naming
that field and returns no bytes.

- **Implemented here.** `serialize` and `answer_line` in
  `src/command/line.rs`.
- **Evidence.** Negative:
  `a_line_over_max_output_bytes_fails_with_a_resource_limit_and_no_output`,
  with a value line, an error line and an `error-at` line at their exact
  length, one byte less, half and nothing, and under too little work; and
  `representative_lines_pass_at_their_exact_limits_and_fail_one_below`, in
  `tests/command.rs` and in `src/command/tests.rs`, which writes the line of
  each representative outcome under `max_output_bytes` and `max_work` at
  exactly what it needs and one less, and checks that the retained storage
  of the context does not change. Positive: every test that writes a line
  checks that its output equals its length.

### CMD-R09

**Determinism.** The same outcome is written as the same bytes, whatever
shares its nodes, the clock and the deadline; the same request under the same
limits, when no cancellation and no passed deadline is observed, charges the
same work, through `Session::execute` on a session with the same bindings,
assumptions and version; a sum or a product of the same operands in another
order is
the same canonical term, so its value has the same line; and a result
depends on the order of the operand table only through the indices and the
order of a repeatable role.

- **Implemented here.** `execute`, `Session::execute` and `serialize`.
- **Evidence.** `the_same_outcome_is_written_as_the_same_bytes`, a property
  test of 1,000 cases from the fixed seed `0x5EED_0000_0000_0201`, with
  requests with an operand table and sums and products in both orders of
  their operands, whose values have the same line and whose errors, unless
  one order exhausts `max_work`, the same kind, and the same line when
  neither has a span; `operands_are_read_in_the_order_of_the_signature`
  in `src/command/tests.rs`; and, for a session,
  `the_same_requests_give_the_same_lines` in `src/session/tests.rs`, which runs
  one random session of 40 requests twice and compares their work, outcomes,
  lines and versions.

### CMD-R10

**Cause frames and spans.** An error of an operand carries the entry frame
of the operation and the index of the operand, an error outside the operands
carries none, the span counts bytes of the operand that the innermost frame
names, and an `error-at` line writes the frames as its location.

- **Implemented here.** `at_operand` and `in_operand` in
  `src/command/operands.rs`, the operations in `src/command/dispatch.rs`,
  `src/command/collection.rs`, `src/command/iterator.rs`,
  `src/command/encoding.rs`, `src/command/random.rs`, `src/command/multivariate.rs`,
  `src/command/numerical.rs`, `src/command/program.rs` and `src/command/session.rs`, the reading of a `binding` in
  `src/command/bindings.rs`, and the location in `src/command/line.rs`; the
  frames themselves in the
  [errors](../errors/contract.md#cause-frames).
- **Evidence.** `the_entry_frame_names_the_operation_and_the_operand`;
  `errors_outside_the_operands_have_no_frame`, in `tests/command.rs` and in
  `src/command/tests.rs`; `deepest_causal_chain_has_exactly_d_nested_frames_via_alg_at`
  and `nested_algebraic_evaluation_writes_location_via_alg_at` in
  `tests/command.rs`, exercising the live `alg-at` nested `algebraic-evaluation`
  category and `0>algebraic-evaluation#0` location;
  `approx_precision_text_errors_have_spans_in_the_operand`, also there, for
  the numbers after `abs:` and `rel:` in the display text of a precision; in
  `src/command/tests.rs`
  `every_nested_category_writes_its_frame_in_the_location`, one example of
  each nested category;
  `session_set_enters_the_nested_categories_of_the_operation_it_runs` in
  `src/session/tests.rs`, for the entry frame of `session-set`;
  `the_line_of_an_error_does_not_grow_with_the_calls` in `tests/programs.rs`; and
  `causal_frames_are_records_without_charges` in `src/error.rs`.

### CMD-R11

**The deadline and cancellation.** The entry observes the deadline and
cancellation of its context at its charge points, a request after a
cancellation does no work, and a line cancelled at any of its charge points
gives no bytes.

- **Implemented here.** The charge points of the steps of `execute`, of
  `Session::execute` and of `serialize`.
- **Evidence.** `cancellation_is_observed_at_the_next_charge_point`, at every
  poll of a request and of a value, an error and an `error-at` line;
  `a_cancellation_at_any_charge_point_writes_a_whole_line_or_nothing` in
  `src/command/tests.rs`, with a fake clock and an injected probe, for
  every kind of line but `committed`, and
  `a_cancelled_committed_line_leaves_the_commit` in `src/session/tests.rs`, for
  the `committed` line, whose commit stays; `representative_requests_roll_back`
  in the same file, for the requests and the methods of a session;
  `representative_lines_cancelled_at_every_charge_point_leave_nothing`,
  in `tests/command.rs` and in `src/command/tests.rs`;
  `a_flag_cancelled_between_two_requests_stops_the_second`;
  `a_request_that_fails_before_its_first_charge_reports_its_own_error`, for
  an unknown operation, a malformed variable, a reserved name as the
  variable and an input over `max_input_bytes` under a cancelled flag, and
  with a nonempty operand table for an unknown operation, which still fails
  with `Unsupported`, and for a malformed variable, which gives `Cancelled`
  at the first entry; and `a_deadline_on_an_injected_clock_ends_the_request`,
  with a deadline that passed before the request, one that passes in the
  middle of it, one that passes before a line, and a far deadline on the
  monotonic clock; and, for the collection and literal commands, in
  `tests/collection_commands.rs`
  `pre_charge_malformed_string_and_eval_token_respect_first_charge_point`,
  `collection_and_literal_commands_observe_limits_and_cancellation_at_every_charge_point`,
  `session_set_rolls_back_collection_and_literal_commands_on_limit_and_cancellation`
  and
  `collection_and_literal_commands_observe_a_deadline_on_an_injected_clock`;
  and, for the iterator commands, in `tests/iterator_commands.rs`
  `empty_table_iter_product_stops_at_first_charge_on_cancellation_and_deadline`,
  `iterator_commands_observe_limits_and_cancellation_at_every_charge_point`,
  `session_set_rolls_back_iter_collect_on_limit_and_cancellation` and
  `iter_collect_observes_a_deadline_on_an_injected_clock`; and, for the operations on
  random streams, in `tests/random_commands.rs`
  `each_operation_observes_exact_limits_and_every_cancellation`,
  `a_request_that_fails_changes_no_binding` and
  `a_deadline_ends_the_rejections_of_a_request`.

### CMD-R12

**The fallback line.** `Cancelled` and `DeadlineExceeded` have no line under
the context of their request, and other outcomes have none there when the
work or the output left is less than the line needs, when writing the line
observes a cancellation or a passed deadline, or when the display of their
value fails; the host writes the
line of an `Err` outcome again under a fresh context and never writes a value
or a state again; and every error line fits the bound $B$ under the default
limits.

- **Implemented here.** The rule of the host; `serialize` in
  `src/command/line.rs` writes the same bytes under every context, and
  `CATEGORY_NAMES` and `NESTED_FRAMES` in `src/command/dispatch.rs` are the
  category names and $d$.
- **Evidence.** Positive, the fallback line of each kind:
  `cancelled_and_expired_outcomes_have_no_line_under_their_own_context`, for
  `Cancelled` and `DeadlineExceeded`, and
  `an_outcome_has_no_line_under_its_own_context_when_too_little_is_left`,
  for `ResourceLimit` on `max_work` (`expand` of `(x+1)^5` under every
  `max_work` below 400 that it exhausts), for a fault (`eval` of `0*(1/0)`
  under `max_work = 24`) and for a line over `max_output_bytes`; and
  `an_exhausted_max_work_has_its_line_when_the_work_left_is_enough`, the
  98-byte line of `diff` in a variable of 300 letters `a` under
  `max_work = 200`, written under its own context. Negative:
  `a_value_is_never_written_again_under_another_context`. The bound:
  `a_fallback_line_with_d_nested_frames_fits_its_bound` in
  `src/command/tests.rs`, which writes the longest `error-at` lines, with
  $d$ nested frames of the longest frame name, under the default limits,
  checks that they have at most $B$ bytes, that this contract states the
  current values, that $d$ is `NESTED_FRAMES` of `src/command/dispatch.rs`
  wherever this contract states it, so that the integration tests read it
  from here, that $N$ is the longest of the frame names of the list of
  nested categories, whose category names are those of
  `src/command/dispatch.rs`, and of the operations of the table, that $K$
  is the longest of the kind names that it reads from the source of the
  two matches of `src/command/line.rs` that write them, which have no
  wildcard, and that the lines of the three request failures and of every
  fault kind have those names, that $Q$ is the longest limit of the
  fields of `LimitField::ALL`, and that $M$ is the longest escaped message
  that the sources give, which the message of an unknown operation has: of
  the string literals of the code of the library outside its tests and
  attributes, which the test reads from `src/lib.rs` through the
  declarations of its modules, and of the messages of a limit and of a
  missing role with the longest name of a field and of a required role of
  the dispatch table;
  `a_deep_input_has_no_more_than_d_nested_frames`,
  with 1,000 levels of parentheses;
  `deep_1000_level_condition_has_at_most_d_nested_frames`,
  with 1,000 levels of conditions; `ten_thousand_random_requests_never_panic`,
  which writes the fallback line of every error; and review, which checks
  that no place of the library builds a `LimitId::Parameter` with a name
  outside the list.

### CMD-R13

**A job of several requests.** A job publishes the line of every request
that ran and ends in one terminal state by the rule of
[a job of several requests](#a-job-of-several-requests).

- **Implemented here.** The rule of the host, which the example `run_job`
  shows.
- **Evidence.** `a_job_of_several_requests_ends_by_the_stop_rule`, with a
  host of the rule on injected clocks: a completed job; a failed job whose
  faults and `ResourceLimit` outcomes do not stop it; a cancellation and a
  passed deadline of the job seen between two requests; a deadline that
  passes in a request after a fault; and a cancel request during that
  request, polled and not polled by its context, which ends the job
  `cancelled`. The documentation test of `execute` runs `run_job`.

### CMD-R14

**The answer vectors.** All 58 cases of `vectors/r02.tsv` run through
`execute` under their limits, set explicitly from the limits column of each
case: the 49 answers are compared by canonical form, and the 9 errors by
kind and, for `ResourceLimit`, by the limit identifier of the field that the
limits column sets; never by display text or work.

- **Implemented here.** The whole component, with the parser, the term core
  and the polynomials.
- **Evidence.** Positive: `every_vector_of_r02_replays_through_the_command_entry`,
  which compares every case with `compare_case` and also checks the line of
  every case and that it fits the limits of the case: written under the
  context of its request, it has the same bytes as under wide limits; and
  `every_vector_of_r02_replays_through_line_mode_byte_for_byte` in
  `tests/cli.rs`, whose lines are those of the entry. Negative:
  `a_corrupted_expectation_fails_the_comparison`, in which `compare_case`
  rejects a case whose answer, error kind or limit field is changed.

### CMD-R15

**Host fixtures.** The four cancellation and budget fixtures planned for
krepi's calculator worker have host counterparts, run by a host of the
[rule for a job of several requests](#a-job-of-several-requests) that writes
a line only when `serialize` has returned all of its bytes: the total budget
of a job exceeded, cancellation between two evaluations, a deadline that
expires on an injected clock, and cancellation in the middle of an
evaluation, which never leaves half a line in the output.

- **Implemented here.** The rule of the host, in the test, over `execute`,
  `serialize` and `Context::with_observers`.
- **Evidence.** `fixture_total_budget_exceeded`,
  `fixture_cancellation_between_two_evaluations`, `fixture_deadline_expiry`
  and `fixture_mid_evaluation_cancellation`, in `tests/host_fixtures.rs`.

### CMD-R16

**No panic on random requests.** No request panics, every outcome is a
value, a state or an error of a kind that a request without a deadline or a
cancellation may end with, and every error has its fallback line with at most
$d$ nested frames.

- **Implemented here.** `execute`, `Session::execute` and `serialize`, with the
  components below them.
- **Evidence.** `ten_thousand_random_requests_never_panic`,
  `random_requests_include_alg_at_with_bounded_nested_frames`,
  `function_diff_and_rat_diff_1000_seeded_random_requests_never_panic`,
  `f_series_1000_seeded_random_requests_never_panic`,
  `seeded_1000_random_real_algebraic_requests_never_panic`,
  `seeded_1000_random_subs_f_subs_and_at_requests_never_panic`,
  `random_requests_cover_rel_ops_and_contains_nested_frames`,
  `seeded_1000_random_real_set_requests_never_panic`, and
  `random_requests_cover_field_value_nested_frames_and_1000_seeded_number_field_requests` in
  `tests/random_requests.rs`, together with
  `rel_and_ineq_nested_frame_location`,
  `contains_membership_nested_frame_location`, and
  `field_value_complex_embedding_nested_frame_location` in `tests/command.rs`: 10,000 requests from a fixed seed, of which
  4,000 general (including `alg-at`, `rel-and`, `rel-or`, `rel-not`,
  `contains`, and `field-value` with nested `algebraic-evaluation`, `ineq`,
  `membership`, and `complex-embedding`
  chains and other requests with an operand table), 2,000 with exponents near
  $2^{32}$, $2^{63}$ and the `u64` bound, 2,000 under limits with fields at
  `u64::MAX` and 2,000 with inputs nested up to 20,000 levels, plus 1,000
  seeded random `f-diff` and `rat-diff` requests, 1,000 seeded random
  `f-series` requests, 1,000 seeded random real algebraic requests across all
  six operations, 1,000 seeded random `subs`, `f-subs`, and `at` requests,
  1,000 seeded random real-set and inequality requests across all eleven
  operations, 1,000 seeded random number-field requests across
  `number-field`, `field-element`, and `field-value` on a 2 MiB stack, and, in
  `random_sessions_do_not_panic` of `src/session/tests.rs`, 256 sessions of 40
  requests each from fixed seeds, with `session-set`, `session-get`,
  `session-vars` and `session-clear`, in which `session-set` enters every
  nested category, and, in
  `seeded_10240_requests_follow_a_model_of_the_assumptions` of
  `tests/session.rs`, 256 sessions of 40 requests each with session-scoped
  assumptions, and, in
  `seeded_10240_requests_follow_a_model_of_the_stored_names` of the same file,
  as many with operands that name stored values, and, in
  `seeded_random_requests_across_all_collection_and_iterator_operations_never_panic`
  of `tests/iterator_commands.rs`, 2,048 seeded random requests across all 21
  collection, literal and iterator operations, and, in
  `four_thousand_random_requests_give_a_value_or_a_known_error` of
  `tests/random_commands.rs`, 1,000 of each operation on random streams;
  `deep_nested_zips_stay_within_two_mib_stack_and_default_limits` of the same
  file steps 1,000 nested `iter-zip`s on a 2 MiB stack; each error
  is also written under `Context::new(Limits::new(), CancelFlag::new())`; and
  a failing request is reported with its index and the seed, and a panic in one
  of the random sessions with the index and the seed of that session.

### CMD-R17

**The names of the crate root.** The public names of the crate root are
those of `api/root-names.txt`.

- **Implemented here.** `src/lib.rs` and `api/root-names.txt`.
- **Evidence.** Positive: `the_crate_root_has_exactly_the_listed_public_names`.
  Negative: `a_public_name_added_without_the_list_changing_fails` and
  `no_file_under_src_exports_a_macro`. Also
  `the_scan_reads_every_form_of_public_item`,
  `the_list_holds_names_in_byte_order` and
  `every_public_enum_is_listed_and_non_exhaustive_but_the_exceptions`, which
  checks that `Answer` is listed and `#[non_exhaustive]`; all in
  `tests/root_names.rs`.

### CMD-R18

**No memory left behind.** 100 runs of each case of
[the allocation check](#the-allocation-check) leave the live bytes at their
baseline. The cases are those of the answer vectors, the request with an
operand table, and cases of the number fields, the numerical operations, the
numerical kernel, the value model and the session.

- **Implemented here.** The allocation check in `checks/allocation/` and the
  step `kalyx-allocation` of `cargo xtask check`.
- **Evidence.** The run of the allocation check, and its tests
  `equal_runs_without_leftovers_pass`, `a_run_that_leaves_bytes_behind_fails`,
  `a_run_with_another_result_or_without_a_line_fails`,
  `a_run_with_another_line_fails`,
  `the_check_reads_the_58_cases_with_their_limits`,
  `the_check_runs_a_request_with_an_operand_table` and
  `a_run_publishes_the_fallback_line_of_an_error` in
  `checks/allocation/src/main.rs`. In
  `xtask`,
  `the_allocation_step_checks_and_runs_the_allocation_crate` in
  `xtask/src/check.rs`, `an_allocation_failure_stops_the_check` in
  `xtask/src/check/lanes.rs`, and
  `the_lock_file_of_a_check_crate_holds_only_listed_packages`,
  `a_check_crate_without_its_lock_file_is_a_finding`,
  `scans_the_rust_files_of_the_package_outside_src` and
  `files_under_checks_outside_the_check_crate_are_scanned` in
  `xtask/src/guard.rs`.

## Defects of the earlier implementation

- **An operation without an operand fell back to simplification.** The
  command layer took the command word of a request line only when
  whitespace followed it
  (`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/command.rs:72-75`)
  and otherwise read the whole line as an expression to simplify
  (`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/command.rs:316`),
  so the line `eval` succeeded with the symbol `eval`. Here an operation
  without an operand that it requires fails with `Syntax`, and an unknown
  operation with `Unsupported`
  (`an_operation_without_an_operand_never_falls_back_to_a_result`).

## Testing obligations

1. **Requirements.** One positive and one negative test per requirement
   where it has both, as each entry above names them.
2. **Rejected requests.** One negative case each for an unknown operation, a
   missing operand, an unknown role, a second entry of a role that is not
   repeatable, a missing required role, a byte sum over `max_input_bytes`
   and settings other than the default, and one for the defect of the
   earlier implementation. The settings of this release have no field, so
   no request with settings other than the default can be built: the
   negative case runs the check of the entry, which compares the whole
   record with its default, on a record with a field, and the positive case
   and the `compile_fail` documentation test show that the default is the
   only value that callers can build. The first setting brings a
   request-level negative case. The cases of unknown, repeated and missing
   roles and of the byte sum run requests of the operations that read roles
   of the table, and the unit tests run the steps of the entry with
   signatures of their own as well, which the dispatch table does not hold.
3. **Lines.** One negative case over `max_output_bytes`, the property test
   of determinism from a fixed seed, with at least 1,000 cases, and for each
   kind of line a case of its fields.
4. **Deadline and cancellation.** With an injected clock and an injected
   probe, never the speed of a clock: a cancellation at every charge point
   of a request and of each kind of line. The fallback line has a positive
   case for `Cancelled`, `DeadlineExceeded`, `ResourceLimit` on `max_work`
   and a fault, and the rule for a job of several requests a case for each
   way to stop and to end without a stop.
5. **Vectors.** Every case of `vectors/r02.tsv`, compared by canonical form or
   by kind and limit, never by text, and one negative case of a corrupted
   expectation.
6. **Names of the crate root.** One positive and one negative case.
7. **Allocation.** 100 runs of every case of `vectors/r02.tsv`, of the
   request with an operand table and of the number-field, numerical,
   value-model and session cases under the counting allocator.
8. **Host fixtures and random requests.** One test for each of the four
   fixtures planned for krepi's worker, and 10,000 random requests from a
   fixed seed in four categories of fixed counts, each error with its
   fallback line.
9. **No message text.** No test of the command entry, `Session::execute`
   included, compares a message of an error of the library with a fixed
   text. These tests check a part of a message or its length: that the
   message of a missing role ends with the name of the role; that the
   message of an unknown operation lists the operations of the dispatch
   table; that the message of an unknown operation, the longest message of
   the library, has the $M$ bytes that
   [the fallback line](#the-fallback-line) states; that the message of a
   session-only operation through `execute` does not hold its name; that the
   message of `StaleEnvironment` holds no digit, and so no version number;
   and that the message of a reserved name as the variable does not hold the
   words "of a later release". Other tests compare the messages of two errors
   with each other, for example those that `session-get` and another operation
   give in one session for a name without a binding. A test that reads the
   message field of a line compares it with the escaped message of the error.
   This obligation is about the tests of the command entry only.

## Extractability

The component is at tier A1 with no upgrade to A3 planned, so the provable
subset of Rust is not required of it. It is written in that style where the
style costs nothing: the lookup of the operation of a request and of a role,
the checks of the operand table but the one of `session-set`, the byte sum,
`read` in `src/command/operands.rs`, the location and the escaping are index
loops without closures. Other parts of the component pass closures and function
items as values, which R1 and R4 of the subset exclude: the writers of the
`answer` lines in `src/command/line.rs` take the formatters of a text, a
condition and a decimal approximation as closures, and the lookup of the
metadata, the readers of single operands and some operations give closures or
function items to methods of iterators, options and results. The component
calls neither `Iterator::any` nor `Iterator::flatten` (R2 and R3), the
enumeration of the operations has the name `CommandOperation`, unique in kalyx,
and no public enumeration is named `Kind`, `State` or `Outcome` (R6); `Outcome`
is a structure. The lines are built with `Vec<u8>`, `String` and the decimal
formatting of `u64`, and the request holds `String` fields and a
`Vec<Operand>`, which a proof target would need models of; no proof target is
registered, and none of its code has been extracted.

## Current deviations

None: the code and the tests follow every rule above.

The deviations that [the fallback line](#the-fallback-line) asks for here are
the examples and the generated requests that an operation entering a listed
category lacks. For the six operations of the list, and for `session-set`,
which enters the categories through them, the answer is None: each of them has
both.
