# Standalone interactive REPL

This contract specifies the standalone interactive REPL executable
(`kalyx-repl`, located in `repl/`) of release 0.3 of kalyx. It fixes the
independent Cargo workspace topology, exact-pinned signal-handling dependency
and safe `CancelProbe` bridge, repository guard allowlist and library-isolation
invariants, interactive line syntax, Ctrl-C behavior, unified exit-code
compliance, and the boundary with external UI hosts.

The [architecture](../../architecture.md#later-foundations) places the
standalone interactive REPL at the outer front-end layer for release 0.3.
Request execution, `serialize`, and the single authoritative
[unified exit code table](../command/contract.md#unified-exit-codes) belong to
[command entry](../command/contract.md). Stateful `Session` execution and
atomic commits belong to [session environment](../session/contract.md),
one-shot CLI option syntax and `kalyx repl` subcommand dispatch to
[command-line interface](../cli/contract.md), cancellation polling and limits
to [context](../context/contract.md), and user functions and program blocks to
[user functions and programs](../program/contract.md).

**Status.** Implemented in the crate `repl/`, and `kalyx repl` starts it. The
[testing obligations](#testing-obligations) are met;
[current deviations](#current-deviations) states what CI leaves out.

## Scope and external UI-host boundary

- **Included in release 0.3.**
  - Standalone binary crate `repl/Cargo.toml` (`kalyx-repl`) in its own Cargo
    workspace with an independent `repl/Cargo.lock`, depending exclusively on
    the public API of `kalyx`.
  - Safe `SIGINT` cancellation bridging via pinned
    `signal-hook = { version = "=0.4.6", default-features = false }` and a
    safe `SignalCancelProbe` implementing `kalyx::context::CancelProbe`, while
    keeping `#![forbid(unsafe_code)]` in both `kalyx` and `kalyx-repl` and
    keeping all signal crates 100% outside the `kalyx` library non-test
    dependency closure.
  - Separate `guard/repl-crates.txt` allowlist and mechanical repository guard
    checks (`check_repl_crate`) enforcing dependency isolation and public-API
    boundaries.
  - Interactive line syntax (`:get`, `:vars`, `:clear`, `:help`, `:quit`,
    `:exit`, top-level `let NAME = ...`, and every dispatch-table operation)
    emitting stdout result lines exclusively through `kalyx::command::serialize`.
  - Ctrl-C behavior at idle prompts vs during in-flight requests, plus unified
    exit code semantics.
- **Explicit boundary with external UI hosts.** `kalyx-repl` is strictly a
  terminal line-oriented front end (line reading, interactive prompt
  diagnostics, session execution, and plain-text output lines). Structured edit
  trees, visual cursors, incomplete-input placeholders, mathematical
  typesetting, document layout, and multi-cell reactive sheets belong strictly
  to external UI hosts and are out of scope for both `kalyx` and `kalyx-repl`.
  The line syntax, the prompt and the diagnostics of `kalyx-repl` serve the
  terminal of kalyx itself and are not an interface for a host: a host builds
  each `Request` itself and calls the library.

## Standalone crate layout and distribution

- **Independent workspace (`repl/Cargo.toml` + `repl/Cargo.lock`).**
  - `repl/Cargo.toml` declares its own `[workspace]`, `name = "kalyx-repl"`,
    `edition = "2024"`, `license = "MIT"`, `publish = false`,
    `rust-version = "1.99"`, `[lints.rust] unsafe_code = "forbid"`, and
    `[profile.release] overflow-checks = true`, matching the repository
    precedent of `xtask/` and `checks/allocation/`.
  - Root `Cargo.toml` lists `"repl"` in `[workspace] exclude` and `"/repl/"` in
    package `exclude`; without the leading `/`, the published package would
    also lack this page.
  - `repl/Cargo.toml` depends on `kalyx = { path = ".." }` through the public
    `kalyx` API only (`kalyx::session::Session`, `kalyx::command::operations`,
    `kalyx::command::serialize`, `kalyx::context::CancelProbe`, and related
    public types).
  - Keeping `repl/` in an independent workspace with its own `repl/Cargo.lock`
    structurally guarantees that root `Cargo.toml`, root `Cargo.lock` (14
    registry packages), formal verification vendoring, and library dependency
    audits have zero references to `kalyx-repl` or any signal crate.
  - The code of the session is in a library target of this crate, and
    `repl/src/main.rs` only calls it, so that the tests with a clock, a probe
    or a signal of their own run the code of the program. The target is
    internal: it is not published, and nothing outside `repl/` uses it.
- **Packaging and invocation (`publish = false`).**
  - `kalyx-repl` is not published to crates.io in release 0.3; crates.io
    continues to publish only the audited `kalyx` package.
  - `cargo xtask check` builds, lints, and tests `repl/` with
    `--manifest-path repl/Cargo.toml --locked`.
  - End users obtain `kalyx-repl` from repository source
    (`cargo install --path repl`) or release archives alongside `kalyx`, and
    launch it either through `kalyx [OPTS] repl` (which uses Unix `exec` image
    replacement) or directly as `kalyx-repl [OPTS]`.

## Signal handling and safe `CancelProbe` bridge

- **Pinned dependency.** `repl/Cargo.toml` pins:
  ```toml
  signal-hook = { version = "=0.4.6", default-features = false }
  ```
- **Audited closure properties.**
  - Adds 6 registry packages to the signal sub-closure (`signal-hook@0.4.6`,
    `signal-hook-registry@1.4.9`, `errno@0.3.15`, `libc@0.2.191`,
    `windows-sys@0.61.2`, `windows-link@0.2.1`), of which 4 compile on Unix
    (only 3 beyond `libc`, which is already in the root lock file; 19 registry
    packages total in `repl/Cargo.lock`).
  - 100% `MIT OR Apache-2.0` licensing across the closure; zero denied crates;
    zero background OS threads; empty `signal-hook` build script with default
    features disabled.
  - Preserves `#![forbid(unsafe_code)]` in both `kalyx` and `kalyx-repl`
    (`kalyx-repl` itself contains 0 `unsafe` code).
  - **Hard isolation invariant:** No signal-handling crate (`signal-hook`,
    `signal-hook-registry`, `ctrlc`, `errno`) may ever appear in root
    `Cargo.lock`, root `guard/crates.txt`, or the `kalyx` library non-test
    dependency closure.
- **`SignalCancelProbe`.** `kalyx-repl` bridges OS `SIGINT` delivery to
  cooperative request cancellation by registering an `Arc<AtomicBool>` flag
  through `signal_hook::flag::register` (async-signal-safe `sigaction` handler,
  zero background threads) and wrapping it in a safe `SignalCancelProbe`
  implementing `kalyx::context::CancelProbe`. Each request receives a fresh
  `Context` constructed with `Context::with_observers` wired to
  `SignalCancelProbe` and the configured `Clock`/`MonotonicClock` and
  `Limits`.

## Guard allowlist and repository check policy

- **Separate allowlists.**
  - Root `guard/crates.txt` remains strictly library-only and must never list
    `kalyx-repl` or any signal crate.
  - `guard/repl-crates.txt` lists the exact set of registry packages permitted
    in `repl/Cargo.lock`.
- **Guard rules (`check_repl_crate` in `xtask/src/guard/repl.rs`).** The
  source scan of the library skips `repl/`, and a check of its own holds the
  crate to these rules on every CI run. The lists of `std` paths,
  `guard/std-paths.txt` for the library and `guard/bin-std-paths.txt` for
  `src/main.rs`, do not hold for `repl/`: what the session uses of `std` is
  nothing that the library needs of its host.
  1. **Manifest.** `repl/Cargo.toml` is valid TOML. It sets
     `name = "kalyx-repl"`, `publish = false`, `license = "MIT"` and
     `unsafe_code = "forbid"`, and an empty `[workspace]`. Its only profile is
     `[profile.release]` with `overflow-checks = true` alone, so that the
     manifest turns the checks off for no package, `kalyx` included. It depends
     on `kalyx = { path = ".." }` and on `signal-hook`, given as
     `{ version = "=X.Y.Z", default-features = false }`, and on nothing else.
     It has no table besides `package`, `workspace`, `dependencies`, `lints`
     and `profile`, and in `[package]` no key besides `name`, `version`,
     `description`, `edition`, `license`, `publish` and `rust-version`: no key
     names another source file, replaces a package or leaves out a target.
  2. **Lock file.** `repl/Cargo.lock` holds only `kalyx` and `kalyx-repl`,
     each once and from the repository, and the exact set of packages listed
     in `guard/repl-crates.txt`, by name, all from crates.io, with zero denied
     crates. The lock file itself fixes their versions.
  3. **Library.** Root `Cargo.lock` and root `guard/crates.txt` hold zero
     occurrences of `kalyx-repl` and zero occurrences of REPL-only signal
     crates (`signal-hook`, `signal-hook-registry`, `ctrlc`, `errno`), and
     root `Cargo.toml` excludes `repl` from its workspace and `/repl/` from the
     published package.
  4. **Sources.** `repl/` holds the manifest, the lock file and, below
     `repl/src/` and `repl/tests/`, regular files that are not the manifest or
     the lock file of another crate: no build script, no Cargo configuration,
     no symbolic link and no submodule. `repl/src/` contains no `include!` and
     no `#[path]`, nor a macro metavariable in an attribute, which could stand
     for one. So no source file of the library is compiled into the session,
     and the compiler gives it the public API of `kalyx` alone.
  5. **Program paths.** The `std` paths with which the program starts another
     (`std::process::Command`, `std::env::current_exe`,
     `std::os::unix::process::CommandExt`) are listed in
     `guard/bin-std-paths.txt`, which holds for `src/main.rs` alone. An entry
     of `guard/std-paths.txt` may not permit one of them, or a part of one,
     and the package may not compile `src/main.rs` as a module, as
     [the guard](../../../CONTRIBUTING.md#guard) states.

  The rules see names and tokens, not types, and stop what a change could
  bring in unnoticed. A macro written to deceive them is left to review.

## Interactive line syntax, Ctrl-C handling, and exit codes

`kalyx-repl` holds one `kalyx::session::Session` across input lines, creates a
fresh `Context` per request with the limits and the deadline of the request,
executes requests through `Session::execute` or `Session::define` passing
`session.version()` as `context_version`, and writes result lines exclusively
via `kalyx::command::serialize` (using the standard fallback step for `Err`
outcomes whose line does not fit the request's context). Standard output holds
these lines and the text of `:help`, and nothing else.

### Startup options

`kalyx-repl` takes `--limits`, `--work` and `--deadline`, in the format and with
the conflicts of the [pre-operation options](../cli/contract.md#pre-operation-options).
Any other argument, a missing or an invalid value, a repeated option and
`--work` beside a `--limits` that sets `max_work` are usage errors: the program
writes a diagnostic with its usage, runs no session and exits with status `2`.
The options hold for every request of the session. `kalyx repl` passes its own
options on in [one form](../cli/contract.md#kalyx-repl-subcommand-dispatch). The
two programs read the options with code of their own, and their tests read the
same cases, `tests/fixtures/startup_options.tsv`.

### Reading a line

- **Length.** A line may have as many bytes as the `max_input_bytes` that the
  session was started with. The line feed is not counted, a carriage return
  before it is. A longer line is read to its end, without being kept, and is a
  usage error; `--limits` on the line does not change the bound. The last line
  may lack its line feed.
- **White space** is the space, the tab, the line feed, the form feed and the
  carriage return of ASCII, no other character. One carriage return at the end
  of a line is dropped, and white space around a line, a word or a text is not
  part of it. A line of white space alone asks for nothing.
- **Commands.** A line that starts with `:` is a command. Its name is
  case-sensitive and ends at white space. `:get` takes one word after it,
  `:clear` and `:help` take one or none, `:vars`, `:quit` and `:exit` none.
- **Options.** Before anything else but a command, a line may have options:
  `--` with an ASCII letter after it starts one, and its value is the next word.
  `--var NAME` gives the variable of the request. `--work N`, `--limits SPEC`
  and `--deadline DURATION` hold for the request of this line alone: `--work`
  and `--deadline` replace the value of the start, and `--limits` changes the
  fields that it names, `-` none.
- **Binding.** When the next word is `let`, the line binds a name. The name goes
  up to the first `=`, and the calculation follows it.
- **Calculation.** When its first word is the name of an operation, the rest is
  `INPUT; ROLE=TEXT; ...`, or `ROLE=TEXT; ...` for an operation that reads no
  input. For `fn` and `call` the input starts with that word itself, which the
  grammar of the [definition and of the
  call](../syntax/contract.md#programs-and-user-functions) asks for: `fn f(x) = x + 1`
  and `call f(2)` are lines, and so is `let y = call f(2)`. The word alone is still a
  missing input. A program needs no such rule, since the word `program` may be left out
  of its text: `program { let a = 1; a }` is a line. Every operand but the input is
  written with the name of its role, so
  `at f; 1` is a usage error. When the first word names no operation, the
  whole calculation is the input of the operation `literal`, which reads an
  expression, a string, a truth value, a list, a tuple, a record or a map:
  `1/3 + 1/6` is a line, and so is `[1, 2]`. A set or an interval is written
  with its operation, such as `set Icc(0, 1)`. A misspelled operation is read
  as an expression: alone it is a symbol, with more after it it is most often a
  syntax error, and with an entry `ROLE=TEXT` an error about an unknown role.
- **Text.** An input or a `TEXT` ends at a `;` or at the end of the line. A `;`
  inside brackets is text: `(`, `[` and `{` open a level and `)`, `]` and `}`
  close one, without regard to their kind, and a closing one without an open
  one counts as text. So is every character of a string from `"` to `"`, in
  which a `\` keeps the character after it; an unclosed one goes to the end of
  the line, for the library to report. Elsewhere `\` writes the character after
  it as text, one of `\`, `;`, `"`, the six brackets and the space, and `\t`,
  `\n` and `\r` write a tab, a line feed and a carriage return; any other `\` is
  a usage error. White space written with `\` is kept at the ends of a text.
- **Role.** A role goes up to the first `=` of its entry. It may not be empty or
  hold a `;` or a `\`; whether the operation has it is for the library to say.

Of the requests whose operation is in the dispatch table, which have every role
that it requires and an input only when it reads one, and whose roles have the
form above, without a line feed and without white space at their ends, four
cannot be written: one whose operation reads an input that is empty, one with a
form feed at an end of a text and outside a string, one whose variable is
empty though given, or holds white space, and one of `fn` or `call` whose input
is not that word, then white space other than a line feed, and then more text.

### Front-end line forms

None of the `:meta` commands or top-level `let` syntax enters the library
dispatch table (`OPERATIONS`); each is translated by `kalyx-repl` into public
`kalyx` API calls:

| REPL line form | Translation / behavior | Output and session effect |
| --- | --- | --- |
| `:get NAME` | Executes `session-get` through `Session::execute` | Writes `serialize` line (`value` / `answer` / `error` / `error-at`, the last for a name that is reserved or not bound); session unchanged |
| `:vars` | Executes `session-vars` through `Session::execute` | Writes `serialize` line (`answer` of `list` of `text` in UTF-8 ascending order, or `error`); session unchanged |
| `:clear` / `:clear NAME` | Executes `session-clear` through `Session::execute` | Commits removal atomically and writes `committed` line (decimal count removed), or `error` / `error-at` without a change |
| `:help` / `:help OP` | Reads `kalyx::command::operations()` / `kalyx::command::operation(op)` dynamically | Writes to stdout help text derived from the single dispatch table without duplicating metadata, for `OP` its entry alone; another `OP` is a usage error; session unchanged |
| `:quit` / `:exit` | Ends the interactive session loop | Exits with the highest status observed so far |
| Unknown `:meta` | Unrecognized colon-prefixed command | Writes stderr diagnostic, records status `2` (`USAGE`), session unchanged |
| `let NAME = ...` (top-level) | Evaluates and binds `NAME` via `Session::define` / `session-set` | Commits binding atomically and writes `committed` line, or `state`, `error` or `error-at` without a binding; strictly distinct from program-local `let` inside `program { ... }` and delayed `fn`, which is frame-local and never mutates `Session` |
| `<OPERATION> ...` | Looks up `<OPERATION>` in `kalyx::command::operation` and runs via `Session::execute` | Writes byte-identical `serialize` line (`value`, `answer`, `state`, `error`, `error-at`, or `committed`). Missing a required operand (`INPUT` when required, or any `RolePresence::Required` or `RolePresence::RequiredRepeatable` role) on a recognized command is a usage error (stderr diagnostic with whole-line span, status `2`, no fallback) |
| Any other line | Runs `literal` with the calculation as its input via `Session::execute` | As the line of an operation |

### Diagnostics and prompt

A line that is a usage error has no result line. Its diagnostic is

```text
kalyx-repl: line N: bytes A..B: PROBLEM
```

`N` counts the lines that were read, from 1, blank and dropped ones included.
`A..B` is a half-open span of the line in bytes from 0, as in the
[places of line mode](../cli/contract.md#places-in-the-whole-line), whose table
holds here for what both have. The other spans are:

| Problem | Span |
| --- | --- |
| A line over the bound | none, since the line is not kept |
| An unknown, repeated or conflicting option, or one without a value | the name of the option, of two the later one |
| An invalid value of an option | the value |
| Options without a calculation | from the first option to the end of the last value |
| `let` without a name, a `=` or a calculation | from `let` to the end of the line |
| A missing input or a missing role | from the operation to the end of the line |
| An unknown command, one that lacks its name, or one after an option | the name of the command |
| More than a command takes, or a `:help` of no operation | all that follows the command |

An end leaves out the white space before it. Of several problems the first is
reported, in this order: a line that is not UTF-8; an invalid command; the
options from left to right; `--work` beside a `--limits` that sets `max_work`;
options without a calculation or before a command; the form of a `let`; the
texts and entries from left to right; a missing input; the missing roles, all in
one diagnostic. A request that ends with an error has its result line and no
diagnostic.

The prompt `kalyx> ` goes to standard error, before each line, and only when
standard input and standard error are both terminals.

### Ctrl-C (`SIGINT`) semantics

The signal sets a flag, which every `Context` reads through its
`SignalCancelProbe`. One place clears it: reading a line does, each time that
standard input has given bytes or its end, also when the next line was read
together with the one before. The request before is over then, and the request
of the line has not started. So a request that has seen the flag set sees it
set until its end, and a Ctrl-C cancels at most one request. One that comes
after the end of a line was read and before the request of the line starts
cancels that request; on a line that asks for no request it cancels none.

- **At an idle prompt.** A Ctrl-C that comes while the program waits for a line,
  or for the rest of one, cancels no request. When a part of the line has been
  read already, the line is dropped up to its line feed. `Session` bindings,
  assumptions, and version stay unchanged, and no failure is recorded. The
  terminal itself drops what was typed on the line and not yet sent. The program
  goes on waiting for a line and does not write the prompt again.
- **During an in-flight request.** The running request stops cooperatively at
  the next `Context` charge point with `ErrorKind::Cancelled`. Because mutating
  requests never enter step 9 on error, `Session` bindings, assumptions, and
  version remain completely unchanged. `kalyx-repl` writes the line of the
  cancellation by the fallback step, `error` or, when an operand other than the
  input was being read or a nested step was running, `error-at`; it records
  status `1` (`REQUEST_FAILED`) and goes on with the next line.
- **When writing a line observes it.** When a request has ended in a value or
  a state and a charge of `serialize` observes the Ctrl-C, it has no line:
  `kalyx-repl` writes a diagnostic to standard error, which gives the new version
  if the request made a commit, records status `1` (`REQUEST_FAILED`), and goes
  on with the next line. The commit stays. When the request has ended in an error
  instead, `kalyx-repl` writes the fallback line of that error, records status
  `1`, and goes on with the next line.

### Exit codes

Exit codes for `kalyx-repl` follow the single authoritative
[unified exit code table](../command/contract.md#unified-exit-codes)
(`0` `SUCCESS`, `1` `REQUEST_FAILED`, `2` `USAGE`, `3` `STREAM_FAILED`),
returning the highest status observed across processed lines (`0 < 1 < 2 < 3`)
and stopping immediately with `3` on any stdin/stdout stream failure. This
contract links that table rather than duplicating it. It reads the table so:

- Every line that asks for no request and is not blank, a valid command or
  dropped by Ctrl-C is a usage error, status `2`: one over the bound, one that
  is not UTF-8, one with invalid options or a malformed text or entry, and a
  command that is unknown or does not take what follows it.
- An invalid argument of the program is a usage error, status `2`.
- When the handler of the signal cannot be registered, no session starts, and
  the program exits with status `3`.

## Testing obligations

The unit tests of `repl/src/options.rs`, `repl/tests/session.rs`,
`repl/tests/program.rs`, `repl/tests/interrupt.rs`, `repl/tests/entries.rs`,
`repl/tests/resources.rs`, `repl/tests/replay.rs`, the tests of
`xtask/src/guard/repl.rs` and, for `kalyx repl` and the two other entries, those of
`src/main.rs` and `tests/cli.rs` cover the items below. The test suites and the
repository checks must cover:

1. **Isolation and guard verification.** `cargo tree --manifest-path Cargo.toml --locked --edges normal,build`
   reports 0 signal crates and 0 references to `kalyx-repl`; `check_repl_crate`
   rejects missing pins, unlisted crates, `unsafe` permission changes, and
   `#[path]`/`include!` bypasses.
2. **Signal cancellation and rollback.** Both idle-prompt `SIGINT` (drops a
   line that was read in part, exit `0`, session unchanged) and in-flight
   `SIGINT` (emits the `Cancelled` line, records exit `1`, leaves `Session`
   bindings, assumptions, and version unchanged, and continues the session
   cleanly); and a `SIGINT` that the line of a value observes (no line, records
   exit `1`, keeps a commit, and continues the session). A cancellation at every
   charge of a request, and a deadline that starts with each request on an
   injected clock. No test depends on when a signal arrives, and a test sends a
   signal only to a child of its own, by its process number.
   `repl/tests/resources.rs` takes ten requests, nine of which read or change the
   session, to every charge and to both sides of their limits of work and storage,
   and compares each run with the same requests on a `Session` of the library.
3. **Interactive syntax and dispatch completeness.** `:get`, `:vars`, `:clear`,
   `:help` (matching `kalyx::command::operations()`), `:quit`, `:exit`, unknown
   `:meta` (exit `2`), top-level `let`, missing required operands on recognized
   commands (exit `2`), every case of `repl/tests/fixtures/lines.tsv` with its
   request or its place, and random requests written as a line and read back.
   Top-level `let` vs program-local `let`: `tests/requests/sessions.rs` holds
   sessions beside programs that bind the same names, and
   `repl/tests/resources.rs` checks that a program with a `let` binds nothing in
   the session. A completeness test, which fails if any dispatch-table operation
   lacks a REPL invocation form:
   `every_operation_can_be_written_in_the_session` in `repl/tests/entries.rs`
   runs a written line for each, and `an_operation_without_a_form_fails_the_check`
   takes each of them away.
4. **Three-entry byte parity.** Byte-for-byte `serialize` equivalence across
   library, one-shot CLI, and REPL for representative requests, with `value`,
   `answer` with and without trailing decimal fields, `state`, `error` and
   `error-at` lines. `tests/cli.rs` holds the library and both modes of the CLI to
   the lines written in `tests/requests/`, and `repl/tests/entries.rs` holds the
   library and the REPL to the same lines. Three things are compared between a
   `Session` of the library and the REPL alone:
   - Requests that use the session, with their `committed` lines: those of an
     operation that needs a session, and those that read its names, assumptions or
     functions. The one-shot CLI has no session.
   - Requests in a session that holds a binding or an assumption, also those that
     read none of them: what a session holds
     [counts against](../session/contract.md#unified-storage-pool-and-dependency-closure-boundary)
     `max_nodes` and `max_storage_bytes` of every request, so a request can exceed
     them there and not without a session.
     `what_a_session_holds_counts_against_every_request` in
     `repl/tests/resources.rs` holds both to the same lines.
   - Requests whose outcome depends on `max_work`, the deadline or a cancellation.
     `Session::execute` charges one unit for the
     [version of the session](../session/contract.md#execution-versioning-and-atomic-commit),
     which the stateless `execute` does not, and every charge observes a
     cancellation and the deadline before it checks `max_work`. So such a request
     can end one charge earlier in a session, with another line.
     `repl/tests/resources.rs` compares them.
5. **Sequential replay.** Sequential single-session replay of terminal
   session fixtures without modifying `vectors/` (using a test-only table of the
   lines for updated grammar forms and recording explicit deferrals).
   `repl/tests/replay.rs` replays the two recorded sessions through the program and
   on a `Session` of the library, which give the same bytes, and compares each
   outcome with the recorded reply. It names every known difference of the
   outcomes, and each line that does not run because its value waits for a later
   release or because it is deferred; the other lines of later releases it only
   counts. The [vectors README](../../../vectors/README.md#replay-of-the-recorded-sessions)
   describes the replay.

## Extractability

`kalyx-repl` is a standalone interactive binary crate outside the root library
package and has no proof target or A3 upgrade planned. This contract has no
`paths` block.

## Current deviations

- CI runs on Linux alone. The branch of `kalyx repl` for other systems than Unix
  is neither compiled nor tested, nor is the crate `repl/` there.

The [session environment](../session/contract.md) that the REPL uses is
implemented in part, as the Status of its contract says.
