# Standalone interactive REPL

This contract specifies the planned standalone interactive REPL executable
(`kalyx-repl`, located in `repl/`) for release 0.3 of kalyx. It fixes the
independent Cargo workspace topology, exact-pinned signal-handling dependency
and safe `CancelProbe` bridge, repository guard allowlist and library-isolation
invariants, interactive line syntax, Ctrl-C behavior, unified exit-code
compliance, and the boundary with external UI hosts ahead of the implementation
of the session.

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

**Status.** Planned for release 0.3. The crate `repl/` exists with its lock
file, its package list and its
[guard rules](#guard-allowlist-and-repository-check-policy); the session is
not implemented yet, and `kalyx-repl` says so and exits with status 2.

## Scope and external UI-host boundary

- **Included in release 0.3 (planned).**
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
  crate to these rules on every CI run:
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
fresh `Context` per request (inheriting startup `--limits`, `--work`, and
`--deadline` options), executes requests through `Session::execute` passing
`session.version()` as `context_version`, and writes stdout result lines
exclusively via `kalyx::command::serialize` (using the standard fallback step
for `Err` outcomes whose line does not fit the request's context).

### Front-end line forms

None of the `:meta` commands or top-level `let` syntax enters the library
dispatch table (`OPERATIONS`); each is translated by `kalyx-repl` into public
`kalyx` API calls:

| REPL line form | Translation / behavior | Output and session effect |
| --- | --- | --- |
| `:get NAME` | Executes `session-get` through `Session::execute` | Writes `serialize` line (`value` / `answer` / `error`); session unchanged |
| `:vars` | Executes `session-vars` through `Session::execute` | Writes `serialize` line (`answer` of `list` of `text` in UTF-8 ascending order); session unchanged |
| `:clear` / `:clear NAME` | Executes `session-clear` through `Session::execute` | Commits removal atomically and writes `committed` line (decimal count removed) |
| `:help` / `:help OP` | Reads `kalyx::command::operations()` / `kalyx::command::operation(op)` dynamically | Prints help text derived from the single dispatch table without duplicating metadata; session unchanged |
| `:quit` / `:exit` | Ends the interactive session loop | Exits with the highest status observed so far |
| Unknown `:meta` | Unrecognized colon-prefixed command | Writes stderr diagnostic, records status `2` (`USAGE`), session unchanged |
| `let NAME = ...` (top-level) | Evaluates and binds `NAME` via `Session::define` / `session-set` | Commits binding atomically and writes `committed` line; strictly distinct from program-local `let` inside `program { ... }` and delayed `fn`, which is frame-local and never mutates `Session` |
| `<OPERATION> ...` | Looks up `<OPERATION>` in `kalyx::command::operation` and runs via `Session::execute` | Writes byte-identical `serialize` line (`value`, `answer`, `state`, `error`, `error-at`, or `committed`). Missing a required operand (`INPUT` when required, or any `RolePresence::Required` or `RolePresence::RequiredRepeatable` role) on a recognized command is a usage error (stderr diagnostic with whole-line span, status `2`, no fallback) |

### Ctrl-C (`SIGINT`) semantics

- **At an idle prompt.** Clears the current input buffer, resets the signal
  flag, leaves `Session` bindings, assumptions, and version unchanged, and does
  not record a request failure (exit status stays `0` if no prior line failed).
- **During an in-flight request.** Sets the `SignalCancelProbe` flag so the
  running request stops cooperatively at the next `Context` charge point with
  `ErrorKind::Cancelled`. Because mutating requests never enter step 9 on
  error, `Session` bindings, assumptions, and version remain completely
  unchanged. `kalyx-repl` publishes the fallback `error` line (`Cancelled`),
  records status `1` (`REQUEST_FAILED`), clears the signal flag, and returns to
  the prompt so the user can continue the session.
- **When writing a line observes it.** When a request has ended in a value or
  a state and a charge of `serialize` observes the Ctrl-C, it has no line:
  `kalyx-repl` writes a diagnostic to standard error, records status `1`
  (`REQUEST_FAILED`), clears the signal flag and returns to the prompt. A
  commit that the request made stays. When the request has ended in an error
  instead, `kalyx-repl` writes the fallback line of that error, records status
  `1`, clears the signal flag and returns to the prompt.

### Exit codes

Exit codes for `kalyx-repl` follow the single authoritative
[unified exit code table](../command/contract.md#unified-exit-codes)
(`0` `SUCCESS`, `1` `REQUEST_FAILED`, `2` `USAGE`, `3` `STREAM_FAILED`),
returning the highest status observed across processed lines (`0 < 1 < 2 < 3`)
and stopping immediately with `3` on any stdin/stdout stream failure. This
contract links that table rather than duplicating it.

## Testing obligations

The guard rules of the first item are implemented, with a test for each; the
rest is planned with the session. Its test suites and the repository checks
must cover:

1. **Isolation and guard verification.** `cargo tree --manifest-path Cargo.toml --locked --edges normal,build`
   reports 0 signal crates and 0 references to `kalyx-repl`; `check_repl_crate`
   rejects missing pins, unlisted crates, `unsafe` permission changes, and
   `#[path]`/`include!` bypasses.
2. **Signal cancellation and rollback.** Both idle-prompt `SIGINT` (clears
   input, exit `0`, session unchanged) and in-flight `SIGINT` (emits fallback
   `Cancelled` line, records exit `1`, leaves `Session` bindings, assumptions,
   and version unchanged, and continues the session cleanly); and a `SIGINT`
   that the line of a value observes (no line, records exit `1`, keeps a
   commit, and continues the session).
3. **Interactive syntax and dispatch completeness.** `:get`, `:vars`, `:clear`,
   `:help` (matching `kalyx::command::operations()`), `:quit`, `:exit`, unknown
   `:meta` (exit `2`), top-level `let` vs program-local `let`, missing
   required operands on recognized commands (exit `2`), and a completeness test
   failing if any dispatch-table operation lacks a REPL invocation form.
4. **Three-entry byte parity and sequential replay.** Byte-for-byte `serialize`
   equivalence across library, one-shot CLI, and REPL for representative
   requests (including `value`, `answer` with trailing decimal fields, `state`,
   `error`, `error-at`, and `committed` lines), plus sequential single-session
   replay of terminal session fixtures without modifying `vectors/` (using a
   test-only syntax adapter for updated grammar forms and recording explicit
   deferrals).

## Extractability

`kalyx-repl` is a standalone interactive binary crate outside the root library
package and has no proof target or A3 upgrade planned. This contract has no
`paths` block.

## Current deviations

The session is not implemented yet: the crate `repl/`, its package list and
its guard rules are there, and the program `kalyx-repl` only says that the
session is missing. The
[session environment](../session/contract.md) that the REPL will use is
implemented in part, as the Status of its contract says.
