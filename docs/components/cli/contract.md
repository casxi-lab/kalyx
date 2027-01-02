# Command-line interface

This contract specifies the release 0.3 command-line interface of the `kalyx`
executable (`src/main.rs`) and the read-only dispatch-table metadata API of
`kalyx::command`. It fixes the single pre-operation option parser, option
conflict rules, explicit-unit deadlines over injected clocks, repeatable role
operands, the optional fifth field of line mode, `kalyx repl` subcommand
dispatch, three-entry `serialize` byte parity, whole-line diagnostic span
boundaries, missing-operand usage error scope, and zero-allocation command
introspection.

The [architecture](../../architecture.md#release-01) places the command-line
program (`src/main.rs`) at the top level of the repository (tier A0), and
[the command-line program](../../semantics.md#the-command-line-program) states
its invocation forms and line format. Request execution, `serialize`, and the
single authoritative
[unified exit code table](../command/contract.md#unified-exit-codes) belong to
[command entry](../command/contract.md). Stateful session semantics belong to
[session environment](../session/contract.md), interactive REPL execution and
signal handling to [standalone interactive REPL](../repl/contract.md), and
limits, deadlines, and cancellation to [context](../context/contract.md).

**Status.** Release 0.1 and 0.2 argument mode and line mode are implemented in
`src/main.rs`, and so are the
[pre-operation options](#pre-operation-options) of release 0.3, the
[fifth line-mode field](#line-mode-and-the-optional-fifth-field-operands)
`OPERANDS` and the
[places in the whole line](#places-in-the-whole-line) of its diagnostics. One
function, `invocation`, reads `--limits` with the alias `work`, `--work`,
`--var`, `--deadline` and repeatable `--operand`, with their conflicts and
errors, and the deadline runs on an injected clock. The unit tests of
`src/main.rs` and `tests/cli.rs` cover them, and
`one_function_of_the_program_reads_the_options` in `tests/root_names.rs` checks
that this function holds exactly the option names that the test lists and that
no other item under `src/` holds a string literal that is `-h`, starts with
`-h=`, or, without white space, is exactly `--` or starts with `--` and a
letter or `{`, whether or not it names an option of the program; the head of
that file states which parsers the check does not see. A second test there,
`main_alone_reads_the_arguments_of_the_process`, checks that only `main` reads
the arguments of the process. The
[metadata API](#read-only-dispatch-table-metadata-api) is implemented in
`src/command/metadata.rs`; the program writes its help from it and checks by it
that argument mode has every required operand. In `src/main.rs`,
`the_operands_of_a_line_are_read_from_its_fifth_field`,
`the_problem_of_a_malformed_line_has_its_place_in_the_line` and
`the_span_of_an_error_becomes_a_place_in_the_line` test the fifth field and the
places; in `tests/cli.rs`, `every_operation_can_be_written_in_both_modes` runs
one request of every operation of the dispatch table in argument mode and in
line mode. `kalyx repl` is implemented as well; the tests of
`tests/cli.rs` start it with a script in the place of `kalyx-repl`.

## Scope

- **Included in release 0.3.**
  - A single pre-operation option-parsing function in `src/main.rs` handling
    `--limits`, `--work`, `--var`, `--deadline`, and repeatable `--operand`
    with strict conflict errors (exit `2`) and one unified invalid `--work`
    diagnostic.
  - The `kalyx [OPTS] repl` subcommand dispatching to the companion
    `kalyx-repl` binary via Unix `exec` image replacement (with non-Unix
    fallback).
  - Backward-compatible stateless line mode extending the four tab-separated
    fields of release 0.2 with an optional fifth field `OPERANDS` carrying
    escaped `ROLE=TEXT` entries.
  - Three-entry byte-identical stdout output through `kalyx::command::serialize`
    and missing-operand usage error rules for argument mode and the REPL.
  - Whole-line diagnostic spans confined to stderr.
  - Public, static, zero-allocation read-only dispatch-table metadata API in
    `kalyx::command` (`OperationMeta`, `RoleMeta`, `RolePresence`,
    `operations`, `operation`).
- **Excluded, with their owners.**
  - Request checking order, output line byte grammar, fallback lines, and the
    unified exit code table itself:
    [command entry](../command/contract.md).
  - Interactive REPL loop, `:meta` commands, top-level `let`, Ctrl-C signal
    handling, and standalone crate isolation:
    [standalone interactive REPL](../repl/contract.md).
  - Session storage and version commits:
    [session environment](../session/contract.md).

## Single pre-operation option parser and invocation forms

`src/main.rs` contains strictly **one** option-parsing function (enforced by
tests). Every option MUST appear before `OPERATION` (or `repl`); every argument
after `OPERATION` is parsed strictly as a positional operand, so negative
operands such as `kalyx eval -2` evaluate `-2` unambiguously without needing a
`--` separator.

### Pre-operation options

| Option | Format and rules | Conflict and error behavior (exit `2`) |
| --- | --- | --- |
| `--limits SPEC` | `-` or empty for `Limits::new()`, or `;`-separated `field=value` over the nine `Limits` fields plus `work` as an alias for `max_work` (`value` is unsigned decimal `u64` without sign). No field may be set twice, and `work=` and `max_work=` may not both appear in one `SPEC`. | Unknown field, duplicate field, simultaneous `work=` and `max_work=`, invalid number, or repeated `--limits` fails with exit `2`. |
| `--work N` | Shorthand for `max_work=N` (`N` is unsigned decimal `u64` without sign). | Combining `--work` with `--limits` setting `work=` or `max_work=` in either order fails with exit `2` (never silent last-wins override). Every invalid `--work` value (missing, empty, signed, non-decimal, overflow) reports one unified usage error message with exit `2`. A repeated `--work` fails with exit `2`. |
| `--var NAME` | Supplies `Request::variable` in argument mode. | Combining `--var NAME` with a positional `VARIABLE` (`[OPTS] OPERATION VARIABLE INPUT`) or repeating `--var` fails with exit `2`. Rejected before `repl`. |
| `--deadline DURATION` | Explicit `<u64>(ns\|us\|ms\|s)` per [convention 17](../../conventions/public-api.md#17-no-implicit-conventions). Converted to nanoseconds and applied to each request via an injected `Clock`/`MonotonicClock` and `Context::with_observers(...).with_timeout(nanos)`; never reads `SystemTime`. | Bare integer without a unit suffix, unknown unit, signed/empty value, overflow beyond `u64` nanoseconds, or repeated `--deadline` fails with exit `2`. |
| `--operand ROLE=TEXT` | Repeatable. Splits at the first `=` and appends `Operand::new(role, text)` to `Request::operands` in command-line order, supporting all role-bearing operations. | Missing `=`, empty `ROLE`, or use before `repl` fails with exit `2`. |

### Invocation forms

- **No arguments:** Stateless line mode, reading requests from standard input.
- **`--version`:** Prints `kalyx <version>\n` and exits `0`.
- **`--help` or `-h`:** Prints usage and operation summary derived from
  `kalyx::command::operations()` and exits `0`.
- **`[--limits SPEC] [--work N] [--deadline DURATION] repl`:** Interactive
  REPL subcommand dispatch (below). Rejects `--var`, `--operand`, and any
  trailing positional argument with exit `2`.
- **`[OPTS] OPERATION INPUT`** and **`[OPTS] OPERATION VARIABLE INPUT`:**
  One-shot stateless argument mode executing through `kalyx::execute` with all
  request versions set to `0` and writing stdout solely via
  `kalyx::command::serialize`.
- **`[OPTS] OPERATION`:** The same with an empty `INPUT`, only for an
  operation of the dispatch table that reads no input: `poly-ring` and
  `iter-product`, and `session-get`, `session-vars`, `session-clear` and
  `assumptions`, which need a session and fail with `Unsupported` in this mode.
  For `poly-ring` and the session-only operations, a positional `INPUT` is
  ignored; for `iter-product`, any non-empty positional argument (`VARIABLE` or
  `INPUT`) in argument mode is rejected with a usage error (exit `2`) hinting
  `--operand source=TEXT`, while `--var` and empty positional arguments are
  accepted and line mode ignores the `input` field.
- Any unknown option, non-UTF-8 argument, non-empty positional argument to
  `iter-product`, or form with more than two positional operands after
  `OPERATION` is a usage error (exit `2`).

Because no literal writes an iterator or a random stream, `iter-map`, `iter-filter`,
`iter-zip`, `iter-collect`, `iter-step`, `rand-fork`, `rand-int`, and `rand-permute`
produce a value only in a session that binds one, or a function that gives one, and
always return an error in stateless argument and line modes.

### `kalyx repl` subcommand dispatch

When the command word is `repl`, `src/main.rs` validates that only `--limits`,
`--work`, and `--deadline` were provided and forwards those normalized startup
options to the companion `kalyx-repl` executable. The normal form is
`--limits` with the nine fields of `Limits` in their order, `--work` among them,
and, when a deadline is given, `--deadline` with its value in `ns`:

1. Locate `kalyx-repl` in the same directory as `std::env::current_exe()`
   first, falling back to searching `PATH` when there is none. One that is
   there but does not execute is an error, not a reason to search on.
2. On Unix targets, invoke `kalyx-repl` via
   `std::os::unix::process::CommandExt::exec()` so `kalyx-repl` replaces the
   `kalyx` process image in place. This ensures foreground terminal `SIGINT`
   (Ctrl-C) is handled exclusively by `kalyx-repl` without a parent `kalyx`
   process being terminated by default `SIGINT` disposition.
3. On non-Unix targets, spawn `kalyx-repl` with `Command::status()` and
   propagate its exit status. CI runs on Linux and neither compiles nor tests
   this branch.
4. If `kalyx-repl` cannot be located or fails to execute, write an actionable
   diagnostic to standard error (noting how to build or install `kalyx-repl`
   from source or release archives) and exit immediately with status `3`
   (`STREAM_FAILED`).

The binary-only `std` paths required for subcommand dispatch
(`std::process::Command`, `std::env::current_exe`,
`std::os::unix::process::CommandExt`) are strictly restricted to `src/main.rs`
by repository guard rules and are never permitted in `src/lib.rs` or the
library non-test dependency closure.

## Line mode and the optional fifth field (`OPERANDS`)

Line mode remains stateless (`kalyx::execute` with versions `0`, so
session-only operations fail at step 2 with `FaultKind::Unsupported`) and
preserves full backward compatibility with release 0.2:

```text
OPERATION\tVARIABLE\tINPUT\tLIMITS[\tOPERANDS]
```

- **Fewer than four tab fields (release 0.2 unchanged).** A valid UTF-8 line
  with fewer than four tab fields remains a request with empty missing fields
  (for example, `eval` alone runs `eval` on empty input and fails with
  `FaultKind::Syntax`, status `1`; an empty line runs the empty operation name
  and fails with `FaultKind::Unsupported`, status `1`).
- **Optional fifth field `OPERANDS`.** When omitted or empty, the operand table
  is empty. Otherwise, `OPERANDS` is a `;`-separated sequence of one or more
  `ROLE=TEXT` entries in operand-table order:
  - Each entry is split at its first `=` into `ROLE` and escaped `TEXT`.
  - `ROLE` must be non-empty and must contain none of `=`, `;`, or `\`.
  - `TEXT` supports the exact escape set `\\` (`\`), `\;` (`;`), `\t` (`0x09`),
    `\n` (`0x0A`), and `\r` (`0x0D`); an unescaped `;` ends the entry.
  - Any empty entry (such as leading, trailing, or consecutive `;`), missing
    `=`, empty or illegal `ROLE`, trailing `\`, or unrecognized `\X` escape is
    a malformed fifth field.
- **Malformed lines.** Any line that is not valid UTF-8, has more than five tab
  fields, has invalid `LIMITS`, or has a malformed fifth field `OPERANDS` is
  not executed as a request: `src/main.rs` writes a diagnostic with its line
  number and the [place](#places-in-the-whole-line) of its problem to stderr,
  writes nothing to stdout for that line, records status `2`, and continues to
  the next line. A line with several problems is reported by the first of
  these: that it is not UTF-8, its number of fields, its `LIMITS`, then its
  fifth field from left to right.
- **What is taken as it is.** `ROLE` is not trimmed, and `TEXT` may be empty and
  may hold further `=`. One carriage return at the end of the line is dropped;
  any other, not escaped, is a byte of its field. Tabs separate fields before
  anything else is read, so a `\` does not escape a tab.
- **Cost.** Reading a line takes time and memory proportional to its length. No
  position is kept for its bytes; the place of an error is found by reading the
  fifth field again, only when an error has one.

### Places in the whole line

A diagnostic of line mode that points at a part of the line gives the part as a
span of the whole line, half open and in bytes counted from 0 at the start of
the line, without its line feed:

```text
kalyx: line N: bytes A..B: PROBLEM
```

`N` counts the lines from 1. Every line that is not a request has such a
diagnostic, also one of four fields or fewer. Its span is:

| Problem | Span |
| --- | --- |
| The line is not UTF-8 | the first bytes that are not part of a character, or, for a character that the end of the line cuts off, up to the end |
| More than five fields | from the start of the sixth field to the end of the line |
| Invalid `LIMITS` | the whole field |
| An empty entry | the empty span where the entry would be |
| An entry without `=` | the whole entry |
| An empty `ROLE` | the empty span before the `=` |
| A `\` in `ROLE` | that byte |
| A `\` that ends the field | that byte |
| An unrecognized escape | the `\` and the whole character after it |

The carriage return that ends the line is dropped before the line is read, so
no span reaches it.

A request that ends with an error keeps its result line, whose span counts
bytes of the operand. When that error has a span and the line has a fifth field,
an empty one included, the program also writes a diagnostic of this form, after
it has written and flushed the result line. `PROBLEM` is then the message of the
error, `Error::message()`, and the span is that of the error in the line:

- The operand is the one that the entry frame of the error names. The operand 0
  is the field `INPUT`, and the operand $k \ge 1$ is the $k$-th entry of the fifth
  field.
- The line holds `INPUT` as it is, so its span moves by the start of the field.
  A `TEXT` may be escaped: each of its characters stands for the bytes that
  write it, two bytes for an escape, and an empty span is the point between
  them.
- An error of a nested step is placed in the same way. Of the
  [nested categories](../command/contract.md#the-fallback-line), only `ineq`
  gives errors with a span, and it reads the whole text of the operand of the
  entry frame; `only_the_nested_category_ineq_gives_a_span` in
  `tests/command.rs` fails when another one does.

A request that fails in any other case, with an error without a span or in a
line without a fifth field, has its result line and no diagnostic, as in release
0.2. A value or a state that has no line has a diagnostic with the number of the
line and no span, also as in release 0.2, but the text of the diagnostic names
the deadline of the request beside its limits. When the result line cannot be
written, the program reports that and stops with status `3`, without the span.
Argument mode has no line, and its diagnostics have no span.

## Output parity, diagnostic spans, missing operands, and exit codes

- **Three-entry byte-identical `serialize` output lines.** The library entry,
  one-shot CLI (argument mode and line mode), and standalone REPL write stdout
  result lines exclusively through `kalyx::command::serialize`. For a request
  that uses no session, all three entry points, the REPL in a session that holds
  no binding and no assumption, emit byte-identical output lines for the same
  `(Request, Context)`, versions included (`value`, `state`, `error`, `answer`
  including field 9 for `real-ball`/`complex-ball`, and `error-at`), unless its
  outcome depends on
  [`max_work`, the deadline or a cancellation](../repl/contract.md#testing-obligations).
  The one-shot CLI is [stateless](#invocation-forms), so the lines of a request
  that uses a session, `committed` including field 10 among them, are
  byte-identical for the same `(Request, Session, Context)` between a `Session` of
  the library and the REPL alone.
  The fallback step of
  [command entry](../command/contract.md#the-fallback-line) applies identically
  across CLI and REPL when an `Err` outcome's line does not fit the request's
  context.
- **Whole-line spans strictly in diagnostics.** `Error::span()`
  keeps its operand-relative byte range unchanged. Whole-line byte spans (such
  as source-line caret diagnostics) appear strictly on stderr and never modify
  `serialize` result-line bytes, `Request`, or `Outcome`.
  [Places in the whole line](#places-in-the-whole-line) states how line mode
  writes them and which diagnostics have none.
- **Missing-operand usage error scope.** Starting argument mode or a REPL line
  with a recognized command (an operation present in
  `kalyx::command::operations()`) while omitting a required operand (positional
  `INPUT` when `reads_input()` is `true`, or any role with
  `RolePresence::Required` or `RolePresence::RequiredRepeatable`) fails before
  execution as a usage error (status `2`, stderr diagnostic, zero fallback to
  another operation). The diagnostic names the missing roles. An operand whose
  text is empty is not missing: the command entry reads it.
  - **Release 0.2 to 0.3 argument-mode change.** In release 0.2, invoking a
    recognized command in argument mode with `INPUT` present while omitting a
    required role forwarded the request to `execute`, which failed at step 4
    with `FaultKind::Syntax` (status `1`). In release 0.3, this is rejected
    before execution as a usage error (status `2`).
  - **Unrecognized operations.** An unrecognized operation name with 1 or 2
    positional operands (`[OPTS] OPERATION INPUT` or
    `[OPTS] OPERATION VARIABLE INPUT`) is still passed to `execute` and fails
    at step 2 with `FaultKind::Unsupported` (status `1`); with 0 or more than 2
    positional operands it fails as a usage error (status `2`).
  - **Line mode unchanged.** Release 0.2 line mode is not changed by this rule.
- **Unified exit codes.** Process exit statuses for argument mode, line mode,
  and the interactive REPL are defined solely by the authoritative
  [unified exit code table](../command/contract.md#unified-exit-codes)
  (`0` `SUCCESS`, `1` `REQUEST_FAILED`, `2` `USAGE`, `3` `STREAM_FAILED`; line
  mode and REPL return the highest code observed across processed lines and
  stop immediately on `3`). This contract links that table rather than
  duplicating it.

## Read-only dispatch-table metadata API

To let `src/main.rs`, the standalone `kalyx-repl` binary crate (which depends
solely on the public `kalyx` API), and external hosts inspect commands without
duplicating the dispatch table or parsing help text, `kalyx::command` exposes a
static, zero-allocation read-only metadata API (not re-exported at the crate
root, leaving `api/root-names.txt` unchanged):

```rust
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RolePresence {
    Required,
    Optional,
    Repeatable,
    RequiredRepeatable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoleMeta { /* private fields */ }

impl RoleMeta {
    pub fn name(&self) -> &'static str;
    pub fn presence(&self) -> RolePresence;
    pub fn start_symbol(&self) -> &'static str;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperationMeta { /* private fields */ }

impl OperationMeta {
    pub fn name(&self) -> &'static str;
    pub fn reads_variable(&self) -> bool;
    pub fn reads_input(&self) -> bool;
    pub fn roles(&self) -> &'static [RoleMeta];
    pub fn requires_session(&self) -> bool;
    pub fn summary(&self) -> &'static str;
    pub fn since(&self) -> &'static str;
}

pub fn operations() -> &'static [OperationMeta];
pub fn operation(name: &str) -> Option<&'static OperationMeta>;
```

- `RolePresence` is `#[non_exhaustive]` and registered in
  `api/public-enums.txt`. `Required` is exactly one operand of the role,
  `Optional` at most one, `Repeatable` any number, zero included, and
  `RequiredRepeatable` one or more, as the role `binding` of `subs` takes them.
  They are the presences that the signatures of the dispatch table use.
- `RoleMeta::start_symbol()` names how the text of the role is read. For a text
  that the grammar reads, it is the
  [start symbol](../../semantics.md#grammar) (`input`, `literal_input`,
  `scope_input`, `condition_input`, `set_input` or `field_input`). For any
  other text it is one of fourteen names, which are not start symbols:

  | Name | What the text is |
  | --- | --- |
  | `property` | the keyword of an assumption property, such as `positive` |
  | `symbols` | distinct symbol names separated by commas, or none |
  | `monomial_order` | `lex`, `grlex` or `grevlex` |
  | `binding` | `NAME = VALUE`, where `VALUE` is an expression or, for `approx`, also a ball literal |
  | `u32`, `usize` | the decimal digits of a number of that Rust type, without a sign |
  | `rounding` | `nearest`, `down`, `up`, `zero` or `away` |
  | `random_algorithm` | the keyword of a random generator, `chacha20`, with or without ASCII whitespace around it |
  | `precision` | a number of bits, or the display text of a `precision` value |
  | `symbol` | one symbol name, without white space |
  | `operation` | the name of an operation that `session-set` runs: one that needs no session, or one that needs a session, commits nothing and has no role `name` or `operation` |
  | `assume_mode` | `merge` or `replace`, with or without ASCII whitespace around it |
  | `identifier` | one identifier `[A-Za-z_][A-Za-z0-9_]*`, with or without ASCII whitespace around it, including reserved names and keywords, never looked up as a session binding |
  | `deps_kind` | `expr`, `fn`, `program` or `call`, with or without ASCII whitespace around it |

  The role `scope` of `approx` and of `assumptions` is `scope_input` and takes
  `-` for the empty scope as well. In a session, the names in an expression, a
  condition or a `literal_input` stand for the values that are bound to them,
  and the whole text of a role with `condition_input`, `set_input`,
  `field_input`, `literal_input`, `scope_input` or `precision` may be the
  [name of a stored value](../session/contract.md#bound-names-in-operands) of a
  kind that the operation takes there.
- `requires_session()` is `true` exactly for the
  [session-only operations](../command/contract.md#the-dispatch-table) of the
  table, today `session-set`, `session-get`, `session-vars`, `session-clear`,
  `assume`, `assumptions`, `fn`, `call` and `series-coeff`. The roles of
  `session-set` are its own, `name` and
  `operation`; its table also holds the roles of the operation that it runs.
- `operations()` returns one entry per operation in the single dispatch table
  in canonical dispatch-table order, with zero heap allocation and zero global
  mutable state.
- The metadata of an operation comes from its entry in the dispatch table and
  from its signature, and an operation without its variable, input, version and
  summary does not compile, so there is no second table to keep in step.
- `operation(name)` performs an exact byte-for-byte lookup (no trimming, case
  folding, or prefix matching) and returns `None` for any unknown name.

## Testing obligations

The unit tests of `src/main.rs`, `tests/cli.rs`, `tests/root_names.rs`,
`tests/slices.rs` and `src/command/tests.rs` cover the items below:

1. **Single option parser and conflict matrix.** Mechanical check that
   `src/main.rs` has exactly one option-parsing function; tests for negative
   operands (`kalyx eval -2`), `--work` vs `--limits work=`/`max_work=`
   conflicts in both orders (exit `2`), unified invalid `--work` error message,
   `--var` vs positional `VARIABLE` conflicts (exit `2`), `--deadline` with all
   four units (`ns`, `us`, `ms`, `s`) under an injected fake clock plus
   rejection of bare integers, and repeatable `--operand ROLE=TEXT`.
2. **Line mode fifth field and backward compatibility.** All 58 cases of
   `vectors/r02.tsv` unchanged byte for byte; positive and
   negative tests for `OPERANDS` escaping (`\\`, `\;`, `\t`, `\n`, `\r`),
   repeatable roles, empty entries, invalid roles, unknown escapes, and lines
   with more than 5 fields, each with its place in the line; a comparison that
   whole-line spans in diagnostics leave the bytes of the result lines
   unchanged; and for every operation of the dispatch table a request that
   argument mode, line mode and the library answer with the same bytes, with a
   negative test for each operation that is left out. Requests at their limits
   and cancelled at each charge point behave in both modes as in the library,
   and random lines and random arguments from fixed seeds cause no panic.
3. **Missing-operand scope and exit codes.** Argument-mode missing `INPUT` and
   missing required role returning exit `2` for every operation that has one,
   unrecognized operation with 1 or 2
   operands returning exit `1` (`Unsupported`), unrecognized operation with 0
   or 3 operands returning exit `2`, and line-mode `< 4` fields unchanged.
4. **Metadata API and help.** Exact parity between
   `kalyx::command::operations()`, the single dispatch table and the operation
   index of the command entry, `compile_fail,E0004` on `RolePresence`, and a
   help that lists every operation, with a negative test for each that is left
   out.
5. **`kalyx repl` dispatch.** Forwarding `--limits`, `--work`, and
   `--deadline` to `kalyx-repl` in the normal form, in the same process and
   with its exit status, rejecting `--var`/`--operand`/extra arguments
   (exit `2`), the companion beside the program before the one of `PATH`, and a
   missing or barred `kalyx-repl` returning exit `3` with actionable stderr
   guidance. The cases of `tests/fixtures/startup_options.tsv` read alike in
   both programs.
6. **The rows of the earlier program.** The command-line cases of the
   [full vectors](../../../vectors/README.md#rows-that-run-through-the-program)
   about usage errors, options and the help, with the reason of each
   difference.

## Extractability

`src/main.rs` is a top-level command-line binary at tier A0 with no A3 upgrade
planned, and the read-only metadata API in `kalyx::command` is at tier A1
alongside [command entry](../command/contract.md#extractability). This
contract has no `paths` block.

## Current deviations

None: the code and the tests follow every rule above.
