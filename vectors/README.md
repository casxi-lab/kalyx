# Answer vectors

`r02.tsv` holds the 58 answer vectors for kalyx 0.1, the first release:
parsing, exact rational arithmetic, and expansion and differentiation in
$\mathbb{Q}[x]$. They were converted mechanically from two fixtures of the
earlier implementation, without running any of its code (see
[Sources](#sources)). The vectors are test data: `tests/vectors.rs` checks
their format, and `tests/syntax.rs` replays the 32 cases that the parser
decides alone: the 31 evaluations, among them the depth, bit, syntax, division
and exponent cases, and the exponent limit of the expansion `degree_limit_1`,
which fails as its input is read; every error among them is checked with its
span. `tests/polynomials.rs` replays the 27 expansions and derivatives, each
as one request of the parser and the polynomials under its limits, and
compares its result with the answer by canonical form. `tests/command.rs`
replays all 58 through the command entry, each as one request under the limits
that its `limits` column sets: `compare_case` compares an answer by canonical
form, reading the answer and comparing the two terms by structure, and an
error by its kind and, for `ResourceLimit`, by the limit identifier of the
field that its limits set; it never compares display text or work, and a
negative test shows that it rejects a corrupted expectation. `tests/cli.rs`
replays all 58 through the line mode of the command-line program, each line
with the operation, variable, input and limits of its case, and compares the
output with the lines of the command entry byte for byte. The allocation check
in `checks/allocation/` runs each of the 58 cases 100 times under a counting
allocator and checks that every run leaves no memory behind; the [resource
profile](../docs/resource-profile.md) records the heap and the stack of each
case.

The six other files hold the full vectors of the earlier implementation: its
402 command-line cases, the inventory of its 968 integration tests,
12,573 observations of its library, two terminal sessions and the
1,782 outcomes of its root calls. They were exported in one run of that
implementation and record what it did, not answers that kalyx must give.
`tests/vectors.rs` checks the format of each file, and `tests/slices.rs`
replays the rows of the slices whose commands kalyx has today and counts the
rows of the pending slices. [Full vectors](#full-vectors) states where the
files come from, how their fields are written, how their values map to kalyx
and how the tests read them.

`value_encoding.tsv` holds 150 vectors of the value encoding of release 0.3: 84 encodings
and 66 malformed inputs. [Value encodings](#value-encodings) states its format.

`cache_key.tsv` holds 57 vectors of the keys under which a host stores results.
[Cache keys](#cache-keys) states its format.

`random_stream.tsv` holds 47 vectors of the random streams: the keys of seeds and of
forks, blocks, values, integers and permutations. [Random streams](#random-streams) states its format.

`dependency_extraction.tsv` holds 29 vectors of static lexical-scope dependency
extraction and canonical binary encoding. [Dependency
extraction](#dependency-extraction) states its format.

## Format

`r02.tsv` is plain TSV: UTF-8 text with tab-separated columns, no comment
lines and no empty lines, so that any TSV reader, including the file view on
GitHub, takes the first line as the header. The first line is the header row,
which names the seven columns in order:

```text
id	operation	variable	input	result	answer	limits
```

Every following line is one case with these seven columns, none of them
empty:

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the case. |
| `operation` | `eval` evaluates the input to an exact rational number; `expand` expands it as a polynomial in `variable`; `diff` expands it and differentiates with respect to `variable`. |
| `variable` | The polynomial variable. `eval` cases also name one, which they do not use. |
| `input` | The input text in the library's syntax. |
| `result` | `ok`, or the error kind that the request must end with (see below). |
| `answer` | For `ok`, the expected answer in the library's syntax; it is to be compared by canonical form, not as text. For an error, `-`. |
| `limits` | `-` for `Limits::default()`, or `field=value` settings separated by `;`, applied on top of the defaults. |

Of a request's outcome, a vector records only the result kind and, for `ok`,
the answer. Display text, work units and the resource profiles of the earlier
fixtures are not recorded.

## Sources

The first 11 cases come from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/workloads.tsv`
and the other 47 from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/profiles.tsv`,
two fixtures of the earlier implementation, in their order there. The
expected values of the 47 profile cases were computed by an independent
generator with exact integer and rational arithmetic (seed 212148262); the
generator is not public. The 11 workload cases are small identities that can
be checked by hand; their expected values are taken as written.

## Result kinds

The `result` column takes one value from this fixed table:

| Value | Class |
| --- | --- |
| `ok` | The request returns an answer. |
| `ResourceLimit`, `Cancelled`, `DeadlineExceeded` | Request failures raised by the context. |
| `Syntax`, `UnknownSymbol`, `DivisionByZero`, `NonIntegerExponent`, `NotPolynomial`, `Unsupported`, `Internal`, `OutsideDomain`, `VariableMismatch`, `InvalidInterval`, `ContradictoryAssumptions`, `InvalidBinding`, `StaleEnvironment`, `DimensionMismatch`, `InvalidEncoding`, `VerificationFailure` | Faults of the input or of the library; no case of `r02.tsv` names the kinds added after release 0.1 (`OutsideDomain`, `VariableMismatch`, `InvalidInterval`, `ContradictoryAssumptions`, `InvalidBinding`, `StaleEnvironment`, `DimensionMismatch`, `InvalidEncoding`, `VerificationFailure`), since no operation of these cases reaches them. |

The error kinds of the earlier implementation that occur in these cases keep
their names: `Syntax`, `UnknownSymbol`, `DivisionByZero`,
`NonIntegerExponent`, `NotPolynomial` and `ResourceLimit`. In general, its
`UnsupportedSymbolic` and `UnsupportedValue` map to `Unsupported`, and
`NonConstantExponent` maps to `NonIntegerExponent`; none of the three occurs
here. A case whose earlier kind has no counterpart in this table would not be
converted.

## Limits

The `limits` column names `Limits` fields. Each `ResourceLimit` case states
the limit it exceeds, so it does not depend on a default value:

| Case | Limit | What exceeds it |
| --- | --- | --- |
| `degree_limit_1` | `max_exponent=256` | the exponent 257 |
| `bit_limit_1` | `max_integer_bits=4096` | $2^{4096}$, which has 4097 bits |
| `depth_limit_1` | `max_depth=128` | 192 nested parentheses |
| `right_depth_limit_1` | `max_depth=32` | 64 right-nested sums in parentheses |

`max_depth=32` for `right_depth_limit_1` is below the default of 128 (of
`Limits` and of the earlier implementation), so that 64 right-nested sums
exceed it however nesting depth is counted.

## Value encodings

`value_encoding.tsv` has the same plain form as `r02.tsv`, with the header row

```text
id	encoding	result	sha256
```

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the vector. |
| `encoding` | The bytes, in lowercase hexadecimal digits, from the version byte on; `-` for the input without bytes. |
| `result` | `ok` for bytes that encode a value, or the error kind that decoding them under `Limits::default()` ends with. |
| `sha256` | For `ok`, the SHA-256 digest of the bytes, in the same digits; for an error, `-`. |

The bytes of an `ok` vector are the only encoding of their value: decoding and encoding
again gives them back. They cover each of the 53 value kinds of the library, the
rings of an erased polynomial, the stages and states of iterators, empty and nested
containers, functions that have captured functions, and values of the greatest default
depth. The
[contract of the encoding](../docs/components/encoding/contract.md) states the format of the
bytes.

The rows are those of `tests/support/encoding_seeds.tsv`, which marks the fields of each
input for the mutation tests, and the digests were computed outside the library.
`tests/encoding_commands.rs` compares the two files and reproduces every vector by the
functions of the library and by the operations `encode-value`, `decode-value` and
`value-digest`.

## Cache keys

`cache_key.tsv` has the same plain form as `r02.tsv`, with a header row that names its 18
columns. A row describes one input of `kalyx::encoding::compute_cache_key` and what it
gives. `-` stands for what is absent or empty, and `;` separates the entries of a list.

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the vector. |
| `version`, `wire`, `schema` | The engine version. |
| `operation`, `variable` | The operation and the variable of the request. |
| `input` | `source` and the text of the input, or `value` and a compiled input: its literal, or `#` and its encoding. |
| `operands` | The operands of the request, each as `role=text`. |
| `dependencies` | The bindings that the request reads, each as `name=literal`, or as `name=#` and the encoding of the value. |
| `variables` | The free names and the names of whole operands, each as `name=session` or `name=free`. |
| `domain`, `assumptions` | The label of the domain and the text of the scope. |
| `mode` | `exact`, or the precision of an approximate request, as seven fields separated by spaces: the bits, the rounding (`nearest` or `down`), the absolute and the relative tolerance, each as the $k$ of $2^{-k}$, the initial and the largest number of guard bits, and the largest number of iterations. |
| `anchor` | `stateless`, `calls` with the functions that the request calls, or `session` with its version and these functions, or `-` without them. A function is its name, its arity and the byte that fills its digest. |
| `io` | `none`, or `file-or-device` for a request that reads a file or a device. |
| `result` | `ok`, `none` for a request without a key, or the error kind. |
| `preimage`, `key` | For `ok`, the bytes that are hashed and their SHA-256 digest, in lowercase hexadecimal digits; otherwise `-`. |

The preimages and keys were computed outside the library, from the
[contract of the key](../docs/components/dependencies/contract.md#pure-computation-cache-key-specification).
A unit test in `src/encoding/cache_key_tests.rs` reproduces each row, since only code inside
the library can set another engine version. A row whose `id` begins with `F` differs from
another row in one field, and the digit after the letter is the class of that field.

## Random streams

`random_stream.tsv` has the same plain form as `r02.tsv`, with the header row

```text
id	kind	input	expected
```

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the vector. |
| `kind` | What the vector gives: `seed`, `block`, `fork`, `value`, `integers`, `permute` or `chain`. |
| `input` | For `seed`, the seed in decimal. For `block`, the seed of a root stream and the number of the block, and for `fork`, the seed of a root stream and the labels of the forks in their order, separated by a space; a `;` and a space stand between the two parts. For `value`, the display text of a stream. For `integers`, the seed of a root stream, the number of its next block, the two bounds and the number of integers; for `permute`, the seed, the number of the next block and the length $n$ of the list of the integers from 0 to $n - 1$; these parts are separated in the same way. For `chain`, operations one after the other: three integers from 1 to 6 from the stream of the seed 42, the fork of the stream after them with the label 5, a permutation of six elements from the fork, and three more integers from the stream after the first ones. |
| `expected` | In lowercase hexadecimal digits: for `seed` and `fork`, the 32 bytes of the key; for `block`, its 64 bytes; for `value`, the encoding of the value. For `integers` and `permute`, the number of blocks used, then a `;`, a space and the integers, separated by a space, or `-` when there are none. For `chain`, the first integers, the key of the fork, the permutation, the last integers and the counter at the end, separated by `; `. |

The vectors were computed outside the library, from the
[contract of the streams](../docs/components/random-stream/contract.md). The tests in
`src/random/tests.rs` and `src/random/sampling_tests.rs` reproduce every row. The
published vectors of ChaCha20 stand in the first of these files, with the sections of RFC 8439 that state them.

## Dependency extraction

`dependency_extraction.tsv` has the same plain form as `r02.tsv`, with the
header row

```text
id	kind	user_calls	source	bound_names	free_reads	session_deps	wire_encoding
```

Every row describes one compiled unit, a set of bound session names, the
expected free read names, the session projection, and its canonical binary wire
encoding (`list` `0x45` of `text` `0x44`). `-` stands for an empty list, and
`;` separates list entries in strictly ascending UTF-8 byte order.

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the vector (`E01` through `E29`). |
| `kind` | The compiled unit kind: `term`, `expr`, `fn`, `program`, or `call`. |
| `user_calls` | User function entries supplied to the parser as `name/arity`, or `-` when empty. |
| `source` | The source text parsed into the compiled unit of `kind`. |
| `bound_names` | The bound session names `S` against which the unit is projected, or `-` when empty. |
| `free_reads` | Expected output of `kalyx::dependencies::free_read_names`, or `-` when empty. |
| `session_deps` | Expected output of `kalyx::dependencies::extract_dependencies` (`free_reads` intersected with `bound_names`), or `-` when empty. |
| `wire_encoding` | Expected output of `DependencySet::encode` on `session_deps`, in lowercase hexadecimal digits (`0145ff` for the empty set). |

Rows `E01` through `E13` match the thirteen worked examples of the
[dependencies contract](../docs/components/dependencies/contract.md#thirteen-worked-examples)
(including command calls `E11`, `E12`, and `E13`). Rows `E14` through `E29`
cover `CompiledUnit::Term`, built-in-spelled symbols, `substitute`/`root`
shadowing boundaries with same-named user functions, cancelling terms in
`CompiledExpr`, a fourth command call (`E23`), immediate-function
non-recursion, `if`-branch scope isolation, UTF-8 byte ordering, stateless empty
projection, collection literal keys, and braced literal-input expressions
(`{ [a, b] }`). All expected columns were computed independently outside the
library from the formal rules and binary wire format; `tests/dependencies.rs`
checks the TSV format, verifies malformed rejections, and replays every row.

## Full vectors

### Provenance

The six files below were produced by an independent generator, which is not
public: an export tool that built
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78` with Rust 1.99.0 and
wrote the files in one run. It recorded the outputs of the command-line
cases, the library requests and the root calls, and executed the cases and
the requests twice, with the same outputs both times; it listed the
integration tests from the source, with their outcomes in that run; and it
converted the two recorded terminal sessions of the earlier implementation
(see [Terminal sessions](#terminal-sessions)).
The paths of files of the earlier implementation in this section, such as
`tests/interface/cases`, are paths in that tree, and a column that names such
a file writes `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:<path>`.

The program name of the earlier implementation is written `cas-project`
wherever the program printed it, which is in its usage text. Apart from this
name, the escaping, the outcomes written in kalyx's terms (see
[Kinds](#kinds)) and the words that name the scopes, the recorded outputs
are those that the earlier implementation wrote; the work that it counted,
other than through the budgets of `library.tsv`, and the messages of the
errors of its library requests and root calls are not recorded, and no row
was added or removed.

### Files

| File | Rows | One row per |
| --- | --- | --- |
| [`cli_cases.tsv`](cli_cases.tsv) | 402 | case of the command-line program, see [Command-line cases](#command-line-cases) |
| [`integration_tests.tsv`](integration_tests.tsv) | 968 | integration test, see [Integration tests](#integration-tests) |
| [`library.tsv`](library.tsv) | 12,573 | request to the library, see [Library observations](#library-observations) |
| [`terminal_session.tsv`](terminal_session.tsv) | 471 | input line of a terminal session, see [Terminal sessions](#terminal-sessions) |
| [`terminal_collections.tsv`](terminal_collections.tsv) | 35 | input line of a terminal session of collection values, see [Terminal sessions](#terminal-sessions) |
| [`root_calls.tsv`](root_calls.tsv) | 1,782 | root call, see [Root calls](#root-calls) |

### Escaping

The six files have the format of `r02.tsv`: UTF-8 text, tab-separated
columns, the header row first, no comment lines, no empty lines and no empty
field. Their fields can hold any text, such as the output of a command, so
every field of these files is escaped as the message of an
[output line](../docs/semantics.md#output-lines) is:

| Byte in the value | Written in the field |
| --- | --- |
| backslash | `\\` |
| tab | `\t` |
| line feed | `\n` |
| carriage return | `\r` |
| every other byte from `0x00` to `0x1F`, and `0x7F` | `\x` and two lowercase hexadecimal digits, such as `\x1b` |

Every other byte is written as it is, so UTF-8 text stays UTF-8. A field `-`
holds no value or the empty text, and a value that is exactly `-` is written
`\-`, which is valid only as a whole field. A backslash that starts none of
these escapes is a format error, so every value has one written form. A
reader splits a line at its tabs first and then decodes each field. A stream
is recorded exactly, with its final line feed: an output of the one line `3`
is written `3\n`.

A column that holds a list, `args` of `cli_cases.tsv` and `commands` of
`integration_tests.tsv`, joins its items with tabs before the field is
escaped, so the items are separated by `\t`; an empty list is `-`. An empty
item is the empty text between two separators, before the first one or after
the last one: `i\t--work\t` is the list of `i`, `--work` and an empty
argument. A list of one empty item cannot be written; it does not occur. The
`limits` column of `library.tsv` keeps the form of `r02.tsv`, `field=value`
settings separated by `;`. A yes-or-no column holds `yes` or `no`.

`r02.tsv` holds no backslash and no control character, and its fields `-`
mean no value, so it reads the same under this rule.

### Command-line cases

`cli_cases.tsv` holds the 402 cases of the command-line program of the
earlier implementation, one for each case file
`tests/interface/cases/<area>/<name>.toml`, in the order of their paths. For
each case the export ran the program with the arguments of its case file
and, for the 15 sessions of its line mode (14 with `kind` `-` and 1 usage
error), with the standard input of the case, and recorded the exit status and
both output streams. Where a case
file accepts any text in an output, the row holds the text that the program
actually wrote.

```text
id	source	command	args	stdin	status	stdout	stderr	kind
```

| Column | Meaning |
| --- | --- |
| `id` | `<area>/<name>` of the case file. |
| `source` | The case file, as `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:tests/interface/cases/<area>/<name>.toml`. |
| `command` | The first argument, or `-` for the case without arguments. |
| `args` | The other arguments, as a list (see [Escaping](#escaping)), or `-` when there are none. |
| `stdin` | The standard input, or `-` when the case gives none or an empty one; the program then reads an empty input. |
| `status` | The exit status. |
| `stdout`, `stderr` | What the program wrote to each stream, exactly, or `-` for nothing. |
| `kind` | `-` for a session of the line mode; otherwise `ok` for status 0, `usage` for status 2, and else the kind in kalyx of the error that the program reported, or `unknown`; see [Kinds](#kinds). |

Each case ran under the default limits of the earlier implementation. The
arguments `--work N` set its work budget, `max_work`, to `N` of that
implementation's work units; when `N` is not 0, the outcome can depend on how
work is counted, as the budgets of the
[library observations](#library-observations) do.

### Integration tests

`integration_tests.tsv` lists the 968 integration tests of the earlier
implementation, one per line, in the order of `id`. They belong to nine test
binaries: algebra (150), core (56), environment (147), equations (106),
interface (23), linear_algebra (199), nonlinear (137), numerics (55) and
symbolic (95). The file is a list, not a set of answers: it says where each
test is, how it reaches the command-line program and whether it passed, not
what it asserts.

```text
id	file	module	test	category	commands	ignored	status	blob
```

| Column | Meaning |
| --- | --- |
| `id` | `<binary>::<module>::<test>`, the path of the test function in its test binary; `cargo test --test <binary> -- --exact <module>::<test>` runs exactly this test. |
| `file` | The source file of the test, as `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:tests/<binary>/<file>.rs`. |
| `module` | The module of the test in its binary, as `cargo test` prints it before the test name. |
| `test` | The name of the test function. |
| `category` | `examples`, `properties`, `constructions`, `boundaries`, `resources` or `regressions` when the test sits in the submodule of that name directly below the module of its file, otherwise `-`. |
| `commands` | The first arguments that the test passes to the command-line program: its command words, `repl` for a session, and the options `--help`, `-h` and `--version`, each once and in code-point order, as a list (see [Escaping](#escaping)); `-` when the test does not run the program. Other first arguments, which the program rejects as usage errors, and the commands typed within a session or a `program` text are not listed. |
| `ignored` | `yes` for the 6 tests marked `#[ignore]`, otherwise `no`. |
| `status` | The result of one `cargo test` run of the nine binaries with Rust 1.99.0 in a debug build: `pass`, `fail`, or `ignored` for a test that the run skipped because it is marked `#[ignore]`. |
| `blob` | The Git blob SHA-1 of `file` at that commit. |

In that run 962 tests passed, 0 failed and the 6
tests marked `#[ignore]` did not run. The list was read from the source and
checked against the names that each test binary lists.

### Library observations

`library.tsv` holds 12,573 observations of the library of the
earlier implementation: a driver program linked against the library ran 93
inputs through five operations, four of them under each of four assumption
scopes, every request at several work budgets and once with a cancelled
token. The rows are its output in its order: by input in byte order, then
by scope (`none`, `real`, `pos`, `neg`) and operation (`simplify`, `parse`,
`expand`, `diff`, `ask`), then the full budget, the other budgets in
ascending order and the cancelled request.

```text
id	scope	operation	input	limits	cancelled	result	answer
```

| Column | Meaning |
| --- | --- |
| `id` | `i<NN>_<scope>_<operation>_w<budget>`, or `i<NN>_<scope>_<operation>_cancelled` for the cancelled request; `NN`, from `01` to `93`, is the position of the input in byte order. |
| `scope` | The assumption on `x`: `none`, no assumption; `real`, `x` is real; `pos`, `x` is positive; `neg`, `x` is negative. |
| `operation` | The operation of the earlier library; see the table below. |
| `input` | The input text in the syntax of the earlier implementation. |
| `limits` | `max_work=<budget>`, the only limit set on the request. |
| `cancelled` | `yes` when the request ran with a token cancelled before it started, otherwise `no`. |
| `result` | `ok`, or the outcome in kalyx's terms; see [Kinds](#kinds). |
| `answer` | For `ok`, the value as the earlier implementation displayed it: for `simplify`, the simplified expression; for `parse`, `expand` and `diff`, the function expression, followed by ` where <condition>` when its domain condition is not `true`; for `ask`, `true`, `false` or `unknown`. For any other result, `-`. |

Four of the operations correspond to one kalyx command each; `expand`
corresponds to a kalyx command only for some inputs:

| `operation` | What the earlier library did | kalyx command |
| --- | --- | --- |
| `simplify` | read the input as an expression and simplified it; only in the scope `none` | `simplify` |
| `parse` | read the input as a function expression under the scope | `fexpr` |
| `diff` | the same, then differentiated it once with respect to `x` | `f-diff` with the variable `x` and the order 1 |
| `ask` | the same, then asked whether it is positive | `f-ask` with the property `positive` |
| `expand` | the same, then expanded it | none in release 0.2: for the 8 inputs that denote a polynomial in $\mathbb{Q}[x]$ in the syntax of release 0.1, `(-x)^2`, `(x+x)^3`, `-x`, `-x^3`, `0`, `0^0`, `x` and `x+x-x`, the polynomial expansion `expand` of that release with the variable `x`; for the other inputs, a later release |

A scope maps to the entry of the role `scope` in the operand table of the
request of the kalyx command: `none` to no entry, and `real`, `pos` and `neg`
to the texts `x: real`, `x: positive` and `x: negative`; the file names a
scope only by the word in its `scope` column. The operands of the commands
in the table above, the order 1 of `f-diff` and the property `positive` of
`f-ask`, are entries of their roles `order` and `property`. The earlier
command-line program wrote the four scopes `{}`, `{x:real}`, `{x:positive}`
and `{x:negative}`.

For each input, scope and operation, the driver first ran the request with
`max_work=1000000` and read the work $n$ that it used; then once with each
budget of the set $\{0, 1, \lfloor n/2 \rfloor, n-1, n, n+1\}$, in ascending
order; then once more with `max_work=1000000` and a cancelled token. The
work units are those of the earlier implementation. Three groups of rows,
1,581 each, do not depend on how work is counted: the requests that were not
cancelled and had the budget 1000000, above the work of every request here;
those with the budget 0, which ended with `ResourceLimit`, since a request
charges work before it answers; and the cancelled requests, which ended with
`Cancelled` at their first charge. The other 7,830 rows
ran with the budget 1 or with a budget taken from the work $n$ that the
earlier implementation counted. kalyx charges work in its own units, so the
same `max_work` need
not end the same way in kalyx: such a row records the earlier outcome under
that budget, and another outcome in kalyx is a difference of the limit
mapping (see
[Limits of the earlier implementation](#limits-of-the-earlier-implementation)),
not a change of the row.

### Terminal sessions

`terminal_session.tsv` (471 rows) and `terminal_collections.tsv` (35 rows)
hold two recorded sessions of the interactive mode of the earlier
implementation, `cas-project repl`, taken from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:tests/data/interface/terminal_session.txt`
and
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:tests/data/interface/terminal_collections.txt`.
The first was ported from an earlier test script of that implementation; the
expected replies of the second were calculated by hand. Each row is one input
line of the session, in its order, and the text that the terminal showed in
reply before the next prompt.

```text
id	input	output
```

| Column | Meaning |
| --- | --- |
| `id` | `line_N`, where `N` counts the input lines of the session from 1; the error messages of the session name the same number, as in `line 9: singular matrix has no inverse`. |
| `input` | The input line, without the prompt and the line end. |
| `output` | The reply: standard output and standard error together, as the terminal showed them, every line ended by a line feed, written `\n`. |

The rows of one file are one session: they run in order, in a session that
starts with no bindings, and the later rows depend on the bindings and on
the line numbers of the earlier ones. The last input, `:quit`, ends the
session; its output is the status line `session completed with errors`, and
the session exits with status 1 because of the deliberate errors before it.
The earlier implementation replayed both sessions in a pseudo-terminal and
compared every reply exactly; that replay passed at that commit, with Rust
1.99.0, in the run that exported these files. An input that ends with
`--work N` ran under that budget of the earlier implementation's work units,
as in [Command-line cases](#command-line-cases).
[Replay of the recorded sessions](#replay-of-the-recorded-sessions) says how
kalyx replays them.

### Root calls

`root_calls.tsv` holds 1,782 calls, one for each combination of 2 scopes, 11
requests and 81 sources. The sources are roots of every degree around the
special cases 0, 1 and 2 and the limit 4096, roots inside other calls, powers,
conditions and held forms, degrees that are not unsigned integer literals, and
calls of the other elementary functions. The rows were written by the test
`functions::boundaries::root_calls_keep_the_outcomes_and_work_measured_on_main`
of
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:tests/symbolic/functions.rs`,
run at that commit with its table writer enabled, in the order scope, request,
source; their scope, request and source agree row for row with
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:tests/data/symbolic/root_calls.tsv`.

```text
id	scope	request	source	result	answer
```

| Column | Meaning |
| --- | --- |
| `id` | `<scope>_<request>_<NN>`: the scope, the request in the short form of the table below, and the position of the source among the 81, from `01`. |
| `scope` | `none`: no assumptions; `real`: `x` is real. |
| `request` | One of the 11 requests below, run on the parsed source in the same context. |
| `source` | The input, parsed as a function expression under the scope. |
| `result` | `ok`, or the outcome in kalyx's terms of the error that the parse or the request ended with; see [Kinds](#kinds). |
| `answer` | For `ok`, the display of the result in the earlier implementation; for any other result, `-`. |

| Request | Short form | What it computes |
| --- | --- | --- |
| `parse` | `parse` | the parsed expression itself |
| `differentiate` | `differentiate` | the first derivative with respect to `x` |
| `series` | `series` | the series in `x` at 1, to order 3 |
| `limit 0+` | `limit_0_right` | the limit as `x` tends to 0 from above |
| `limit +inf` | `limit_pos_inf` | the limit as `x` tends to $+\infty$ |
| `integral` | `integral` | an antiderivative with respect to `x` |
| `approximate 2` | `approximate_2` | the numerical value at `x` = 2, with 53 bits and rounding to nearest, ties to even |
| `approximate -8` | `approximate_neg_8` | the same at `x` = -8 |
| `substitute -8` | `substitute_neg_8` | the exact substitution of -8 for `x` |
| `refine positive` | `refine_positive` | the expression refined under the fact that `x` is positive |
| `ask real` | `ask_real` | whether the value is real: `True`, `False` or `Unknown` |

The answer of an `approximate` request is the earlier implementation's record
of the approximation (such as its status, method, bits, enclosure, rounded
value and error bound), not an expression. Every request ran under the default
limits of the earlier implementation with a budget of 10,000,000 of its work
units; the work that each request used is not recorded.

### Kinds

The `kind` column of `cli_cases.tsv` and the `result` column of `library.tsv`
and `root_calls.tsv` name an outcome in kalyx's terms. The earlier
implementation had one enum of 25 error kinds; each maps as the [errors
contract](../docs/components/errors/contract.md#kinds-of-the-earlier-implementation)
fixes it:

| Earlier kinds | Value |
| --- | --- |
| `ResourceLimit`, `Cancelled`, `DeadlineExceeded` | the same names |
| `Syntax`, `DivisionByZero`, `UnknownSymbol`, `NotPolynomial`, `NonIntegerExponent` | the same names |
| `UnsupportedSymbolic`, `UnsupportedValue` | `Unsupported` |
| `NonConstantExponent` | `NonIntegerExponent` |
| `OutsideDomain` | the same name, a kind of kalyx since the integer kernel |
| `VariableMismatch` | the same name, a kind of kalyx since the pair check of the coefficient fields |
| `ContradictoryAssumptions`, `InvalidBinding`, `InvalidInterval` | the same names |
| `StaleEnvironment`, `DimensionMismatch` | the same names |
| `InvalidMatrix`, `SingularMatrix` | the same names |
| `FactorizationFailure`, `RootIsolationFailure` | `Internal`: every constructor of these kinds in the earlier implementation reports a failed self-check, so the state `NotApplicable` of a method that legitimately gives up does not occur |
| `InfiniteRoots` | `OutsideDomain` |
| `Indeterminate` | `Undecided`, a result state |
| `IntegrationFailure` | `Internal` for a failed check; `NotConverged`, a result state, for an initial sensitivity evaluation that misses its tolerance; `unknown` for an incomplete inner integration of a dynamic fit, whose outcome the contract leaves to the component that brings dynamic fitting |

A value is therefore `ok`, one of the 19 kalyx error kinds of this table,
one of the result states `Undecided` and `NotConverged`, or `unknown`;
`cli_cases.tsv` adds `usage` and `-`. A kind that kalyx adds in a later
release keeps its earlier name, so a row can name a kind before kalyx
defines it.

The library observations and the root calls recorded the earlier kind of
each error, so their `result` follows from the table. For
`FactorizationFailure`, `RootIsolationFailure` and `IntegrationFailure` it
is the value of the constructor whose message pattern, as in rule 5 below,
matches the message of the error, and `unknown` when none or several values
match. The command-line program printed only the message of an error and
its span, so the `kind` of a case follows from its arguments, its exit
status and its standard error, by the first of these rules that applies:

1. A session of the line mode, `repl` without other arguments, has no kind
   of its own and is `-`: each of its lines has its own outcome.
2. Status 0 is `ok`.
3. Status 2 is `usage`: a usage error of the program, which the library
   entry of kalyx does not have.
4. Any status other than 0, 1 and 2 is `unknown`.
5. For status 1, the message is the standard error without its final line
   feed and without a final ` at bytes N..M`. A message that is empty or has
   more than one line is `unknown`. Otherwise the message is matched as a
   whole against the patterns of the messages that the error constructors
   of the earlier implementation can build, read from its source: each `{...}`
   of a formatted message matches any text, and each pattern has the kind of
   its constructor. Of the patterns that match, those with the most literal
   characters decide, and their common value is the kind; if they have
   different values, or the value `unknown`, the kind is `unknown`. One
   message, `numeric divisor enclosure contains zero`, has two kinds,
   `DivisionByZero` for a point zero and `Undecided` otherwise, and is always
   `unknown`.
6. A message that no constructor builds but that the operand check of a
   command writes is `Syntax`; a message that matches nothing is `unknown`.

Of the 402 cases, 218 are `ok`, 45 `usage`, 14 `-` and 0 `unknown`; the other
125 have an error kind. `library.tsv` has 0 rows and `root_calls.tsv` 0 rows
whose `result` is `unknown`.

### Limits of the earlier implementation

The `Limits` of the earlier implementation had 24 fields. kalyx has nine and
derives every other bound from them, or takes it as an explicit parameter of
the request ([limits](../docs/components/context/contract.md#limits)). Each
earlier field maps to the kalyx field that bounds the same quantity, under
the same name or another, to the field that kalyx derives the bound from, or
to none:

| Earlier field | Default | kalyx field | Default | Mapping | Change |
| --- | --- | --- | --- | --- | --- |
| `max_input_bytes` | 65536 | `max_input_bytes` | 65536 | same | none |
| `max_parse_depth` | 128 | `max_depth` | 128 | renamed | The earlier nesting of calculation commands was bounded by the smaller of this field and 8; kalyx has no limit that corresponds to that bound: entering a nested operation opens no frame and does not count against `max_frames`. |
| `max_nodes` | 8192 | `max_nodes` | 8192 | same | The earlier field also bounded numeric iterations; in kalyx an iteration bound is a parameter of its method, and reaching it is a result state. |
| `max_work` | 100000 | `max_work` | 100000 | same | kalyx charges its own amounts of work, so a budget set from the work of the earlier implementation has no fixed counterpart; see [Library observations](#library-observations). |
| `max_integer_bits` | 4096 | `max_integer_bits` | 4096 | same | kalyx also derives the bits of a working precision from it. |
| `max_exponent` | 4096 | `max_exponent` | 4096 | same | A 32-bit field before, 64-bit now. kalyx also derives degrees and orders of derivatives from it. |
| `max_degree` | 256 | `max_exponent` | 4096 | derived | Under the defaults a degree from 257 to 4096 is admitted. `max_exponent=256` reproduces the earlier bound and also bounds exponents by 256. |
| `max_terms` | 257 | `max_nodes` | 8192 | derived | A term is at least one node. Under the defaults up to 8192 one-node terms are admitted where 257 terms were. |
| `max_symbolic_depth` | 128 | `max_depth` | 128 | renamed | One depth for syntax, terms and values. |
| `max_symbolic_bytes` | 262144 | `max_storage_bytes` | 262144 | derived | Measured by kalyx's byte formulas; the bytes of an output, which the earlier field also bounded, are bounded by `max_output_bytes`. The earlier integer functions compared the bytes of their operands, and those of each result of several integers, with this field as a bound on one value; kalyx admits each value that the integer kernel returns with `check_storage` at `LimitScope::Value`, together with the open frames and the reserved temporaries, and does not check the operands, so the bound on one value is the case of `max_storage_bytes` in which nothing else is retained. |
| `max_domain_conditions` | 64 | `max_nodes` | 8192 | derived | A condition is at least one node. Under the defaults up to 8192 one-node conditions are admitted where 64 were. |
| `max_environment_bindings` | 128 | `max_nodes` | 8192 | derived | A binding of a session is at least one node, and kalyx has no separate limit on their number. Under the defaults up to 8192 bindings of one node each are admitted where 128 were, as far as `max_storage_bytes` has room for them. |
| `max_call_depth` | 32 | `max_frames` | 32 | renamed | The earlier field was also capped at 64. |
| `max_environment_nodes` | 65536 | `max_nodes` | 8192 | derived | The nodes of open frames and temporaries, and those of the bindings of a session, which count in every request that the session runs, except that `session-clear` counts only those that it keeps. Under the defaults kalyx admits 8192 nodes in all where the earlier field admitted 65536 nodes, so a request that fitted before can end with `ResourceLimit` on `max_nodes`. |
| `max_environment_bytes` | 1048576 | `max_storage_bytes` | 262144 | derived | As `max_environment_nodes`, in bytes. Under the defaults kalyx admits 262144 bytes in all where the earlier field admitted 1048576 bytes, so a request that fitted before can end with `ResourceLimit` on `max_storage_bytes`. |
| `max_factor_cells` | 65536 | `max_nodes` | 8192 | derived | Temporaries of factorization. Under the defaults kalyx admits 8192 nodes in all where the earlier field admitted 65536 cells, so a request that fitted before can end with `ResourceLimit` on `max_nodes`. |
| `max_root_cells` | 65536 | `max_nodes` | 8192 | derived | Temporaries of real root isolation. Under the defaults kalyx admits 8192 nodes in all where the earlier field admitted 65536 cells, so a request that fitted before can end with `ResourceLimit` on `max_nodes`. |
| `max_matrix_dimension` | 256 | none | | cannot map | A size without elements is an explicit parameter of the request, reported by its name. |
| `max_matrix_cells` | 65536 | `max_nodes` | 8192 | derived | A cell is at least one node. Under the defaults kalyx admits 8192 nodes in all where the earlier field admitted 65536 cells, so a request that fitted before can end with `ResourceLimit` on `max_nodes`. |
| `max_matrix_scratch_cells` | 131072 | `max_nodes` | 8192 | derived | Temporaries of elimination. Under the defaults kalyx admits 8192 nodes in all where the earlier field admitted 131072 cells, so a request that fitted before can end with `ResourceLimit` on `max_nodes`. |
| `max_sparse_dimension` | 1000000 | none | | cannot map | As `max_matrix_dimension`. |
| `max_sparse_nnz` | 65536 | `max_nodes` | 8192 | derived | An entry is at least one node. Under the defaults kalyx admits 8192 nodes in all where the earlier field admitted 65536 entries, so a request that fitted before can end with `ResourceLimit` on `max_nodes`. |
| `max_sparse_bytes` | 8388608 | `max_storage_bytes` | 262144 | derived | Bytes of sparse storage. Under the defaults kalyx admits 262144 bytes in all where the earlier field admitted 8388608 bytes, so a request that fitted before can end with `ResourceLimit` on `max_storage_bytes`. |
| `max_sparse_fill` | 131072 | `max_nodes` | 8192 | derived | Temporaries of sparse elimination. Under the defaults kalyx admits 8192 nodes in all where the earlier field admitted 131072 cells, so a request that fitted before can end with `ResourceLimit` on `max_nodes`. |

`max_output_bytes` has no earlier field. The earlier implementation also
capped some fields by constants: the parse depth by 256 in expressions and
algebraic literals, by 128 in function expressions, programs and algebraic
literals and by 64 in user functions and programs; the symbolic depth by 128
in terms, function expressions, definite integrals and sparse operators and
by 64 in user functions; the call depth by 64; the nesting of calculation
commands by 8; and the exponents and orders of power series by 268435455.
The request context of kalyx applies every field as it is given; some
operations have a fixed bound of the library besides, as **Fixed bounds** in the
[contract of the command entry](../docs/components/command/contract.md#table-1-outcomes-and-the-terminal-states-of-a-job)
states.

The limit of a row maps through this table. For a field marked `same` or
`renamed`, other than `max_work`, whose units differ, the kalyx field set to
the earlier value bounds the same quantity, so a row that exceeded such a
field carries its setting over. A row that ran under the earlier defaults and
reached a derived field whose default differs, a field that cannot be mapped
or one of the caps above ran under a bound that kalyx does not have, and a row
that fitted a larger earlier default of a derived field can exceed the smaller
default of kalyx; the file keeps its outcome as observed. `cli_cases.tsv` and
the terminal sessions have no `limits` column: they ran under the default
limits, with `max_work=N` where an input sets `--work N`. `root_calls.tsv` ran
under the default limits with `max_work=10000000`; of its 82 `ResourceLimit`
rows, the 66 that exceed the root degree and the 4 that exceed the integer
bits have the same default in kalyx (`max_exponent` and `max_integer_bits`,
4096), and the 12 that exceed the numeric root degree, the earlier degree
bound 256, ran under a default that kalyx does not have.

### Format checks

`tests/vectors.rs` runs five checks on each of the six files, in this order:

1. Plain TSV: UTF-8 text in lines that each end with a line feed, with no
   empty line, no line that starts with `#` and no empty field, and every
   field written as [Escaping](#escaping) states: no control byte is
   written as it is, and every backslash starts an escape.
2. The header row: the first line names the columns of the file, as the
   sections above give them.
3. The columns: every row has as many fields as the header row.
4. The ids: no value occurs twice in the `id` column, the first one.
5. The rows: the file has the number of rows of the table in
   [Files](#files).

A negative test for each check corrupts a copy of each of the six files in
memory and shows that the check rejects it.

### Slice replay

A slice is the part of the full vectors that one capability of kalyx
answers. `tests/slices.rs` holds the table of the slices (`SLICES`). Each
selects its command-line cases either by the `command` column of
`cli_cases.tsv` or, where a slice owns a subset of a shared command (`program`,
`repl`) or non-dispatch CLI invocations (`--help`, `-`, `unknown`), by an
explicit list of row `id` values; selects the requests of its root calls by
the `request` column of `root_calls.tsv`; and selects the operations of its
library observations by the `operation` column of `library.tsv`, each with its
kalyx command from the table of [Library observations](#library-observations)
and the inputs that the slice takes, where it does not take all of them. One
enabled slice, `binary64_scalar_fixtures`, tracks 6 external scalar fixture
files totaling 1,053 rows in `tests/fixtures/` (replayed bit-exact on host by
`tests/binary64.rs`) and selects 0 rows from `vectors/`. Each slice also
states the number of rows that it selects in each of the three files, and no
row is in two slices. Rows outside every slice in the three files are neither
replayed here nor counted as pending: the 6 remaining line-mode `repl` sessions and
188 other command-line cases of later releases (among them later `program`
cases, `cancel`, `solve` and `matrix`); the 2,720 `expand` observations of the
85 inputs other than the eight polynomial inputs; and the 486 root calls of
the three requests `limit 0+`, `limit +inf` and `integral`. The integration
test inventory (`integration_tests.tsv`) and the two terminal session
transcripts (`terminal_session.tsv` and `terminal_collections.tsv`) are not
selected by the three-file replay table; the slices below cover their release 0.3
subsets, those of the transcripts by the
[replay of the recorded sessions](#replay-of-the-recorded-sessions). A test checks
these numbers.

A slice is enabled when its entry in `SLICES` is marked enabled and the
dispatch table of the command entry registers every command that it selects by
name. The test looks each name up in the metadata of that table
(`kalyx::command::operation`), since `execute` fails an operation that needs a
session as it fails a name that the table does not hold. Every slice is enabled
now. One that waits for a capability would be marked pending (so slices with no
dispatch commands or row-id subsets remain pending until explicitly enabled):
the test counts the rows of such slices, prints the counts and checks them, and
replays none of them. The test reads the three files once and replays the rows of an
enabled slice, each row that it runs as one request through `execute`, but
for the rows of `session_environment`, which run through `Session::execute`, for
the rows about the command line, which run through the program
([below](#rows-that-run-through-the-program)), and for the nine `repl` rows of
`terminal_session`, which the crate `repl/` replays
([below](#replay-of-the-recorded-sessions)):

- A command-line case takes the input of the request from its arguments,
  the variable from `--var NAME`, or `x` without it, and runs under the
  default limits, with `max_work=0` for `--work 0`. A scope argument of the
  earlier program, such as `{x:positive}`, becomes the entry of the role
  `scope` with the text `x: positive`, and the empty scope `{}` no entry; a
  ring argument such as `Q[x,y]:lex` becomes the entries of the roles
  `variables`, `x, y`, and `monomial_order`, `lex`. A case with more than
  one argument after these is a difference, since the arguments of each
  command map to its roles by its signature, which the change that delivers
  the command states. Its expectation is its `kind` and, for `ok`, its
  standard output without the final line feed. A case with the kind `usage`
  runs through the program, since the library entry has no usage error. A
  case with `--work N` for an `N` other than 0 is not compared, but for seven
  that run through the program.
- A case of `program` is written in the syntax of kalyx, in which `;` stands
  between the statements, a call has its arguments in parentheses and `run` stands
  before a command. `WRITTEN_PROGRAMS` in `tests/slices.rs` holds the text of three
  programs that differ. Two are compared as requests, and the third runs through the
  program; its text and that of one more are among the
  [rows that run through the program](#rows-that-run-through-the-program).
- A case of `assume` or `assumptions` runs in a new session under the default
  limits. The scope that `assumptions` takes becomes an entry of its role
  `scope`. The arguments of `assume` are a scope, a name, a property and `true`
  or `false`: the case becomes `assume` of the scope, unless it is empty, and
  then `assume` of the fact, `x: integer`, or `x: !integer` for `false`. The
  expected answer is a scope, which must be the text of the value in the
  `committed` line of `assume` or the `answer` line of `assumptions`, without
  the braces of the earlier program and as `-` when it is empty. After an
  expected error the version and the assumptions of the session must be what
  they were.
- **Frozen algebraic literal rewrites (replay harness only).** The earlier
  command-line vectors are never edited; when a slice replays an expression
  operand or expected answer written with an earlier literal head,
  `tests/support/expected.rs` mechanically rewrites only those literal heads to
  release 0.2 syntax before parsing:
  - `principal(u, n)` $\mapsto$ `rootn(u, n)` (principal $n$-th root);
  - `radical(q, n)` $\mapsto$ `rootn(q, n)` when $q$ is a nonnegative rational
    literal, and `-rootn(-q, n)` when $q$ is a negative rational literal and
    $n$ is odd.
- **Frozen real-set and interval literal mapping (replay harness only).**
  Because release 0.2 uses strictly additive `set_input` constructors rather
  than bracketed intervals, `inf`, or `empty`, `tests/support/expected.rs`
  mechanically translates frozen set/interval operands and expected outputs before
  replay (leaving the vector files untouched):
  - `empty` and `empty set` $\mapsto$ `union()`;
  - `(-inf, inf)` $\mapsto$ `reals()`;
  - `[a, b]` $\mapsto$ `Icc(a, b)`, `[a, b)` $\mapsto$ `Ico(a, b)`,
    `(a, b]` $\mapsto$ `Ioc(a, b)`, `(a, b)` $\mapsto$ `Ioo(a, b)`;
  - `[a, inf)` $\mapsto$ `Ici(a)`, `(a, inf)` $\mapsto$ `Ioi(a)`,
    `(-inf, b]` $\mapsto$ `Iic(b)`, `(-inf, b)` $\mapsto$ `Iio(b)`;
  - `I1 union I2 ...` $\mapsto$ `union(I1, I2, ...)` after translating each
    component interval;
  - `interval lo hi flags` (with two-character bracket `flags` in `[]`, `[)`,
    `(]`, `()`) maps by combining `flags[0]`, `lo`, `hi`, and `flags[1]` into
    the interval form above (`interval -inf inf ()` $\mapsto$ `reals()`);
    closed infinite endpoints such as `interval 0 inf []` have no `set_input`
    representation and remain an accounted unmappable difference;
  - `ineq lhs op rhs` joins its three frozen positional arguments as
    `lhs op rhs` for `condition_input`.
- A library observation runs the kalyx command of its operation on its
  input, with the variable `x`: the budget 1000000 under the default limits,
  the budget 0 under `max_work=0`, and the cancelled request under the
  default limits with its flag cancelled before the request starts. The
  rows under the other budgets, which depend on how the earlier
  implementation counted work, are not compared. A row in a scope other
  than `none` has the entry of its scope in the role `scope`, and a row of
  `diff` or `ask` the entry of the order 1 or of the property `positive`.
  The polynomial expansion reads no scope, since a scope assumes a property
  of `x`, which does not change a polynomial, so its rows in all four scopes
  are the same request, without an entry.
- A root call of an enabled slice maps to its command request under the default
  limits: `parse` to `fexpr`, `refine positive` to `f-refine` with `x: positive`,
  `ask real` to `f-ask` with `property = real`, `differentiate` to `f-diff` with
  `order = 1`, `series` to `f-series` with `center = 1` and `order = 3`,
  `substitute -8` to `f-subs` with `binding = x = -8` (each carrying the row's
  `scope` when not `none`), and `approximate 2` / `approximate -8` to `approx`
  with `precision = 53`, `scope` (`-` for `none` or `x: real` for `real`), and
  `binding = x = 2` or `binding = x = -8` under `max_work = 10_000_000`. Other
  root-call requests (`limit 0+`, `limit +inf` and `integral`) have no request
  form yet and are reported as a difference if replayed directly.

The replay compares only the answer, the result state and the error kind,
never work, and display text only for the scopes above. A row that is `ok` needs
a value equal by
canonical form to its answer, read with `parse`; a result state needs the same
state; and an error needs the same kind and, for a `ResourceLimit` under
`max_work=0`, the field `max_work`. An expected answer splits as an answer
line holds it: a trailing ` assuming {...}` is its scope, written as the role
`scope` is, and the text before the first ` where ` is the text of its value
and the rest its condition. An answer that is a string, a list, a tuple, a
record or a map is instead read whole with `parse_literal` and compared by its
stored form, and a truth value by its keyword. The replay compares the parsed
value together with its split condition and scope where the answer kind carries
them; an answer of a kind that has no comparison yet is a difference, and a row
whose outcome kalyx does not define is a difference. A negative test corrupts,
each in a copy of its file, the answer of a library observation, the kind of a
command-line case and the outcome of a cancelled request, and shows that each
gives exactly one difference, at its row; another checks the requests that a
scope, a property and an order give, and the difference of each while its
command is pending; another checks the requests of a ring and of a scope
argument, a case that stays a difference, and the split of a condition and of
a scope; and another corrupts the answer of a string, a truth value and a list
of the slice `collections`.

#### Rows that run through the program

35 command-line cases run through the program: 28 test the command line
itself, and seven are requests with a budget, six with an answer and one with an
error.
`PROGRAM_CASES` in `tests/slices.rs` names them, and the replay runs the
program `kalyx` on each, with an empty standard input, and checks its exit
status and what it writes. 16 of them are usage errors with the same
arguments in both programs. The other 19 differ, for one of three reasons,
and the file keeps them as they are:

| Reason | Cases | What kalyx does |
| --- | --- | --- |
| Options are read only before the operation; every argument after it is an operand. | the three `algebra/mfactor-...` cases with `--work 1000000`, `algebra/complex-equal-principal-square-root`, `algebra/field-value-with-named-variable` | The replay writes the options before the operation and the operands of the roles as `--operand ROLE=TEXT`; in `algebra/complex-equal-principal-square-root` it also writes `principal(3+4*i,2)` as `rootn(3+4*i,2)`, by the rewrites of literals above. The status is 0, the answer is that of the case, and the line is the one that `execute` and `serialize` give for the same request under the same `max_work`. |
| The same | `environment/program-rejects-missing-argument` with `--work 1000000` | The replay writes the option before the operation and the program as `{ fn f(x) = x; call f() }`, which fails with `InvalidBinding` and status 1, as in the case. |
| The same | `numerics/approx-reports-the-iteration-limit` with `--work 500000000` | The replay writes the option before the operation and the program as `{ let P = run precision(40, nearest, 1/1000000000000, 0, 16, 16, 1); run approx(exp(1), P) }`. The status is 0 and the line is the state `IterationLimit`, the status of the answer of the case. |
| The same | `environment/program-invalid-work-is-a-usage-error` | The replay writes `--work bad` before the operation, which is a usage error, status 2, as in the case. |
| The same | `algebra/factor-missing-variable-name-is-a-usage-error` | `factor x --var` factors the input `--var` in the variable `x` and fails with `UnknownSymbol`, status 1. |
| The help is written from the dispatch table and lists only the operations of this release. | the six `interface/help-lists-...` cases | The help has status 0 and does not name the matrix operation of the case. |
| The [contract of the command line](../docs/components/cli/contract.md) states another behavior. | `equations/count-roots-missing-bound-is-a-usage-error` | The bounds of `count-roots` are optional roles, so `count-roots x 0` counts the roots of the polynomial 0 and fails with `OutsideDomain`, status 1. |
| The same | `environment/program-extra-operand-is-a-usage-error` | Of two operands the first is the variable, which `program` does not read, so `program {} extra` runs the input `extra`, which is no block, and fails with `Syntax`, status 1. |
| The same | `interface/missing-command-is-a-usage-error` | Without arguments the program reads requests from its standard input, which is empty here: status 0 and no output. |
| The same | `interface/unknown-command-is-a-usage-error` | An unknown operation with an input is a request, which fails with `Unsupported`, status 1. |

The slice `command_line` also covers 8 rows of `integration_tests.tsv`,
`interface::cases::command_line_cases` and the seven rows of
`interface::cli`, whose behavior tests in `tests/cli.rs` and `tests/slices.rs`
check; `COMMAND_LINE_TESTS` names the tests of each row. The answers of
`ex5_options_select_the_variable_and_the_work_budget` and
`ex6_the_command_module_serves_the_library` that need `igcd`, an operation of
a later release, have no counterpart yet; the tests in `src/session/tests.rs`
cover what the second does with a session. The first of the two
also has its options after the operation. Two of the six usage errors of
`ex4_usage_errors_exit_with_status_2` are the two cases of the interface
above.

#### Replay of the recorded sessions

`repl/tests/replay.rs` replays the two terminal sessions, the nine `repl` cases of
the slice `terminal_session` and the sessions of ten more rows `interface::repl` and
`interface::terminal` of `integration_tests.tsv`. The lines of a recording run in
their order in one session, through the program `kalyx-repl` and on a `Session` of
the library, which must give the same lines, diagnostics and status, byte for byte.
The sessions of three tests, which the earlier implementation ran in a
pseudo-terminal, run in the process of the test, with the prompt on. Each outcome is
then compared with the recorded reply. When a line had failed, the earlier session
wrote `session completed with errors` at its end; kalyx does not, and of the end of
a session only the status is compared.

| | `terminal_session.tsv` | `terminal_collections.tsv` | Together |
| --- | --- | --- | --- |
| lines that run | 187 | 26 | 213 |
| lines that read a value of a later release | 27 | 2 | 29 |
| lines about the members of a value, which are put off (`member`, `promote`) | 8 | 0 | 8 |
| lines of later releases | 249 | 7 | 256 |

- **Lines.** A line runs as it was typed or as the table of the test writes it in
  the [line syntax](../docs/components/repl/contract.md) of kalyx: the options and
  the variable before the operation, each operand with its role, a scope as
  `x: real`, a ring as `variables` and `monomial_order`, a real set by its
  constructors, a call with parentheses, and the scope of `assume` as
  `assumptions` of two scopes, since `assume` changes the session in kalyx and
  gives no scope to bind. An empty line stands for a line that does not run, so
  the line numbers stay; where such a line bound a name, the name is bound to a
  string, so that `:vars` and `:clear` find the same names.
- **Values.** A value is compared as an [answer](#slice-replay) of the slices, without
  the name that the reply of a `let` starts with. A real root that is written by
  an isolating interval, `root(x^2 - 2, (1, 2))`, is first written by its index,
  `root(x^2 - 2, 1)`. `:clear` is compared by the number of removed bindings and
  `:vars` by the list of names; a scope is read with `parse_scope`; the ends of a
  ball of the operation `ball` are compared; and a precision and a function are
  compared by their text. A line that bound a name must commit.
- **Errors.** A recording has the message of an error and not its kind. A table of
  the test gives each message the kind that the earlier implementation built it
  with, and the [errors contract](../docs/components/errors/contract.md#kinds-of-the-earlier-implementation)
  gives the kind in kalyx.

A table of the test, `KNOWN`, holds every difference with what kalyx gives now that
the comparison finds, in the answer, the result state, the kind of an error, what is
committed, how a line is written or read, the help, and the status of a session. The
texts of errors and the last line of a session are not among them. The test fails
when a row of the table does not differ or another row does:

| Cause | Rows |
| --- | --- |
| An option stands after the calculation, where kalyx reads it as text; the replay writes it in front, and the outcome is compared. | 12 lines, 2 tests |
| `--work` without a number is a usage error of the line, with a diagnostic and no error line. | 1 line, 2 tests |
| `fexpr` and `f-diff` keep `sqrt(x^2)` for a real `x`; `f-refine` gives `abs(x)`. | 4 lines |
| The condition that a value is not zero is written with `!=`, as in `0*(1/x)` with `x != 0`. | 2 lines |
| The series of `sin(x)/x` has no condition `x != 0` and no assumption that `x` is real. | 1 line |
| The text of a function is written from its tree, in the syntax of kalyx. | 4 lines |
| `call f` without parentheses is a syntax error, and not an error of the number of arguments. | 1 line |
| The end points of a set are evaluated while they are read, so a name of the session in them is an `UnknownSymbol`; the replay writes the value of the name. | 1 line |
| `(1 + 2*i)^2` stays a power of a sum. | 1 line |
| `sin(2*pi*k + pi/2)` stays as it is for an integer `k`; only rational multiples of $\pi$ are taken away. | 1 line |
| An approximation that ends in a state binds no name, so a later `:clear` removes one binding less. | 2 lines |
| A line that asks for no request is a usage error, and the session ends with status 2 in place of 1. | 1 line, 6 tests |
| The help and the usage are written anew. | 2 cases, 2 tests |
| `i` cannot be bound; the replay binds `k`. | 1 case |
| A removal of a name without a binding commits. | 1 test |

Of the 15 rows of `integration_tests.tsv` that the slice covers, 12 have a test of
the same name in `repl/tests/replay.rs`, and 3 have their input, byte for byte, in
`repl/tests/program.rs` and `repl/tests/session.rs`.

#### The slices

| Slice | Commands | Root-call requests | Library operations | Rows: cases, observations, root calls | State |
| --- | --- | --- | --- | --- | --- |
| `exact_numbers` | `eval` | | | 9, 0, 0 | enabled: 7 compared, 2 through the program |
| `polynomials` | `expand`, `diff` | | `expand` on the eight inputs of [Library observations](#library-observations) | 5, 256, 0 | enabled: 101 compared, 160 under other budgets |
| `function_expressions` | `fexpr`, `simplify` | `parse` | `parse`, `simplify` | 7, 3,645, 162 | enabled: 1,563 compared, 1 through the program, 2,250 under other budgets |
| `questions_and_refinement` | `f-refine`, `ask`, `f-ask` | `refine positive`, `ask real` | `ask` | 3, 2,976, 324 | enabled: 1,443 compared, 1,860 under other budgets |
| `substitution` | `f-subs`, `subs`, `at` | `substitute -8` | | 20, 0, 162 | enabled: 177 compared, 5 through the program |
| `function_derivatives` | `f-diff`, `rat-diff` | `differentiate` | `diff` | 6, 2,976, 162 | enabled: 1,283 compared, 1 through the program, 1,860 under other budgets |
| `series` | `f-series` | `series` | | 2, 0, 162 | enabled: 164 compared |
| `univariate_polynomials` | `compose`, `discriminant`, `divrem`, `gcd`, `gcdex`, `resultant`, `squarefree` | | | 16, 0, 0 | enabled: 13 compared, 3 through the program |
| `univariate_factorization` | `factor`, `apart` | | | 7, 0, 0 | enabled: 6 compared, 1 through the program |
| `multivariate_polynomials` | `mdiff`, `mdiv`, `mfactor`, `mgcd`, `mp-at`, `mpoly`, `msubs`, `poly-ring` | | | 17, 0, 0 | enabled: 14 compared, 3 through the program |
| `real_roots` | `roots`, `count-roots`, `refine` | | | 12, 0, 0 | enabled: 11 compared, 1 through the program |
| `real_algebraic_numbers` | `alg`, `alg-root`, `radical`, `alg-compare`, `minpoly`, `alg-at` | | | 12, 0, 0 | enabled: 12 compared |
| `complex_algebraic_numbers` | `complex`, `complex-at`, `complex-equal`, `complex-imag`, `complex-minpoly`, `complex-real`, `complex-root`, `complex-roots`, `conjugate`, `norm2`, `principal-root` | | | 19, 0, 0 | enabled: 16 compared, 3 through the program |
| `number_fields` | `field-element`, `field-value`, `number-field` | | | 6, 0, 0 | enabled: 5 compared, 1 through the program |
| `real_sets_and_inequalities` | `contains`, `ineq`, `interval`, `rel-and`, `rel-not`, `rel-or`, `set`, `set-complement`, `set-difference`, `set-intersect`, `set-union` | | | 19, 0, 0 | enabled: 19 compared |
| `numerical_rounding` | `round` | | | 1, 0, 0 | enabled: 0 compared, 1 under other budgets |
| `numerical_evaluation` | `approx` | `approximate 2`, `approximate -8` | | 3, 0, 324 | enabled: 326 compared, 1 under other budgets |
| `binary64_scalar_fixtures` | | | | 0, 0, 0 | enabled: 0 compared (6 external fixture files, 1,053 rows) |
| `collections` | `col-concat`, `col-contains`, `col-elem`, `col-equal`, `col-field`, `col-len`, `col-lookup`, `col-slice` | | | 15, 0, 0 | enabled: 14 compared, 1 through the program |
| `session_environment` | `assume`, `assumptions` | | | 4, 0, 0 | enabled: 4 compared |
| `command_line` | `-`, `--help`, `unknown` (8 by id) | | | 8, 0, 0 | enabled: 0 compared, 8 through the program |
| `programs` | `program` (7 by id) | | | 7, 0, 0 | enabled: 3 compared, 4 through the program |
| `terminal_session` | `program`, `repl` (10 by id) | | | 10, 0, 0 | enabled: 1 through the program, 9 in the tests of `repl/` |

The 23 enabled slices hold 208 command-line cases, 9,853 library observations
and 1,296 root calls in `vectors/` (11,357 rows total, plus 6 external scalar
fixture files totaling 1,053 rows for `binary64_scalar_fixtures` replayed
bit-exact on host in `tests/binary64.rs`), and replay with all specification
differences accounted for in `tests/slices.rs` and `repl/tests/replay.rs`. No
slice is pending. The slice `terminal_session` also covers 15 rows of
`integration_tests.tsv`, 222 rows of `terminal_session.tsv` and 28 rows of
`terminal_collections.tsv`, as the
[replay of the recorded sessions](#replay-of-the-recorded-sessions) states.
The slice `session_environment` also covers the 21 rows `environment::sessions`
of `integration_tests.tsv`: 20 have a test of the same name in
`tests/session.rs`, and the one that `LATER` names there needs an operation that
is planned for a later release. The slice `collections` also covers 80 rows of
`integration_tests.tsv` (`environment::collections` 51,
`environment::iterators_commands` 12, `environment::arrays_commands` 10 and
`environment::data_commands` 7): 63 have a test of the same name in
`tests/collections_slice.rs`, 10 (`arrays_commands`) are deferred to release 0.5 and 7
(`data_commands`) to release 0.6. The slice `programs` also covers 46 rows
(`environment::user_functions` 31 and `environment::program_loops` 15): 41 have a
test of the same name in `tests/programs_slice.rs`, and the five that `LATER` names
there need operations of later releases. A test in `tests/slices.rs` parses the table
above and asserts that it matches `SLICES` row for row.
