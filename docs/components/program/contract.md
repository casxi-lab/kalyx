# User functions and programs

This contract specifies the compiled units of expressions, user functions,
programs and calls and the values of user-defined functions (`user-function`,
wire tag `0x4A`) and statement-block programs (`program`, wire tag `0x4B`),
which are implemented, and the planned component of release 0.3 of kalyx that
runs them. It fixes
capture-by-freeze closure semantics, program control-flow statements (`let`,
local `fn`, `for`, `if`, `return`), call-frame bounding against `max_frames`
without adding a nested error-frame category, canonical display and binary wire
encoding, and explicit deferrals out of release 0.3 ahead of the modules that
implement them.

The [architecture](../../architecture.md#later-foundations) places user
functions and programs among the release 0.3 session-layer components at tier
A1 (tested with a written contract), and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Grammar productions, `UserCallTable`, built-in shadowing rules, the
commands that a program may run and the four entry points that return the
compiled units belong to
[syntax](../syntax/contract.md#programs-and-user-functions), and so do the
[compiling](../syntax/contract.md#compiling), with its order, limits, charges
and spans, and the skeleton of the units. Session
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

**Status.** The compiled units are implemented in `src/program.rs`,
`src/program/compile.rs` and `src/program/free.rs`, at tier A1 (tested with a
written contract): their types, their equality, the compiling of the syntax
trees into them and, crate-internal, their free names. So are the values of both
kinds, in `src/program/function.rs`, `src/program/measure.rs`,
`src/program/display.rs` and `src/program/decimal.rs`: a `UserFunction` with the
values that it has captured, a program, their costs and depths, their equality
and their display; their encoding is in `src/encoding/programs.rs`. The rest is
planned for release 0.3: nothing looks up the values that a definition captures,
evaluates a unit or calls a function yet, and no command makes a value of these
kinds but `decode-value`.

## Scope

- **Included in release 0.3.** The first and the last item are implemented, the
  others planned.
  - Span-free compiled AST units (`CompiledExpr`, `CompiledFunction`,
    `CompiledProgram`, `CompiledCall`, and the types of their nodes), which
    parsing returns, and which evaluation, dependency extraction and canonical
    wire encoding are to share.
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

`kalyx::syntax::{parse_with_calls, parse_user_function, parse_program, parse_call}`
return the four public types of `kalyx::program`. Their values carry no source
text, no white space and no byte offsets:

| Type | What it holds | Public methods |
| --- | --- | --- |
| `CompiledExpr` | an expression, whose calls name registered functions and functions of the `UserCallTable` | none |
| `CompiledFunction` | the name, the parameters and the body of a definition | `name() -> &str`, `params() -> &[String]` |
| `CompiledProgram` | the block of a program | none |
| `CompiledCall` | the name and the arguments of a call form | `name() -> &str` |

Each implements `Clone`, `Debug`, `PartialEq` and `Eq`. The fields are private,
so outside the crate only the entry points make a unit.

**Nodes.** The nodes of a unit are one vector of `CompiledNode` in postorder: a
node names the nodes in it by their indices, which are smaller than its own, and
every node is held once, by another node or by the unit. A definition or a call
form that is the whole input is no element of the vector: a `CompiledFunction`
holds its `FunctionDefinition` itself, and a `CompiledCall` its name and the
indices of its arguments. A local function is a node of the vector. So
comparing, cloning and dropping a unit do not recurse. The types of the nodes
are crate-internal, in `src/program.rs`:

| Type | Variants or fields |
| --- | --- |
| `CompiledNode` | `Value` (a `ProgExpr`), `Condition` (a `LitCondition`), `Statement` (a `Stmt`) and `Block` (a `ProgramBody`) |
| `FunctionDefinition` | `name`, `params` and `body`, an `FnBody`; that of a `CompiledFunction` and of a local function |
| `FnBody` | `Immediate`, the expression after `=`, and `Delayed`, the block after `:=` |
| `ProgramBody` | `statements`, at least one |
| `Stmt` | `Expr`, `Let`, `LocalFn`, `For`, `Return` and `If` |
| `ProgCond` | what an `if` decides on: `Cond`, a condition, and `Expr`, a value, which must be a truth value when the program runs |
| `ProgExpr` | a value: `Lit`, a `LiteralExpr`; `Call`, a call form with its name and arguments; and `CommandCall`, a command with its name and operands |
| `CommandOperand` | `Value`, and `Word`, an identifier that stands for itself |
| `LiteralExpr` | `Expr`, a `SyntaxExpr`; and the literals `Truth`, `Text`, `List`, `Tuple`, `Record` and `Map` |
| `SyntaxExpr` | `Number`, `Constant` (`pi` or `i`), `Undefined`, `Symbol`, `Negate`, `Power`, `Sum`, `Product`, `Call`, `Piecewise`, `Derivative`, `Substitute`, `RealRoot` and `ComplexRoot` |
| `ChainOperand` | an operand of a `Sum` or a `Product`: its node, and the `operator` in front of it |
| `LitCondition` | `Truth`, `Not`, `And`, `Or`, `Defined`, `Predicate` and `Comparison` |

- **Two calls.** `SyntaxExpr::Call` is a call `f(a, b)`, of a registered
  function or of a user function, which its name tells apart, as no user
  function has a built-in name. `ProgExpr::Call` is a call form `call f(a, b)`.
- **Two truth values.** `true` and `false` are `LitCondition::Truth` in the
  place of a condition and, where the grammar reads literals,
  `LiteralExpr::Truth` in that of a value.
- **Expressions without literals.** A `CompiledExpr` and the body of an
  immediate function hold no `LiteralExpr` but `Expr`, since their
  [grammar](../syntax/contract.md#the-body-of-an-immediate-function) has no
  literals. In them, `true` in the place of a value is a `Symbol`.

**Equality.** Two units of one type are equal when their names, their parameters
and their nodes are, one by one. Texts that differ in spelling alone give equal
units: with or without the word `program` or white space between tokens, with
`1.50` or `1.5`, `[1]` or `list(1)`, a character of a string or its escape, and
with parentheses that change nothing in the reading, `(x + 1)` or `x + 1`. What
the grammar keeps apart is not equal, even where it means the same:

- the chain `a + b + c` and the sum `(a + b) + c`; `a - b` and `a + -b`; `a/b`
  and `a*b^-1`; and `x + 1` and `1 + x`;
- the call `f(2)` and the call form `call f(2)`;
- `{ if true then { 1 } else { 2 } }`, which decides on a condition, and
  `{ if (true) then { 1 } else { 2 } }`, which decides on a value;
- records and maps with the same entries in another order; and
- functions with other names of their parameters.

The canonical wire encodings of equal units are byte-identical.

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

`UserFunction::new` makes the value of a function of its definition and the
values that it is given to capture, and `UserFunction::definition` and
`UserFunction::captures` give both back. That the values of the free names are
looked up when a function is defined is a plan: the library already finds the
free names of a function that `parse_user_function` returns, but those of a local
function only as far as they are free in the whole unit that holds it.

- **What a function holds.** `UserFunction::new` checks that the name of each
  captured value is an identifier (`FaultKind::InvalidBinding`), and the depth and
  the cost below against their limits. It does not compare the names with those
  that are free in the definition: a captured value that the body does not read is
  kept, belongs to the stored form of the function and changes nothing in a call.
- **Equality.** Two functions have equal stored forms when their definitions are
  equal and they have captured equal stored forms under the same names, and two
  programs when their blocks are equal, in the sense of the [equality of the
  units](#span-free-compiled-ast). For different stored forms of one kind
  `Value::equal` is [`Truth::Unknown`](../value/contract.md#equality-of-atoms).
- **Frozen value captures.** When a `user-function` value is created (whether
  at session level via `fn` or inside a program block via `Stmt::LocalFn`), the
  free names of its definition that are bound in the enclosing lexical or
  session scope are captured by value as an immutable snapshot stored in
  strictly ascending UTF-8 key order. `UserFunction::new` takes them as a
  `BTreeMap<String, Value>`.
- **Which names are free.** The
  [rules of direct extraction](../dependencies/contract.md#formal-direct-extraction-rules)
  say it, and the crate-internal `CompiledFunction::free_names` of
  `src/program/free.rs` follows them.
  - Inside their scopes, the parameters, the local names of the body and, for a
    delayed function, its own name are not free. Outside its scope such a name
    can be: `fn f() := { let a = a + 1; a }` has `a` free, read before the `let`
    binds it.
  - A symbol with the spelling of a built-in head, such as `sin` or `list`
    without parentheses, is free like any other. The head of a built-in call, the
    name of a command, the word `run` before it, a field name, a rounding mode
    and the key of a record are not.
  - The variables that a `substitute` binds and those of the polynomial of a
    `root` or a `croot` are no local names of the body, and they hide symbols
    alone. In the target and in the polynomial, a symbol of that name is not
    free, but a user function of that name that is called there is. So
    `fn g(u) = substitute(x(u) + x, x = 2)`, read with a table that holds a
    function `x` of one parameter, has `x` free, and that function is captured
    when it is bound.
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
  `program` costs $(1, 8)$ and the cost of its block. Both are computed once, when
  the value is made, for one unit of work for each node. The cost of a body or a block
  is the sum of the costs of its nodes, which the
  [table of the syntax](../encoding/contract.md#syntax-of-functions-and-programs)
  states.
- **Depth accounting.** A `user-function` counts one level more toward
  `Limits::max_depth` than the deepest of its body and its captured values, so
  nested closure capture layers count, and a `program` has the depth of its block.
  In a body or a block every expression, condition, block and local `fn` is a level,
  and the other statements are none. `UserFunction::new` and `Value::from_program`
  compare this depth with the limit, where a captured term counts no level, as in the
  [check of the levels of a
  value](../value/contract.md#depth-enforcement-and-explicit-stack-traversals). The
  limit is enforced with the levels of the terms at the wire
  encoding/decoding boundary, whose contract has the
  [rule in full](../encoding/contract.md#receiving-checks-limits-and-error-mapping).
  The depth and the nodes of the definition alone, without its captures, are checked
  before, when it is compiled, as
  [syntax](../syntax/contract.md#limits-and-their-measures) states.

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
  - Canonical display: signature `fn <name>(<params>)`, mode (`=` or `:=`) and
    [canonical body](#canonical-text-of-a-unit), and then `; captures: [<names>]`
    with the names of the captured values in ascending order of their UTF-8 bytes:
    `fn f(x) = a*x + 1; captures: [a]`, and `; captures: []` without any. The text
    leaves out the captured values, so different functions can have the same text.
    What stands in front of `; captures:` is a `fn_input`. When
    [some source gives the definition](#canonical-text-of-a-unit) and the functions
    that it calls as `g(x)` are in the table of the reader, it reads back as the
    same definition.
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
  - Canonical display: `program { <stmts> }` with the [canonical
    text](#canonical-text-of-a-unit) of its statements. It is a `program_input`,
    which reads back under the same conditions.
  - Canonical wire encoding: canonical binary encoding of the span-free
    `ProgramBody` AST with no raw source text, spans, or whitespace
    ([encoding](../encoding/contract.md#composite-iterators-user-functions-and-programs)).

### Canonical text of a unit

The text of a unit depends only on its nodes. When some source gives the unit, the
text is such a source, in one spelling:

- statements are separated by `; `, and a block is `{ s1; s2 }`; `fn g(x, y) = e`
  and `fn g() := { ... }`, `let a = e`, `for k in e do { ... }`, `return e` and
  `if c then { ... } else { ... }` are the statements with words;
- one space stands on both sides of `+`, `-` between two operands, the relations
  and `=`, and behind a comma, and none beside `*`, `/`, `^` and a sign;
- a number is the shortest decimal without a leading or a closing zero that is not
  needed: `1.5` for `1.50`;
- a string is written as the [display of a
  `text`](../value/contract.md#display-of-collection-values), a list and a tuple as
  `list(...)` and `tuple(...)`, and a record or a map as `record(k: e)` or
  `map(k: e)` in the order of the source;
- parentheses stand only where the text would be another unit without them, which
  includes a symbol with the spelling of a word and a truth value at a place where
  the grammar reads the word: `(let) + 1`, `if (true) + 1 then { 1 } else { 2 }`.

Decoding also accepts units that no source gives, since it
[checks less](../encoding/contract.md#syntax-of-functions-and-programs) than the
compiler. Examples are a program with the symbol `true` outside the body of an
`=` function, and one that calls one function both as `f(x)` and as `f(x, y)`. Such
a unit has a text by the same rules, but the text does not read back as the same
unit, and two units can share it: a block with the symbol `true` and one with the
truth value are both `{ true }`. Their encodings differ.

Each step of the writer charges one unit, and every piece of text is charged by
`Context::charge_output` before it is written. The numerator and the denominator of
a number are checked against `max_integer_bits` before their conversion to decimal,
whose work grows with the square of the number of digits.
A failure returns no part of the text.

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

## Testing obligations

The compiled units are tested in `src/program/tests.rs`: their equality in
`units_are_equal_when_they_differ_in_spelling_alone` and
`a_call_form_is_not_equal_to_a_call`; that comparing, cloning and dropping them
does not recurse in
`deep_units_are_compiled_compared_cloned_and_dropped_on_a_2_mib_stack`; and their
nodes and the compiling in the tests that the
[syntax contract](../syntax/contract.md#programs-user-functions-and-calls)
lists. `member_and_promote_are_no_operations` confirms that the two deferred
operations fail with `FaultKind::Unsupported`. The free names of the units are
tested in `src/program/free_tests.rs`, whose tests the
[dependencies contract](../dependencies/contract.md#testing-obligations) lists.

The values of both kinds are tested in `src/program/function_tests.rs`: the text of
every form of a unit and the places of the parentheses, in
`a_program_is_written_in_its_canonical_form` and
`parentheses_stay_where_a_word_or_a_truth_value_needs_them`, and that the texts of
2,000 random units of a fixed seed read back as the same units, in
`seeded_2000_written_units_read_back_from_their_display`; the formulas of the costs
and the exact limits of cost and depth, in
`a_unit_costs_its_names_its_numbers_and_its_nodes` and
`the_cost_and_the_depth_of_a_function_are_limited_exactly`; the equalities, in
`functions_and_programs_are_equal_by_their_stored_forms`; and a chain of 100,000
functions that have captured each other, on a stack of 2 MiB, in
`a_chain_of_100000_closures_is_used_and_dropped_on_a_2_mib_stack`. The round trips
through bytes are in `src/encoding/program_tests.rs`, which the
[encoding contract](../encoding/contract.md#testing-obligations) describes.

When the modules of the planned parts land, their test suites must cover:

1. **Capture-by-freeze isolation.** Defining `fn f(x) = a*x + 1` with `a = 3`,
   rebinding `a = 99` or removing `a` in `Session`, and asserting `call f(2)`
   still evaluates to `7` and `f`'s canonical wire encoding and digest remain
   unchanged. Capturing those free names of a definition that are bound, and no
   others; among them a function that is called in the target of a `substitute`
   that binds its name.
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
4. **Explicit deferrals.** Confirmation that `member` and `promote` are absent
   from the release 0.3 dispatch table (failing with `FaultKind::Unsupported`).

## Extractability

The compiled units are at tier A1 (tested with a written contract) with no
upgrade to tier A3 planned, and so are the values of functions and programs, so
their files, `src/program.rs` and those of `src/program/`, are no proof targets and
this contract has no `paths` block. The provable subset of Rust is not required
of them: the compiler and the walk for the free names pass closures to the
adapters of iterators. Program and user-function evaluation is planned for the
same tier, while the canonical binary encodings of `user-function` (`0x4A`) and
`program` (`0x4B`) are part of the tier A2 specification of [stable value
encoding and digests](../encoding/contract.md#extractability).

## Current deviations

None.
