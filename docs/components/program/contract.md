# User functions and programs

This contract specifies the compiled units of expressions, user functions,
programs and calls, the values of user-defined functions (`user-function`,
wire tag `0x4A`) and statement-block programs (`program`, wire tag `0x4B`), and
the component that runs them. It fixes
capture-by-freeze closure semantics, program control-flow statements (`let`,
local `fn`, `for`, `if`, `return`), the evaluation of expressions and calls,
call-frame bounding against `max_frames`
without adding a nested error-frame category, canonical display and binary wire
encoding, and explicit deferrals out of release 0.3.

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
and their display; their encoding is in `src/encoding/programs.rs`. The units are run by
`src/program/machine.rs` with `src/program/calls.rs`, and the operations
`program`, `fn` and `call` with the values of expressions are in
`src/command/program.rs`. The calls of user functions in the
[operands](../session/contract.md#calls-in-operands) of the other operations are in
`src/command/operands/calls.rs`.

## Scope

- **Included in release 0.3.**
  - Span-free compiled AST units (`CompiledExpr`, `CompiledFunction`,
    `CompiledProgram`, `CompiledCall`, and the types of their nodes), which
    parsing returns, and which evaluation, dependency extraction and canonical
    wire encoding share.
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
`UserFunction::captures` give both back. The operation `fn` and a local `fn` look
up the values of the free names when the function is defined, each for one unit, one
more for every scope around it in the program and the bytes of the name.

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

A `ProgramBody` is a non-empty sequence of statements `[s_1; ...; s_n]`. They run one
after the other on explicit stacks in the heap, without native recursion, and each
step charges one unit of work. The arguments of a call, the operands of a command and
the parts of an expression that run first charge one unit each before they are
scheduled as well. These steps are work and no storage; of a block only the next
statement waits, so what a call leaves behind does not grow with the statements after
it:

- **Scopes.** The body of a program or a function, each branch of an `if` and each
  round of a loop is a scope, and the names of a scope end with it. An expression sees
  the innermost scope that has a name, then what the function has captured or, in a
  program, the session. Nothing that a program binds changes a binding, the assumptions
  or the version of the `Session`.
- **`let NAME = expr`.** Evaluates `expr` first, so `let a = a + 1` reads any outer
  `a`, and then binds `NAME` in the innermost scope. In a loop it changes the name that
  is there already:
  - a name that a round of the loop or the scope around the loop has keeps its place
    and gets the new value, so a loop can add up:
    `let s = 0; for k in [1, 2, 3] do { let s = s + k }; s` is 6;
  - a name that only a scope outside that one has, as when the loop is in a branch,
    starts in the scope around the loop with the new value, and the outer one stays as
    it is; and
  - any other name lives for the round, and the next round does not see it.

  The variable of a loop and the parameters are names like any other. Reserved names
  fail with `FaultKind::Unsupported` when the program is read.
- **Local `fn`.** Makes a `user-function` that has captured the values which its
  [free names](#capture-by-freeze-closure-semantics) have at that place, and binds it
  as a `let` does.
- **`for VAR in SOURCE do { BODY }`.**
  - Evaluates `SOURCE` once. It is an iterator, a list or a tuple, and a value of any
    other kind, a string, a record or a map among them, fails with
    `FaultKind::Unsupported`.
  - Each round makes one [step of the
    iterator](../value/contract.md#iterators), which charges its work and
    sees a cancellation and the deadline, and binds `VAR` to the element in the scope
    of the round.
  - A `return` in the body ends the round and not the loop, and its value is dropped
    like that of any last statement of a round.
- **Tail-only `if COND then { THEN } else { ELSE }`.**
  - A condition is decided as [`f-refine`](../functions/contract.md) decides it under
    the assumptions of the session, and a value has to be a truth value, or it fails
    with `FaultKind::Unsupported`. `Truth::Unknown` ends the whole program with
    `Settled::State(MathState::Undecided)`, which is no error.
  - In a function that is called in the first operand of a `derivative` or a
    `substitute`, and in the functions that this one calls, the facts about the names
    that are bound there are not used. They are about the symbols of these names
    outside, as [for a function value](../functions/contract.md#fex-r13). Nor are those
    about the symbols that an operation binds [in an
    operand](../session/contract.md#calls-in-operands) with the call, such as its
    variable.
  - Only the branch that is chosen runs.
- **Tail-only `return expr` and the value of a block.** The value of a block is that
  of its last statement: of the expression, also after `return`; of what a `let` or a
  local `fn` binds; of the branch that an `if` chooses; and the empty tuple for a `for`.
- **States and errors.** A command that ends in a state, such as `approx`, ends the
  whole program in that state, and so does a `filter` whose function gives
  `Truth::Unknown`, with `MathState::Undecided`. An error is uncatchable and ends the
  program. Either way the frames are closed, what the program has reserved is given
  back, and the `Session` stays as it is.

## Evaluation of expressions, commands and calls

- **Expressions.** An expression of a program is read by the rules of the operand of
  [`literal`](../value/contract.md#collection-commands) in a session, with the names of
  the program as the
  [bound names](../session/contract.md#bound-names-in-operands). So a name as a whole
  stands for its value of whatever kind, a name without a value is a symbol, and
  `program { e }` gives for an expression without calls what `literal` gives for `e`.
  There is one exception: a compiled unit keeps no parentheses around a value, so
  `(NAME)` is the name as a whole. With `l` bound to `[1, 2]`, `program { (l) }` gives
  the list, and `literal (l)`, where `(l)` is an expression, fails with
  `Fault(Unsupported)`.
  In particular a `substitute` does not reach the symbols inside the value of a name:
  with `R` bound to `x + 2`, `substitute(R, x = 7)` keeps them, while
  `substitute(x + 2, x = 7)` is another expression.
  A `derivative` and a `substitute` are kept as they are written and not worked out, as
  `literal` keeps them: `program { substitute(x + 2, x = 7) }` gives
  `substitute(2 + x, x = 7)` and not 9. For a substitution that is worked out, call a
  function with that parameter, as in `{ fn g(x) = x + 2; call g(7) }`. No command of a
  program works out a derivative; in a session `diff` and `f-diff` do.
- **The body of an immediate function.** It is an
  [`expression`](../syntax/contract.md#the-body-of-an-immediate-function), and is read
  by the rules of an operand that is one, such as the input of `eval`. So `true` and
  `false` are symbols in it, which can be parameters: with `fn f(true) = true + 1`,
  `call f(5)` is 6. Everywhere else they are truth values, also for a unit with such
  symbols that [only a decoding gives](#canonical-text-of-a-unit), which means what its
  text does.
- **The text that is read.** It is the [canonical text](#canonical-text-of-a-unit) of
  the expression, in which a short new name stands for each part that has run. As in a
  [session](../session/contract.md#bound-names-in-operands), this text has to fit in
  `max_input_bytes`, `max_nodes` and `max_depth` by itself, though the request does not
  send it: `call f(1)` fails with `ResourceLimit` under a `max_input_bytes` that is
  smaller than the text of the body of `f`. The canonical text can be longer than the
  source, `1 + 2` for `1+2`, so a function whose definition just fits in the limit can
  be one that no call under the same limit can run.
- **The value of a name.** A name holds a value as
  [`col-elem`](../value/contract.md#collection-commands) gives it. An element of a
  decoded collection and what a decoded function has captured can be of a kind of a
  single term shape, such as `number`; once a name has it, it is the `term` of that
  value, and can stand in an expression.
- **The names of a body.** In the body of a function a name that is no parameter, no
  local name and not captured is a symbol, whatever the session binds to it when the
  function is called.
- **Commands.** `run NAME(...)` and a command without `run` give what the operation of
  that name gives for these values, in the order of the
  [table of the commands](../syntax/contract.md#commands-that-a-program-may-run). `approx`
  has no bindings and no scope of its own in a program and uses the assumptions of the
  session, [as in a session](../session/contract.md#session-scoped-assumptions); its
  second operand is a precision or a number of bits, as in `run approx(sqrt(2), 40)`.
- **Functions of iterators.** A `for`, an `iter-collect` and an `iter-step` call the
  functions of the `map` and `filter` stages of their iterator, as [its
  steps](../value/contract.md#steps-and-materialization) state. Such a call is like
  `call f(a)` with the element as its argument and takes one frame. What waits for it,
  the iterator, the element that a `filter` decides about and the list of the elements
  so far, is reserved meanwhile.
- **Calls.** `f(a, b)` is an expression and can call only a function of the session
  that no local name hides; `call f(a, b)` is a value of its own and can call every
  function: also a local one, a parameter and, in its own block, the function itself, as
  the [syntax](../syntax/contract.md#calls-of-user-functions) states. So a recursion
  binds the result of the call first: `let r = call fact(n - 1); n*r`. Both find the
  function first, then check the number of its arguments, then evaluate the arguments
  from left to right and then open a frame:

  | What is wrong | Error |
  | --- | --- |
  | the name has no value | `Fault(UnknownSymbol)` |
  | its value is no function | `Fault(Unsupported)` |
  | another number of arguments, for a function of the session that no local name hides | `Fault(Syntax)`, when the input is read |
  | another number of arguments, for any other function | `Fault(InvalidBinding)`, when the call runs |

- **Calls inside an expression.** They run before the expression is built, the inner
  ones first and otherwise from left to right, but for the order of a `derivative`,
  and the expression is built with their
  results as it is with the values of names. Three operators take a call in them apart:
  - **`piecewise`** with a call in a branch runs the calls of its condition first. When
    the constructors reduce the condition to `true` or `false`, only the chosen branch
    runs. They reduce the truth values and what `and`, `or` and `not` make of them and
    compare no numbers, so both branches of `piecewise(0 > 1, f(0), 5)` run and an error
    of `f(0)` is the result, as `piecewise(0 > 1, 1/0, 5)` is an error of `literal`. An
    `if` decides more: `if 0 > 1 then { call f(0) } else { 5 }` is 5.
  - **`derivative` and `substitute`** with a call in the first operand bind the variable
    there: in `derivative(f(t), t, 1)` the argument is the variable, and the result is
    that of the derivative with the body of `f` written out. When the variable also has
    a value and the calls leave no variable in the operand, the result is the
    derivative alone, without the `substitute` of the value around it, which changes
    nothing. The order of a `derivative` runs before its first operand, which binds
    nothing when the order is 0. A function that is called
    there, or a value that is read there, can itself have a symbol of that name, which
    cannot be told from the variable. That fails with `FaultKind::Unsupported`, and
    another name of the variable avoids it.
  - **`root` and `croot`** with a call in the polynomial fail with
    `FaultKind::Unsupported`. Their index can hold calls.
- **Calls in an operand of another operation.** In a session an expression or a literal
  that is an operand of another operation can call the functions of the session. The
  rules above say which calls run, in which order and with which variables, but all else
  of the operand is built by its own rules, which also decide its conditions and its
  orders. The [session contract](../session/contract.md#calls-in-operands) states which
  operands can have a call, what stays of them, when the calls run and what the operand
  charges.
- **No spans.** An error while a program runs has no span, since the text that is read
  again is not that of the input. An error when the input is read has the span there.

## Call frames, `max_frames`, and unchanged error-frame bound

- **Explicit frame bounding via `Context::enter_frame`.** A program opens one frame
  and every call of a user function opens one
  ([context](../context/contract.md#frames-and-temporaries)), so `Limits::max_frames`
  (default `32`) bounds the depth of the calls. A loop, a branch, a command and the
  request `call` itself open none, and neither does an operand that has a call: `call
  f(1)` and `eval` of `f(1)` take one frame and `program { f(1) }` two.
- **Storage of a frame.** A frame costs, for each name of its scopes, the bytes of the
  name and the storage of its value, a parameter like a local name. What a function has
  captured is part of the function and is not counted again. The values that wait, such
  as the arguments before the call and the iterator of a loop, are reserved as
  temporaries. Both count toward `max_nodes` and `max_storage_bytes` with the bindings
  of the session, and are released when the frame closes or the value is used.
- **Limit excess.** Exceeding `Limits::max_frames` fails with
  `ErrorKind::ResourceLimit` naming `LimitField::Frames` (`max_frames`) and
  leaves `Session` unchanged. The same `Context` can run another request then.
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

## Command interface

The [dispatch table](../command/contract.md#the-dispatch-table) has three operations
of this component. None has a role or reads the variable, and each reads its input
with a `UserCallTable` of the functions that the session binds, for which it charges
one unit for each binding and the bytes of the names of the functions:

- **`program`.** Reads a `program_input` and gives the result of the program, a value
  of any kind or a state. It runs without a session too, where no name has a value and
  nothing is assumed. In a session it reads the bindings and the assumptions and changes
  neither; `session-set` with the operation `program` binds its result.
- **`fn` (`session only`, `mutating`).** Reads a `fn_input` and binds the function, with
  the values that the session binds to its free names, to its own name, in place of any
  earlier value. The body is compiled and not run: `fn bad(x) = 1/0` is a definition, and
  `call bad(1)` has the error. Its line is a `committed` line with the kind
  `user-function`, the display text, the condition `-` and the assumptions `-`.
- **`call` (`session only`, read-only).** Reads a `call_input`, evaluates the arguments
  as the expressions of a program with the names of the session, and gives the result of
  the function, a value of any kind or a state.

No operation gives a value of the kind `program` but `decode-value` and those that
return a stored value.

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

The machine is tested in five places. `src/command/program/tests.rs` has the
statements, the scopes, the commands, the conditions, the states, the limits and the
cancellation of programs without functions, and `src/command/program/function_tests.rs`
the definitions and calls in a program, the order of the calls, the three operators that
take calls apart, and a recursion of 100,000 calls on a stack of 2 MiB.
`src/command/program/iterator_tests.rs` has the iterators with functions in programs:
their results, states and errors, their frames and limits, and a chain of 100,000
stages that a loop builds.
`tests/programs.rs` has the three operations as a caller sees them, and
`tests/programs_slice.rs` the [tests of an earlier
implementation](../../../vectors/README.md#the-slices) on functions, programs and loops,
in the grammar of this contract. That calls and programs leave no memory behind is part
of the [allocation check](../command/contract.md#the-allocation-check). Together they
cover:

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
4. **Explicit deferrals.** `member` and `promote` are absent from the dispatch table
   of release 0.3 (failing with `FaultKind::Unsupported`).

## Extractability

The compiled units are at tier A1 (tested with a written contract) with no
upgrade to tier A3 planned, and so are the values of functions and programs, so
their files, `src/program.rs` and those of `src/program/`, are no proof targets and
this contract has no `paths` block. The provable subset of Rust is not required
of them: the compiler and the walk for the free names pass closures to the
adapters of iterators. Program and user-function evaluation is at the same tier,
while the canonical binary encodings of `user-function` (`0x4A`) and
`program` (`0x4B`) are part of the tier A2 specification of [stable value
encoding and digests](../encoding/contract.md#extractability).

## Current deviations

None: the code and the tests follow every rule above.
