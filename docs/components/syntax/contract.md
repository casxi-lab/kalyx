# Syntax

This contract states the parser of kalyx: how `parse`, `parse_condition`,
`parse_binding`, `parse_scope`, `parse_real_set`, `parse_number_field`,
`parse_field_element`, and `parse_literal` read text in the one input
grammar of the library into canonical terms of the term core, assumption
scopes, canonical real sets, embedded number fields, field elements, or
values; how `parse_with_calls`, `parse_user_function`, `parse_program` and
`parse_call` read an expression that may call user functions, a user function,
a program and a call into compiled units; the three limits of the parser with
their measures; its charges; the spans of its errors; and its tests. It applies
to the module `src/syntax.rs` with its submodules in `src/syntax/`, to
`src/value/collection/literal.rs`, which builds the values of literals, and,
for the order, the limits, the charges and the spans of compiling, to
`src/program/compile.rs`. The grammar
itself, with its precedence and associativity, its lexical rules, its calls,
conditions, bindings, assumption scopes, real sets, number fields, field elements, reserved names and the
mapping to terms, scopes, real sets, and number fields, is stated in
[the input syntax](../../semantics.md). The
[architecture](../../architecture.md#release-01) places the component among
the foundations of the library, and the
[public API conventions](../../conventions/public-api.md) state the rules that
every public interface follows. The limits and the charges belong to the
[context](../context/contract.md), the errors to the
[errors and result states](../errors/contract.md), the decimal literals to the
[exact numbers](../numbers/contract.md), the terms to the
[term core](../terms/contract.md), the registered function metadata to the
[function registry](../registry/contract.md), the assumption scopes to the
[assumption system](../assumptions/contract.md), exact real algebraic endpoint
evaluation to [real root isolation and real algebraic numbers](../real-roots/contract.md),
canonical interval sets to [real sets](../real-sets/contract.md), the values
of literals to the [value model](../value/contract.md), and the compiled units
to [user functions and programs](../program/contract.md).

**Status.** Implemented in `src/syntax.rs` and `src/syntax/`, at tier A1
(tested with a written contract). The parser is written anew for kalyx; from
the earlier implementation, which served as a reference, only the rules of the
characters and the escapes of string literals are taken over, in
`src/syntax/string.rs`. Cases of `tests/syntax.rs` and
`src/syntax/literal_tests.rs` are adapted from its tests, as
[PORTING](../../../PORTING.md) records. The first caller of the parser in the
library is the [command entry](../command/contract.md), which gives it the
texts of a request that the grammar reads. The entry point of
[collection and string literals](#collection-and-string-literals),
`parse_literal`, is implemented as well, and the collection commands, `literal`
and the iterator commands in the [command entry](../command/contract.md) read
`literal_input` through its crate-internal reader `read_literal_tree`. The four entry points of
[programs and user functions](#programs-and-user-functions), which compile what
they read, are implemented too. The operations `program`, `fn` and `call` use
`parse_program`, `parse_user_function` and `parse_call`. The [operands that can call
the functions of a session](../session/contract.md#calls-in-operands) are read through
the crate-internal readers `read_tree_with_calls` and `read_literal_tree`, with the
grammar of `parse_with_calls` and of `parse_literal` with calls.
`parse_scope` reads `&` and unary `!` in
[assumption scopes](#assumption-scopes) since release 0.3.

## Scope

- **Included.** The lexer, the parser and the private syntax tree, and the
  builder that turns the tree, set tree, field/element tree or fact list into a canonical term,
  `Assumptions` scope, `RealSet`, embedded `NumberField`, `FieldElement`, or the `Value` of a literal; all twelve entry points (`parse`,
  `parse_condition`, `parse_binding`, `parse_scope`, `parse_real_set`, `parse_number_field`, `parse_field_element`, `parse_literal`,
  `parse_with_calls`, `parse_user_function`, `parse_program`, `parse_call`); the
  three limits of the parser (input bytes, syntax depth and syntax nodes); the
  charges of reading and building; the spans of every error; the faults of
  syntax, unknown call or set heads, arity mismatches, duplicate bindings,
  repeated keys of records and maps, reserved names in symbol slots, evaluated
  `undefined`, and literals that are no terms; lazy branch
  selection in `piecewise`; the grammar, the syntax tree, the terms of the
  elements and the building of the value of
  [collection and string literals](#collection-and-string-literals);
  the grammar and the syntax tree of
  [programs and user functions](#programs-and-user-functions), with the table
  of the user functions that an input may call and the list of the commands
  that a program may run; the [compiling](#compiling) of that tree; the grammar
  of [assumption scopes](#assumption-scopes); exact algebraic endpoint
  evaluation and canonical interval assembly for `parse_real_set`; univariate
  polynomial expansion, irreducibility certification, and generator-`a`
  reduction for `parse_number_field` and `parse_field_element`; and the reading
  of exponents as integers.
- **Excluded, with their owners.**
  - The canonical forms of terms, their display text and the checks of every
    node of a term: the [term core](../terms/contract.md).
  - The conversion of a decimal literal into a rational: the
    [exact numbers](../numbers/contract.md#decimal-literals), whose
    crate-internal `Rational::literal_at` the parser calls.
  - The function names, arities and mathematical properties of registered
    functions: the [function registry](../registry/contract.md), which the
    parser queries via `lookup` and `record`.
  - The six-class assumption model, property names and consistency rules: the
    [assumption system](../assumptions/contract.md).
  - Command words, operations, settings and the serialization of outcomes:
    the [command entry](../command/contract.md), which gives the text of an
    operand to the parser.
  - The arguments and the line format of the command-line program, which
    split a request into its operation, variable, input and limits before
    the input reaches the parser, and are not part of the grammar:
    [the command-line program](../../semantics.md#the-command-line-program).
  - The kinds of value that literals stand for, with their checked
    constructors, storage cost, order of keys, equality and
    [display](../value/contract.md#display-of-collection-values), which is
    written in the constructor forms of literals: the
    [value model](../value/contract.md#collection-values).
  - Canonical interval representation, `InvalidInterval` validation, set
    algebra and real-set display: [real sets](../real-sets/contract.md).
  - The types of the compiled units and what makes two of them equal, and what a
    user function or a program does when it runs and the values that it
    captures, which are planned:
    [user functions and programs](../program/contract.md). The operations that
    its commands run: the
    [command entry](../command/contract.md#the-dispatch-table).
  - Later extensions of the grammar, which come with their first user: dot
    field access `r.field`, which release 0.3 explicitly
    [excludes](#explicit-non-acceptance-of-rfield-and-dot-disambiguation);
    linear matrix and vector syntax, deferred to release 0.4; and the number
    literals `.5`, `1.` and scientific notation, release 0.7.

## Interface

The module `kalyx::syntax` holds twelve functions and one type:

```rust
pub fn parse(source: &str, context: &mut Context) -> Result<Term>
pub fn parse_condition(source: &str, context: &mut Context) -> Result<Term>
pub fn parse_binding(source: &str, context: &mut Context) -> Result<(String, Term)>
pub fn parse_scope(source: &str, context: &mut Context) -> Result<Assumptions>
pub fn parse_real_set(source: &str, context: &mut Context) -> Result<RealSet>
pub fn parse_number_field(source: &str, context: &mut Context) -> Result<NumberField>
pub fn parse_field_element(source: &str, context: &mut Context) -> Result<FieldElement>
pub fn parse_literal(source: &str, context: &mut Context) -> Result<Value>

pub fn parse_with_calls(source: &str, user_calls: &UserCallTable, context: &mut Context) -> Result<CompiledExpr>
pub fn parse_user_function(source: &str, user_calls: &UserCallTable, context: &mut Context) -> Result<CompiledFunction>
pub fn parse_program(source: &str, user_calls: &UserCallTable, context: &mut Context) -> Result<CompiledProgram>
pub fn parse_call(source: &str, user_calls: &UserCallTable, context: &mut Context) -> Result<CompiledCall>

pub struct UserCallTable { /* private fields */ }

impl UserCallTable {
    pub const fn new() -> Self
    pub fn insert(&mut self, name: &str, arity: usize)
    pub fn arity(&self, name: &str) -> Option<usize>
    pub fn len(&self) -> usize
    pub fn is_empty(&self) -> bool
}
```

Each function of the module has the shape of
[convention 5](../../conventions/public-api.md#5-uniform-parse-signature):
the source text first and the context last, and every error carries the byte
span of the text that caused it. The crate root re-exports `parse` as
`kalyx::parse`, the one request-level expression reading function that
[convention 3](../../conventions/public-api.md#3-extensible-enums-and-records)
names.

`UserCallTable` holds the names and the numbers of parameters of the user
functions that an input may [call](#calls-of-user-functions). `insert` adds a
function, in place of an earlier one of the same name. It accepts every string:
a name that no input can call, a built-in name or one that is no identifier, is
held and counted, and changes nothing that the parser reads. The methods take
no context, so they charge nothing and check no limit, and a caller bounds the
table that it makes. The type implements `Clone`, `Debug`, `Default`,
`PartialEq` and `Eq`: two tables are equal when they hold the same names with
the same numbers. Four functions take a table, by a shared reference:
`parse_with_calls`, `parse_user_function`, `parse_program` and `parse_call`.
They return the
[compiled units](../program/contract.md#span-free-compiled-ast) of
`kalyx::program`, and the crate root does not re-export them.

Nothing else of the component is public: the tokens, the syntax trees, the list
of the commands and the stages are private or crate-internal, so internal
representations can change without changing the interface.

Four crate-internal functions read the inputs of the entry points that take a
table. Each takes the source, a `UserCallTable` and the context, and returns a
syntax tree, which its entry point then [compiles](#compiling):

| Function | Start symbol | Tree | Entry point |
| --- | --- | --- | --- |
| `read_tree_with_calls` | `input`, with [calls of user functions](#calls-of-user-functions) | `SyntaxTree` | `parse_with_calls` |
| `read_user_function_tree` | `fn_input` | `SyntaxProgramTree` | `parse_user_function` |
| `read_program_tree` | `program_input` | `SyntaxProgramTree` | `parse_program` |
| `read_call_tree` | `call_input` | `SyntaxProgramTree` | `parse_call` |

Crate-internal as well are the types of `SyntaxProgramTree`, in
`src/syntax/tree/program.rs`, and the
[list of the commands](#commands-that-a-program-may-run) that a program may
run, in `src/syntax/commands.rs`: `PROGRAM_COMMANDS`, whose rows are
`ProgramCommand` values with the `ProgramOperandKind` of their second operand,
and `program_command`, which finds the row of a name. So is `is_built_in`, in
`src/syntax/parser.rs`, which tells the names that no user function can have; the
decoder of the encoding asks it as well.

Crate-internal items of other components that the parser uses:
`Rational::literal_at`, `Integer::magnitude_u64` and `Integer::negated` of the
exact numbers; the rule of symbol names (`starts_name`, `continues_name`,
`is_digit`, `character_length`), `is_reserved` and `integer_exponent` of the
term core; `lookup` and `record` of the function registry;
`Error::with_default_span` of the errors; and `charge_at`, `check_at`,
`check_storage_at` and `check_width_at` of the context, which put the parser's
span on their errors. The value of a literal is built by `Value::from_literal`,
crate-internal, in the module of the collection values,
`src/value/collection/literal.rs`, where the stored form of a container is
visible. That module uses `Error::with_default_span`, `charge_at` and
`check_at` as well, `check_bound_at` of the context, and the items inside the
collection values that [extractability](#extractability) lists. Of the parser,
it uses these crate-internal items: `SyntaxTree`, the tree that it is given;
`SyntaxTerms` and `SyntaxElement`, which give it each element as a term or as a
literal; and `SyntaxLiteral`, `SyntaxEntry` and `SyntaxRange`, the literals of
the tree, their entries and their places. A unit is compiled by the
crate-internal function `from_tree` of its type, in `src/program/compile.rs`.
Of the parser, that module uses `SyntaxTree` and `SyntaxProgramTree` with the
types of their nodes, `SyntaxRange` and `text_at`, and of the context
`check_at`, `check_storage_at` and `charge_at`. Public items used include the
constructors and `CondShape`/`Relation` types of `kalyx::term`, `MapKey` of
`kalyx::value` for the keys of map and record literals,
`Assumptions`/`Property` of `kalyx::assumptions`, `NumberField`/`Rationals` of
`kalyx::coefficient`, `PolynomialRing` of `kalyx::polynomial`, `RealAlgebraic`,
`ComplexAlgebraic`, `FieldElement`, `evaluate_algebraic_term` and
`number_field_from_polynomial` of `kalyx::real_roots`, and `RealSet`/`Endpoint`
of `kalyx::real_sets`.

## Rules

### Reading, then building

Every entry point works in two stages. The first reads the whole input, and the
second builds a term or another value of the library or, for the four entry
points that take a table, compiles a unit:

1. **Reading.** The parser checks the length of the source and depth 1, then
   reads tokens one at a time, as it needs them, into a private postorder
   syntax tree (for `parse`, `parse_condition`, `parse_binding` and
   `parse_with_calls`), a real-set
   tree with a shared postorder endpoint syntax tree (for `parse_real_set`), a
   number-field or field-element tree with a shared postorder syntax tree (for
   `parse_number_field` and `parse_field_element`), or
   a fact list with one entry for each property (for `parse_scope`). The tree
   of `parse_literal` is a syntax tree with the nodes of literals, and
   `parse_user_function`, `parse_program` and `parse_call` read into the
   [tree of a program](#the-trees-of-programs).
   In a syntax tree, every node comes after the nodes of its operands,
   which it names by their indices, and the root is the last node. Parentheses
   add no node and only widen the outer range of the operand they enclose, so
   `(undefined)` still points directly to `SyntaxShape::Undefined`. Registered
   function heads and arities are queried from `crate::registry` rather than
   hardcoded. Fixed-arity calls continue reading comma-separated arguments (in
   `Condition` role for `not`, `Field` role for argument 0 of `field_element`,
   and `Value` role for value calls, `defined`, `is_*`, `piecewise`,
   `derivative`, `set_input` interval constructors, `field`, and remaining
   arguments of `field_element`) until `)` so arity
   mismatches always span the whole call. In `set_input`, `reals()` requires
   `)` immediately after `(`, `union(...)` accepts zero or more comma-separated
   interval constructors (rejecting trailing commas, nested `union(...)` and
   `reals()` inside `union(...)`), and bracket notation such as `[0, 1)` or
   bare `inf`/`empty` fails during reading with `Syntax`. In `field_input` and
   `element_input`, `field(p, k)` requires head `field` with two `Value`
   arguments, and `field_element(field(p, k), e)` requires head `field_element`
   with `field(...)` as argument 0 and a `Value` expression `e` as argument 1.
   `substitute` validates unique binding variable names during reading before
   emitting its node. The lexer reads the tokens of the
   [lexical mode](#lexical-modes) that the start symbol chooses. The
   parser evaluates nothing during reading, so every syntax error, unknown
   call or set head, arity mismatch, duplicate binding, reserved symbol-slot
   name, repeated key, refused name of a function, a parameter or a command,
   and parser limit is reported before any term, scope, real set, number field,
   field element or value is built and before any node is compiled.
2. **Building.** For `parse`, `parse_condition` and `parse_binding`, the
   builder walks the postorder tree from the root using an explicit heap
   stack without native recursion and builds canonical terms through the
   public constructors of the term core, as the
   [mapping](../../semantics.md#from-syntax-to-terms) states. Every construct
   other than `piecewise` evaluates its operands from left to right before
   building its node, and the first error ends the request. `undefined`
   charges one unit and fails with `Fault(OutsideDomain)` at its span when
   evaluated. `piecewise` evaluates its condition first: when that condition
   canonicalizes to `CondShape::Truth(true)`, the `else` branch is skipped
   completely without building or charging any of its nodes, the `then`
   branch is built, the `piecewise` node is charged, and the `then` term is
   returned; symmetrically for `CondShape::Truth(false)`; otherwise `then`
   and `else` are built left to right and `Term::piecewise` is called. For
   `parse_binding`, the builder builds the value tree and charges the binding
   node before returning `(String, Term)`. For `parse_scope`, the builder
   starts with `Assumptions::new()` and applies each property of each fact, from
   left to right, via `Assumptions::with(name, property, holds, context)`, where
   `holds` is `false` after a `!` and `true` otherwise. For `parse_real_set`,
   the builder guards its work with `Context::mark`/`restore`, evaluates each
   interval left to right (building each endpoint term with the explicit-stack
   builder, evaluating it to a `RealAlgebraic` via `evaluate_algebraic_term`,
   charging the interval node and calling `RealSet::interval`), and folds
   `union(...)` items left to right via `RealSet::union` before charging the
   `union` node. For `parse_number_field`, the builder guards its work with
   `Context::mark`/`restore`, builds `p` and `k` left to right, verifies `p`
   has exactly one free symbol and expands it over `PolynomialRing<Rationals>`
   to degree at least 1, validates `k` as a non-negative integer within
   `max_exponent` (capped at `u32::MAX`), charges the `field` node, and calls
   `number_field_from_polynomial`. For `parse_field_element`, the builder
   builds the embedded `NumberField` from `field(p, k)`, builds `e`, charges
   the `field_element` node, and calls `FieldElement::from_term`. For
   `parse_literal`, the builder guards its work with `Context::mark`/`restore`
   and builds the elements as
   [the values of literals](#the-values-of-literals) state. The entry points
   that take a table guard both stages in the same way, and their second stage
   is the [compiling](#compiling) of the tree, which evaluates nothing.

### Terms in the place of syntax nodes

A caller inside the crate can read an input, and then have a term of its own
used where the input has a name or another part. `read_tree`,
`read_condition_tree` and `read_literal_tree`, crate-internal, read an
`input`, a `condition_input` and a `literal_input` into their syntax tree and
build nothing. `read_literal_tree` also takes an optional `UserCallTable`:
without one, or with an empty one, it reads as `parse_literal` does, and with
one the input may also call the functions of the table. `SyntaxTerms`, which
holds such a tree and builds the term of a node by its index, has two methods
for this:

- `place(index, value)` puts `value`, a term or an error, in the place of the
  node, which may be of any kind. When the building reaches the node, it charges
  the one unit of a node at its range and takes the term, or fails with the error
  as it is; the nodes below it are neither built nor charged. So an error is
  reported in the order of the building, and never when the building does not come
  to the node. What it cost to make `value` is up to the caller. An operation that
  fails on the term has the span of its node in the input, as every operation has.
  The method fails with `Fault(Internal)`, without a span, when the tree has no
  such node, or when the node is built or has a term or an error in its place
  already.
- `is_built(index)` tells whether the node has left the tree, whatever fails
  afterwards. A leaf and a node with a value in its place leave it when their
  turn comes, before their charge, a `piecewise` before its condition is built,
  every other node once all its operands are built, and an
  [element](#terms-in-literals) that is a literal when it is given out. The
  nodes that the building does not come to stay: those of a branch that
  `piecewise` does not select, those below a node with a value in its place, and
  those after a failure. A truth value, a string, a collection and a call of a
  user function stay as well when a term comes to them, which then fails there.
  A node that stays, and has no value in its place yet, can still take one. So
  `f(x) + 1` fails at the call of the user function `f` with no node built, and
  `piecewise(1/0 > 0, x, y)` at the division with the `piecewise` built, but not
  the comparison.

`src/command/operands.rs` uses `read_condition_tree` and `place` for the names
that a session binds, as the
[session contract](../session/contract.md#bound-names-in-operands) states.
Nothing outside the tests calls `is_built` yet.

### Lexical modes

The start symbol chooses one of three modes of the lexer, `LexMode`:

| Mode | Tokens | Read by |
| --- | --- | --- |
| `Core` | identifiers, number literals, `+`, `-`, `*`, `/`, `^`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `=`, `,`, `(` and `)` | `parse`, `parse_condition`, `parse_binding`, `parse_real_set`, `parse_number_field`, `parse_field_element` and `parse_with_calls` |
| `Scope` | those of `Core`, and `:`, `&` and a `!` that no `=` follows | `parse_scope` |
| `Extended` | those of `Core`, and `:`, `:=`, `;`, `[`, `]`, `{`, `}` and [string literals](#string-literals) | `parse_literal`, whose start symbol is the `literal_input` of [collection and string literals](#collection-and-string-literals), and `parse_user_function`, `parse_program` and `parse_call`, whose start symbols are the `fn_input`, `program_input` and `call_input` of [programs and user functions](#programs-and-user-functions) |

A character that starts no token of the mode fails with `Syntax`, so the
tokens of `Extended` change nothing that the entry points of the other two
modes read, and `&` and `!` nothing that those of `Core` and `Extended` read. In
`Extended`, `:=` is one token and `: =` are two; `Scope` reads both as two. In
every mode `!=` is one token, also where a property should stand, as in
`x: !=real`; `! =` are two in `Scope`, and in the others the `!` fails. `:=` and
`;` are tokens of `Extended` that no production of a literal uses: in a literal,
each fails with `Syntax` at its own range. They belong to programs and user
functions. `|` starts no token in any mode.

One token has no place in the table, since it is read at one place only: the
name of a command, right after the word `run` that
[starts a command](#words-of-programs). It is a name, and after it every `-`
that a letter, a digit or `_` follows, with the letters, digits and `_` after
it, so `iter-range` is one token there. Before anything else, a `-` ends the
name, as in `iter- range`, and so does whitespace, as in `iter -range`.
Everywhere else, `-` is the operator, and the eight entry points that take no
table read every input as they did before there were programs.

A `;`, `do` or `then` that ends an operand of a program is no token of its own:
the lexer reads a `;` or an identifier, and the parser takes it as the end of
the operand (`SyntaxTokenKind::Stop`) where it [awaits](#words-of-programs)
one.

### Limits and their measures

The parser checks three limits, each through a field of `Limits` and the
checks of the [context](../context/contract.md), with no constant in their
place. Compiling checks two of them again, with measures of its own.

- **Input bytes.** Before any byte is read and before any charge, the length
  of the source in bytes is checked with `check(InputBytes, length)`. An
  excess fails with `LimitId::Field(InputBytes)`, the amount
  `LimitAmount::Required(length)`, no scope and the span of the whole source.
- **Syntax depth.** Every operand or condition is read at a level. The whole
  input is at level 1, and one level deeper than the construct that holds
  them are: the contents of a pair of parentheses, the operand of a unary
  minus, the exponent of a power, every operand of an arithmetic chain after
  its first, every argument of a call (each comma resets back to
  `call_level + 1`), the right-hand side of a binding `=`, and the right-hand
  side of a comparison. The first operand of a chain, the base of a power and
  the left-hand side of a comparison are at the level of the enclosing
  construct. The depth of an input is its greatest level. Before reading at a
  new level, the parser compares the level with `max_depth` through
  `check(Depth, level)`, and level 1 is checked before the first token; an
  excess fails with `LimitId::Field(Depth)`, the amount `Required(level)`, no
  scope, and the span of the token that opens the level (an opening bracket,
  unary `-`, `^`, binary operator, `=` or comparison operator, and the whole
  source for level 1). So a chain of any length, such as `1+2+...+2048`, has
  depth 2; a tower `2^3^4` has depth 3; `sin(cos(x))` has depth 3;
  `and(x > 0, y > 0, z > 0)` has depth 3; in `set_input`, every `(` opens one
  level deeper, so `reals()`, `union()` and `Icc(0, 1)` have depth 2 while
  `union(Icc(0, 1))` has depth 3; in `scope_input`, no token opens a level, so
  a scope has depth 1, whatever the number of its facts and of the properties
  that `&` joins; `field(x, 0)` has depth 2 and
  `field_element(field(x, 0), a)` has depth 3; in `literal_input`, the opening
  bracket of a collection opens one level, that of its elements and values,
  whatever their number, and a key opens none, so `[]`, `[1, 2, 3]` and
  `{-1: 2}` have depth 2 and `[[1]]` has depth 3; and 127 nested parentheses
  around a number have depth 128, while 128 fail under the default `max_depth`
  of 128 at their 128th `(`.

  In [programs and user functions](#programs-and-user-functions), these tokens
  open a level as well: the `{` of a block, the `(` of a call form or a
  command, that of a call `f(a, b)` of a user function, as of every call, and
  the `=` of a `let` or of an immediate function, as every binding `=` does. So
  one level deeper than what holds them are the statements of a block, the
  arguments of a call form or a call, the operands of a command, the value of
  a `let` and the expression of an immediate function. Each `;` resets the
  level to that of the statements, and each `,` to that of the arguments.
  Nothing else that programs add opens a level: a statement, the value of a
  `return`, the source of a `for` and the condition of an `if` are read at the
  level of the statement, and the parentheses around parameters, a word, `:=`
  and the words of programs open none. The statements of a block after `:=`,
  `do`, `then` or `else` are therefore one level deeper than the statement that
  holds it, by the `{` alone. So `{ 1 }` and `{ return x }` have depth 2,
  `{ let x = 1 }`, `{ call f(1, x) }` and `{ for x in l do { 1 } }` depth 3,
  and `{ run col-len(run iter-collect(s)) }` depth 4. The number of statements
  adds no level, but a statement may open levels of its own: a block of 1,000
  statements `1` has depth 2, as a list of 1,000 numbers has, and a block of
  1,000 statements `let x = 1` depth 3. 127 blocks, each but the innermost with
  a `for` over the next, have depth 128.
- **Syntax nodes.** The syntax nodes are: numbers, named constants (`pi`,
  `i`), `undefined`, symbols, truth literals, unary minus signs, powers,
  binary arithmetic operators `+`, `-`, `*` and `/`, calls (registered
  functions, special forms, predicates and connectives), variable slots of
  `derivative`, binding identifiers and `=` signs (in `binding_input` and
  `substitute`), comparisons, the properties of scope facts (one node for each
  property in `scope_input`, with its name and its `!`, so that
  `x: real&!integer, y: zero` has three), set and interval constructors
  (`reals()`, `union(...)`,
  and each interval call in `set_input`), and `field(...)` and
  `field_element(...)` constructors in `field_input` and `element_input`, and,
  in `literal_input`, truth values, strings, collections, the keys of records
  and maps, and their entries `key: value`, so that a key, with the `-` of a
  negative integer, is one node and an entry one more than its key and its
  value. In [programs and user functions](#programs-and-user-functions),
  statements, function definitions, call forms, commands, calls of user
  functions, parameters and the words of commands are one node each; a
  definition in a block is one node, and no statement besides. A block, the
  word `program`, the names after `let`, `for`, `fn` and `call`, and the word
  `run` with the name of its command add none, so `{ let x = 1; return x + 2 }`
  and `fn f(x, y) = x + y` have six nodes each, `{ run col-field(r, then) }`
  four and `{ fn g(x) = x^2; call g(3) }` eight. Parentheses add none, so
  `((x))` has one node, `-x` two, `Icc(0, 1)` three, `union(Icc(0, 1))` four,
  `field(x, 0)` three, `field_element(field(x, 0), a)` five, `[1, "a", [2, 3]]`
  six, `{a: 1}` four, and `1+1+1+1` seven. When a node is complete, the count
  of syntax nodes so far, this one included, is checked with
  `check_storage(Storage::new(count, 0), LimitScope::Value)`: a syntax node
  costs one node and no logical bytes, as the bytes of the source are bounded
  by `max_input_bytes`. Open frames and reserved temporaries count as well.
  An excess fails with `LimitId::Field(Nodes)`, the scope `Value` and the
  span of the node. The tree is not retained against the limits after the
  check; the terms and scopes that the builder makes are checked by the term
  core and assumption system, node by node, and the value of a literal by the
  builder, element by element.
- **Depth of a compiled unit.** In [compiling](#compiling), the depth of a node
  is the number of expressions, literals, conditions, call forms, commands,
  blocks and functions around it, itself included. A program, a statement, a
  parameter and the word of a command add nothing: they are at the depth of what
  holds them, and a program around its block at depth 0. Every operation, every
  call and every collection is a level above its operands, arguments and
  elements, a chain one level whatever its length, and parentheses are none. So
  `1+2+...+2048` has depth 2, `{ 1 }` depth 2, `fn f(x) = x + 1` depth 3,
  `{ run col-len(run iter-collect(s)) }` depth 4, and 127 blocks, each but the
  innermost with a `for` over the next, around a number depth 128. The depth of
  a node is checked with `check(Depth, depth)`. An excess fails with
  `LimitId::Field(Depth)`, the amount `Required(depth)`, no scope and the span
  of the node, which is the first one in the order of compiling that is too
  deep: `{ x^2*3 + 1 }` fails under `max_depth` 4 at `x`, whose depth is 5.
- **Nodes of a compiled unit.** One node each are: a number, a named constant,
  `undefined`, a symbol, a truth value, a string, a collection, a unary minus, a
  power, a chain of `+` and `-` or of `*` and `/`, a call of any function or
  special form, a connective, a predicate, a comparison, a call form, a command,
  a statement, a block, a function, a parameter, the word of a command, and a
  program, besides its block. A function in a block is one node, and no
  statement besides. The operators of a chain, the keys of records and maps, and
  the names of variables, bindings, functions and commands add none. So
  `1+1+1+1` has five nodes, `fn f(x, y) = x + y` six,
  `{ let x = 1; return x + 2 }` eight, `{ run col-field(r, then) }` six and
  `{ fn g(x) = x^2; call g(3) }` ten. At each node, the count of nodes so far,
  this one included, is checked as that of the syntax nodes is, with
  `check_storage(Storage::new(count, 0), LimitScope::Value)`, and an excess
  fails with `LimitId::Field(Nodes)`, the scope `Value` and the span of the
  node. The syntax nodes do not count in it: `max_nodes` bounds each of the two
  counts alone.

The depth and the nodes of a unit are not those of its syntax, and either can be
the greater. `1^2*3 + 1` has the syntax depth 2 and as a unit the depth 4, while
`((x))` has the syntax depth 3 and the depth 1; `{ 1 }` has two syntax nodes and
four nodes, while `1+1+1+1` has seven and five. An input that the reading admits
can therefore fail in compiling, under the default limits as well: `parse`
evaluates 64 nestings of `(`...`*2 + 1)` around `1`, whose syntax depth is 66,
and `parse_with_calls` rejects them at the innermost `1`, whose depth is 129.

The term core, assumption system, `evaluate_algebraic_term`, `RealSet`,
`PolynomialRing::expand`, `number_field_from_polynomial`, and
`FieldElement::from_term` check the depth and storage cost of every term,
scope, algebraic endpoint, real set, number field, and field element that the
builder makes against the same `max_depth`, `max_nodes` and
`max_storage_bytes`, with their own measures. A term can be
deeper than its syntax: `x/y + 1` has the syntax depth 2, and its product
$x y^{-1}$ the depth 3. For a term in a literal, the builder checks the
containers around it and the depth of the term together, as
[the values of literals](#the-values-of-literals) state: `[x/y]` has the syntax
depth 3 and needs a `max_depth` of 4. Depth tests therefore set `max_depth` to
at least the depth that they test, as
[convention 15](../../conventions/public-api.md#15-depth) asks. A term can have
more nodes than its syntax too: `[x/y]` has four syntax nodes, and its value
needs a `max_nodes` of 5. The syntax depth, the syntax nodes, and the depth and
the nodes of a compiled unit do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
the parser states how it counts levels and nodes only in its documentation,
and the amount of its error names no measure.

### Charges

Every step is charged to the context. The amounts depend only on the input,
never on the limits or the remaining work, so the same input charges the
same work under every limits that admit it.

| Step | Charge |
| --- | --- |
| The checks of the input bytes, of a level and of a node count | none |
| A token, the name of a command among them | 1 per byte from the end of the previous token to the end of this one, its leading whitespace included (so two-byte tokens `==`, `!=`, `<=`, `>=` charge leading whitespace plus 2); the end of the input 1 more; charged after the token is scanned and before it is used |
| A number literal, and the digits of an integer key | as `Rational::literal_at`: the check of 4 bits per digit against `max_integer_bits`, then 1 per digit; nothing when the text does not have the form that its place asks for |
| A syntax node (reading) | 1, after its node check |
| Checking `substitute` binding uniqueness | 1 per binding when `)` closes `substitute`, at the binding variable's span |
| Looking at the bytes after `call` and `run`, looking up a name in the table of user functions or in the list of commands, hiding a function behind a local name, and comparing the names of parameters | none: the bytes of a name are charged with its token |
| Comparing a key of a record or map literal with the keys before it | 1, and 1 per byte of a name or of the text that a string stands for, after the node of the key and at its span, before the key is compared; the key meets a number of keys that grows with the logarithm of their count, and these comparisons are not charged one by one |
| Building a syntax node | 1, before the term core, assumption system, real-set, or number-field constructor is called for it: a `-` or a `/` when its operand is negated or inverted, a `+` or a `*` when the chain takes its operand, a leaf or composite node when evaluated (unselected branches of a reduced `piecewise` are skipped without charge), a top-level binding after its value is built, each property of a scope fact before `Assumptions::with`, `reals()` or empty `union()` before `RealSet::reals`/`RealSet::empty`, each interval constructor before `RealSet::interval`, non-empty `union(...)` after folding its intervals, `field(p, k)` before `number_field_from_polynomial`, and `field_element(field(p, k), e)` before `FieldElement::from_term`; and a truth value, a string, a collection or a call of a user function that a term reaches before it fails, as `undefined` |
| Taking a key of a record or map into the value of a literal | 1, and 1 per logical byte of the key, after the check of the bytes |
| Taking an element into the value of a literal | 1, and 1 per node and per logical byte of its part of the [storage cost](../value/contract.md#storage-cost-formulas), after the check of both: the whole cost of a term, a truth value or a string, and the one node and 8 bytes of a container without its keys and elements. A term has the charges of building it before, and a term and a truth value those of `Value::from_term` and `Value::from_truth` after |
| Closing a container of a literal | 1; and for a record or a map of $n$ entries the charges of ordering its keys as its checked constructor has them, the comparison of each key with the next one, and $n$ for moving the entries into their order |
| Finishing the value of a literal | the charges of the checked constructor of its kind, which walks the whole value once; none for a term and a truth value |
| A node of a compiled unit | 1, after its depth and the count of nodes are checked; a name or a string that it takes over is charged as a token alone |
| The terms, scopes, real sets, number fields, and values | the charges of the constructors of the term core, `Assumptions::with`, `evaluate_algebraic_term`, `RealSet::reals`, `RealSet::empty`, `RealSet::interval`, `RealSet::union`, `PolynomialRing::expand`, `number_field_from_polynomial`, `FieldElement::from_term`, and `Value` |

The extensions of the grammar change no charge of a release 0.1 expression: `x`
charges 6, `12` charges 8, `1.5` charges 9, and ` x + y ` charges 35 (8 for its
7 bytes and end, 6 for its 3 syntax nodes, 4 for the two symbols and 17 for
their sum). A node that its node check rejects is not charged, so `x` under
`max_nodes` 0 charges 2, for its token and the end of the input; neither is a
character that starts no token (including `&` and a bare `!` in every mode but
`LexMode::Scope`, and `:` in `LexMode::Core`), nor a malformed string literal,
nor the whitespace before either. Every other token is charged
when it is read, before it is used, even when a check then rejects it: the
token that opens a level beyond `max_depth`, an unknown call head and its
`(`, a literal that its form or `max_integer_bits` rejects, and a number with
a point where the key of a map stands. The last two are not charged their
digits, so `map(1.5: 0)` charges 7, for its first three tokens. A reserved
name in a symbol-name slot charges only its own token, and so do a built-in
name where a user function is defined or a `call` names one, the second of two
equal parameters, and the name of a command that a program may not run: each
fails before the token after it is read.

With `f` of two parameters and `c` of none in the table, reading
`f(x, 1) + c()` charges 20: 14 for its 13 bytes and its end, 1 for its digit
and 5 for its syntax nodes. Reading `fn f(x, y) := { let z = x + y; return z }`
charges 51: 42 for its 41 bytes and its end, and 9 for its nodes. Compiling
charges one unit for each node of the unit, 5 for the first input and 10 for the
second, so `parse_with_calls` charges 25 and `parse_user_function` 61. A look-up
in the table compares the name with a number of names that grows with the
logarithm of their count.

`parse_scope` charges 25 for `x: real&!integer`: 17 for its 16 bytes and its
end, 2 for its two nodes, and for each of its two properties 1 for building it
and 2 in `Assumptions::with`, whose charge has the name in it. In
`LexMode::Scope`, a `!` or an `&` out of place is charged as every token is,
before it fails: an input of two spaces and a `!` charges 3.

### Spans

Every error of the parser carries a span: a half-open range of byte offsets
into the source, on character boundaries. These spans do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions),
as the [errors](../errors/contract.md#interface) state for `Span`: only the
documentation says that they count bytes from 0 and exclude their end, and a
span does not name its unit.

| Error | Span |
| --- | --- |
| The input is longer than `max_input_bytes` | the whole source |
| A character that starts no token (incl. `&` and a bare `!` in every mode but `LexMode::Scope`, or `:` in `LexMode::Core`) | the whole character |
| A malformed number literal | its first character outside the form `1` or `1.5`, or an empty span at its end when a digit is missing after the point |
| A literal, or an integer key, beyond `max_integer_bits` | the whole literal, or the digits of the key without its `-` |
| A string literal without its closing quote | from the opening quote to the end of the source |
| A control character in a string literal | the character |
| A malformed escape in a string literal | from its `\` to the end of the first character that it does not admit, as `\q`; only `\u` when no `{` follows it; `\u{}` whole; up to the seventh digit when there are more than six; whole when its digits name no Unicode scalar value; and to the end of the source when the source ends after `\u{` and its digits |
| A missing operand, condition, binding, scope fact, property of a scope fact or statement | the token found instead, as the second `!` in `x: !!real` and the second `&` in `x: real&&positive`, or the empty span at the end of the input, as in `x: real&` |
| In a scope, a token other than `:` after the name of a symbol, or other than `&` and `,` after a property | that token, as the second `:` in `x: real: positive`, or, for a missing `:`, the empty span at the end of the input |
| In a program, a user function or a call form, another token in the place of a word (`fn`, `call`, `in`, `do`, `then`, `else`), of the `{` of a block, of the `(` after a name, of the `=` of a `let`, of the `=` or `:=` of a definition, or of a name | that token, as the `:=` in `{ let a := 1 }`, or the empty span at the end of the input |
| In a program, a user function or a call form, a token that neither continues nor ends a complete statement, value, parameter, argument or operand, or that follows the complete input | that token, as the `,` in `{ 1, 2 }` and the `2` after the `}` in `{ 1 } 2`, or the empty span at the end of the input, as in `{ 1` |
| An operand after an operand, without an operator | the first token of the second operand |
| A `)` without its `(` | the `)` |
| A `(` or call without its `)` | the empty span at the end of the input |
| An unknown call head (value or condition position), with a table also a name that it does not hold or that a local name hides, invalid `is_*` predicate head, unknown set/interval head, or non-interval head inside `union(...)` | the head identifier alone (not including `(`) |
| An unexpected token after `reals(` | that token, or the empty span at the end of the input if unclosed |
| An empty argument list where the call needs an argument, `sin()` or `Icc()`, or wrong argument count on a known call, that of a user function among them, or interval constructor | the whole call from the start of the head to the end of `)` |
| A wrong number of arguments of a call form or of operands of a command | from the start of the name after `call` or `run` to the end of `)` |
| A name after `run` of no command that a program may run | the name |
| In the place of a word of a command, a token that is no word that it takes, or after the word a token other than `,` and `)` | that token: the string in `run col-field(r, "x")`, and the `+` in `run col-field(r, a + b)`, where `a` is the word |
| A trailing comma, but for that of the tuple `(e,)`, in a call, `union(...)`, scope, literal, call form, command or list of parameters | the closing bracket, or the empty span at the end (in a scope) |
| A statement after a `return` or an `if` in the same block | the `;` before it |
| A closing bracket other than the one that the open collection or call needs | the bracket |
| A token that starts no key of its record or map literal, a number with a point among them, or that follows a key in place of its `:` | the token; after the `-` of an integer key, the token after the `-` |
| A key that a record or map literal has already | the second key, with its sign |
| A duplicate binding variable in `substitute` | the duplicate variable identifier |
| A reserved name (`pi`, `i`, `undefined`) in a symbol-name slot (`derivative` variable, binding name, scope symbol; the name of a function, a parameter, a `let`, a `for` or a call form) | the name |
| Another built-in name as that of a function that is defined or that `call` names | the name |
| A parameter with the name of its function or of an earlier parameter | the parameter |
| An unknown property name in `scope_input` | the property identifier, without a `!` before it |
| A second comparison operator (`0 < x < 1`) or unexpected token after a condition | the unexpected token |
| A level beyond `max_depth` | the token that opens the level, or the whole source for level 1 |
| A syntax node beyond `max_nodes` | the node |
| A node of a compiled unit that is deeper than `max_depth` or beyond `max_nodes` | the node, and for a program its block |
| A request failure of a charge | the token or the node that charged, and for a compiled program its block |
| An evaluated `undefined` | `undefined` (without enclosing parentheses) |
| A truth value, string, collection or call of a user function that a term reaches, and a failure of its charge | the literal or the call (without enclosing parentheses) |
| A term in a literal that, with the containers around it, is deeper than `max_depth` | the term (without enclosing parentheses) |
| The cost of a literal beyond `max_nodes` or `max_storage_bytes` at a key, or a failure of the charge of that key | the key, with its sign |
| The same at an element of a list or a tuple, or at the whole literal | the element (without enclosing parentheses) |
| The same at the value of an entry of a record or a map | the entry, from its key to the end of its value |
| A failure of a charge for closing a container of a literal | the container |
| A failure of the checked constructor that finishes the value of a literal | the whole source |
| An exponent that is not an integer, or beyond `max_exponent` | the exponent, with its parentheses |
| A negation of the operand of a subtraction, or the power $-1$ of a divisor, that fails | the operation: from the start of the chain to the end of that operand |
| An endpoint evaluation error from `evaluate_algebraic_term` in `parse_real_set` | the endpoint expression, with its parentheses |
| `InvalidInterval` from `RealSet::interval` in `parse_real_set` | the interval constructor call |
| A polynomial-validation or expansion error in `parse_number_field` / `parse_field_element` | the polynomial expression, with its parentheses |
| An embedding-index validation error in `parse_number_field` / `parse_field_element` | the index expression, with its parentheses |
| An irreducibility or embedding-range error from `number_field_from_polynomial` | the `field(...)` constructor call |
| A reduction or symbol error from `FieldElement::from_term` in `parse_field_element` | the element expression, with its parentheses |
| Properties of a symbol in `scope_input` that contradict each other | from the start of the name in the fact to the end of the first property that leaves nothing: `x: real&!real` in `x: real&!real&positive`, `x: !real` in `x: real, x: !real`, and the whole of `x: !complex` |
| Any other error of the term core, assumption system, real sets, or number fields | the syntax node, scope fact up to its property, interval call, set call, `field` call, or `field_element` call whose construction failed |

The span of a node does not include the parentheses around it: a number,
constant, `undefined`, truth literal or identifier is its token, a unary
minus runs from its sign to the end of its operand, a power from the start of
its base to the end of its exponent, a chain from the start of its first
operand to the end of its last, a call from the start of its head to the end
of its `)`, a comparison from the start of its left operand to the end of its
right operand, a binding from the start of its name to the end of its value,
a truth value or a string is its token, with the quotes, a collection runs
from its opening bracket or the start of its head to the end of its closing
bracket, an entry from the start of its key to the end of its value,
and a property of a scope fact from the start of the symbol of the fact to the
end of the property, with the properties before it in the fact. A statement, a
function definition, a call form and a command run from the start
of their first token, the word `call` or `run` of a form, to the end of their
last one, a parameter and the word of a command are their token, and a block
runs from its `{` to the end of its `}`. An operand in parentheses includes
them in its enclosing operation's span, so the division in `0*(1/0)` is at
bytes 3 to 6, and the one in `(1)/0` at bytes 0 to 5; and so does a statement
with the parentheses around its value, so the one in `{ return (x) }` is at
bytes 2 to 12. A node of a compiled unit has the span of its syntax node, but
for a program: it has that of its block, without the word `program`. Errors of
the term core, assumption system,
`evaluate_algebraic_term`, `RealSet`, `PolynomialRing::expand`,
`number_field_from_polynomial`, and `FieldElement::from_term` and of the
constructors of `Value` carry no span; the builder gives each of them the
span of its node, property, endpoint expression, interval call, set call,
polynomial or index expression, `field` call, element expression,
`field_element` call, or element, entry, container or source of a literal
through `Error::with_default_span`, which keeps any span already set.

### Errors

The parser returns a value or a compiled unit, or one of these errors, and no
other kind. The entry points that take a table build no term and no value, so
they return fewer of them: `Syntax`, `Unsupported` and `InvalidBinding` faults,
the `ResourceLimit` of `max_input_bytes`, `max_depth`, `max_nodes`,
`max_integer_bits` and `max_work`, the request failures and `Fault(Internal)`.
Of these four, `parse_with_calls` returns no `InvalidBinding`, and `parse_call`
only that of a repeated key.

- `Fault(Syntax)` for input outside the grammar, including unknown call heads,
  empty argument lists where a call needs an argument, arity mismatches,
  trailing commas other than that of the tuple `(e,)`, duplicate bindings in
  `substitute`, invalid `is_*` predicates, missing and unknown properties and a
  second `!` in a scope, parenthesized conditions and chained comparisons, and,
  in programs, user
  functions and call forms, a token, a word or a statement out of place, a
  statement after a `return` or an `if`, a call `f(a, b)` of a user function
  that the table does not hold or a local name hides, a wrong number of
  arguments or operands, a word that a command does not take, and a call form
  of a built-in name, unless that is reserved;
- `Fault(Unsupported)` for a reserved name (`pi`, `i`, `undefined`) in a
  symbol-name slot (`derivative` variable, binding name or scope symbol; and in
  programs, user functions and call forms the name of a function, a parameter,
  a `let`, a `for` or a call form), for a command that a program may not run,
  and when a term reaches a truth value, a string or a collection, in
  `parse_literal`, or a call of a user function, which no entry point that
  builds terms reads: none of them is an operand or an argument of a term;
- `Fault(InvalidBinding)` for a key that the same record or map literal has
  already, for the definition of a function under a built-in name that is not
  reserved, and for a parameter with the name of its function or of an earlier
  parameter;
- `Fault(OutsideDomain)` when `undefined` is evaluated, for an exact argument
  outside a registered function's domain, for a non-integer or negative
  `derivative` order, for a `root(p, k)` or `croot(p, k)` literal when the
  canonical term of its first argument has no free symbol, or has one and is
  no polynomial of positive degree with rational coefficients, or when its
  index is negative, non-integer, non-numeric or out of range for the real or
  complex roots of `p`, in `parse_real_set` when the canonical term of an
  endpoint expression contains a non-algebraic constant, unsupported call or
  out-of-domain radical, or in `parse_number_field` / `parse_field_element`
  when `p` is constant, multivariate, reducible or has repeated factors, `k` is
  negative, non-integer, non-numeric or `>= deg(p)`, or the canonical term of
  `e` contains a constant, condition or call;
- `Fault(NotPolynomial)` in `parse_number_field` and `parse_field_element` when
  the defining expression `p` is not a univariate rational polynomial (no other
  entry point returns `Fault(NotPolynomial)`);
- `Fault(UnknownSymbol)` for a `root(p, k)` or `croot(p, k)` literal when the
  canonical term of its first argument has more than one free symbol, whether
  it is a polynomial or not, in `parse_real_set` when the canonical term of an
  endpoint expression contains a free symbol, or in `parse_field_element` when
  the canonical term of `e` contains any free symbol other than `a`;
- `Fault(InvalidInterval)` in `parse_real_set` when a finite interval has
  `lower > upper`;
- `Fault(ContradictoryAssumptions)` in `parse_scope` when no number has all the
  properties that the scope gives a symbol, in one fact or in several, as in
  `x: real&!real`, `x: positive, x: negative` and `x: !complex`;
- `Fault(NonIntegerExponent)` for a power exponent that is not an integer
  constant;
- `Fault(DivisionByZero)` for a division by zero and a negative power of zero
  or of a product with the coefficient 0, from the strict evaluation of the
  term core;
- `ResourceLimit` naming `max_input_bytes`, `max_depth` or `max_nodes` from
  the parser, `max_integer_bits` from a literal, the term core,
  `evaluate_algebraic_term`, `RealSet`, `PolynomialRing::expand`,
  `number_field_from_polynomial`, `FieldElement::from_term`, or polynomial
  expansion, root isolation and factoring in `root(p, k)` or `croot(p, k)`,
  `max_exponent` from an exponent, `rootn` degree, `derivative` order, `root`,
  `croot`, or `field` index (capped at `u32::MAX`, matching
  `RealAlgebraic::from_root`, `ComplexAlgebraic::from_root`, and
  `number_field_from_polynomial`), the degree of a polynomial in the expansion,
  root isolation or factoring of `root(p, k)`, `croot(p, k)`, or `field(p, k)`,
  `evaluate_algebraic_term`, or the term core, `max_nodes`, `max_storage_bytes`
  or `max_depth` from the term core, assumption system,
  `evaluate_algebraic_term`, `RealSet`, `PolynomialRing::expand`,
  `number_field_from_polynomial`, `FieldElement::from_term`, or root isolation
  and factoring in `root(p, k)` or `croot(p, k)` (which may report
  `LimitScope::Temporary` or `LimitScope::Frame`), the same three in
  `parse_literal` for the value of the literal, `max_nodes` and
  `max_storage_bytes` with the scope `Value`, `max_frames` from a greatest
  common divisor of polynomials, which opens one frame at a time, when
  `root(p, k)`, `croot(p, k)`, `evaluate_algebraic_term` or
  `number_field_from_polynomial` isolates the roots of a polynomial of degree 2
  or more or factors it, and `max_work`;
- `Cancelled` and `DeadlineExceeded`, the request failures of the charges;
- `Fault(Internal)`, only when an internal invariant is broken.

The parser never panics
([convention 12](../../conventions/public-api.md#12-no-panic)).

**Order of failures.** When an input breaks more than one rule, the parser
reports the first failure in reading order. It checks the input bytes, then
level 1, then reads tokens one at a time, each only when it needs it, and
checks a level or a syntax node at the step that opens the level or completes
the node, as [limits and their measures](#limits-and-their-measures) state;
every failure of reading comes before any term, scope or value is built and
before any node is compiled. So `parse_with_calls` fails on `1^2*3 + 1 $` under
`max_depth` 3 with `Syntax` at `$`, and not for the depth of the first `1` in
the unit. [Building a literal](#the-values-of-literals) and
[compiling](#compiling) have orders of their own, stated there. Where two rules
apply to the same text, reading order decides:

- Every syntax error, unknown call head, arity mismatch, duplicate binding,
  reserved symbol-slot name and parser limit fails during reading before any
  building-stage domain, division-by-zero, exponent or contradiction error:
  `rootn(x, 0) + foo(y)` fails with `Syntax` at `foo`, and
  `x: positive, x: negative, y: invalid` fails with `Syntax` at `invalid`, and
  `x: real&!real, bad!` with `Syntax` at the last `!`.
  Like argument counts, duplicate binding names in `substitute` are checked
  when `)` closes the call, so reading errors inside earlier tokens of the
  call are reported before duplicate-binding detection.
- In a symbol-name slot (`derivative` variable, binding name, scope symbol),
  a reserved name fails with `Unsupported` as soon as it is read, before the
  token after it: `derivative(x, pi$)` fails with `Unsupported` at `pi`. In
  programs and user functions, every name that its place refuses fails as
  early: that of a function, a parameter, a `let` or a `for`, the name after
  `call`, and the name of a command. Under `max_depth` 2, `{ run eval(x) }`
  fails with `Unsupported` at `eval` and `{ call sin(1) }` with `Syntax` at
  `sin`, not at their `(`.
- An identifier in value position first reads the token after it to detect a
  call, and only then checks its call head or completes its leaf node: `x(`,
  where `x` is no user function, fails with `Syntax` at `x` even under
  `max_nodes` 0, `pi(x)` fails with `Syntax` at `pi`, `x$` under `max_nodes` 0
  fails with `Syntax` at `$`, while `1$` under `max_nodes` 0 fails with
  `max_nodes` at `1`.
- In condition position, two-token lookahead decides before building:
  `true == x` parses `true` as a truth literal and fails with `Syntax` at
  `==`; `is_foo(x)` fails with `Syntax` at `is_foo`, unless that is a user
  function; `not == 1` parses `not` as a symbol on the left of a comparison.
- A token that starts an operand right after a complete operand fails at
  once with `Syntax` and the span of that token: `1 pi`, `1 f(x)` and `1 2x`
  fail at `pi`, `f` and `2x`. So do `=`, `:`, `:=` and `;`, which neither
  continue nor end an operand, before the operation that the operand belongs
  to is a node; a `,`, a closing bracket, a comparison operator or the end of
  the input completes that operation first, even where it is out of place. In
  `literal_input` under `max_nodes` 1, `[-1;` fails with `Syntax` at `;`, and
  `[-1)`, `[-1 == 2]` and `[-1` fail with `max_nodes` at `-1`. In a program,
  three tokens end an operand, as a closing bracket does, where the innermost
  open construct [awaits](#words-of-programs) them: a `;` the value of a
  statement or the body of an immediate function in a block, `do` the source of
  a `for`, and `then` the condition of an `if`. Anywhere else they fail like
  the others: `{ [1; 2] }` at `;`, and `{ 1 do 2 }` at `do`.
- In a program, a call form, a command, a parameter and a word are complete at
  their last token, and a `for`, an `if` and a delayed function at the `}` of
  their last block: each is checked and charged as a node there, before the
  next token is read. Every other statement and an immediate function end with
  a value, and are complete at the token after it, which is checked first. So
  under `max_nodes` 1, `{ call f(1) $` fails with `max_nodes` at the call form,
  and `{ let x = 1, 2 }` with `Syntax` at `,`.
- The node of a `return` or an `if` is checked before the `;` that no statement
  may follow: `{ return 1; 2 }` fails under `max_nodes` 1 at `return 1`, and
  otherwise with `Syntax` at `;`.
- The operands of a command are checked one after another as they are read, and
  their number, like that of the arguments of a call, at the `)`:
  `{ run precision(8, closest, 1) }` fails at `closest`.

### Traversal and stack

- **No native recursion.** The lexer reads one token per call with loops over
  the bytes and, in a string literal, the characters of the source; the parser
  is one loop over its steps, with all open constructs (parentheses, unary
  minus signs, powers, chains, calls, bindings, comparisons, collection
  literals, and the blocks, statements, function definitions, call forms and
  commands of programs) on an explicit stack on the heap whose frames hold
  copied scalars and owned data, and borrow nothing from the input; scope
  reading is one loop over facts, with one over the properties of a fact in it;
  the builder is one loop over an explicit heap stack of build steps (with
  postorder child-index validation `child < parent`); the builder of the values
  of literals is one loop over a heap stack of the open containers; and the
  compiler is one loop over a heap stack of its steps. No function of the component calls itself, directly or
  through another.
- **Drop.** The syntax tree is a flat vector with indices, the tree of a
  program two of them, and the scope fact list and a compiled unit a flat
  vector, so dropping them does not recurse, terms are dropped by the iterative
  drop of the term core, and a value that is built in part by the iterative
  drop of the collection values.
- **Depth.** The native stack use of the parser therefore does not grow with
  the nesting of the input: 20,000 nested parentheses parse on a stack of
  2 MiB, and so do an input that builds a term of depth 20,001, a list nested
  100,000 deep, and 20,000 nested blocks or call forms, which are compiled there
  as well. The parser frame stack, the builder step stack, the stack of open
  containers and the stack of the compiler live on the heap and grow at most
  linearly with the size of the input.

## Collection and string literals

The start symbol `literal_input` reads an expression whose operands may also
be the literals of values that are no terms: truth values, strings, lists,
tuples, records and maps. The parser reads it into the same syntax tree as an
expression, the builder builds the terms in it, and `parse_literal` returns the
[value](../value/contract.md) of the literal.

### Grammar of literals

The 18 productions of literals use `number`, `identifier` and `digit` of
[the input syntax](../../semantics.md#grammar):

```text
literal_input   = lit_expr ;
lit_expr        = lit_term , { ( "+" | "-" ) , lit_term } ;
lit_term        = lit_unary , { ( "*" | "/" ) , lit_unary } ;
lit_unary       = "-" , lit_unary | lit_power ;
lit_power       = lit_primary , [ "^" , lit_unary ] ;
lit_primary     = number | string_lit | truth_lit
                | list_lit | tuple_lit | record_lit | map_lit
                | lit_call | identifier | "(" , lit_expr , ")" ;
lit_call        = identifier , "(" , [ lit_expr , { "," , lit_expr } ] , ")" ;
truth_lit       = "true" | "false" ;
integer_lit     = digit , { digit } ;
string_lit      = ? double-quoted UTF-8 string token with fixed escape set ? ;
list_lit        = "[" , [ lit_expr , { "," , lit_expr } ] , "]"
                | "list" , "(" , [ lit_expr , { "," , lit_expr } ] , ")" ;
tuple_lit       = "(" , ")"
                | "(" , lit_expr , "," , [ lit_expr , { "," , lit_expr } ] , ")"
                | "tuple" , "(" , [ lit_expr , { "," , lit_expr } ] , ")" ;
record_lit      = "{" , record_entry , { "," , record_entry } , "}"
                | "record" , "(" , [ record_entry , { "," , record_entry } ] , ")" ;
record_entry    = record_key , ":" , lit_expr ;
record_key      = identifier ;
map_lit         = "{" , "}"
                | "{" , map_entry , { "," , map_entry } , "}"
                | "map" , "(" , [ map_entry , { "," , map_entry } ] , ")" ;
map_entry       = map_key , ":" , lit_expr ;
map_key         = truth_lit | [ "-" ] , integer_lit | string_lit ;
```

- **As in `input`.** Operators, their precedence and associativity, numbers,
  names and constants are read as in `input`. An input that `input` accepts
  gives the same tree with the same charges, unless an operand of it is named
  `true` or `false`: such an operand is a truth value here and a symbol there.
  `unknown` has no literal and is a symbol.
- **Calls.** A name before `(` is, in this order, a registered function, a
  special form, `root` or `croot`, and one of the constructors `list`,
  `tuple`, `record` and `map`; any other fails with `Syntax` at the name,
  unless it is a [user function](#calls-of-user-functions) of a program or of
  the table that `read_literal_tree` is given. A constructor's name that no
  `(` follows is a symbol. The production `lit_call` writes every argument as
  an expression, but the special forms keep the roles of their arguments from
  `input`: the first argument of `piecewise` is a condition, the second of
  `derivative` a variable, and those of `substitute` from the second on are
  bindings. Every operand in them may be a literal, as in
  `piecewise([1] == [1], 1, 2)` and `substitute(x, x = "a")`. At the start of
  a condition, `true` and `false` are its truth literals, as in
  `condition_input`, so `piecewise(true == x, 1, 2)` fails at `==`.
- **Parentheses.** `(e)` groups `e`, whatever `e` is, `()` is the empty tuple
  and `(e,)` the tuple of one element.
- **Braces.** `{}` is the empty map, and the empty record is `record()`. The
  first key between braces decides the kind: a name other than `true` and
  `false` starts a record, and any other key a map. A key of the other kind
  later in the same braces fails with `Syntax`.
- **Commas.** Only the tuple `(e,)` has a trailing comma. Everywhere else, a
  comma before the closing bracket fails with `Syntax` at the bracket.
- **Keys of records.** The key of a record is any identifier, also a reserved
  name such as `pi`; between braces it is not `true` or `false`, which
  `record(...)` accepts.
- **Keys of maps.** The key of a map is a truth value, an integer or a string
  written as such, and no expression. An integer is its digits with at most
  one `-` in front, and whitespace may stand between them, so `01` and `1` are
  the same key, and so are `-0` and `0`; `1.0`, `--2` and `(1)` are no keys.
  The form comes before the value: a number with a point fails with `Syntax`
  whatever `max_integer_bits` is, and its digits are not charged.
- **Repeated keys.** Each key is compared with the keys before it as soon as
  it is read, before its `:`, by the value that it stands for: `"a"` and
  `"\u{61}"` are the same key, and `1`, `"1"` and `true` are three keys. A
  repeated key fails with `Fault(InvalidBinding)`. The tree keeps the entries
  in the order of the source; the value model
  [orders the keys](../value/contract.md#map-key-total-order-mapkey) of a
  value.

The [limits](#limits-and-their-measures), the [charges](#charges) and the
[spans](#spans) of literals are in the tables and lists of the parser, and an
input that breaks more than one rule fails with the first failure in reading
order, as [errors](#errors) state. Every failure of
reading, a malformed string and a repeated key among them, comes before any
element is built.

### String literals

A string literal is the token between two `"`, so nothing in it is read as
syntax, neither a bracket nor a `;` or `|`. Its characters stand for
themselves, without normalization, except these:

- A control character (`char::is_control`) fails with `Syntax`; it is written
  as an escape.
- The escapes are `\"`, `\\`, `\n`, `\r`, `\t` and `\u{H}`, where `H` is one
  to six hexadecimal digits, in either case, of a Unicode scalar value. Any
  other escape fails with `Syntax`, among them `\0`, `\x41`, `\u41`, `\u{}`,
  `\u{d800}` and `\u{110000}`.
- A string without its closing quote fails with `Syntax`, and so does one
  that ends after a `\`; a malformed character or escape in it is reported
  first.

The lexer checks the whole token before it charges its bytes, quotes and
escapes included, so a malformed string charges nothing.

### Terms in literals

`SyntaxTerms`, crate-internal, holds the tree of an input and builds the term
of one node by its index. The term of an element or of the value of an entry
is the term of the same text as the whole input of `parse`, with the same
charges of building and the same errors at their places in the source, unless
an operand in it is named `true` or `false`: `parse` reads such an operand as
a symbol, so `true + 1` has a term there, while here it is a truth value. A
truth value, a string or a collection that is itself an element is given out
as it was read, without a charge, unless a term stands
[in its place](#terms-in-the-place-of-syntax-nodes). Each node is given out or
built at most once.

A truth value, a string and a collection are no terms, so none of them is an
operand of an expression, an argument of a call, a side of a comparison or
the value of a binding: such an input is read, and when the term reaches the
literal, building charges one unit at it, as it does for `undefined`, and
then fails there with `Fault(Unsupported)`, as in `[1, 2] + 1`, `sin("a")`
and `2^true`. When that charge fails, its failure is the error. The builder
reaches the operands from left to right, and the literal itself before any of
its elements, so `[1/0] + 1` fails at `[1/0]` with `Unsupported`, and
`1/0 + "a"` with `DivisionByZero`. A literal in a branch that `piecewise`
does not select is not reached. The builder of
[function values](../functions/contract.md) charges and fails in the same way at
a literal or at a [call of a user function](#calls-of-user-functions), but no
operation gives it a tree with one.

### The values of literals

`parse_literal` returns a value of the kind `term` for an expression, of the
kind `truth` for `true` and `false`, of the kind `text` for a string, and of
the kinds `list`, `tuple`, `record` and `map` for the collections. In an
expression, `pi` and `i` are the named constants, and `undefined` fails when it
is evaluated. Apart from these three and from `true` and `false`, every name in
it that is no head of a call is a symbol, whatever is bound to it elsewhere.
Both ways of writing a container give the same value, with the same stored form
and the same storage cost, although they charge different work: `[1, 2]` and
`list(1, 2)`, `(1, 2)` and `tuple(1, 2)`, `{b: 1, a: 2}` and
`record(a: 2, b: 1)`, and `{1: 2}` and `map(1: 2)`. It is the value that the
[constructors](../value/contract.md#constructors-and-accessors) of the value
model give for the same elements, by these rules:

- **Order.** The elements are built from left to right, each before the
  container that holds it, and the first error ends the request:
  `[1, 1/0, undefined]` fails with `DivisionByZero` at `1/0`. The key of an
  entry is taken before its value is built.
- **Steps of an element.** A term is built first, with the errors and the
  charges of [terms in literals](#terms-in-literals), and then its depth is
  checked. Every element is then taken: its part of the storage cost is added
  to that of everything taken before it, the sum is checked with
  `check_storage` at `LimitScope::Value`, the nodes before the bytes, and the
  part is charged. A container is taken when it opens, with one node and 8
  bytes, and a key with its logical bytes.
- **Depth.** The containers around a term and the depth of the term together
  may not exceed `max_depth`: an excess fails with `LimitId::Field(Depth)`, the
  amount `Required` of the sum and no scope. A term without a container around
  it is checked in the same way. Truth values, strings and keys add no depth,
  and the syntax depth bounds the containers alone. So the depth of every value
  that `parse_literal` returns, counted by the rule of its
  [encoding](../encoding/contract.md), is at most `max_depth`: 127 lists around
  `1`, or 125 around `x/y`, have the depth 128.
- **Order of keys.** The entries of a record or a map are put into the
  [order of their keys](../value/contract.md#map-key-total-order-mapkey) when
  the container is closed.
- **One construction.** An element is built once and moved into its container,
  never copied, and only the finished form goes through a checked constructor
  of `Value`. The work therefore grows linearly with the storage cost of the
  value, whatever its nesting, beside the building of the terms and the
  ordering of the keys.
- **Failure without a partial result.** After a success and after a failure,
  `Context::retained()` is what it was before the call, and a failure returns
  the error alone.

A tree that the parser does not make, with a repeated key, a name of a record
that is no identifier, or a node that is used twice, fails with
`Fault(Internal)`.

### Examples of the productions of literals

Every production of literals has at least two positive and two negative
examples, 44 and 42 together, and each negative example names its error kind:

| Production | Positive examples | Negative examples |
| --- | --- | --- |
| `literal_input` | (1) `[1, "ok", true]`; (2) `map("k": 2)` | (1) `let x = 1` (`Syntax`: program statement in literal input); (2) `[1, 2` (`Syntax`: unclosed list) |
| `lit_expr` | (1) `1 + 2 - 3`; (2) `x + 1` | (1) `+1` (`Syntax`: unary plus rejected); (2) `1 +` (`Syntax`: missing right operand) |
| `lit_term` | (1) `2 * 3 / 4`; (2) `x * y` | (1) `2 *` (`Syntax`: missing right operand); (2) `2 * / 3` (`Syntax`: unexpected `/`) |
| `lit_unary` | (1) `-x`; (2) `--2` | (1) `-` (`Syntax`: missing operand); (2) `-(1 + )` (`Syntax`: missing operand inside parentheses) |
| `lit_power` | (1) `2^3^2`; (2) `x^-2` | (1) `2^` (`Syntax`: missing exponent); (2) `2**3` (`Syntax`: `**` operator not in grammar) |
| `lit_primary` | (1) `(1 + 2)`; (2) `"abc"`; (3) `[1, 2]` | (1) `r.field` (`Syntax`: dot field access not accepted); (2) `1 2` (`Syntax`: juxtaposition rejected) |
| `lit_call` | (1) `sin(x)`; (2) `f(1, 2)` (with `f -> 2` in `UserCallTable`) | (1) `sin()` (`Syntax`: wrong arity for registered function); (2) `nope(1)` (`Syntax`: unknown call head) |
| `truth_lit` | (1) `true`; (2) `false` | (1) `map(unknown: 1)` (`Syntax`: `unknown` is not a truth literal); (2) `map(TRUE: 1)` (`Syntax`: truth literals are lowercase) |
| `integer_lit` | (1) `0`; (2) `42` | (1) `map(1.5: 0)` (`Syntax`: fractional decimal is not an integer key); (2) `map(1_000: 0)` (`Syntax`: underscores rejected in numeric literals) |
| `string_lit` | (1) `"hello"`; (2) `"tab\there\u{1}\u{1f600}"` | (1) `"unterminated` (`Syntax`: missing closing quote); (2) `"a\qb"` (`Syntax`: unknown escape `\q`); (3) `"\u{d800}"` (`Syntax`: surrogate scalar rejected); (4) `"\0"` (`Syntax`: `\0` not in escape set) |
| `list_lit` | (1) `[]`; (2) `[1, 2, 3]`; (3) `list(1, [2, 3])` | (1) `[1, 2; 3, 4]` (`Syntax`: semicolon rejected inside list); (2) `[1, 2,]` (`Syntax`: trailing comma); (3) `list(1,)` (`Syntax`: trailing comma) |
| `tuple_lit` | (1) `()`; (2) `(1,)`; (3) `(1, 2)`; (4) `tuple(1)` | (1) `(1, 2,)` (`Syntax`: trailing comma on multi-element tuple); (2) `tuple(1,)` (`Syntax`: trailing comma in constructor) |
| `record_lit` | (1) `{a: 1, b: 2}`; (2) `record()`; (3) `record(true: 1)` | (1) `{a: 1, a: 2}` (`InvalidBinding`: duplicate record field); (2) `{a: 1, "b": 2}` (`Syntax`: mixed record and map keys); (3) `{a: 1,}` (`Syntax`: trailing comma) |
| `record_entry` | (1) `a: 1`; (2) `name: "kalyx"` | (1) `record(a = 1)` (`Syntax`: `=` instead of `:`); (2) `record(a:)` (`Syntax`: missing entry value) |
| `record_key` | (1) `alpha`; (2) `field_1` | (1) `record(1a: 1)` (`Syntax`: invalid identifier key); (2) `record("a": 1)` (`Syntax`: string key rejected in `record(...)`) |
| `map_lit` | (1) `{}`; (2) `{true: 1, -2: "a", "k": 3}`; (3) `map()`; (4) `map(1: 2)` | (1) `{0: 1, -0: 2}` (`InvalidBinding`: duplicate canonical integer key `0`); (2) `map(unknown: 1)` (`Syntax`: `unknown` rejected as map key); (3) `map(1: 2,)` (`Syntax`: trailing comma) |
| `map_entry` | (1) `"k": 1`; (2) `-1: true` | (1) `{"k" => 1}` (`Syntax`: `=>` not in grammar); (2) `{"k":}` (`Syntax`: missing entry value) |
| `map_key` | (1) `true`; (2) `-7`; (3) `"key"` | (1) `map(unknown: 1)` (`Syntax`: `unknown` rejected); (2) `map(1.5: 1)` (`Syntax`: non-integer numeric key); (3) `map(x: 1)` (`Syntax`: bare symbol key) |

The second positive example of `lit_call` needs a table of user functions, as
the [entry points with a table](#entry-points-with-a-table) take one:
`{ f(1, 2) }` is a program with a call of `f`. `parse_literal` takes no table,
so `f` is an unknown head there, and `f(1, 2)` fails with `Syntax` at `f`. The
positive examples of entries and keys are the contents of a constructor,
`record(...)` or `map(...)`, and those of keys have a value after them there.

## Programs and user functions

The start symbols `fn_input`, `program_input` and `call_input` read the
definition of a user function, a program and a call of a user function, and
`input` takes calls of user functions as well when its reader has a table of
them. The parser reads each into a [syntax tree](#the-trees-of-programs), and
[compiling](#compiling) turns the tree into a unit of
[user functions and programs](../program/contract.md), which states how the units
run.

### Entry points with a table

`parse_with_calls`, `parse_user_function`, `parse_program` and `parse_call` take
a `UserCallTable` between the source and the context, and return the compiled
unit of an expression, a user function, a program and a call. They only read the
table, which their caller, such as a session, makes: `parse_user_function` does
not add the function that it returns. Each of them reads the whole input with
the [reader](#interface) of its start symbol and then compiles the tree, so
every failure of the reading comes before those of the compiling. Neither stage
evaluates anything.

`parse` takes no table. With an empty one, `parse_with_calls` reads an input as
`parse` does, with the same syntax tree, the same charges and the same errors.
What follows is different: `parse` builds a term, while `parse_with_calls`
compiles the tree, and checks and charges the nodes of the unit apart from
those of the syntax. So either can reject an input that the other admits.
`parse` fails on `1/0` with `DivisionByZero`, and `parse_with_calls` compiles
it. Under a `max_depth` of 3, `parse` evaluates `1^2*3 + 1`, whose syntax depth
is 2, to 4, and `parse_with_calls` fails with `ResourceLimit` at the first `1`,
which has the depth 4 in the unit.

### Grammar of programs

The 20 productions of programs and user functions use `identifier`,
`expression`, `relation` and `property_head` of
[the input syntax](../../semantics.md#grammar), and `lit_expr` and `truth_lit`
of the [grammar of literals](#grammar-of-literals):

```text
(* Start symbols *)
fn_input        = fn_def ;
program_input   = [ "program" ] , block ;
call_input      = call_form ;

(* A further call of input, read with a table of user functions *)
user_call       = ? a name of the table that is neither built in nor hidden ?
                , "(" , [ expression , { "," , expression } ] , ")" ;

(* User functions and programs *)
fn_def          = "fn" , identifier , "(" , [ param_list ] , ")"
                , ( "=" , expression | ":=" , block ) ;
param_list      = identifier , { "," , identifier } ;
block           = "{" , stmt , { ";" , stmt } , "}" ;
stmt            = let_stmt | fn_def | for_stmt | return_stmt | if_stmt | prog_expr ;
let_stmt        = "let" , identifier , "=" , prog_expr ;
for_stmt        = "for" , identifier , "in" , prog_expr , "do" , block ;
return_stmt     = "return" , prog_expr ;
if_stmt         = "if" , prog_cond , "then" , block , "else" , block ;
prog_expr       = call_form | command_form | lit_expr ;
prog_cond       = lit_condition | prog_expr ;
lit_condition   = truth_lit
                | "not" , "(" , lit_condition , ")"
                | ( "and" | "or" ) , "(" , lit_condition , "," , lit_condition , { "," , lit_condition } , ")"
                | ( "defined" | property_head ) , "(" , lit_expr , ")"
                | lit_expr , relation , lit_expr ;

(* Calls and commands *)
call_form       = "call" , identifier , "(" , [ prog_expr , { "," , prog_expr } ] , ")" ;
command_form    = "run" , command_name , "(" , [ command_operand , { "," , command_operand } ] , ")" ;
command_name    = ? the name of a command that a program may run, as one token ? ;
command_operand = prog_expr | operand_word ;     (* the list of the commands says which *)
operand_word    = identifier ;                   (* data, not a name *)
```

- **Blocks.** A block has at least one statement, and `;` stands only between
  two statements: `{}`, `{ 1; }` and `{ 1;; 2 }` fail with `Syntax`. A `{`
  opens a block after `program`, `:=`, `do`, `then` and `else` and at the start
  of `program_input`, and a record or a map wherever a value may start, so
  `{ {a: 1} }` is a block with a record.
- **Last statements.** A `return` and an `if` are the last statements of their
  block; a `;` after one fails with `Syntax`.
- **Values.** A value of a program is a call form, a command, or an expression
  or a literal, read as in `literal_input` but for the
  [calls of user functions](#calls-of-user-functions) in it. A call form and a
  command are the whole value: they are no operands of an operator or a
  comparison, stand in no parentheses and in no collection, and are arguments
  of nothing but call forms and commands. So `{ call f(1) + 1 }` fails at `+`,
  and `{ return (call f(1)) }` at `f`, since `call` is a name there.
- **Two signs of a definition.** After `=`, the body of a function is an
  [expression](#the-body-of-an-immediate-function); after `:=`, it is a block.
  `fn f(x) = { return x }` and `fn f(x) := x + 1` fail with `Syntax` at the
  token after the sign. A `let` takes `=` alone.
- **What is not there.** `if-zero` is no word: `{ if-zero x then ... }` reads
  the condition `-zero` and fails at `x`. Conditions are written without
  parentheses around them.

### Words of programs

No word of a program is reserved. Each means something at the places below, and
is a name everywhere else, in the other start symbols as well:

| Word | Where it is a word |
| --- | --- |
| `fn` | at the start of `fn_input` and of a statement |
| `program` | at the start of `program_input` |
| `let`, `for`, `return`, `if` | at the start of a statement, whatever follows |
| `call` | at the start of `call_input`, whatever follows; and at the start of a `prog_expr` when a name and a `(` follow |
| `run` | at the start of a `prog_expr` when the name of a command and a `(` follow |
| `in` | after the name of a `for` |
| `do` | after the source of a `for`, once that is complete |
| `then` | after the condition or the value of an `if`, once that is complete |
| `else` | after the first block of an `if` |

- **Looking past `call` and `run`.** Whether `call` or `run` is a word is
  decided by the bytes after it: a name and a `(`, with any whitespace before
  each, where the name after `run` is that of a [command](#lexical-modes), with
  its `-`. The parser reads no token for that, so it charges nothing and
  reports nothing. No function or command of that name need exist. So `call`
  and `run` are names in `{ call + 1 }`, `{ if call then { 1 } else { 2 } }`
  and `{ for x in run do { x } }`, and `{ for x in run do (x) }` is a command
  `do`, which no program may run. Where `run` is a name, the error is that of a
  name: `{ run x }` fails with `Syntax` at `x`, and
  `{ run iter - range(0, 3) }` at `iter`.
- **The awaited words.** `do` and `then`, and likewise a `;`, end the operand
  before them only where the innermost open construct awaits them, not inside a
  bracket that is still open and not after the value of another statement:
  `{ if (x then { 1 } else { 2 } }` fails at `then`. Where an operand starts,
  each of these words is a name: `{ for in in in do { in } }` binds `in` and
  takes its source from the symbol `in`.
- **The words as names.** They may be the names of a `let`, a `for`, a
  parameter and a function. A name of the program changes no word:
  `{ let call = 1; call f(2) }` still ends with a call form. `{ (let) + 1 }`
  reads the symbol `let`, which starts no statement there, and `{ let + 1 }`
  fails at `+`.

### The condition of an `if`

An `if` decides on a condition or on a value. Which of them it has follows from
its first tokens or, where these do not tell, from the token that ends its
first operand; nothing is read twice.

- A call form or a command is a value. `then` must follow it, so
  `{ if call f(x) == 1 then ... }` fails at `==`.
- `true`, `false`, and `not`, `and`, `or`, `defined` or a property predicate
  before a `(` start a condition, as in `condition_input`. So `true == x` fails
  with `Syntax` at `==`, while `(true) == x` and `x == true` compare truth
  values. And `{ if true then { 1 } else { 2 } }` decides on a condition, but
  `{ if (true) then { 1 } else { 2 } }` on a value, so the two compile to
  different units.
- Anything else is an operand. When `then` follows it, the `if` decides on that
  value, which must be a truth value when the program runs. Otherwise it is the
  left side of a comparison, and fails with `Syntax` where that fails in
  `condition_input`: `{ if (x == 0) then ... }` at the `==` inside the
  parentheses, and `{ if 0 < x < 1 then ... }` at the second `<`. Only the
  operands, as below, and the tokens differ, since each of the two reads those
  of its own [mode](#lexical-modes): in `if x := 1`, the `:=` is out of place,
  and in the `condition_input` `x := 1` the `:`, which starts no token there.

The operands of a condition are read as in `literal_input` but for the
[calls of user functions](#calls-of-user-functions) in them, so
`{ if [1, 2] == list(1, 2) then ... }` compares two lists.

### The body of an immediate function

After the `=` of a definition stands an `expression` of `input`, although the
tokens are those of `LexMode::Extended`. It has no strings and no collections,
its parentheses only group, `true` and `false` are symbols in value position,
and it has no call forms and no commands: `fn f(x) = [x]` fails with `Syntax`
at the `[`, `fn f(x) = "a"` at the string, `fn f(x) = (x, 1)` at the `,`, and
`fn f(x) = list(x)` at `list`. It may call the functions of the table whose
names are neither built in nor hidden by a
[local name](#calls-of-user-functions): `fn f(g) = g(1)` fails with
`Syntax` at the second `g`, whatever the table holds. The statements after the
definition read literals again, so `{ fn g(x) = x; [1] }` ends with a list.

### Names of functions and parameters

A user function has no built-in name. These 38 names are built in, and the
definition of a function under one of them fails at the name:

| Built-in names | Error |
| --- | --- |
| the 3 reserved names `pi`, `i` and `undefined` | `Unsupported` |
| the 11 registered functions `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `exp`, `log`, `sqrt`, `rootn` and `abs` | `InvalidBinding` |
| the 5 special forms and algebraic heads `piecewise`, `derivative`, `substitute`, `root` and `croot` | `InvalidBinding` |
| the 4 collection constructors `list`, `tuple`, `record` and `map` | `InvalidBinding` |
| the 4 condition heads `not`, `and`, `or` and `defined`, the 9 property predicates `is_complex`, `is_real`, `is_integer`, `is_positive`, `is_negative`, `is_nonnegative`, `is_nonpositive`, `is_zero` and `is_nonzero`, and the 2 truth values `true` and `false` | `InvalidBinding` |

Every other identifier may name a function, the words of programs, `unknown`
and a name such as `is_prime` among them.

A function has any number of parameters, 0 included, without a trailing comma.
A parameter with the name of the function or of an earlier parameter fails with
`InvalidBinding`: `fn f(x, y, x) = 1` at the last `x`, and `fn f(f) = f` at the
`f` in parentheses.

A parameter, a `let` and a `for` may have a built-in name that is not reserved;
a reserved one fails with `Unsupported` in all three. Binding a built-in name
does not change what the grammar reads: after `let sin = 1`, `sin` is a symbol
and `sin(x)` still the registered function, and after `let true = 1`, `true` is
still a truth value.

### Calls of user functions

A `UserCallTable` tells the parser which user functions the input may call, and
with how many arguments. The parser resolves the name of a call by these rules:

- **`f(a, b)`.** A name before a `(` is looked up among the built-in names
  first, in value position and at the start of a condition, and in the table
  only when it is none of them, so a function may be called `is_prime`. One
  function of the parser, `value_head`, decides on the heads in value position.
  The arguments are expressions as in the place of the call: `expression` in
  `input` and in the body of an immediate function, and `lit_expr` in a
  `literal_input` and in the rest of a program. Their number is that of the
  table, 0 included, as in `c()`; any other fails with `Syntax` over the whole
  call. A name that the table does not hold fails with `Syntax` at the name.
- **Built-in names in the table.** An entry with a
  [built-in name](#names-of-functions-and-parameters) changes nothing, at every
  place: `sin(1)` is the registered function, `if is_real(x)` the predicate,
  and `is_real(1)` in value position an unknown head, whatever the table holds.
- **An empty table.** It holds no function, so `parse_with_calls` reads an input
  [as `parse` does](#entry-points-with-a-table).
- **Local names.** A local name hides the function of the table that has the
  same name: a call `f(2)` of it fails with `Syntax` at `f`, as an unknown head
  does. The name of a `let` hides it from after its value to the end of the
  block, the name of a `for` in its body, a parameter in the body of its
  function, and the name of a local function from after its definition to the
  end of the block. The name of a delayed function hides it in its own body
  too. In the body of an immediate function, the name of that function is still
  the one outside. So with `f` in the table, `{ let f = f(1); 2 }`,
  `{ for f in f(1) do { 1 }; f(2) }` and `{ fn f(x) = f(x); 1 }` are read,
  while `f(2)` fails in `{ let f = 1; f(2) }`, and `f(x)` in the block of
  `{ fn f(x) := { f(x) }; 1 }`. The names that a `substitute` binds, the
  variable of a `derivative` and that of the polynomial of a `root` or a
  `croot` are no local names and hide no function: `substitute(f(x), f = 1)`,
  `derivative(f(x), f, 1)` and `root(f(f), 1)` call the `f` of the table.
- **`call f(a, b)`.** A call form names a function by its identifier alone. A
  built-in name is refused, also when a local name is the same: a reserved one
  with `Unsupported`, any other with `Syntax`, at the name. When the table
  holds the function and no local name hides it, the number of arguments is
  that of the table, and any other fails with `Syntax` from the name to the
  `)`. Otherwise the form is read with any number of arguments, and only
  running the program can tell whether there is such a function: this is how a
  program calls a local function, a parameter that is a function, and a delayed
  function itself.

A user function never enters the [function registry](../registry/contract.md),
which stays static. A call `f(a, b)` is a node of the syntax tree,
`SyntaxShape::UserCall`, and has no term: a term that reaches it charges one
unit and then fails there with `Fault(Unsupported)`, before any of its
arguments is built, as at a [literal](#terms-in-literals). In a compiled unit it
is a node like the call of a registered function, and its name tells the two
apart.

### Commands that a program may run

The list of `src/syntax/commands.rs` holds the 22 commands that `run NAME(...)`
may name, with the numbers of operands of each and the operands that are words.
All of them are operations of the [command entry](../command/contract.md) too.

| Commands | Operands |
| --- | --- |
| `iter-range` | 2 or 3 |
| `iter-counter` | 1 or 2 |
| `iter-repeat`, `iter-list`, `iter-collect`, `iter-step` | 1 |
| `iter-map`, `iter-filter`, `iter-zip`, `iter-permutations`, `iter-combinations` | 2 |
| `iter-product` | any number, 0 included |
| `col-len` | 1 |
| `col-elem`, `col-concat`, `col-equal`, `col-lookup`, `col-contains` | 2 |
| `col-slice` | 3 |
| `col-field` | 2, the second a word: any identifier |
| `precision` | 2, 4, 6 or 7, the second a word: `nearest`, `down`, `up`, `zero` or `away` |
| `approx` | 2 |

- **Values and words.** Every operand is a value, a `prog_expr`, but for the
  two words. A word is an identifier that stands for itself: it is not
  evaluated, and nothing that is bound to its name matters. A field name may be
  a word of programs, a truth value or a reserved name, as in
  `run col-field(r, then)` and `run col-field(r, pi)`. In the place of a value,
  `then` and `nearest` are symbols.
- **Other names.** A name that the list does not hold fails with `Unsupported`
  at the name, before its `(` is read. The message is the same for every name
  and does not repeat it.
- **Operands out of place.** In the place of a word, a token that is no word
  that the command takes fails with `Syntax`, as the string in
  `run col-field(r, "x")`. After the word stands a `,` or the `)`, and any
  other token fails with `Syntax`: `run col-field(r, a + b)` has the word `a`
  and fails at the `+`. A wrong number of operands fails, once the `)` is read,
  with `Syntax` from the name to the `)`.
- **No registration.** The list states how a program writes the operands of a
  command, and it registers no operation: that is the business of
  [the dispatch table](../command/contract.md#the-dispatch-table) alone. A
  command of the list is read whether that table holds its operation or not, so
  a name in the list does not mean that its operation exists.

### The trees of programs

`SyntaxProgramTree` holds two vectors. `nodes` has the statements, blocks,
definitions, call forms and commands, and `expressions` is a `SyntaxTree` with
every expression, literal and condition, one after another in the order of the
source. Both are in postorder, and the last of `nodes` is the function, the
block of the program, or the call form that was read. A `SyntaxProgramValue`
says in which of the two a value is. A local function is its definition,
without a statement around it, and a block is a node of the tree although it
counts as no [syntax node](#limits-and-their-measures). Parameters and words,
which do count, are kept as ranges of the source, like names, and are no nodes
of the tree.

### Compiling

The second stage of the entry points that take a table turns the syntax tree
into a unit without source text, white space or ranges. It walks the tree from
its root and writes the nodes of the unit into one vector, in which a node comes
after the nodes in it.

- **Order.** The nodes in a node are completed before it, in the order of the
  source, except the parameters of a function and the words of a command: they
  follow the other nodes in it, right before the function or the command. The
  program is the last node, after its block. So the nodes of
  `fn h(x, y) = 2/z` are completed in the order `2`, `z`, `2/z`, `x`, `y`, and
  the function.
- **One node.** When a node is complete, its
  [depth](#limits-and-their-measures) is checked first, then the count of nodes,
  and then one unit is [charged](#charges), all with the [span](#spans) of that
  node. The first node in the order above that fails one of the three ends the
  request, and a node that fails more than one reports the first of them.
- **Nodes outside the vector.** Parameters, words and the program are checked
  and charged like every node, but have no place in the vector. Neither has a
  function or a call form that is the whole input: the unit holds it itself,
  with the places of the nodes in it. So the vector of `fn h(x, y) = 2/z` has
  the nodes `2`, `z` and `2/z`. Everywhere else a function or a call form is a
  node of the vector.
- **Chains.** A chain holds each operand with the operator in front of it. The
  two nodes that the parser adds, the negation of an operand after `-` and the
  reciprocal of one after `/`, are left out: `a - b` has three nodes, and
  `a + -b`, whose `-` is in the source, four.
- **Values.** Nothing is evaluated or reduced: `1/0`, `2 + 3` and both branches
  of `piecewise(true, 1, 2)` are compiled as they are. A number is the exact
  number that its text writes, and a string the text that it stands for. The
  entries of a record and of a map stay in the order of the source.

The units have this skeleton, which they share with
[stable value encoding and digests](../encoding/contract.md); the
[program contract](../program/contract.md#span-free-compiled-ast) lists the
kinds of `SyntaxExpr`, `LiteralExpr` and `LitCondition`:

```text
CompiledExpr     := { root: SyntaxExpr }
CompiledProgram  := { body: ProgramBody }
CompiledFunction := { name: Ident, params: Vec<Ident>, body: FnBody }
CompiledCall     := { name: Ident, args: Vec<ProgExpr> }
FnBody           := Immediate(SyntaxExpr) | Delayed(ProgramBody)
ProgramBody      := { statements: Vec<Stmt> }         // non-empty
Stmt             := Expr(ProgExpr)
                  | Let { name: Ident, value: ProgExpr }
                  | LocalFn(CompiledFunction)
                  | For { var: Ident, source: ProgExpr, body: ProgramBody }
                  | Return(ProgExpr)                  // tail-only in statements
                  | If { cond: ProgCond, then_body: ProgramBody, else_body: ProgramBody } // tail-only
ProgExpr         := Lit(LiteralExpr)
                  | Call { name: Ident, args: Vec<ProgExpr> }
                  | CommandCall { command: CommandName, operands: Vec<CommandOperand> }
CommandOperand   := Value(ProgExpr) | Word(Ident)
ProgCond         := Cond(LitCondition) | Expr(ProgExpr)
```

A `CommandName` is the name of a command, which the production `command_name`
reads. It can have a `-` in it, as `iter-range` does, so it is no `Ident`.

### Examples of the productions of programs

Every production of programs has at least two positive and two negative
examples, 48 and 57 together, and each negative example names its error kind.
An example that is no whole input is a part of one: a parameter list, a
statement or a value of a block, or the condition of an `if`.

| Production | Positive examples | Negative examples |
| --- | --- | --- |
| `fn_input` | (1) `fn sq(x) = x^2`; (2) `fn step(x) := { return x + 1 }` | (1) `fn sin(x) = x` (`InvalidBinding`: shadows registered function); (2) `fn pi(x) = x` (`Unsupported`: reserved function name) |
| `program_input` | (1) `program { let x = 1; return x + 2 }`; (2) `{ return 42 }` | (1) `{}` (`Syntax`: empty program block); (2) `program 1` (`Syntax`: missing block braces) |
| `call_input` | (1) `call sq(3)`; (2) `call mix(1, call sq(2))` | (1) `call sq; 3` (`Syntax`: semicolon call form rejected); (2) `call sq(3,)` (`Syntax`: trailing comma) |
| `user_call` | (1) `f(x, 1)` (with `f -> 2` in `UserCallTable`); (2) `c()` (with `c -> 0` in `UserCallTable`) | (1) `f(x)` (`Syntax`: arity mismatch against `f -> 2` in `UserCallTable`); (2) `unknown_fn(1)` (`Syntax`: absent from registry and `UserCallTable`) |
| `fn_def` | (1) `fn f(x) = x + 1`; (2) `fn g() := { return 0 }`; (3) `fn h(x, y) := { let z = x + y; return z }` | (1) `fn f(x) = { return x }` (`Syntax`: block after `=`); (2) `fn f(x) := x + 1` (`Syntax`: non-block after `:=`); (3) `fn root(x) = x` (`InvalidBinding`: shadows special or algebraic head); (4) `fn list(x) = x` (`InvalidBinding`: shadows collection constructor); (5) `fn not(x) = x` (`InvalidBinding`: shadows condition head) |
| `param_list` | (1) `x`; (2) `x, y, z` | (1) `fn f(x, x) = x` (`InvalidBinding`: duplicate parameter); (2) `fn f(x,) = x` (`Syntax`: trailing comma); (3) `fn f(pi) = 1` (`Unsupported`: reserved parameter name); (4) `fn f(f) = f` (`InvalidBinding`: parameter matches function name) |
| `block` | (1) `{ 1 }`; (2) `{ let x = 2; return x * x }` | (1) `{}` (`Syntax`: empty block); (2) `{ 1; }` (`Syntax`: trailing semicolon); (3) `{ 1;; 2 }` (`Syntax`: empty statement); (4) `{ 1 \| 2 }` (`Syntax`: `\|` reserved) |
| `stmt` | (1) `let x = 1`; (2) `return x`; (3) `x + 1` | (1) `{ return 1; 2 }` (`Syntax`: non-tail `return`); (2) `{ if x == 0 then { 1 } else { 2 }; 3 }` (`Syntax`: non-tail `if`) |
| `let_stmt` | (1) `let a = 1 + 2`; (2) `let m = {true: 1}` | (1) `let pi = 1` (`Unsupported`: reserved binding name); (2) `let a := 1` (`Syntax`: `:=` invalid in `let`); (3) `let a =` (`Syntax`: missing initializer) |
| `for_stmt` | (1) `for x in [1, 2, 3] do { x + 1 }`; (2) `for k in list(1, 2) do { let y = k; y }` | (1) `for pi in [1] do { 1 }` (`Unsupported`: reserved loop variable); (2) `for x in [1] { 1 }` (`Syntax`: missing `do`); (3) `for x in [1] do 1` (`Syntax`: body must be a block) |
| `return_stmt` | (1) `{ return x + 1 }`; (2) `{ return call f(2) }` | (1) `{ return }` (`Syntax`: missing return expression); (2) `{ return 1; return 2 }` (`Syntax`: non-tail `return`) |
| `if_stmt` | (1) `{ if x == 0 then { 1 } else { 2 } }`; (2) `{ if true then { return 1 } else { return 0 } }` | (1) `{ if-zero x then { 1 } else { 2 } }` (`Syntax`: `if-zero` rejected); (2) `{ if (x == 0) then { 1 } else { 2 } }` (`Syntax`: parenthesized condition rejected); (3) `{ if x == 0 then { 1 } }` (`Syntax`: missing `else` branch) |
| `call_form` | (1) `call f()`; (2) `call g(1, call f(2))` | (1) `call f; 1` (`Syntax`: semicolon call form rejected); (2) `call 1(2)` (`Syntax`: callee must be an identifier); (3) `call f(1,)` (`Syntax`: trailing comma) |
| `prog_expr` | (1) `call f(x)`; (2) `[1, 2]`; (3) `x + 1`; (4) `{ return run col-len(s) }` | (1) `{ return let x = 1 }` (`Syntax`: statement not allowed as `prog_expr`); (2) `{ return r.field }` (`Syntax`: dot field access rejected); (3) `{ return (run col-len(s)) }` (`Syntax`: command in parentheses) |
| `prog_cond` | (1) `x == 0`; (2) `and(x > 0, is_integer(x))`; (3) `call pred(x)` | (1) `{ if (x == 0) then { 1 } else { 2 } }` (`Syntax`: parenthesized condition); (2) `{ if 0 < x < 1 then { 1 } else { 2 } }` (`Syntax`: chained comparison) |
| `lit_condition` | (1) `true`; (2) `not(x == 0)`; (3) `defined("a")`; (4) `[1, 2] == list(1, 2)` | (1) `{ if (x == 0) then { 1 } else { 2 } }` (`Syntax`: parenthesized condition); (2) `{ if is_prime(x) then { 1 } else { 2 } }` (`Syntax`: invalid property predicate); (3) `{ if and(true) then { 1 } else { 2 } }` (`Syntax`: `and` requires at least 2 arguments) |
| `command_form` | (1) `run iter-range(0, 3)`; (2) `run col-elem(run iter-collect(s), 0)`; (3) `run iter-product()` | (1) `run iter-range 0; 3` (`Syntax`: operands without parentheses); (2) `run iter-range(0,)` (`Syntax`: trailing comma); (3) `run iter-range(0)` (`Syntax`: wrong number of operands); (4) `1 + run col-len(s)` (`Syntax`: command as an operand of `+`) |
| `command_name` | (1) `run col-len(s)`; (2) `run precision(40, nearest)` | (1) `run simplify(x)` (`Unsupported`: no command that a program may run); (2) `run iter - range(0, 3)` (`Syntax`: whitespace ends the name); (3) `run 1(2)` (`Syntax`: no name after `run`) |
| `command_operand` | (1) `run iter-map(s, inc)`; (2) `run approx(sin(t), call f(8))` | (1) `run col-len({ 1 })` (`Syntax`: block as an operand); (2) `run col-len(let x = 1)` (`Syntax`: statement as an operand) |
| `operand_word` | (1) `run col-field(r, then)`; (2) `run precision(8, down)` | (1) `run col-field(r, "x")` (`Syntax`: string in the place of a word); (2) `run precision(8, closest)` (`Syntax`: no rounding mode); (3) `run col-field(r, run col-len(s))` (`Syntax`: command in the place of a word) |

## Assumption scopes

The start symbol `scope_input` reads facts about symbols: the properties that a
symbol has and, after a `!`, those that it does not have. `parse_scope` returns
them as a scope of the [assumption system](../assumptions/contract.md), which
states the numbers that each property stands for.

### Grammar of scopes

Of the four productions of scopes, release 0.3 extends the first two, which had
one `property_name` for each fact before, and adds the last two:

```text
scope_input     = fact , { "," , fact } ;
fact            = identifier , ":" , prop_conj ;
prop_conj       = prop_lit , { "&" , prop_lit } ;
prop_lit        = [ "!" ] , property_name ;
```

`identifier` and `property_name`, one of nine names, are those of
[the input syntax](../../semantics.md#grammar).

- **Meaning.** Each `prop_lit` is applied left to right via
  `Assumptions::with(name, property, holds, context)`, where `holds` is `true`
  for a positive name and `false` for `!property`. Each narrows what those
  before it leave for the symbol, whether `&` joins them in one fact or they
  stand in facts of their own: `x: real&!integer`, `x: !integer&real` and
  `x: real, x: !integer` are equal scopes.
- **Signs.** A `!` belongs to the one property after it. Double negation
  (`!!real`) fails during reading with `Fault(Syntax)`, and so do parentheses
  and braces, which are not part of the grammar. Whitespace may stand before and
  after both signs.
- **Contradictions.** Contradictory conjunctions (`x: real&!real`) fail during
  building with `Fault(ContradictoryAssumptions)`, as contradictory facts do. So
  does `x: !complex` by itself, since every number is complex.
- **Every scope with facts has a text.** `&` and unary `!` cover all 26
  constructible non-trivial six-class masks in `Assumptions::mask_basis`: 14
  positive-intersection masks plus 12 negated-literal masks. The
  [text of a scope](../assumptions/contract.md#text-of-a-scope), which an
  [output line](../../semantics.md#output-lines) has in its assumptions column,
  is therefore written for each of them, and reads back as the same scope. It
  has a fact for each literal and never a `&`: mask 32 is written `x: !real`,
  also when it was read from `x: complex&!real`.
- **Earlier scopes.** An input with neither `&` nor `!` reads as in release 0.2,
  with the same scope or error, the same spans and the same work.

### Examples of the productions of scopes

Every production of scopes has at least two positive and two negative examples,
8 and 9 together, and each negative example names its error kind. The examples
of `prop_conj` and `prop_lit` are what follows the `:` of a fact.

| Production | Status | Positive examples | Negative examples |
| --- | --- | --- | --- |
| `scope_input` | extended | (1) `x: complex&!real`; (2) `x: real, y: !integer` | (1) `x: real,` (`Syntax`: trailing comma); (2) `x: real; y: positive` (`Syntax`: semicolon invalid in scope) |
| `fact` | extended | (1) `x: positive&!integer`; (2) `z: !real` | (1) `pi: real` (`Unsupported`: reserved symbol name); (2) `x: real: positive` (`Syntax`: second colon in fact) |
| `prop_conj` | new | (1) `complex&!real`; (2) `integer&positive` | (1) `real&` (`Syntax`: trailing ampersand); (2) `&real` (`Syntax`: leading ampersand) |
| `prop_lit` | new | (1) `!real`; (2) `nonnegative` | (1) `!!real` (`Syntax`: double negation rejected); (2) `!` (`Syntax`: missing property name); (3) `!prime` (`Syntax`: unknown property name) |

With the 20 [productions of programs](#examples-of-the-productions-of-programs),
and beside the 18 of [literals](#examples-of-the-productions-of-literals), these
are 24 new and extended productions of release 0.3 (2 extended, 22 new) with 56
positive and 66 negative examples, at least 2 of each for every production. The
alternative that `value_call` gains is `user_call`, which counts as a new one.

## Compatibility and reserved notation

Of the release 0.1 and 0.2 productions, release 0.3 extends only `scope_input`
and `fact`, and `value_call` for the readers that take a `UserCallTable`. The
other productions and the entry-point signatures are unchanged; the extensions
change neither the canonical forms nor the results nor the error spans nor the
work charges of the six non-scope entry points (`parse`, `parse_condition`,
`parse_binding`, `parse_real_set`, `parse_number_field`, and
`parse_field_element`).

The [lexical modes](#lexical-modes) keep new tokens from the entry points that
do not read them. The allocation of tokens and the places of the words are also
listed in
[lexical domains and reserved tokens](../../semantics.md#lexical-domains-and-reserved-tokens)
and [positional keyword rules](../../semantics.md#positional-keyword-rules). In
every release 0.3 mode:

- `=` remains binding-only (`binding_input`, `substitute`,
  immediate `fn f(x) = EXPR`, and program-local `let x = e`); it is never an
  equation or assignment expression.
- `{ }` has two syntactically disjoint roles in `LexMode::Extended`: record
  and map literals in value position versus
  [statement blocks](#grammar-of-programs).
- `|` is rejected, and stays reserved for future set-builder and
  pattern-alternation syntax.
- `true` and `false` are truth values at the start of a condition, as in the
  first argument of `piecewise`, and, as a value or as a key of a map, in
  `literal_input` and in the values and conditions of programs. Everywhere else
  they are names: the field in `record(true: 1)`, and a symbol in `input` and
  in the body of an immediate function. `unknown` has no input literal and is
  always an ordinary symbol.
- `&` and unary `!` stand only between and before the properties of a scope, in
  `LexMode::Scope`. They are no operators of conditions, whose connectives are
  `and`, `or` and `not`.

### Explicit non-acceptance of `r.field` and dot disambiguation

Release 0.3 explicitly does **not** accept dot field-access syntax (`r.field`).
Record field projection uses the collection command `col-field`, neither
`Term` nor `ProgramBody` has a field-access node, and the lexer's dot-handling
path is unchanged.

To document forward compatibility with both release 0.7 numeric literals
(`.5`, `1.`, `1e-3`) and any future `.ident` field-access extension, three
disjoint lexical rules partition every `.` occurrence without ambiguity:

1. **Lexical rule L1 (digit-started run unchanged).** Whenever a token begins
   with an ASCII digit `'0'..='9'`, the lexer greedily consumes all contiguous
   bytes in `[A-Za-z0-9_.]` as a single `Number` token. Therefore `1.`, `1.5`,
   `1.2.3`, `1e-3`, `1.field`, `2x`, and `1_000` are never split: in release
   0.3, `1.` still fails with `Syntax` at empty span `2..2` and `1.field`
   fails at `f`; in release 0.7, `1.` reads as exact rational `1`, `1e-3` as
   `1/1000`, and `1.field` still fails at `f` rather than reading `(1).field`.
2. **Lexical rule L2 (dot followed by digit is a number token).** Whenever a
   leading `.` is immediately followed by an ASCII digit `'0'..='9'`, the
   lexer greedily consumes all contiguous `[A-Za-z0-9_.]` as a single `Number`
   token. Therefore `.5`, `x + .5`, and `.5e-2` stay single `Number` tokens
   (`Syntax` in release 0.3, exact rationals in release 0.7), and `r.5` lexes
   as `Ident("r")` followed by `Number(".5")`, failing by juxtaposition rather
   than as numeric field `.5`.
3. **Lexical rule L3 (dot not followed by digit confined to extended mode).**
   Because identifier scanning stops at `.` (`continues_name(b'.') == false`),
   a `.` not followed by an ASCII digit (as in `r.field` or `({a: 1}).a`)
   cleanly separates from a preceding identifier and would emit a `Dot` token
   only in an extended mode, while standalone `.` or `1 + .` still fails with
   `Syntax`. `LexMode::Core` and `LexMode::Scope` never enable L3, so L3
   changes no span and no charge of an input that they read.

### Explicit non-acceptance of matrix and vector linear syntax (release 0.4 reservation)

Release 0.3 does **not** add linear syntax for matrices or vectors. In
extended literal and program positions, `[1, 2, 3]` denotes `list(1, 2, 3)`
and `[[1, 2], [3, 4]]` denotes the nested list `list(list(1, 2), list(3, 4))`.
Because canonical text display always formats lists using the constructor form
`list(...)`, displayed lists never collide with future matrix display. Three
conflict-free additive paths remain open for release 0.4:

1. Explicit constructor heads `matrix(...)`, `vector(...)`, and `zeros(...)`
   (all rejected as unknown call heads in release 0.3, unless user functions
   have these names).
2. Dedicated start symbols `matrix_input` and `vector_input` (following
   `set_input`, `field_input`, and `element_input`).
3. Row-semicolon brackets `[a, b; c, d]` (since `;` is rejected inside `[...]`
   in release 0.3).

## Requirements

The earlier implementation has no requirement identifiers for its parser, so
the requirements of this component are named after what they state. Tests
are in `tests/syntax.rs` unless the entry names `src/syntax/tests.rs`,
`src/syntax/literal_tests.rs`, `src/syntax/program_tests.rs`,
`src/syntax/keyword_tests.rs`, `src/program/tests.rs`,
`src/assumptions/tests.rs`, `src/error.rs`, `src/term/exponent.rs`,
`src/value/collection/literal/tests.rs`, `tests/cli.rs`, `tests/command.rs`,
`tests/literals.rs`, `tests/literal_properties.rs`, `tests/syntax_corpus.rs` or
`tests/syntax_properties.rs`.

### The single grammar

`parse`, `parse_condition`, `parse_binding`, `parse_scope`, `parse_real_set`,
`parse_number_field`, `parse_field_element` and `parse_literal`
read exactly the grammar of [the input syntax](../../semantics.md): its value
expressions, registered and special-form calls, named constants and `undefined`,
conditions, bindings, assumption scopes, real sets, embedded number fields,
number-field elements, [literals](#literals-of-collections-and-strings), operator precedence and
associativity, unary minus in front of every value operand and after `^`, and
whitespace. The parser does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
here: only the documentation states the precedence and associativity under
which `-2^2` is $-4$ and `2^3^2` is 512, and that names are case-sensitive,
and the returned term does not name the grammar.

- **Implemented here.** `src/syntax/lexer.rs` and `src/syntax/parser.rs`.
- **Evidence.** `the_first_five_eval_vectors_parse_to_their_answers`,
  `every_evaluation_of_r02_is_decided_by_the_parser`,
  `precedence_and_associativity_follow_the_grammar`,
  `a_unary_minus_may_start_every_operand`, `whitespace_separates_tokens`,
  `multi_argument_calls_constants_conditions_and_bindings_parse`,
  `real_set_grammar_is_additive_and_accepts_all_constructors`,
  `parse_number_field_and_parse_field_element_accept_valid_inputs`,
  `parse_number_field_and_parse_field_element_reject_invalid_inputs`
  and, in `src/syntax/tests.rs`,
  `tokens_cover_the_input_and_charge_its_bytes`,
  `the_tree_is_in_postorder_with_the_root_last`,
  `parenthesized_undefined_in_piecewise_keeps_undefined_shape`,
  `real_set_stage_one_tree_tracks_shapes_and_ranges` and
  `number_field_and_element_stage_one_trees_track_ranges`. In
  `tests/syntax_corpus.rs`, five tests, one for each source of operands and
  named `the_outcomes_of_the_<source>_are_unchanged`, pin the display text or
  the error with its span, and the work, of 28,971 operands that the tests and
  fixtures of the repository give to five of the entry points, so that an
  extension of the grammar changes none of them. In
  `src/syntax/keyword_tests.rs`,
  `the_words_of_programs_are_symbols_of_an_expression`,
  `the_words_of_programs_are_names_of_conditions_bindings_and_scopes`,
  `the_words_of_programs_are_symbols_of_a_literal` and
  `the_words_of_programs_head_no_call_of_an_expression` pin the outcomes and
  the work of the words of programs in the start symbols that read no program,
  as they were before the grammar had programs.

### Literals of collections and strings

`parse_literal` reads the grammar of
[collection and string literals](#collection-and-string-literals) and returns
[the value](#the-values-of-literals) of the literal.

- **Implemented here.** `read_literal_tree` in `src/syntax.rs`,
  `read_literal`, `read_literal_with_calls` and `value_head` in
  `src/syntax/parser.rs`, `src/syntax/parser/collection.rs`,
  `src/syntax/string.rs`, the tokens of `LexMode::Extended` in
  `src/syntax/lexer.rs`, `SyntaxTerms` in `src/syntax/build.rs`, and
  `src/value/collection/literal.rs`.
- **Evidence.** For reading, in `src/syntax/literal_tests.rs`: the examples of every
  production, by the nodes with their ranges or by the kind and the span of
  the error, in `the_positive_examples_of_the_contract_have_their_trees`,
  `the_negative_examples_of_the_contract_fail_at_their_spans` and
  `every_production_has_two_examples_of_each_sort`; the tokens and the
  strings in `the_extended_mode_adds_its_tokens_and_no_other_mode_has_them`,
  `strings_end_after_their_closing_quote`,
  `unterminated_strings_are_syntax_errors_with_their_span`,
  `malformed_text_is_a_syntax_error_with_its_span` and
  `a_string_literal_stands_for_its_decoded_text`; the rules in
  `no_other_start_symbol_reads_a_literal`,
  `tokens_and_brackets_out_of_place_are_syntax_errors`,
  `a_token_out_of_place_fails_before_the_node_that_it_follows`,
  `parentheses_group_and_names_stay_symbols`,
  `special_forms_read_their_arguments_in_their_roles`,
  `an_expression_reads_as_in_input`,
  `keys_are_names_of_records_and_typed_values_of_maps`,
  `the_form_of_an_integer_key_comes_before_its_value`,
  `a_repeated_key_fails_at_its_second_place` and
  `seeded_15000_written_literals_use_every_production`; the limits and the charges in
  `reading_charges_tokens_digits_nodes_and_keys`,
  `keys_and_entries_are_checked_as_they_are_completed`,
  `every_open_literal_is_one_level` and
  `deep_literals_are_read_on_a_2_mib_stack`; the terms in
  `the_terms_of_the_elements_are_those_of_their_text`,
  `a_literal_is_no_operand_of_a_term` and
  `a_node_is_taken_out_of_the_tree_once`; and `read_literal_tree` in
  `a_literal_built_from_its_tree_is_the_parsed_one`,
  `read_literal_tree_recognizes_user_calls_and_checks_arity` and
  `read_literal_tree_malformed_string_fails_before_first_charge`. For the
  values, in `tests/literals.rs`: the values of the examples in
  `the_examples_of_the_contract_have_their_values` and
  `literals_build_the_values_they_display`; the two ways of writing a
  container in `both_ways_of_writing_a_container_give_the_same_value`; names,
  strings and operands in
  `names_are_truth_values_named_constants_or_symbols`,
  `escapes_read_back_as_their_characters`,
  `the_text_of_a_string_is_never_parsed` and
  `a_literal_is_no_operand_or_argument_of_a_term`; the order, and the faults of
  the terms at their places, in
  `elements_are_built_from_left_to_right_after_the_whole_input_is_read` and
  `a_key_needs_its_colon_and_an_operation_is_complete_at_the_next_token`; the
  limits, the charges and their places in
  `the_containers_and_the_term_inside_share_max_depth`,
  `the_depth_of_a_term_is_checked_at_the_term_and_before_its_cost`,
  `literals_are_bounded_by_the_parser_limits`,
  `every_growth_step_is_admitted_against_the_value_budget`,
  `a_quotient_that_the_reading_admits_can_exceed_max_nodes_in_the_value`,
  `reading_charges_every_byte_before_it_starts`,
  `representative_literals_have_their_costs_and_charges`,
  `exact_limits_admit_a_literal_and_one_less_names_the_limit`,
  `a_literal_is_cancelled_at_every_charge`,
  `a_deadline_ends_the_reading_and_the_building` and
  `a_failed_charge_of_the_building_names_the_place_of_its_step`; and the work
  and the stack in `the_work_of_nested_lists_is_linear_in_their_depth`,
  `deep_literals_are_read_without_native_recursion` and
  `wide_literals_are_sorted_and_need_no_depth`. In
  `tests/literal_properties.rs`: `displays_read_back_as_the_same_values`,
  `random_texts_give_a_value_or_an_error_in_the_text` and
  `random_literals_are_read_and_their_edits_never_panic`. In
  `src/value/collection/literal/tests.rs`:
  `the_nodes_of_the_value_are_checked_before_its_bytes`,
  `a_tree_that_the_parser_does_not_make_is_an_internal_fault` and
  `doubling_the_keys_of_a_literal_multiplies_the_comparisons_by_at_most_two_and_a_half`.

### Programs, user functions and calls

`parse_with_calls`, `parse_user_function`, `parse_program` and `parse_call` read
exactly the grammar of
[programs and user functions](#programs-and-user-functions), with the user
functions of a `UserCallTable` and the commands of the list, into the
[trees of programs](#the-trees-of-programs), and compile the trees as
[compiling](#compiling) states.

- **Implemented here.** The four functions in `src/syntax.rs`;
  `src/program/compile.rs`; `src/syntax/parser/program.rs`; `value_head`,
  `is_built_in` and `condition_call_kind` in `src/syntax/parser.rs`;
  `command_name` and `call_follows` in `src/syntax/lexer.rs`;
  `src/syntax/calls.rs`, `src/syntax/commands.rs`,
  `src/syntax/tree/program.rs`; and, for the missing term of a call,
  `not_a_term` in `src/syntax/build.rs`.
- **Evidence.** In `src/syntax/program_tests.rs`, the examples of every
  production, by the nodes with their ranges or by the kind and the span of the
  error, in `the_positive_examples_of_the_grammar_have_their_trees`,
  `the_negative_examples_of_the_grammar_fail_at_their_spans` and
  `every_production_has_two_examples_of_each_sort`; the words and the places of
  values in `a_word_is_a_name_where_it_means_nothing`,
  `a_word_out_of_place_fails_at_the_token_that_does_not_fit`,
  `a_word_that_nothing_awaits_ends_no_statement`,
  `the_end_of_a_value_ends_all_its_operators`,
  `the_text_of_a_string_ends_nothing_in_a_program`,
  `a_let_and_a_loop_take_a_call_form_or_a_command`,
  `a_let_and_a_loop_bind_built_in_names_and_words`,
  `a_statement_holds_the_parentheses_of_its_value` and
  `the_right_side_of_a_comparison_may_be_a_truth_value`; the start symbols and
  the bodies of functions in
  `the_start_symbols_and_the_immediate_body_refuse_what_they_do_not_read`,
  `a_delayed_body_reads_literals_and_an_immediate_body_none` and
  `a_statement_after_an_immediate_function_reads_literals`; the names of
  functions and parameters, over all 38 built-in names, in
  `no_user_function_has_a_built_in_name`,
  `every_other_name_may_be_that_of_a_function`,
  `a_call_form_takes_no_built_in_name` and `a_parameter_has_a_name_of_its_own`;
  the table in `a_call_names_a_function_of_the_table`,
  `a_call_with_another_name_or_arity_is_refused`,
  `a_call_without_arguments_needs_a_function_without_parameters`,
  `a_table_holds_the_last_arity_of_each_name`,
  `a_built_in_name_in_the_table_changes_nothing`,
  `a_user_function_is_no_registered_function`,
  `a_local_name_hides_a_function_up_to_the_end_of_its_scope`,
  `an_empty_table_reads_an_expression_as_without_one` and
  `a_call_of_a_user_function_has_no_term`; the commands in
  `a_command_is_read_with_its_operands`,
  `a_command_with_other_operands_is_refused`,
  `the_number_of_operands_decides_whether_a_command_is_read`,
  `a_command_that_a_program_may_not_run_is_unsupported` and
  `a_hyphen_joins_a_letter_or_a_digit_to_the_name_of_a_command`; the limits,
  the charges and the order in `the_syntax_nodes_of_a_program_are_counted`,
  `blocks_forms_and_binding_signs_open_a_level`,
  `the_number_of_statements_adds_no_level`,
  `a_program_nests_127_blocks_under_the_default_depth`,
  `a_statement_that_ends_with_a_block_is_complete_at_its_brace`,
  `a_node_a_level_or_a_name_is_checked_at_its_token`,
  `reading_charges_tokens_digits_and_nodes` and
  `looking_past_a_word_charges_nothing`; and the stack and arbitrary input in
  `deep_programs_are_read_on_a_2_mib_stack` and
  `seeded_20000_random_programs_never_panic`. The documentation test of
  `UserCallTable` shows its use. In `src/program/tests.rs`, the node that each
  construct compiles to in `every_construct_compiles_to_its_node`,
  `every_property_relation_function_command_and_word_is_kept_in_its_node`,
  `a_chain_holds_its_operands_with_the_operators_in_front_of_them`,
  `a_truth_value_is_a_condition_or_a_value_by_its_place`,
  `an_if_decides_on_a_literal_a_negation_and_a_power` and
  `a_function_may_have_the_name_of_a_real_set_or_a_number_field`; the nodes, the
  depth and the order of the checks in `the_nodes_of_a_unit_are_counted`,
  `the_examples_of_the_contract_have_their_nodes_depth_and_charges`,
  `the_depth_is_checked_at_the_first_node_that_exceeds_it`,
  `an_expression_can_be_too_deep_where_its_term_is_not`,
  `the_number_of_statements_adds_no_depth`,
  `the_default_depth_admits_127_blocks_and_126_commands`,
  `a_node_is_checked_and_charged_at_its_own_range` and
  `a_node_is_checked_for_its_depth_then_counted_then_charged`; the charges of
  both stages in `the_entry_points_charge_the_reading_and_then_every_node`; the
  empty table in
  `an_empty_table_reads_every_operand_of_the_earlier_releases_as_without_one`;
  and the builder of function values in
  `a_literal_or_a_user_call_in_a_function_value_is_unsupported`.

### Signs in assumption scopes

`parse_scope` reads the [grammar of scopes](#grammar-of-scopes): it applies the
properties of a symbol in their order, with their signs, and reports every error
at its place. Every operation of the command entry that has a `scope` operand
reads it so.

- **Implemented here.** `token_at` in `src/syntax/lexer.rs`,
  `read_scope_facts`, `read_one_fact` and `read_property` in
  `src/syntax/parser.rs`, and `build_scope` in `src/syntax/build.rs`.
- **Evidence.** The grammar in
  `the_examples_of_the_scope_productions_read_as_the_contract_states`,
  `whitespace_separates_the_signs_of_a_scope` and
  `misplaced_signs_of_a_scope_are_syntax_errors`, and, in
  `src/syntax/tests.rs`,
  `an_ampersand_and_a_bare_bang_are_tokens_of_a_scope_alone` and
  `a_scope_has_one_entry_for_each_property`; the meaning, in
  `src/assumptions/tests.rs`, in
  `signed_properties_narrow_the_mask_of_a_symbol` and
  `every_pair_of_signed_properties_reads_as_its_intersection`; the spans in
  `a_contradiction_spans_its_fact_up_to_the_property_that_makes_it` and
  `a_request_failure_at_a_sign_comes_before_the_syntax_error`; the limits, the
  charges and the depth in
  `extended_entry_points_enforce_exact_resource_bounds`,
  `cancellation_at_every_charge_point_across_entry_points` and
  `a_long_conjunction_has_depth_one_and_needs_a_small_stack`, and, in
  `src/syntax/tests.rs`, in `a_scope_with_negations_needs_exactly_its_limits`
  and `the_nodes_of_a_scope_are_counted_over_all_its_facts`; the operations, in
  `tests/command.rs`, in
  `negated_scopes_reach_every_operation_with_a_scope`; the line of a scope
  without signs that does not read, in `tests/cli.rs`, in
  `a_broken_scope_without_signs_keeps_its_line`; and, in
  `tests/syntax_properties.rs`, the scopes without signs in
  `scopes_without_conjunction_and_negation_are_unchanged`, and those with signs
  in `scope_examples_have_their_masks_spans_and_work`,
  `scopes_of_up_to_three_facts_read_as_their_facts_and_read_back` and
  `seeded_10000_random_syntax_inputs_never_panic`, the last two against the model
  that `the_scope_model_reads_the_examples` checks.

### Terms in the place of nodes

A term that a caller makes stands in the place of a node as
[terms in the place of syntax nodes](#terms-in-the-place-of-syntax-nodes) states:
where a name has it, the result is that of the input with the term written in
the place of the name.

- **Implemented here.** `read_condition_tree` in `src/syntax.rs`, and
  `SyntaxTerms::place`, `SyntaxTerms::is_built` and `eval_node` in
  `src/syntax/build.rs`.
- **Evidence.** In `src/syntax/tests.rs`,
  `a_condition_builds_from_its_tree_as_it_parses`,
  `a_symbol_in_its_own_place_changes_nothing`,
  `a_term_in_the_place_of_a_name_acts_as_if_it_were_written_there`,
  `the_term_of_any_node_can_stand_in_its_place`,
  `a_special_form_is_built_from_its_operands_and_put_back`,
  `is_built_tells_the_nodes_that_were_reached`,
  `a_term_has_no_place_at_a_missing_a_built_or_a_replaced_node`,
  `a_term_in_the_place_of_a_node_charges_that_node`,
  `a_term_can_stand_in_the_place_of_an_element`,
  `a_term_can_stand_in_the_place_of_a_user_call` and
  `ten_thousand_levels_with_a_term_in_place_need_a_small_stack`.

### Number literals

A number literal is the whole run of letters, digits, `_` and points that
starts with a digit or a point, converted exactly by the decimal literal
function of the exact numbers; only the forms `1` and `1.5` are valid, so
`.5`, `1.` and `1e-3` fail with `Syntax` and a span.

- **Implemented here.** The literal run of `src/syntax/lexer.rs`, and the call
  of `Rational::literal_at` in `src/syntax/parser.rs`.
- **Evidence.** `decimal_literals_are_read_by_the_literal_function` and
  `incomplete_and_scientific_literals_are_syntax_errors`.

### Limits of the parser

The input bytes, the syntax depth and the syntax nodes are checked as
[limits and their measures](#limits-and-their-measures) state, and so are the
depth and the nodes of a compiled unit, each failing with `ResourceLimit`, its
own field and a span.

- **Implemented here.** `check_entry`, `deeper`, `SyntaxParser::complete` and
  `read_property` in `src/syntax/parser.rs`, and `Compiler::complete` in
  `src/program/compile.rs`.
- **Evidence.** `input_bytes_are_checked_before_any_byte_is_read`,
  `syntax_nodes_are_checked_against_max_nodes`,
  `the_syntax_depth_is_checked_against_max_depth`,
  `the_depth_vectors_of_r02`,
  `extended_entry_points_enforce_exact_resource_bounds`,
  `real_set_parser_enforces_limits_cancellation_and_2mib_stack`,
  `parse_number_field_and_parse_field_element_accept_valid_inputs` and
  `parse_number_field_and_parse_field_element_reject_invalid_inputs`, and the
  tests of the limits under
  [programs, user functions and calls](#programs-user-functions-and-calls) and
  [signs in assumption scopes](#signs-in-assumption-scopes).

### Deep input on a small stack

Input of any nesting that the limits admit is read, and built or compiled, with
a native stack that does not grow with its nesting.

- **Implemented here.** The explicit-stack loops of `src/syntax/parser.rs`,
  `src/syntax/build.rs`, `src/value/collection/literal.rs` and
  `src/program/compile.rs`.
- **Evidence.** `twenty_thousand_nested_parentheses_on_a_2_mib_stack`, with
  `max_depth` raised above the tested depth for the result and the default
  limits for the failure, unary minus signs nested as deeply, and
  10,000 products nested in sums, `x*(y+x*(y+...x...))`, which the builder
  turns into a term of depth 20,001 on the same stack; and
  `deep_calls_conditions_and_long_and_on_a_2_mib_stack` for deeply nested
  `not`, `sin` and `piecewise` inputs and wide `and` calls on a 2 MiB stack,
  and `real_set_parser_enforces_limits_cancellation_and_2mib_stack` for deeply
  nested endpoint expressions and wide `union(...)` inputs on a 2 MiB stack,
  and `parse_number_field_and_parse_field_element_reject_invalid_inputs` for
  deeply nested polynomial and field-element expressions (including Stage-2
  arithmetic depth) on a 2 MiB stack; and, in `tests/literals.rs`,
  `deep_literals_are_read_without_native_recursion` for a list nested 100,000
  deep; and, in `src/syntax/program_tests.rs`,
  `deep_programs_are_read_on_a_2_mib_stack` for loops, branches and functions
  in 20,000 nested blocks and for 20,000 nested call forms and commands, each
  read to its end and, one byte shorter, to its error;
  `a_long_conjunction_has_depth_one_and_needs_a_small_stack` for 10,000
  properties in one fact; and, in `src/program/tests.rs`,
  `deep_units_are_compiled_compared_cloned_and_dropped_on_a_2_mib_stack` for the
  same nestings and for expressions as deep.

### Calls, reserved names and command words

Registered functions (queried from the function registry), the special forms
`piecewise`, `derivative` and `substitute`, and the algebraic literals
`root(p, k)` and `croot(p, k)` parse in value position (and in condition
position, on the left of a comparison or, after `if`, as a value), while bare
`root` and `croot` remain ordinary symbols; condition connectives and
predicates parse in condition position; unknown call heads fail
with `Syntax` at the head name alone; `pi` and `i` parse as named constants,
`undefined` fails with `OutsideDomain` if evaluated, and using any of the three
in a symbol-name slot fails with `Unsupported`; command words are ordinary
symbols.

- **Implemented here.** `identifier`, `condition_identifier`, `condition_call`,
  `value_head`, `value_call_kind`, `call_variable_arg`, `start_binding` and
  `read_one_fact` in `src/syntax/parser.rs`, `build_real_root` and `build_complex_root` in
  `src/syntax/build.rs`, with
  `registry::lookup`/`record` and `is_reserved` of the term core.
- **Evidence.** `function_call_syntax_is_unsupported`,
  `reserved_names_are_unsupported`, `command_words_are_ordinary_names`,
  `failures_come_in_reading_order`,
  `multi_argument_calls_constants_conditions_and_bindings_parse`,
  `algebraic_literal_grammar_is_additive_and_accepts_root_p_k`,
  `algebraic_literal_grammar_rejects_bad_arity_poly_and_index`,
  `complex_algebraic_literal_grammar_is_additive_and_accepts_croot_p_k`,
  `complex_algebraic_literal_grammar_rejects_bad_arity_poly_and_index`,
  `real_set_grammar_is_additive_and_accepts_all_constructors`,
  `real_set_grammar_rejects_invalid_syntax_and_endpoints`,
  `parse_number_field_and_parse_field_element_accept_valid_inputs` and
  `parse_number_field_and_parse_field_element_reject_invalid_inputs`.

### Terms and scopes through their core constructors

The term of an input is built through the public constructors of the term
core, and a scope through `Assumptions::with`, as the
[mapping](../../semantics.md#from-syntax-to-terms) states: operands before
operations from left to right, lazy branch selection in `piecewise`, integer
constant exponents, and strict evaluation everywhere else. `parse` does not
follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
for the exponent 0: through `Term::power` it reads `0^0`, `(x-x)^0` and
`x^0` as 1, which only the documentation states, and the term that it
returns does not name the convention.

- **Implemented here.** `src/syntax/build.rs`, with `integer_exponent` of the
  term core.
- **Evidence.** `exponents_are_integer_constants`,
  `numbers_are_evaluated_strictly`, `the_error_vectors_of_r02`,
  `every_evaluation_of_r02_is_decided_by_the_parser`,
  `multi_argument_calls_constants_conditions_and_bindings_parse` and, in
  `src/term/exponent.rs`, `integers_become_exponents_under_the_same_check`.

### Spans

Every error carries the span that [spans](#spans) states.

- **Implemented here.** The ranges of the tokens and nodes of
  `src/syntax/tree.rs`, the parser error builders in `src/syntax/parser.rs`,
  and `spanned` in `src/syntax/build.rs`.
- **Evidence.** `syntax_errors_carry_the_span_of_their_text`,
  `errors_of_the_term_core_carry_the_span_of_their_node`,
  `request_failures_carry_the_span_of_their_step`,
  `multi_argument_calls_constants_conditions_and_bindings_parse`,
  `extended_entry_points_enforce_exact_resource_bounds`,
  `cancellation_at_every_charge_point_across_entry_points`,
  `real_set_grammar_rejects_invalid_syntax_and_endpoints`,
  `real_set_parser_enforces_limits_cancellation_and_2mib_stack`,
  `parse_number_field_and_parse_field_element_accept_valid_inputs`,
  `parse_number_field_and_parse_field_element_reject_invalid_inputs`, and, in
  `src/syntax/tests.rs`, `chains_keep_the_ranges_of_their_operations`,
  `powers_and_negations_keep_their_ranges`,
  `real_set_stage_one_tree_tracks_shapes_and_ranges` and
  `number_field_and_element_stage_one_trees_track_ranges`; in
  `src/program/tests.rs`, `a_node_is_checked_and_charged_at_its_own_range`; and,
  in `src/error.rs`, `a_default_span_fills_only_a_missing_span`.

### Order of failures

An input that breaks more than one rule fails with the first failure in
reading order, as the [errors](#errors) state.

- **Implemented here.** The two-stage architecture of `src/syntax.rs`, the
  loop of `src/syntax/parser.rs` reading one token at a time, and immediate
  validation of reserved names in symbol-name slots.
- **Evidence.** `failures_come_in_reading_order`,
  `multi_argument_calls_constants_conditions_and_bindings_parse`,
  `real_set_grammar_rejects_invalid_syntax_and_endpoints`,
  `parse_number_field_and_parse_field_element_reject_invalid_inputs`, and, in
  `tests/syntax_properties.rs`,
  `full_inputs_give_only_the_listed_errors_with_spans_in_the_input` and
  `the_model_reads_the_examples_of_the_documents`.

### Display text reads back

The display text of every canonical value term parses back through `parse`
into the same term, the display text of every canonical condition term parses
back through `parse_condition` into the same condition, the display text of
every canonical `RealSet` parses back through `parse_real_set` into the same
real set, and the display text of every embedded `NumberField` and
`FieldElement` parses back through `parse_number_field` and
`parse_field_element` into the same field or element, under limits that admit
the text. So does the
[text of an assumption scope](../assumptions/contract.md#text-of-a-scope) that
has facts through `parse_scope`, into the same scope.

- **Implemented here.** The extended grammar covering named constants, real and
  complex algebraic constants (`root(p, k)` and `croot(p, k)`), registered
  calls, formal calls (`piecewise`, `derivative`, `substitute`), rank-7
  conditions, canonical real sets (`reals()`, `union(...)`, and the eight
  interval constructors), embedded number fields (`field(p, k)`),
  self-contained field elements (`field_element(field(p, k), e)`), and the signs
  of [assumption scopes](#assumption-scopes).
- **Evidence.** `the_display_of_a_term_reads_back`; in
  `src/assumptions/tests.rs`,
  `mask_basis_covers_every_constructible_six_class_mask_exactly` for a scope
  with each of the 26 masks, and `format_scope_orders_names_and_signs`; and, in
  `tests/syntax_properties.rs`,
  `scopes_of_up_to_three_facts_read_as_their_facts_and_read_back`,
  `display_text_reads_back_as_the_same_term`,
  `seeded_1000_displayed_terms_and_conditions_parse_back_equal`,
  `seeded_1000_real_algebraic_and_term_constants_display_parse_roundtrip`,
  `seeded_1000_complex_algebraic_and_term_constants_display_parse_roundtrip`,
  `seeded_1000_real_set_display_parse_roundtrip` and
  `seeded_1000_number_field_and_field_element_display_parse_roundtrip`.

### Accounting under the request context

Every step is charged as [charges](#charges) state, and the charges do not
depend on the limits.

- **Implemented here.** `next_token` and `command_name` in
  `src/syntax/lexer.rs`, `SyntaxParser::complete`, `read_property` and
  `insert_unique_binding` in `src/syntax/parser.rs`, `entry_key` in
  `src/syntax/parser/collection.rs`, the charges of `src/syntax/build.rs`
  and `src/value/collection/literal.rs`, and `Compiler::complete` in
  `src/program/compile.rs`.
- **Evidence.** `charges_follow_the_charge_table`, the charge of a rejected
  node in `syntax_nodes_are_checked_against_max_nodes`,
  `extended_entry_points_enforce_exact_resource_bounds`,
  `cancellation_at_every_charge_point_across_entry_points`,
  `real_set_parser_enforces_limits_cancellation_and_2mib_stack`,
  `parse_number_field_and_parse_field_element_accept_valid_inputs`,
  `tokens_cover_the_input_and_charge_its_bytes` in `src/syntax/tests.rs`,
  `representative_literals_have_their_costs_and_charges` and
  `a_failed_charge_of_the_building_names_the_place_of_its_step` in
  `tests/literals.rs`, and
  `the_entry_points_charge_the_reading_and_then_every_node` in
  `src/program/tests.rs`.

### Arbitrary input

Every input gives a value, a compiled unit or an error of the kinds that
[errors](#errors) list, and never a panic.

- **Implemented here.** The whole component.
- **Evidence.** In `tests/syntax_properties.rs`,
  `restricted_inputs_give_a_term_a_syntax_error_or_a_resource_limit`,
  `full_inputs_give_only_the_listed_errors_with_spans_in_the_input`,
  `seeded_10000_random_syntax_inputs_never_panic`,
  `seeded_2000_random_real_set_inputs_never_panic` and
  `seeded_2000_random_number_field_inputs_never_panic`; for literals, in
  `src/syntax/literal_tests.rs`, `seeded_20000_random_literals_never_panic`
  and `seeded_15000_written_literals_use_every_production`, and, through
  `parse_literal` in `tests/literal_properties.rs`,
  `random_texts_give_a_value_or_an_error_in_the_text` and
  `random_literals_are_read_and_their_edits_never_panic`; and for programs and
  user functions, in `src/syntax/program_tests.rs`,
  `seeded_20000_random_programs_never_panic`, and, through the four entry points
  that take a table, in `src/program/tests.rs`,
  `seeded_10000_random_texts_are_read_or_fail_at_whole_characters` and
  `seeded_2000_written_programs_use_every_production_and_command`.

## Testing obligations

1. **Grammar.** The first five cases of the answer vectors, the evaluations,
   parse to their answers, among them `-2^2 + 2^3^2` to 508, and every other
   evaluation of the answer vectors parses to its answer or fails with the
   kind of its result; each precedence level, each associativity, each place
   of a unary minus, registered calls, special forms (`piecewise`,
   `derivative`, `substitute`), named constants, `undefined`, conditions,
   bindings and assumption scopes has coverage.
2. **Literals.** `1.5` is $3/2$ through the decimal literal function, and
   `.5`, `1.` and `1e-3` each fail with `Syntax` and a span.
3. **Limits.** Negative cases for `max_input_bytes`, `max_nodes` and
   `max_depth` across entry points, each a `ResourceLimit` with its `LimitId`
   and a span; the three depth cases of the answer vectors, and their limits
   of integer bits and of an exponent, under their limits.
4. **Depth.** 20,000 nested parentheses on a thread with a stack of 2 MiB give
   a result with `max_depth` raised, and `ResourceLimit` under the default
   limits, and an input whose term has the depth 20,001 is built on the same
   stack; none overflows the stack.
5. **Calls, reserved names, lazy `piecewise`, command words.** Registered
   functions and special forms parse; unknown call heads fail with `Syntax`
   at the head name alone; arity mismatches and empty argument lists of
   registered functions and special forms fail with `Syntax` over the whole
   call; duplicate bindings in `substitute` fail with `Syntax` at the duplicate
   name during reading; `pi` and `i` parse as constants; `undefined` fails with
   `OutsideDomain` when evaluated and is skipped in the unselected branch of a
   reduced `piecewise` (including `(undefined)`); reserved names in symbol-name
   slots fail with `Unsupported`; and command words are ordinary symbols.
6. **Spans.** Typical syntax errors, condition/binding/scope errors, errors
   of the term core and assumption system, and request failures carry the
   spans of this contract, and reading-order examples fail in reading order.
7. **Work.** Tests pin the charges of representative inputs (including exact
   release 0.1 charges) and check that charges do not depend on limits.
8. **Random input and round trips.** Property tests from fixed seeds in
   `tests/syntax_properties.rs`, written by an author other than the author
   of the parser:
   - 10,000 inputs over an alphabet without `/`, `^` and letters: digits,
     `.`, `+`, `-`, `*`, parentheses, spaces and some characters outside the
     syntax, among them characters outside ASCII; each gives a term, a
     `Syntax` error or a `ResourceLimit`, and none panics;
   - 10,000 inputs over the full alphabet of the grammar (including calls,
     comparisons, commas, `=`, `:`, `&`, `!`) with the same extra characters;
     none panics, and each gives a value or an error of a kind that
     [errors](#errors) list; the inputs of `parse_scope` have `&` and `!` in and
     out of place, and each has the result, the span and the work of a model of
     the grammar of scopes;
   - 1,000 round trips: random canonical value terms (including constants,
     registered calls and formal calls) and condition terms displayed and
     parsed back through `parse` / `parse_condition` equal the original term
     (`Term::equals`), plus 1,000 fixed-seed canonical `RealSet` values
     (rationals, irrationals, singletons, rays, `reals()`, `union()` and
     multi-interval unions) displayed via `RealSet::format_display` and parsed
     back through `parse_real_set` equal the original set (`RealSet::equals`),
     plus 1,000 fixed-seed embedded `NumberField` and `FieldElement` values
     (degrees 1..=6, real and non-real embeddings, rational/negative/inverted/general
     elements) displayed via `format_number_field` / `FieldElement::format_display`
     and parsed back through `parse_number_field` / `parse_field_element` equal
     the original field and element (`same_parent` / `FieldElement::equals`).
9. **No message text.** No test asserts the message of an error; tests
   compare the kind, the span and the exceeded limit. A test may compare the
   messages of two readings with each other, or check that a message does not
   repeat a name of the input, but it writes out no message.
10. **Literals.** Every example of the
    [productions of literals](#examples-of-the-productions-of-literals) gives
    its nodes and ranges, or its error kind and span; strings, keys, repeated
    keys, limits, charges at every charge point, and the terms of elements
    have cases of their own; an expression reads in `literal_input` as in
    `input`, and no other start symbol reads a literal; none of 20,000 inputs
    from a fixed seed, put together from pieces of literals or made from the
    examples, panics; and each of 5,000 inputs from a fixed seed that the
    productions of literals make is read with the charges that they count,
    with every production and special form in at least 100 of them, while none
    of 10,000 inputs made from the same productions, with one character
    replaced or with repeated keys and reserved names, panics. Through
    `parse_literal`, every positive example, but for the one that needs
    `UserCallTable`, has its value; both ways of writing each container give
    the same value; a bare name is a truth value, a named constant or a symbol,
    and `undefined` fails; representative literals have pinned costs and
    charges, succeed with exactly the work, nodes and bytes that they need, fail
    with one unit less of each, and are cancelled at every charge; a root of a
    quadratic polynomial needs one frame; every part of a value that does not
    fit, and every charge of the building that fails, is reported at its place;
    the depth is checked at its bound; the work of nested lists is at most 2.5
    times as much for twice the depth, and so are the comparisons for twice as
    many keys; and 12,000 inputs from fixed seeds give a value or a listed error
    in the text without a panic, with every production in at least 300 of the
    2,000 that the productions make.
11. **Unchanged input.** An extension of the grammar changes no outcome and no
    work of the 28,971 operands of `tests/syntax_corpus.rs`; the pinned
    constants of that file never change. The same holds for the words of
    programs in the start symbols that read no program, whose outcomes and work
    `src/syntax/keyword_tests.rs` pins as they were before the grammar had
    programs.
12. **Programs and user functions.** Every example of the
    [productions of programs](#examples-of-the-productions-of-programs) gives
    its nodes and ranges, or its error kind and span. Each word of programs has
    cases as a word of a program and as a name in a start symbol that reads no
    program, and `call`, `run`, `let`, `in`, `then` and `else` also as names in
    a program; each of the 38 built-in names is refused as the name of a
    function and after `call`, and changes nothing in a table, in value
    position, in a condition and in an expression; a function is hidden by a
    local name of each sort from the place where that is declared to the end of
    its scope, and no longer, and by no variable of a substitution, a
    derivative or a root; an empty table reads expressions as without one, with
    the same charges. Each of the 22 commands is tried with each number of
    operands from 0 to 8, and each operation of the command entry outside the
    list is refused at its name. The nodes, the levels with the tokens that
    open them, and the charges of representative inputs are pinned, and a
    reading fails with one unit of work, one node or one byte less than it
    needs, at every smaller amount of work and nodes, and when it is cancelled
    at any charge. Where a node, a level or a name is checked at one token and
    the input is wrong at the next, or the other way round, the error that
    comes first is pinned. Blocks, call forms and commands nested 20,000 deep
    are read on a stack of 2 MiB, and none of 20,000 inputs from a fixed seed,
    put together from pieces of programs or made from the examples, panics.
13. **Compiled units.** Every construct has a case that pins the node that it
    compiles to, a truth value in both of its places among them, and so has each
    property, relation, registered function and command. For each of the four
    entry points that take a table, the nodes, the depth and the charges of
    representative inputs are pinned: they succeed with exactly the work, the
    nodes and the depth that they need, fail with every smaller amount of work
    or nodes and with one level less, and are cancelled at every charge, and
    what the request retains is the same afterwards. The span of every node of
    representative inputs and the order of the three checks of a node are
    pinned. With an empty table, the 21,337 operands of `input` among those of
    `tests/syntax_corpus.rs` are read to the same tree or the same error as
    without one, with the same work. Loops, branches, local functions, call
    forms, commands and expressions nested 20,000 deep are compiled, compared,
    cloned and dropped on a stack of 2 MiB. Through each of the four entry
    points, 10,000 texts from a fixed seed, put together from tokens, words and
    pieces of the grammars, give a unit or an error. From another seed, 500
    inputs for each entry point, which together use every production of programs
    at least 100 times and every command at least 20 times, give a unit, and
    with one change each a unit or an error. Each of these errors is a `Syntax`,
    `InvalidBinding` or `Unsupported` fault or a `ResourceLimit`, with a span
    between characters of the text.
14. **Assumption scopes.** Every example of the
    [productions of scopes](#examples-of-the-productions-of-scopes) gives its
    scope, or its error kind and span. `&` and a bare `!` are tokens of
    `LexMode::Scope` and start none in the other modes, and `!=` stays one token
    in all three. Each of the 324 ordered pairs of a property or its negation,
    joined with `&` and as two facts, gives the intersection of the two, 225
    pairs, or a contradiction at the first property that leaves nothing, 99
    pairs. The text of a scope with each of the 26 masks reads back as the same
    scope. Whitespace around the signs changes the work alone. Signs out of place
    fail at the token found, a syntax error comes before a contradiction, and a
    failure of the charge of a sign before the syntax error at it. A scope with
    negations is read, built and written with exactly the work, the nodes, the
    storage bytes and the output bytes that it needs, fails with one less of
    each, and is cancelled at every charge. A fact with 10,000 properties is read
    on a small stack with a `max_depth` of 1. Every operation with a `scope`
    operand takes a scope with negations, and a scope without signs that does not
    read has the error line that it had before there were signs. Of all 597,871
    texts of up to six of nine pieces, none with `&` or `!`, digests taken before
    there were signs pin the scope, or the span of the error, and the work. Every
    list of one to three facts over two symbols, with and without `!` and up to
    an exchange of the symbols, is read as its facts, and each different scope is
    written and read back. The nodes are counted over all the facts of a scope.
15. **Terms in the place of nodes.** A symbol in its own place changes neither
    the result nor the work, but for the charge of making the symbol. A term in
    the place of a name gives the result of the input with the term written there
    in parentheses, in expressions and in conditions, and the term of any node
    can stand in its place, also that of the call of a user function, which has
    no term of its own. The nodes that count as built, after a failure too, the
    places that the others still have for a term, the three refusals of a
    place, and the span of the charge are pinned, and a tree of 10,000 levels
    with a term at its bottom is built on a small stack.

## Extractability

The parser is at tier A1, and no proof is planned for it. It is written in
the style of the provable subset of Rust that the term core follows, the krepi
convention on the provable subset, so that it can join a proof target without
a rewrite; none of its code has been extracted. The compiler,
`src/program/compile.rs`, is not a part of what this section lists: the
[program contract](../program/contract.md#extractability) states its tier.

- **Constructs.** No function item is passed as a value (R1), no
  `Iterator::any` (R2) or `Iterator::flatten` (R3) is called, and no closure
  is given to a combinator, an adapter or a parameter (R4): `match` takes the
  place of combinators, and scans are index loops over bytes or slices. No
  mutable borrow of an element is held across a write to another value (R5).
  The enumerations have names that are unique in kalyx: `LexMode`,
  `SyntaxTokenKind`, `SyntaxOperator`, `SyntaxShape`, `SyntaxLiteral`,
  `SyntaxIntervalKind`, `SyntaxSetShape`, `SyntaxChainKind`,
  `SyntaxCallKind`, `SyntaxHead`, `SyntaxCollectionKind`,
  `SyntaxCollectionForm`, `SyntaxArgRole`, `SyntaxFrame`, `SyntaxBuildStep`,
  `SyntaxElement`, `SyntaxProgramStep`, `SyntaxProgramFrame`,
  `SyntaxProgramShape`, `SyntaxProgramValue`, `SyntaxProgramCondition`,
  `SyntaxFunctionBody`, `SyntaxCommandOperand` and `ProgramOperandKind`, and,
  in `src/value/collection/literal.rs`, `LiteralContent`, `LiteralStep`,
  `LiteralItem` and `LiteralRoot` (R6). The name of `SyntaxStep` is not unique:
  `src/functions/build.rs` has a private enumeration of the same name. No proof
  target extracts either of the two. R7 concerns Lean code, which the component
  does not have.
- **Loop shapes.** A function has at most one loop, at the top level of its
  body, and no function with a loop returns early before the loop while owning
  drop values; byte slices, operand lists, binding lists, fact lists, the list
  of the commands, the open frames above the construct that awaits a word and
  the order of the keys of a literal are walked by index loops, the characters
  of a string by `while let` over a step function, the builder slots and the
  names of a record by `while let` over `Vec::pop`, the builder steps by
  `while let` over `stack.pop()`, scope facts, the properties of a fact and the
  parameters of a function by `while more`, the local names of a scope that ends
  by a `while` over the length of their list, and the parser steps and the steps
  of the value of a literal by `while let` over a step function called with `?`;
  no loop condition is a macro.
- **Frames and state.** The frames of the parser, the steps of the builder and
  the open containers of a literal hold copied scalars and owned data: vectors,
  the keys of a collection and the built elements of a literal. A step of the
  value of a literal can hold the element built last, which is owned as well.
  A frame of a command holds a copy of its row of the list, whose names are
  static text. No frame has a lifetime parameter, since the source is passed to
  each function that reads it. Two structures have one, for the table of user
  functions, which they borrow while an input is read: `SyntaxCalls`, which
  also holds the names of the table that are hidden, and `SyntaxParser`, the
  state of the parser, which holds it.
- **Integer conversions.** `usize` to `u64` is an `as` cast, which loses
  nothing on the 64-bit targets that the library supports; an exponent
  becomes an `i64` by an `as` cast of its magnitude after the bound check of
  `integer_exponent`, and that magnitude comes from `Integer::magnitude_u64`
  of the exact numbers. No `try_from`, `unsigned_abs` or `From` conversion
  between machine integers is used.
- **Design rules.** The check of the input bytes and depth 1 comes before any
  charge, and the check of a node count before the charge and write of its
  node; a level is checked after the charge of the token that opens it and
  before its frame is pushed; a number literal is charged as a token before
  `literal_at` checks it; and in the value of a literal, the depth of a term
  and the cost of a key or an element are checked before the charge for taking
  it, and a container is opened after both (1). The tree, frame stack, fact
  list, builder stack and the open containers of a literal with their built
  elements are allocated at run time and bounded by the input bytes,
  `max_nodes` and `max_depth`; tokens are copied values and are never stored;
  rules 2 and 3 are written for kernels and do not apply. Every loop is bounded
  by charged steps or postorder node indices (`child < parent`), or, without a
  charge, by the bytes after a word up to its `(`, the 22 rows of the list of
  the commands, or the frames that the token after them completes (4). Operand
  levels, syntax node counts, source ranges and the cost of the keys and
  elements taken so far are explicit fields (5). The one public type,
  `UserCallTable`, has a private field and no invariant, since every map from
  names to numbers is a table, so no compile-time guard is needed (6). There is
  no `cfg` other than the test modules and the
  `#[cfg_attr(not(test), expect(dead_code, ..))]` of
  `SyntaxTerms::is_built`, which changes a lint and not the code (7). There is
  no `Cell` and no `RefCell` (8), and the library forbids `unsafe` code (9).
- **External declarations.** No code has been extracted, so this list follows
  the records that the [term core](../terms/contract.md#extractability) cites.
  Recorded as external: `Vec::pop`, `Vec::is_empty`, `str::len`, `String::len`,
  `str::as_bytes`, `String::new`, `String::push`, the equality of `str`, also
  in a `match` on string literals, and `std::mem::take` with `Default` for
  `Vec`. Recorded as translated with library models: `Vec::push`, indexing and
  `len` of `Vec` and slices, and `std::mem::replace`. The machine-integer
  operations `saturating_add` and `saturating_sub` on `usize` and `u64` are not
  recorded as external, as for the term core, and the step of `str::chars`, its
  `next`, is recorded as opaque in the library of the tools, without a model.
  Not recorded: `Vec::new`, `Vec::with_capacity`, `Vec::reverse`, the `vec!`
  macro, `slice::get`, `slice::get_mut`, `slice::last`, `slice::last_mut`,
  `slice::contains`, `str::get` with a range, `str::strip_prefix`,
  `str::starts_with`, `str::split_once`, `str::parse` for `Property`,
  `String::from`, the dereference of `String`, `Default` for
  `String` in `std::mem::take`, `BTreeSet::new` and `BTreeSet::insert` (for
  duplicate binding checks in `substitute`, for the parameters of a function,
  for the names that hide functions and for the keys of literals, `MapKey`),
  `BTreeSet::from` for an array, `BTreeSet::contains` and `BTreeSet::remove`,
  `BTreeMap::new`, `BTreeMap::insert`, `BTreeMap::get`,
  `BTreeMap::get_key_value`, `BTreeMap::len` and `BTreeMap::is_empty`, with the
  derived traits of `UserCallTable`, `Option::copied`, `Option::take`,
  `Option::is_none`, `Option::is_some`, `Result::is_ok`, `char::len_utf8`,
  `char::is_control`, `char::to_digit`, `char::from_u32` and `char::from` for a
  byte. An extraction also needs the operations of `Rational` and `Integer`
  (`is_integer`, `is_negative`, `numerator`, `Rational::literal_at`,
  `Integer::magnitude_u64`, `Integer::negated`, `Clone` of `Integer`), the
  context methods (`check_at`, `check_bound_at`, `check_storage_at`,
  `charge_at`, `check_width_at`, `mark`, `restore`) with `Storage::new` and
  `Storage::ZERO`, the public constructors and accessors of `Term` with its
  `StorageCost::storage`, and the shared helpers (`integer_exponent`,
  `is_reserved`, `starts_name`, `continues_name`, `is_digit`,
  `character_length`), `registry::lookup` and `registry::record`,
  `Assumptions::new`, `Assumptions::with` and `Property::from_str`,
  `NumberField`, `Rationals`, `PolynomialRing::new`, `PolynomialRing::expand`,
  `Polynomial::degree`, `RealAlgebraic::from_root`,
  `ComplexAlgebraic::from_root`, `number_field_from_polynomial`,
  `FieldElement::from_term`, `evaluate_algebraic_term`,
  `RealSet::{reals, empty, interval, union}`, `Endpoint`, `Span::new`,
  `Error::new`, `Error::kind` and `Error::with_default_span`. Of the
  [value model](../value/contract.md#extractability) it needs `MapKey` with its
  `Clone` and `Ord`, `Value::from_term`, `Value::from_truth`,
  `Value::from_text`, `Value::from_list`, `Value::from_tuple`,
  `Value::from_record`, `Value::from_map` and `Value::clone_checked`, `Clone`
  of `Value`, `TRUTH_STORAGE` and `truth_from_bool`, and these items inside the
  collection values: the stored form `Tree` with its `Drop`; the fields of
  `Text`, `List`, `Tuple`, `Record` and `Map`, which `literal.rs` builds
  directly; and `CostSum`, `container`, `text_cost`, `grow`, `to_tree`,
  `sorted_order`, `has_repeated_key`, `Key::logical_bytes` and `is_identifier`.
  Of the [compiled units](../program/contract.md#extractability) it needs
  `from_tree` of each.

## Current deviations

None: the code and the tests follow every rule above.
