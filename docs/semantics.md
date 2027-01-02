# Input syntax and semantics

This document states the one grammar of the input of kalyx, the text of an
expression, condition, binding, assumption scope, real set, embedded number
field, number-field element, literal, user function, program, or call that the
library is given, and how that text becomes a term of the
[term core](components/terms/contract.md), an
[assumption scope](components/assumptions/contract.md), a
[canonical real set](components/real-sets/contract.md), an
[embedded number field or field element](components/real-roots/contract.md), a
[value](components/value/contract.md), or a
[compiled unit](components/program/contract.md). The
parser exposes twelve entry points in `kalyx::syntax`: `parse` (also
`kalyx::parse`), `parse_condition`, `parse_binding`, `parse_scope`,
`parse_real_set`, `parse_number_field`, `parse_field_element`,
`parse_literal`, `parse_with_calls`, `parse_user_function`, `parse_program`, and
`parse_call`. Its
[contract](components/syntax/contract.md) states the limits of the parser
with their measures, its charges, its spans and errors, and its tests. The
section [output lines](#output-lines) states the bytes of the one output
format of the library, the line that the command entry writes for the
outcome of a request, the section [value kinds](#value-kinds) the table of
the kinds of values that a line writes, and the last section,
[the command-line program](#the-command-line-program), the forms of the
program `kalyx`, its line format and its exit statuses. The additive grammar
extensions of release 0.3 are stated in
[release 0.3 grammar extensions](#release-03-grammar-extensions) and detailed
with per-production examples in the syntax contract: those of
[collection and string literals](components/syntax/contract.md#collection-and-string-literals),
which `parse_literal` reads, those of
[programs and user functions](components/syntax/contract.md#programs-and-user-functions),
which the last four entry points read, and those of
[assumption scopes](components/syntax/contract.md#assumption-scopes), which
`parse_scope` reads.

**Status.** The grammar of this release reads value expressions (numbers, the
named constants `pi` and `i`, `undefined`, identifiers, calls of registered
functions, the special forms `piecewise`, `derivative` and `substitute`, and
real and complex algebraic literals `root(p, k)` and `croot(p, k)`, the binary
operators `+`, `-`, `*`, `/` and `^`, parentheses and unary minus), conditions (`true`, `false`, comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`,
property predicates `is_<property>`, `defined`, and the connectives `not`,
`and` and `or`), bindings (`identifier = expression`), assumption scopes
(`identifier: property, ...`, where `&` joins properties of one symbol and `!`
negates one), real sets (`reals()`, `union(...)`, and the
eight interval constructors `Icc`, `Ico`, `Ioc`, `Ioo`, `Ici`, `Iic`, `Ioi`
and `Iio`), embedded number fields (`field(p, k)`), self-contained
number-field elements (`field_element(field(p, k), e)`), and literals (truth
values, strings, lists, tuples, records and maps, and expressions), and is
implemented in `src/syntax.rs` and `src/syntax/`, with the building of the
values of literals in `src/value/collection/literal.rs`. The grammar of
[programs and user functions](#release-03-grammar-extensions) is implemented
there as well, with the compiling of what it reads in `src/program/compile.rs`.
Later releases extend the grammar as
[the single-grammar rule](#the-single-grammar-rule) states. The output lines
are implemented in `src/command/line.rs`, and the command-line program in
`src/main.rs`.

## The single-grammar rule

kalyx has one input grammar. Every expression, condition, binding,
assumption scope, real set, embedded number field, field element, literal, user
function, and program that the library reads is read by this grammar, except
that the command entry itself splits an operand of the role `binding` at its
`=`, a ball literal of `approx` into its bounds and the display text of a
precision into its parts, and reads only the expressions in them by the
grammar. It also reads the operands that hold none of these texts, such as a
list of names, a number of bits or the `-` that `approx` takes for the empty
scope; the
[metadata of the roles](components/cli/contract.md#read-only-dispatch-table-metadata-api)
says how each role is read. Any other feature that needs more syntax extends
this grammar; it never writes a scanner or a parser of its own. An extension
only adds productions for input that the grammar rejects, and never changes the
meaning or the canonical form of input that the grammar accepts: an input
accepted by an earlier release reads the same in every later release. For this
reason juxtaposition and number literals beyond the forms `1` and `1.5` remain
errors today, so that later releases can give them a meaning. An input that
reads the same can still run out of a limit in one release and not in another,
after a correction of a charge or of a check,
as the [contract of the command entry](components/command/contract.md#command-entry)
states. The term core can also give such an input another canonical form, as
[changed results of released operations](components/command/contract.md#changed-results-of-released-operations)
lists for release 0.3.

The rule covers the text of operands. The arguments of the command-line
program and the tab-separated fields and limits of its input lines frame a
request around that text and are outside the grammar; see
[the command-line program](#the-command-line-program).

## Grammar

The grammar in ISO EBNF, where `,` is concatenation, `|` alternation,
`{ ... }` repetition, `[ ... ]` an option and `? ... ?` a set described in
words:

```text
input           = expression ;
condition_input = condition ;
binding_input   = binding ;
scope_input     = fact , { "," , fact } ;
set_input       = set ;
field_input     = field ;
element_input   = element ;

expression      = term , { ( "+" | "-" ) , term } ;
term            = unary , { ( "*" | "/" ) , unary } ;
unary           = "-" , unary | power ;
power           = primary , [ "^" , unary ] ;
primary         = number
                | value_call
                | identifier
                | "(" , expression , ")" ;

value_call        = registered_call
                  | piecewise_call
                  | derivative_call
                  | substitute_call
                  | real_root_call
                  | complex_root_call ;
registered_call   = ? a function name held by the function registry ? , "(" , expression , { "," , expression } , ")" ;
piecewise_call    = "piecewise" , "(" , condition , "," , expression , "," , expression , ")" ;
derivative_call   = "derivative" , "(" , expression , "," , identifier , "," , expression , ")" ;
substitute_call   = "substitute" , "(" , expression , "," , binding , { "," , binding } , ")" ;
real_root_call    = "root" , "(" , expression , "," , expression , ")" ;
complex_root_call = "croot" , "(" , expression , "," , expression , ")" ;
binding         = identifier , "=" , expression ;

condition       = "true"
                | "false"
                | connective_call
                | predicate_call
                | comparison ;
connective_call = "not" , "(" , condition , ")"
                | ( "and" | "or" ) , "(" , condition , "," , condition , { "," , condition } , ")" ;
predicate_call  = ( "defined" | property_head ) , "(" , expression , ")" ;
property_head   = "is_" , property_name ;
comparison      = expression , relation , expression ;
relation        = "==" | "!=" | "<" | "<=" | ">" | ">=" ;

fact            = identifier , ":" , prop_conj ;
prop_conj       = prop_lit , { "&" , prop_lit } ;
prop_lit        = [ "!" ] , property_name ;
property_name   = "complex" | "real" | "integer" | "positive" | "negative"
                | "nonnegative" | "nonpositive" | "zero" | "nonzero" ;

set             = "reals" , "(" , ")"
                | "union" , "(" , [ interval , { "," , interval } ] , ")"
                | interval ;
interval        = ( "Icc" | "Ico" | "Ioc" | "Ioo" ) , "(" , expression , "," , expression , ")"
                | ( "Ici" | "Iic" | "Ioi" | "Iio" ) , "(" , expression , ")" ;

field           = "field" , "(" , expression , "," , expression , ")" ;
element         = "field_element" , "(" , field , "," , expression , ")" ;

number          = digit , { digit } , [ "." , digit , { digit } ] ;
identifier      = ( letter | "_" ) , { letter | digit | "_" } ;
letter          = ? an ASCII letter, "A" to "Z" or "a" to "z" ? ;
digit           = ? an ASCII digit, "0" to "9" ? ;
```

The [lexical rules](#lexical-rules) below add what the productions do not
show: where whitespace may stand, how far a number literal extends, the
reserved names, the registered function names and two-token lookahead in
condition position.

### Precedence and associativity

From the tightest binding to the loosest:

| Operators | Associativity | Examples |
| --- | --- | --- |
| Parentheses and calls | grouping | `(1+2)*3` is 9; `sin(x)^2` is $(\sin x)^2$ |
| `^` | right | `2^3^2` is $2^9 = 512$; `(2^3)^2` is 64 |
| unary `-` | prefix | `-2^2` is $-4$; `(-2)^2` is 4; `-3^2*2` is $-18$ |
| `*`, `/` | left | `8/4/2` is 1; `2/3*3` is 2 |
| `+`, `-` | left | `5-2-1` is 2 |
| `==`, `!=`, `<`, `<=`, `>`, `>=` | non-associative (conditions only) | `x + 1 <= 2*y`; `0 < x < 1` is a syntax error |

So `-2^2 + 2^3^2` is $-4 + 512 = 508$.

- **Unary minus.** A unary minus binds less tightly than `^` and more tightly
  than `*` and `/`. It may start every value operand: the input, the contents
  of parentheses, a value argument of a call, the right-hand side of a binding,
  either side of a comparison, the operand after a binary operator and the operand of
  another unary minus. So `2*-3+4` is $-2$, `1--1` is 2 and `--2` is 2.
- **Unary minus after `^`.** It may follow `^`: the exponent of a power is a
  `unary`, which may itself be a power. So `2^-2` is $2^{-2} = 1/4$, `-2^-2`
  is $-1/4$, and `2^-1^2` is $2^{-(1^2)} = 1/2$.
- **No unary plus.** `+1` and `1++2` are syntax errors.
- **Disjoint value and condition classes.** Values and conditions never mix
  implicitly. Comparisons, `true`, `false`, `not`, `and`, `or`, `defined` and
  `is_<property>` are recognized as conditions only in condition position
  (`condition_input`, the first argument of `piecewise`, the arguments of
  `not`, `and` and `or`, and the condition of an `if` in a program). In
  condition position, two-token lookahead distinguishes a bare `true` or
  `false` (truth literal, so `true == x` fails at `==`, while `(true) == x`
  compares the symbol `true` with `x`), a condition head followed by `(`
  (`not(`, `and(`, `or(`, `defined(`, `is_<property>(`), a value call followed
  by `(` starting the left-hand side of a comparison (`sin(x) > 0`), and any
  bare identifier such as `not == 1` or `defined + 1 >= 0` starting the
  left-hand side of a comparison. In a literal and in a value of a program,
  `true` and `false` are truth values, so after `if`, `(true) == x` compares a
  truth value with `x`. After `if`, a value may also stand in place of a
  condition: a call form, a command, or, when `then` follows it, what would be
  the left-hand side of a comparison, as in `if sin(x) then`. The `if` decides
  on that value.

### Lexical rules

- **Characters and whitespace.** The input is UTF-8 text, and every token is
  ASCII. Whitespace, which is space, tab, line feed, form feed and carriage
  return, separates tokens and has no other meaning. The punctuation and
  operator tokens of every start symbol are `+`, `-`, `*`, `/`, `^`, `(`, `)`,
  `,`, `=`, `==`, `!=`, `<`, `<=`, `>` and `>=`. Which other tokens there are
  depends on the lexical mode that the start symbol chooses: `scope_input` also
  has `:`, `&` and a `!` that no `=` follows, and `literal_input`, `fn_input`,
  `program_input` and `call_input` have `:`, `:=`, `;`, `[`, `]`, `{`, `}` and
  string literals, as the table of
  [lexical domains and reserved tokens](#lexical-domains-and-reserved-tokens)
  and the [lexical modes](components/syntax/contract.md#lexical-modes) of the
  contract state. The two-byte
  operators `==`, `!=`, `<=` and `>=` are scanned greedily. Any character that
  starts no token of the mode (such as a `:`, an `&` or a `!` without its `=` in
  `input`, a vertical tab or, outside a string literal, any character outside
  ASCII) is a syntax error with the span of the whole character: `1+λ` fails at
  bytes 2 to 4.
- **Number literals.** A number literal starts with a digit or a point, and
  the token runs over every ASCII letter, digit, `_` and point that follows
  without whitespace. The whole run is one literal, and in this release it
  must have the form of `number`: one or more digits, optionally followed by a
  point and one or more digits. `.5`, `1.`, `1e3`, `1.2.3`, `2x` and `1_000`
  are therefore each one literal that fails with a syntax error at its first
  character outside that form, or with an empty span at its end for `1.`;
  none of them is read as two operands. A sign is an operator, never part of
  a literal, so `1e-3` is the literal `1e`, a `-` and the literal `3`, and
  fails in its first literal, at the `e`. A literal is converted exactly, by
  the decimal literal function of the
  [exact numbers](components/numbers/contract.md#decimal-literals): its
  digits as an integer over $10^k$ for $k$ digits after the point, reduced,
  so `1.5` is $3/2$ and `0.1 + 0.2` is $3/10$.
- **Identifiers.** An identifier is an ASCII letter or `_`, followed by ASCII
  letters, digits and `_`: the rule of
  [symbol names](components/terms/contract.md#symbol-names) of the term core,
  which the parser shares with it. Identifiers are case-sensitive. Not
  followed by `(`, an identifier in value position is a named constant (`pi`,
  `i`), the undefined primary (`undefined`), or an ordinary symbol (`x`,
  `true`, `sin`, `not`, `is_real`, and so on).
- **Reserved names.** `pi`, `i` and `undefined` are reserved: `pi` and `i`
  name the constants $\pi$ and $i$, and `undefined` denotes the undefined
  primary, which is accepted during reading and fails with `OutsideDomain` if
  evaluated during building (so `piecewise(true, 1, undefined)` yields `1`).
  None of the three is a symbol name: where a symbol name is required (the
  variable slot of `derivative`, a binding name in `binding_input` or
  `substitute`, a symbol name in `scope_input`, or the name of a function, a
  parameter, a `let`, a `for` or a call form), each fails with `Unsupported`
  and the span of the name as soon as it is read. An operand of the role
  `binding` is split by the command entry instead, and a reserved name before
  its `=` fails with `InvalidBinding` and the span of the name. The calls
  `pi(x)`, `i(x)` and `undefined(x)` fail with `Syntax` at the name. Names that
  only resemble them, such as `Pi`, `ii`, `pi2` or `undefined_`, are ordinary
  symbols.
- **Calls.** In value position and in condition position, an identifier
  followed by `(`, with or without whitespace between them, is a call. In value
  position, the accepted heads are the eleven functions of the
  [function registry](components/registry/contract.md) (`sin`, `cos`, `tan`,
  `asin`, `acos`, `atan`, `exp`, `log`, `sqrt`, `rootn` and `abs`, whose
  arities come from the registry), the three special forms
  `piecewise`, `derivative` and `substitute`, and the algebraic literals
  `root(p, k)` and `croot(p, k)` (arity 2; bare `root` and `croot` without `(`
  remain ordinary symbols).
  In condition position, the
  accepted condition heads are `not` (arity 1), `and` and `or` (arity at least
  2), `defined` (arity 1), and `is_<property>` (arity 1, where `<property>` is
  one of the nine lowercase property names of `kalyx::assumptions::Property`),
  while a value call head begins the left-hand side of a comparison or, after
  `if`, a value on which the `if` decides. Two more sorts of names are accepted
  heads: in `literal_input` and in the values and conditions of programs, the
  constructors `list`, `tuple`, `record` and `map`; and a user function, where
  the reader takes a `UserCallTable`, as those of
  [user functions, programs and calls](#extended-scope-masks-literals-strings-and-programs)
  do, the table holds the name, the name is not built in, and no local name
  hides it. Any other call head fails with `Syntax` and the span of the head
  name alone. Arity mismatches and empty argument lists where a call needs an
  argument fail with `Syntax` over the whole call; trailing commas fail with
  `Syntax` at `)`. Duplicate binding variables in `substitute` fail during
  reading with `Syntax` at the duplicate name.
- **Real sets.** In `set_input`, the accepted top-level heads are `reals`
  (arity 0), `union` (zero or more comma-separated `interval` items; nested
  `union(...)` and `reals()` inside `union(...)` fail with `Syntax`), and the
  eight interval constructors `Icc`, `Ico`, `Ioc`, `Ioo` (arity 2) and `Ici`,
  `Iic`, `Ioi`, `Iio` (arity 1), whose arguments are `expression`s evaluated
  to exact real algebraic numbers. In value position (`input` and embedded
  expressions), all ten names — along with `inf` and `empty` — remain ordinary
  symbols, and calling any of them in value position fails with `Syntax` at the
  head name alone, unless it is a user function that **Calls** accepts.
- **Number fields and field elements.** In `field_input`, the sole top-level
  head is `field` (arity 2: a univariate irreducible rational polynomial
  expression `p` in one local variable and a 0-based canonical complex
  embedding index `k`). In `element_input`, the sole top-level head is
  `field_element` (arity 2: a `field(p, k)` constructor followed by an
  `expression` in the local generator `a`; any free symbol other than `a` in
  the canonical term of `e` fails with `UnknownSymbol`). In value position (`input` and embedded expressions), both
  `field` and `field_element` remain ordinary symbols, and calling either of
  them in value position fails with `Syntax` at the head name alone, unless it
  is a user function that **Calls** accepts.

### What the grammar does not contain

- **Juxtaposition.** Two operands with no operator between them, such as
  `2 x`, `x y`, `2(x + 1)` or `(x + 1)(x - 1)`, are a syntax error at the
  second operand: `1 pi`, `1 f(x)` and `1 2x` fail with `Syntax` at `pi`, `f`
  and `2x`. A later release may read juxtaposition as multiplication.
  It will never split a number literal: the run of letters, digits, `_` and
  points that follows a digit stays one literal token, so `2x`, `1e3` and
  `1.5` are never read as the products `2*x`, `1*e3` or `1*.5`, and the
  number literals that a later release adds, `.5`, `1.` and scientific
  notation such as `1e-3`, keep their meaning.
- **Command words.** Outside the
  [values of programs](components/syntax/contract.md#grammar-of-programs), the
  grammar has no command words. Operations such as evaluation, expansion and
  differentiation are chosen by the
  [command entry](components/command/contract.md), by the name of the
  operation that a request gives apart from its input, before it gives the
  input to `parse`. Inside an expression, a word such as `eval`, `expand` or
  `diff` is an ordinary symbol, and `diff(x)` fails as an unknown call head
  with `Syntax` at `diff`, unless `diff` is a user function that the input may
  call. At the start of a value of a program, `run` is a word when the name of
  a command and a `(` follow it, and starts a command, which names one of the
  [commands that a program may run](components/syntax/contract.md#commands-that-a-program-may-run).
- **Other notation.** Unary plus, `**`, parenthesized conditions such as
  `(x > 0)`, chained comparisons such as `0 < x < 1`, `|`, `&` and a bare `!`
  outside `scope_input`, `:` outside `scope_input`, `literal_input`, programs,
  user functions and call forms, brackets outside the last four of these,
  bracket interval notation such as `[0, 1)`, bare `inf` or `empty` in
  `set_input`, and operators outside ASCII are not part of the grammar and are syntax errors.

### Release 0.3 grammar extensions

The extensions of this section are implemented: the signs of `scope_input`;
`literal_input` with its entry point `parse_literal`; and the productions of
user functions, programs, calls and commands with `UserCallTable`, the four
entry points that read them, and the
[compiled units](components/program/contract.md#span-free-compiled-ast) that
these return.

Release 0.3 extends the input grammar additively. Of the release 0.1 and 0.2
productions, it extends only `scope_input` and `fact`, and `value_call` for the
readers that take a `UserCallTable`; the other productions and the entry-point
signatures are unchanged. The extensions change neither the canonical forms nor
the behavior nor the error spans nor the work charges of the six non-scope entry
points (`parse`, `parse_condition`, `parse_binding`, `parse_real_set`,
`parse_number_field`, and `parse_field_element`).
`parse_scope` accepts conjunction (`&`) and negation (`!`) of property masks as
well, and `kalyx::syntax` has five new strongly typed entry points (with
`source` first and `context` last, and no new crate-root re-exports):

- `parse_literal(source, context) -> Result<Value>` (`literal_input`)
- `parse_user_function(source, user_calls, context) -> Result<CompiledFunction>` (`fn_input`)
- `parse_program(source, user_calls, context) -> Result<CompiledProgram>` (`program_input`)
- `parse_call(source, user_calls, context) -> Result<CompiledCall>` (`call_input`)
- `parse_with_calls(source, user_calls, context) -> Result<CompiledExpr>` (`input` with `UserCallTable`)

#### Additive ISO EBNF

The productions below extend `scope_input` and `fact`, add `user_call` as an
additive alternative of `value_call` for the readers that take a
`UserCallTable`, and define the new release 0.3 start symbols and nonterminals
alongside the release 0.1 and 0.2 grammar. Those of scopes stand in the
[grammar](#grammar) above as well:

```text
(* Extended scope productions: & and unary ! *)
scope_input     = fact , { "," , fact } ;
fact            = identifier , ":" , prop_conj ;
prop_conj       = prop_lit , { "&" , prop_lit } ;
prop_lit        = [ "!" ] , property_name ;

(* New top-level start symbols *)
literal_input   = lit_expr ;
fn_input        = fn_def ;
program_input   = [ "program" ] , block ;
call_input      = call_form ;

(* Additive call alternative, read with a table of user functions *)
user_call       = ? a name of the table that is neither built in nor hidden ?
                , "(" , [ expression , { "," , expression } ] , ")" ;

(* Collection and string literals *)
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

#### Lexical domains and reserved tokens

The lexer partitions token recognition into three modes so the release 0.1 and
0.2 entry points other than `parse_scope` never observe new tokens:

- `LexMode::Core`: used by `parse`, `parse_condition`, `parse_binding`,
  `parse_real_set`, `parse_number_field`, `parse_field_element`, and
  `parse_with_calls`. Recognizes only the release 0.1 and 0.2 token set.
- `LexMode::Scope`: used by `parse_scope`. Recognizes `:`, and since release 0.3
  `&` and unary `!` for composite and negated assumption masks.
- `LexMode::Extended`: used by `parse_literal`, `parse_user_function`,
  `parse_program`, and `parse_call`. Recognizes `[`, `]`, `{`, `}`, `"`, `:`,
  `:=`, and `;` in addition to the core operators, and the name of a command as
  one token, but only after the word `run` that starts a command.

| Token | Release 0.1-0.2 status | Release 0.3 mode | Release 0.3 syntactic role | Compatibility |
| --- | --- | --- | --- | --- |
| `[`, `]` | `Syntax` | `Extended` | List literals `[e1, ...]` and `[]` in `literal_input` and in the values of programs | The 7 entry points of releases 0.1 and 0.2 still report `Syntax` at the same span |
| `{`, `}` | `Syntax` | `Extended` | 1. Record/Map literals `{k: v}` and `{}` in value position; 2. statement blocks `{ stmt ; ... }` at the start of `program_input` and after `program`, `fn ... :=`, `then`, `else`, and `do` | The 7 entry points of releases 0.1 and 0.2 still report `Syntax`; literal and block positions are syntactically disjoint |
| `"` | `Syntax` | `Extended` | Single-token UTF-8 string literals `"..."` | The 7 entry points of releases 0.1 and 0.2 still report `Syntax` |
| `:` | `scope_input` only | `Scope`, `Extended` | `sym: prop_conj` in `scope_input`; key-value separator `k: v` in `Extended` | The 6 non-scope entry points of releases 0.1 and 0.2 still report `Syntax`; positive `scope_input` unchanged |
| `:=` | `Syntax` (at `:`) | `Extended` | Delayed function definition `fn f(x) := { ... }` only | Not enabled in `Scope` (`x: =` already fails); zero conflict |
| `=` | `binding_input`, `substitute` | All modes | Binding only (`binding_input`, `substitute`, `fn f(x) = EXPR`, local `let x = e`); never an equation or assignment expression | Identical to releases 0.1 and 0.2 |
| `;` | `Syntax` | `Extended` | Sole statement separator inside `block` (no empty statements, no trailing `;`; rejected inside `[...]`) | The 7 entry points of releases 0.1 and 0.2 still report `Syntax` |
| `&`, bare `!` | `Syntax` (except `!=`) | `Scope` only | Composite and negated masks `complex&!real`, `!real` (rejects `!!real`) | All other entry points still report `Syntax` |
| The name of a command, such as `iter-range` | Several tokens: `iter`, `-`, `range` | `Extended`, only after the word `run` that starts a command | The `command_name` of a command, with every `-` that a letter, a digit or `_` follows, and with no whitespace in it | The eight entry points that take no table are unchanged; everywhere else, `-` is the operator |
| `|` | `Syntax` | None (reserved) | Not accepted in release 0.3; reserved for future set-builder and pattern-alternation syntax | All entry points report `Syntax` |
| `.` | Consumed by numbers | Unchanged | Release 0.3 does not accept `r.field`; dot-consumption rules for numbers stay unchanged | Byte-for-byte identical to releases 0.1 and 0.2 |

#### Positional keyword rules

Every new release 0.3 keyword is positional or restricted to its own start
symbol; none is reserved globally in `input`:

| Word class | `input` value position | Followed by `(` | `condition_input` | `literal_input` and the values and statements of programs | Symbol, binding, parameter, or `fn` name slot |
| --- | --- | --- | --- | --- | --- |
| `pi`, `i` | Named constant | `Syntax` | Constant in comparison operand | Named constant | `Unsupported` |
| `undefined` | Lazy `piecewise` primary; `OutsideDomain` if evaluated | `Syntax` | Not a condition | Same as `input` | `Unsupported` |
| 11 registered functions; 5 special forms and algebraic heads (`piecewise`, `derivative`, `substitute`, `root`, `croot`) | Ordinary symbol | Built-in call, special form, or algebraic literal | Same in value position | Same in value position | `fn` name fails with `InvalidBinding`; ordinary name elsewhere |
| `list`, `tuple`, `record`, `map` | Ordinary symbol | `Syntax` in `input`; collection constructor in literals and the values of programs | Same as `input` | Collection constructor before `(`; ordinary symbol when bare | `fn` name fails with `InvalidBinding`; ordinary name elsewhere |
| `true`, `false` | Ordinary symbol | `Syntax` | Truth literal at condition start; `(true)` is a symbol in comparisons | Bare `Truth` literal (and `MapKey::Bool`); `unknown` is always an ordinary symbol | `fn` name fails with `InvalidBinding`; ordinary name elsewhere |
| `not`, `and`, `or`, `defined`, `is_<property>` | Ordinary symbol | `Syntax` in `input` | Connective or predicate before `(` | Same in condition position; ordinary symbol when bare in value position | `fn` name fails with `InvalidBinding`; ordinary name elsewhere |
| `fn`, `program` | Ordinary symbol | `Syntax` (unless in `UserCallTable`) | Same as `input` | Keyword only at the start: `fn` of `fn_input` and of a statement, `program` of `program_input` | Ordinary name |
| `call`, `run` | Ordinary symbol | Same as above | Same as `input` | Keyword only at the start of a value of a program, when a name (after `run`, the name of a command) and a `(` follow, and `call` at the start of `call_input`; ordinary symbol in `literal_input` | Ordinary name |
| `let`, `for`, `return`, `if` | Ordinary symbol | Same as above | Same as `input` | Keyword only at the start of a statement, whatever follows | Ordinary name |
| `in`, `do`, `then`, `else` | Ordinary symbol | Same as above | Same as `input` | Keyword only where a `for` awaits its `in` or `do`, or an `if` its `then` or `else` | Ordinary name |
| `reals`, `union`, `Icc`..`Iio`, `field`, `field_element` | Ordinary symbol | Valid only in their own start symbols (unless in `UserCallTable`) | Same as `input` | Ordinary symbol (zero conflict with `union`) | Ordinary name |

The body of an immediate function, after its `=`, is an `expression` of
`input`, so the column of the value position of `input` holds there. After
`call`, a reserved name fails with `Unsupported` and every other built-in name
with `Syntax`, and the words of programs are ordinary names. The contract
states
[where each word of programs is a word](components/syntax/contract.md#words-of-programs).

`pi`, `i` and `undefined` fail with `InvalidBinding` instead of `Unsupported`
where they are the name in an operand of the role `binding`, as
**Reserved names** in the [lexical rules](#lexical-rules) states.

#### Extended scope masks, literals, strings, and programs

- **Extended assumption scopes (`scope_input`).** Each fact maps an identifier
  to a non-empty `&`-separated conjunction of positive or negated property names
  (`[ "!" ] , property_name`). Double negation (`!!real`) is a
  syntax error. Literals are applied left to right through `Assumptions::with`,
  failing with `ContradictoryAssumptions` when the resulting six-class mask is
  empty. Together, `&` and `!` cover all 26 constructible non-trivial masks of
  `Assumptions::mask_basis` (14 positive-intersection masks and 12
  negated-literal masks, such as mask 32 displayed canonically as `x: !real`,
  to which `x: complex&!real` also parses), so that every scope with facts has a
  [text](components/assumptions/contract.md#text-of-a-scope) that reads back as
  the same scope.
- **Collection literals and canonical text display.** Lists, tuples, records,
  and maps accept both bracket shorthand and explicit constructors:
  - List: `[e1, ...]` / `[]` and `list(e1, ...)` / `list()`.
  - Tuple: `()` / `(e,)` / `(e1, e2, ...)` and `tuple()` / `tuple(e)` /
    `tuple(e1, e2, ...)`. A single parenthesized expression `(e)` remains a
    grouping expression, not a 1-tuple.
  - Record: non-empty `{ident: v, ...}` (where `ident` is neither `true` nor
    `false`) and `record(ident: v, ...)` / `record()`. An empty record must be
    written `record()`; inside `record(...)`, `record(true: v)` is valid, while
    brace `{true: v}` parses as a `Bool`-keyed map.
  - Map: empty `{}` (which denotes the empty map `map()`), `{map_key: v, ...}`,
    and `map(map_key: v, ...)` / `map()`. A `map_key` accepts only `Bool`
    (`true`/`false`), `Integer` (`[ "-" ] , integer_lit`), and `Text`
    (`string_lit`); `unknown` has no input literal and is rejected as a map
    key. Map keys canonicalize in ascending `Bool < Integer < Text` order, and
    duplicate keys (including `-0` and `0`) or duplicate record fields fail
    during reading with `Fault(InvalidBinding)`.
  - Canonical text display always uses constructor forms (`list(...)`,
    `tuple(...)`, `record(...)`, `map(...)`, and `"..."`), so nested lists
    render as `list(list(1, 2), list(3, 4))` and never collide with future
    matrix notation.
- **String literals (`string_lit`).** Delimited by ASCII `"` and lexed as a
  single token in `LexMode::Extended` so internal `;`, `|`, `{}`, `then`, or
  option text are literal character data. Unterminated strings fail with
  `Syntax` spanning `open_quote..source.len()`. Raw Unicode control characters
  (`char::is_control()`) are rejected with `Syntax` at the character's byte
  span. The exact escape set is `\"`, `\\`, `\n`, `\r`, `\t`, and `\u{H...}`
  (1 to 6 ASCII hexadecimal digits denoting a valid Unicode scalar value,
  rejecting surrogates `D800..=DFFF` and values above `10FFFF`); every other
  `\X` (including `\0` and `\xHH`) fails with `Syntax` at the escape span.
  Valid non-control UTF-8 scalars are stored verbatim without NFC or NFD
  normalization. Canonical text display uses the five short escapes for `"`,
  `\`, `\n`, `\r`, `\t` and lowercase `\u{<hex>}` without leading zeros for
  every other `char::is_control()` scalar.
- **User functions, programs, and `UserCallTable`.** `fn_def` defines an
  immediate expression function with `=` or a delayed block function with `:=`,
  taking zero or more distinct non-reserved parameters (none equal to the
  function name, no trailing comma). `program_input` accepts an optional
  `program` keyword before a non-empty `block`. `call_input` uses uniform
  parenthesized comma-separated arguments `call name(arg1, ...)`. Inside
  `block`, `;` is the sole statement separator (no empty block, no trailing
  `;`, no `;;`; `|` is rejected). `return` and `if ... then { ... } else { ... }`
  are tail-only within their enclosing block; `if-zero` and parenthesized
  conditions such as `if (e == 0) then { ... } else { ... }` are rejected.
  Defining `fn NAME(...)` rejects all five built-in shadowing categories during
  reading: reserved names (`pi`, `i`, `undefined`) fail with `Unsupported`; the
  11 registered functions, 5 special forms and algebraic heads, 4 collection
  constructors, and condition heads plus `true`/`false` fail with
  `InvalidBinding`.
- **Calls of user functions.** Call resolution checks built-in heads first and
  then the caller-supplied read-only, `dyn`-free `UserCallTable`
  (`name -> arity`); `crate::registry` holds zero user-function entries, and an
  entry of the table under a built-in name changes nothing. A call `f(a, b)`
  needs the function in the table, with this number of arguments, each an
  `expression` in `input` and in the body of an immediate function and a
  `lit_expr` in a `literal_input` and in the rest of a program. A local name (that of a `let`, a `for`,
  a parameter or a local function and, in its own body, that of a delayed
  function) hides the function of the same name
  [in its scope](components/syntax/contract.md#calls-of-user-functions): the
  call then fails with `Syntax` at the name, as an unknown head does. In the
  body of an immediate function, the name of that function is still the one
  outside, and the names that `substitute` binds and the variables of
  `derivative`, `root` and `croot` hide no function. A call
  form `call f(a, b)` is read for every name that is not built in, since the
  function may be a local one, a parameter or the delayed function itself, and
  its arguments are counted during reading only when the table holds the
  function and no local name hides it. An arity mismatch fails with `Syntax`,
  over the whole call for `f(a, b)` and from the name to the `)` for a call
  form. In a session an operand that is read with `input`, `literal_input` or
  `binding` is read with the functions that the session binds, so `eval` of `f(3) + 1`
  [calls `f`](components/session/contract.md#calls-in-operands). So are the numbers
  after `abs:` and `rel:` in the operand `precision` of `approx`, and the inputs of
  `program`, `fn` and `call`, but not those of `field-element` and `field-value`. No
  other operand takes a call of a user function, and none does outside a session.
- **Commands in programs.** `run NAME(e1, ...)` names one of the 22 commands
  that
  [a program may run](components/syntax/contract.md#commands-that-a-program-may-run).
  All of them are operations of the
  [command entry](components/command/contract.md) too. The list only states how the
  operands of a command are written and registers no operation. The operands are
  values of the program, but for two that are words and stand for themselves: the field of
  `col-field` and the rounding mode of `precision`. A name outside the list
  fails with `Unsupported` at the name. In the place of a word, a token that is
  no word that the command takes fails with `Syntax`, and so
  does, after the word, a token other than `,` and `)`, each at that token:
  `run col-field(r, a + b)` fails at the `+`. A wrong number of operands fails
  with `Syntax` from the name to the `)`. A call form and a
  command are the whole value: they are no operands of an operator or a
  comparison, stand in no parentheses and in no collection, and are arguments
  of nothing but call forms and commands.
- **Span-free canonical program AST.** The four entry points that take a
  `UserCallTable` [compile](components/syntax/contract.md#compiling) what they
  read, without evaluating it, into canonical representations carrying no source
  text, whitespace, or byte spans, which they share with
  [stable value encoding and digests](components/encoding/contract.md):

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

- **Explicit exclusions and future reservations.**
  - **No `r.field` dot field access in release 0.3.** Release 0.3 explicitly
    does not accept dot field-access syntax (`r.field`). Record field lookup
    uses `col-field`, neither `Term` nor `ProgramBody` includes a dot-access
    node, and the lexer's dot-handling path is unchanged. If a later release
    adds `.ident` field access, three disjoint lexical rules prevent any
    conflict with numeric dot consumption or release 0.7 numeric literals
    (`.5`, `1.`, `1e-3`): (L1) any token starting with an ASCII digit greedily
    consumes all contiguous `[A-Za-z0-9_.]` as one `Number` token (`1.`,
    `1e-3`, and `1.field` are never split); (L2) a leading `.` followed by an
    ASCII digit greedily consumes `[A-Za-z0-9_.]` as one `Number` token (`.5`
    is one number and `r.5` is `Ident("r")` followed by `Number(".5")`,
    rejected by juxtaposition); (L3) a `.` not followed by an ASCII digit
    terminates an identifier cleanly and would emit a separate `Dot` token only
    in an extended mode, leaving `LexMode::Core` and `LexMode::Scope`
    completely unchanged.
  - **No matrix or vector linear syntax in release 0.3.** Release 0.3 does not
    add linear syntax for matrices or vectors; `[[1, 2], [3, 4]]` parses as a
    list of lists and displays canonically as `list(list(1, 2), list(3, 4))`.
    Three conflict-free additive paths remain open for release 0.4: explicit
    constructors (`matrix(...)`, `vector(...)`, `zeros(...)`), dedicated start
    symbols (`matrix_input`, `vector_input`), and row-semicolon brackets
    (`[a, b; c, d]`, since `;` is rejected inside `[...]` in release 0.3).
- **Flat depth and node charging.** Containers (`[...]`, `(...)`, `{...}`,
  `list(...)`, `tuple(...)`, `record(...)`, `map(...)`), blocks (`{...}`),
  calls of user functions, call forms and commands increment syntax depth by 1
  on their opening delimiter and reset to `container_level + 1` after each `,`
  or `;`, so a list of 1,000 numbers and a block of 1,000 statements `1` have
  syntax depth 2. As in a binding, the `=` of a `let` and of an immediate
  function increments it as well, so a block of 1,000 statements `let x = 1`
  has syntax depth 3. Every syntax node checks `max_nodes` via
  `Storage::new(count, 0)` and charges 1 work unit; statements, function
  definitions, call forms, commands, calls of user functions, parameters and
  the words of commands are nodes, and blocks are none. The nodes of a compiled
  unit are counted, checked and charged apart from these, with
  [measures of their own](components/syntax/contract.md#limits-and-their-measures).
  The syntax contract states the full spans, the order of errors, and positive
  and negative examples of every production, for
  [literals](components/syntax/contract.md#collection-and-string-literals), for
  [programs and user functions](components/syntax/contract.md#programs-and-user-functions)
  and for [assumption scopes](components/syntax/contract.md#assumption-scopes).

## From syntax to terms

The parser reads the whole input first, and only then builds the term,
assumption scope, real set, embedded number field, field element, or value, so every
syntax error, unknown call head, arity mismatch, duplicate binding, repeated
key and parser
limit is reported before any term, scope, real set, number field, field
element, or value is built. Terms are built through the constructors of the term core,
which keep them in canonical form, scopes through `Assumptions::with`, real
sets through `evaluate_algebraic_term` and `RealSet`, number fields and
field elements through `PolynomialRing::expand`,
`number_field_from_polynomial`, and `FieldElement::from_term`, and the values
of literals as [the contract](components/syntax/contract.md#the-values-of-literals)
states:

| Syntax | Result |
| --- | --- |
| a number literal | `Term::number` of its exact value |
| `pi`, `i` | `Term::constant` of its name |
| `undefined` | `Fault(OutsideDomain)` when evaluated |
| any other bare identifier (value position) | `Term::symbol` of its name |
| `-a` | `a.negate()`, the product of $-1$ and $a$ |
| a chain `a + b - c` | `Term::sum` of $a$, $b$ and $-c$: every operand after a `-` is negated first, which is `a.subtract(c)` |
| a chain `a * b / c` | `Term::product` of $a$, $b$ and $c^{-1}$: every operand after a `/` is raised to the power $-1$ first, which is `a.divide(c)` |
| `a ^ e` | `a.power(k)`, where $e$ is the integer constant $k$ |
| `( a )` | $a$ |
| a registered call `f(a1, ...)` | `Term::call(f, &[a1, ...])` |
| `piecewise(c, a, b)` | $a$ when $c$ reduces to `true` ($b$ skipped), $b$ when $c$ reduces to `false` ($a$ skipped), else `Term::piecewise(&c, &a, &b)` |
| `derivative(u, x, n)` | `Term::derivative(&u, x, &n)` |
| `substitute(u, x1 = v1, ...)` | `Term::substitute(&u, &[(x1, v1), ...])` |
| `root(p, k)` | isolates the 0-based `k`-th ascending real root of the univariate rational polynomial `p` (in its unique local free symbol) via `RealAlgebraic::from_root` and embeds it via `Term::from_real_algebraic` |
| `croot(p, k)` | isolates the 0-based `k`-th `(Re, Im)` ascending complex root of the univariate rational polynomial `p` (in its unique local free symbol) via `ComplexAlgebraic::from_root` and embeds it via `Term::from_complex_algebraic` |
| `true`, `false` (condition position) | `Term::truth` |
| `a rel b` | `Term::comparison(rel, &a, &b)` |
| `is_<property>(u)` | `Term::property(property, &u)` |
| `defined(u)` | `Term::defined(&u)` |
| `not(c)`, `and(c1, ...)`, `or(c1, ...)` | `Term::not`, `Term::and`, `Term::or` |
| `x = v` (`binding_input`) | `(String::from(x), v)` |
| `x1: p1, ...` (`scope_input`) | `Assumptions::new()` extended left to right by `with(xk, pk, true)`, or by `with(xk, pk, false)` for `!pk`, once for each property that `&` joins |
| `reals()` (`set_input`) | `RealSet::reals` |
| `union()` / `union(I1, ...)` (`set_input`) | `RealSet::empty` folded left to right with `RealSet::union` over each interval |
| `Icc`/`Ico`/`Ioc`/`Ioo(a, b)` (`set_input`) | evaluates `a` and `b` via `evaluate_algebraic_term` and builds `RealSet::interval` with matching closed/open finite endpoints |
| `Ici`/`Iic`/`Ioi`/`Iio(a)` (`set_input`) | evaluates `a` via `evaluate_algebraic_term` and builds the matching closed/open ray via `RealSet::interval` |
| `field(p, k)` (`field_input`) | expands the univariate rational polynomial `p` in its unique local symbol, evaluates non-negative integer `k`, and builds an embedded `NumberField` via `number_field_from_polynomial` |
| `field_element(field(p, k), e)` (`element_input`) | builds `field(p, k)` and reduces `e` in the local generator `a` via `FieldElement::from_term` |
| an expression (`literal_input`) | the value `Value::from_term` of its term |
| `true`, `false` (`literal_input`) | the truth value `Value::from_truth` |
| `"..."` (`literal_input`) | a `text` of its characters, with the escapes decoded |
| `[a1, ...]`, `list(a1, ...)`, `(a1, ...)`, `tuple(a1, ...)` (`literal_input`) | a `list` or a `tuple` of the values of its elements, in their order |
| `{k1: a1, ...}`, `record(k1: a1, ...)`, `map(k1: a1, ...)` (`literal_input`) | a `record` or a `map` of the values of its entries, in the order of their keys |

- **Order.** Operands are built before their operation, from left to right,
  and the first failure ends the request. In a chain, the operand after a
  `-` is negated, and the operand after a `/` raised to the power $-1$, as
  soon as it is built and before the next operand is, as in the
  left-associative reading of the chain: `1/0 + x^y` and `1/0*x^y` fail with
  `DivisionByZero`, while `x^y + 1/0` and `x^y*1/0` fail with
  `NonIntegerExponent`. The sum or the product of a whole chain is then built
  by one call of the term core, so a long sum or product is sorted and merged
  once, not once per operator.
- **Lazy `piecewise`.** `piecewise(c, a, b)` evaluates `c` first. When `c`
  canonicalizes to `true`, the builder skips `b` completely without building
  or charging any node of `b`, builds `a`, charges the `piecewise` node, and
  returns `a`. When `c` canonicalizes to `false`, it skips `a` completely and
  returns `b`. Thus `piecewise(true, 1, undefined)` and
  `piecewise(true, 1, 1/0)` yield `1`, and `piecewise(false, log(0), 2)`
  yields `2`. When `c` does not reduce to `true` or `false`, `a` is built then
  `b`, and `Term::piecewise` builds the formal node.
- **`undefined` branches of a function value.** `fexpr`, `f-refine`, `f-ask`,
  `f-diff`, `f-series`, `f-subs` and `approx` build their `input` as a function
  value, and `f-subs` and `approx` the expression of each `binding` too.
  There, when `c` does not reduce and one branch is `undefined` itself, also
  in parentheses, `piecewise(c, a, b)` is the other branch, and `c`, or
  `not(c)` when `a` is `undefined`, joins the condition of the value. Two
  `undefined` branches fail with `OutsideDomain` and the span of the whole
  `piecewise`. A condition that joins twice is kept once, but a condition and
  its negation both stay, as in `and(x > 0, not(x > 0))`; a condition that the
  operation reduces to `false` later, for example by its scope or by a
  binding, fails with `OutsideDomain` without a span.
  `undefined` evaluated in any other position still fails with
  `OutsideDomain` at its own span, as
  [FEX-R03](components/functions/contract.md#fex-r03) states. A `piecewise`
  that drops an `undefined` branch in this way may not stand in the operand of
  a `derivative` of order 1 or more, the target of a `substitute` or the
  operand of `defined`, as [FEX-R04](components/functions/contract.md#fex-r04)
  states, nor in the polynomial of `root` or `croot`: that call fails with
  `OutsideDomain` and its whole span. A `piecewise` in an operand of an `and`
  that reduces to `false`, or of an `or` that reduces to `true`, does not count
  here.
- **Exponents.** The exponent of a power is built after its base and before
  the power, so `(1/0)^(1/0)` fails at the division of its base. It must be a
  number that is an integer; otherwise the power fails with
  `NonIntegerExponent`, the exponent is not an integer constant, with the span
  of the exponent and its parentheses: `2^(1/2)`, `x^0.5`, `x^y` and
  `x^(x/x)`. Since the exponent is canonical, `x^(1+1)` is $x^2$ and
  `x^(x-x)` is $x^0 = 1$. The integer becomes an `i64` under the exponent
  rules of the term core: a magnitude beyond `max_exponent` or beyond
  $2^{63} - 1$ fails with `ResourceLimit` naming `max_exponent`, also with
  the span of the exponent. Setting `max_exponent = 0` (which `--limits`
  accepts) rejects every non-zero exponent, including the implicit exponent 1
  of a symbol or call inside a monomial or product: for example,
  `--limits max_exponent=0 eval '2*x'` fails with `ResourceLimit` naming
  `max_exponent` while building `2*x`, before `eval` checks for free symbols.
- **Strict numeric evaluation.** Outside the unselected branch of a reduced
  `piecewise` and the dropped `undefined` branch of a function value, numbers
  and domain checks are evaluated strictly as their terms are built, so an
  invalid subterm fails at once and cannot be absorbed by the term around it.
  `0*(1/0)` and `(1/0)^0` fail with `DivisionByZero` at the division `1/0`,
  `0^(-1)` and `0^-1` at the power, `x/(x-x)` at the division
  because $x - x$ is 0, and `log(0)` and `undefined` with `OutsideDomain`;
  `0^0` is 1. Terms are not simplified beyond their canonical form, so `x/x`
  is $x \cdot x^{-1}$, not 1, while `x - x` is 0 and $\pi / \pi = 1$.

## Reading display text back

The [display text](components/terms/contract.md#display) of every canonical
value term that the term core builds is input of `parse` that reads back as
the same term, the display text of every canonical condition term is input
of `parse_condition` that reads back as the same condition, the display
text of every canonical real set is input of `parse_real_set` that reads back
as the same `RealSet`, and the display text of every embedded number field or
field element is input of `parse_number_field` or `parse_field_element` that
reads back as the same `NumberField` or `FieldElement`:

- a number is its integer or fraction, `-3/4`, which reads as $-3$ divided
  by 4, since a unary minus binds more tightly than `/`;
- the named constants `pi` and `i` read back as `Term::constant`, real
  algebraic constants `root(m, k)` read back via `root(p, k)` as the same
  rank-1 real constant, and complex algebraic constants `croot(m, k)` read back
  via `croot(p, k)` as the same rank-1 complex constant;
- a negative exponent is written in parentheses, `x^(-1)`, and a base that
  is not a constant, a symbol or a call is in parentheses, `(x + y)^(-2)` and
  `(x^(-1))^0`;
- a product writes its coefficient first, `1/2*x^(-1)*y^(-1)` or `-z*(x + y)`,
  which reads from the left as $\frac{1}{2} \cdot x^{-1} \cdot y^{-1}$, and a
  sum among its factors in parentheses;
- a sum writes its constant first and its monomials after ` + ` or ` - `,
  `-3/4 + x - 1/2*y`, and keeps a witness monomial with the coefficient 0,
  `5 + 0*x^(-1)`, which reads back as the same witness;
- a registered call `sin(x)` or `rootn(x, 3)` and a formal call
  `piecewise(x > 0, 1, 2)`, `derivative(x^2, x, 1)` or
  `substitute(x + y, x = 1, y = 2)` read back as the same call;
- a condition writes `true`, `false`, comparisons `a rel b` (wrapping `a` in
  parentheses as `(true) == x` when its leftmost token is `true` or `false`),
  `is_<property>(u)`, `defined(u)`, `not(c)`, `and(c1, c2, ...)` and
  `or(c1, c2, ...)`, each of which `parse_condition` reads back as the same
  condition;
- a canonical real set writes `union()`, `reals()`, a single interval head
  `Icc`/`Ico`/`Ioc`/`Ioo`/`Ici`/`Iic`/`Ioi`/`Iio`, or `union(I1, I2, ...)` in
  ascending order, each of which `parse_real_set` reads back as the same
  `RealSet`;
- an embedded number field writes `field(m, k)` (with monic minimal polynomial
  `m` in `x` and 0-based complex root index `k`), which `parse_number_field`
  reads back as the same `NumberField`, and a field element writes
  `field_element(field(m, k), e)` (with reduced representative `e` in `a`),
  which `parse_field_element` reads back as the same `FieldElement`.

Display text is read under the limits of the request like any other input,
and it can need more than its term. Its syntax depth can exceed the depth of
its term. It has more syntax nodes than its term has nodes: `x^(-1)` is a
term of two nodes and has four syntax nodes, and a monomial of a sum such as
` - 2/3*x^2` has eight syntax nodes, while it adds two nodes to the term of
the sum, the power and the symbol, since the sum holds its coefficient. So
the display of $\sum_{k=1}^{1100} -\frac{k}{k+1} x^k$, a term of 2,200
nodes, has more than 8,192 syntax nodes, the default `max_nodes`. And a
literal is bounded by 4 bits per decimal digit, so a number with more than
about 83 percent of `max_integer_bits` bits in its numerator or its
denominator is read back only under a larger `max_integer_bits`. The text of
a term near these limits therefore reads back only under a larger
`max_depth`, `max_nodes` or `max_integer_bits`, and reading it charges work
like any other input.

## Limits

The parser (or, for an input that the operation reads itself, the operation)
checks the length of the input against `max_input_bytes` before it reads it,
and the parser compares the nesting of the input with `max_depth` while it
reads,
and checks the number of its syntax nodes with `check_storage` at scope
`Value`, so against `max_nodes`. The [contract](components/syntax/contract.md)
defines the measures. In short, the whole input is at level 1, and one level
deeper are the contents of parentheses, the operand of a unary minus, the
exponent of a power, every operand of a chain after its first, every argument
of a call, the right-hand side of a binding `=` and the right-hand side of a
comparison, so `1+2+3` has the depth 2, a tower `2^3^4` the depth 3,
`union(Icc(0, 1))` the depth 3 and 127 nested parentheses around a number the
depth 128; and each primary, unary minus, binary operator, call, variable
slot, binding name and `=`, comparison, property of a scope fact, set or
interval constructor, and `field`/`field_element` constructor counts as a syntax
node, while parentheses add none. Literals and programs have levels and nodes of
their own, which
[the extensions of release 0.3](#extended-scope-masks-literals-strings-and-programs)
sum up.

## Output lines

The command entry writes the outcome of a request as one line of bytes with
`kalyx::command::serialize`. This line is the only output format of the
library: a program shows results only through it. The
[contract of the command entry](components/command/contract.md) states how
the line is charged and when it is written; this section states its bytes.

**Lines and fields.** A line is UTF-8 text: fields separated by one tab, the
byte `0x09`, and ended by one line feed, the byte `0x0A`. A line holds no
other tab, line feed or control character: the line escapes a message and the
name of a parameter (**Escaping** below), and the display of a value writes a
string as a
[string literal](#extended-scope-masks-literals-strings-and-programs), with
escapes of its own. The first field names the kind of the line, and
the kind fixes the number of fields, except that an `answer` line's number
of fields is fixed jointly by the line kind and field 5 (the kind of the
value), and a `committed` line's number of fields is fixed jointly by the
line kind and field 6 (the kind of the value):

| First field | Fields |
| --- | --- |
| `value` | 5: `value`, the three versions and the text of the value |
| `state` | 5: `state`, the three versions and the name of the state |
| `error` | 11: `error`, the three versions, the kind, the span, the limit, the scope, the allowed value, the amount and the message |
| `answer` | 8 (`answer`, the three versions, the kind of the value, its text, its condition and its assumptions) for every non-term value kind other than `real-ball` and `complex-ball`; 9 unconditionally for `real-ball` and `complex-ball`, appending field 9 (the display-only trailing decimal approximation) |
| `error-at` | 12: `error-at`, then fields 2 to 11 as an `error` line has them, and the location |
| `committed` | 9 (`committed`, the three echoed request versions, `committed_context_version`, the kind of the value, its text, its condition and its assumptions) for `term` and for every value kind whose `answer` line has 8 fields; 10 unconditionally for `real-ball` and `complex-ball`, appending field 10 (the display-only trailing decimal approximation); in every case one field more than the `answer` line of its value kind would have |

A value of an `Answer::Term` that does not commit has a `value` line; a
value of every other kind of the [table of value kinds](#value-kinds) that
does not commit has an `answer` line; and the line of every value whose
outcome commits (`outcome.committed_context_version().is_some()`) is a
`committed` line.
An error without a location, or whose location is the input with no nested
frame, has an `error` line, and every other error an `error-at` line. For
every line written by a released request, apart from the lines of the requests
that a
[correction of a charge or a check](components/command/contract.md#command-entry)
makes run out of a limit earlier or later and those that the changes listed in
[changed results of released operations](components/command/contract.md#changed-results-of-released-operations)
affect, the fields and bytes of the released kinds (`value`, `state`, and
`error` from release 0.1, `answer` and `error-at` from release 0.2, and
`committed` from release 0.3) do not change; new information comes as a new kind
of line or as a trailing field added to a value kind that no tagged release has
written yet, which always carries that trailing field thereafter. An `answer`
line's number of fields is fixed jointly by the line kind and field 5 (the value
kind), and a `committed` line's number of fields is fixed jointly by the line
kind and field 6 (the value kind).

Fields 2, 3 and 4 are the input version, the context version and the
settings version of the request, which the outcome echoes; on a `committed`
line, field 5 is `committed_context_version`, written by the same decimal
`u64` rule below. A version, a
span offset, an allowed value, an amount and an operand index are `u64`
numbers, written in decimal ASCII digits without a sign, separators or
leading zeros, so zero is `0`. The display text of a value is not such a
number: it follows the term core and may hold signs, fractions and integers
of any size, such as `-2/3`.

**Value lines.** The fifth field is the display text of the term of the
result, as the [term core](components/terms/contract.md#display) writes it:
input of this grammar that [reads back](#reading-display-text-back) as the
same term. The display text of a term holds only printable ASCII characters,
so it is written as it is. Results are compared with expected answers by
their canonical terms, never by this text.

**State lines.** The fifth field is the name of the mathematical state:
`NotConverged`, `Unevaluated`, `NotApplicable`, `Undecided` or
`IterationLimit`. Operations that may abandon a bounded verification method
(`factor` and `apart`) can end in `NotApplicable`. An `approx` that does not
converge ends in `NotConverged`, `Undecided`, `IterationLimit` or
`NotApplicable`. A `program` or a `call` ends in `Undecided` when the condition
of an `if` is undecided, and in the state in which a command that it runs ends.
An `iter-collect` or an `iter-step`, and a `program` or a `call` with a `for` over
an iterator, end in `Undecided` when the function of an `iter-filter` gives an
undecided truth value, and in the state in which a call of a function of the
iterator ends. A `session-set` ends in the state in which the operation that it
runs ends. In a session every operation ends in the state in which a call of a user
function [in one of its operands](components/session/contract.md#calls-in-operands)
ends.

**Answer lines.** Structured values of the
[table of value kinds](#value-kinds) that do not fit a single term (`divrem`,
`gcdex`, `squarefree`, `roots`, `root-count`, `function-value`,
`factorization`, `partial-fractions`, `rational-function`, `query`,
`multivariate-ring`, `multivariate-polynomial`, `multivariate-division`,
`multivariate-factorization`, `series`, `real-algebraic`, `complex-algebraic`,
`complex-roots`, `real-set`, `relation`, `number-field`, `field-element`,
`precision`, `real-ball`, `complex-ball`, `rounded-real`, `truth`, `text`,
`list`, `tuple`, `record`, `map`, `iterator`, `assumption-scope`, and kinds
that later releases add) are written with an
`answer` line when their request does not commit. The fields after the versions:

| Field | Bytes |
| --- | --- |
| Kind | the name of the kind of the value in the [table of value kinds](#value-kinds): lowercase ASCII letters and `-`, never renamed and never reused |
| Text | the display text of the value, which the input grammar or the display grammar that the table names for the kind reads, with the exceptions that the section [value kinds](#value-kinds) states; for `real-ball` and `complex-ball`, the rational-endpoint enclosure followed by `; guarantee: <guarantee_keyword>; bits: <b>; working_bits: <w>; method: <method>` (where `guarantee_keyword` is `exact`, `certified`, `estimated` or `heuristic`, and `ball` results use `guarantee: certified; bits: <b>; working_bits: <b>; method: ball`) |
| Condition | the condition of the value, written as a condition is written, so that it reads back as a condition; `true` for a conditioned kind (`function-value`, `partial-fractions`, `rational-function`, `query` from `f-ask`, and `series`) whose condition is trivial, and `-` for a kind without a condition part (including `query` from `ask`, `complex-equal`, and `contains`, and `real-ball` and `complex-ball`); what it says is stated below |
| Assumptions | the scope of assumptions of the value, written as the role `scope` of a request is written, such as `x: positive`, so that it reads back as a scope; `-` for a kind without a scope part and for a scope without facts |
| Decimal approximation (field 9 of `answer`, field 10 of `committed`) | present unconditionally on `real-ball` and `complex-ball` `answer` lines (field 9) and `committed` lines (field 10), for both `ball` and `approx`, and absent on every other kind; display-only and exempt from the read-back rule, specified below |

These fields are UTF-8 text without control characters, and the line adds no
escapes to them: a reader takes each field as it is, and does not undo in it
the escapes of a message (**Escaping** below). The kind, the condition, the
assumptions and the decimal approximation are printable ASCII. The text is
printable ASCII too, unless the display of the value writes a string, such as
that of a `text` or of a `list` that holds a `text`. A display writes a string
as a [string literal](#extended-scope-masks-literals-strings-and-programs): it
escapes the quotation mark, the backslash and every control character
(`char::is_control`, so U+0080 to U+009F as well), and keeps every other
character as it is, bidirectional controls such as U+202E and the separators
U+2028 and U+2029 included. A reader ends a line at the byte `0x0A` and a
field at the byte `0x09`, and at no other character.

The condition and the text belong together: the value holds where the condition
is true and the text has a value. So the condition of a `function-value` need
not name a pole that the text shows: `fexpr` of `1/x` has the text `x^(-1)` and
the condition `true`. A `query` does not show the value that was asked about,
and a `series` that is not evaluated does not either, so their conditions also
say that the base of a negative power in it is not 0: `f-ask` of `1/x` has the
condition `x != 0`. Some powers are left out, such as one below an `and` or an
`or` in the condition of a `piecewise`. The condition of a `series` with
coefficients names the bases without the variable that no coefficient shows. The
[contract of function values](components/functions/contract.md#f-ask) states the
rules and which powers these are. `ask` has no condition: its answer is about
the points where the input has a value and does not say which these are. A
condition gets longer with each layer of a nested value, and by a factor with
each layer for the nests that
[FEX-R08](components/functions/contract.md#fex-r08) names, most of which hold an
`and` or an `or`.

The condition and the assumptions of a `user-function` and of a `program` are
`-`, also when the function has captured values that have some.

For a `list`, a `tuple`, a `record`, a `map` and an `iterator` the condition
and the assumptions are `-`, whatever values they hold: the line shows neither
the conditions nor the assumptions of these values. To see those of a value in
a collection, take it out with `col-elem`, `col-field` or `col-lookup`.

**Committed lines.** The line of an outcome is a `committed` line if and
only if `outcome.committed_context_version()` is `Some(new_version)` (a
mutating request executed through `Session::execute`, including
`Session::define`, that ended in `Ok(Settled::Value(_))` and committed
atomically; never for stateless `execute`, never for read-only session
requests, never for `Settled::State`, and never for `Err`); such a line can
still fail under the context of its request, and the outcome then has no
line, as the command entry contract states. Field 1 is `committed`; fields
2, 3
and 4 are the echoed request versions (`input_version`, `context_version`
and `settings_version`); field 5 is `committed_context_version` (always
`context_version + 1`), written in decimal ASCII digits without a sign,
separators or leading zeros, by the same `u64` rule above. Fields 6 to 9
have the exact meaning and bytes of fields 5 to 8 of an `answer` line
(`Kind`, `Text`, `Condition` and `Assumptions`): when the committed value is
an `Answer::Term`, field 6 is `term`, field 7 is the exact display text
that a `value` line writes in field 5, field 8 is `-` and field 9 is `-`.
When the committed value is `real-ball` or `complex-ball`, field 10 is
present unconditionally with the exact bytes, pure-integer computation,
`max_work` and `charge_output` charging, fixed rounding exception and
read-back exemption of field 9 of an `answer` line. All fields of a
`committed` line are UTF-8 text without control characters, and the line adds
no escapes to them. All but field 7, the text, are printable ASCII. Field 7
follows the rule of field 6 of an `answer` line above, so it is printable
ASCII unless the display of the value writes a string, and always for the
kind `term`. The line and its fields end at the same bytes as those of an
`answer` line.

**Trailing decimal approximation of `real-ball` and `complex-ball` lines
(`answer` field 9, `committed` field 10).** This trailing field (field 9 on
`answer` lines, field 10 on `committed` lines) is a display-only decimal
midpoint-plus-radius summary derived solely from the `Outcome`. No
floating-point value determines any byte of field 9 or field 10: it is
computed with integer and rational arithmetic, without platform
floating-point formatting; `num-bigint`, which kalyx builds without its
feature `std`, uses no floating-point arithmetic in the decimal conversion
either. It is exempt from the
value read-back rule below: only the text field (field 6 of an `answer`
line, field 7 of a `committed` line) is read back by a display grammar.
Non-converged mathematical outcomes of `approx` (insufficient precision,
indeterminate domain, iteration limit, and missing bracket) map to
`Settled::State` (`MathState::NotConverged`, `MathState::Undecided`,
`MathState::IterationLimit`, and `MathState::NotApplicable`, respectively)
and emit standard 5-field `state` lines with no trailing decimal field;
insufficient precision is never an `ErrorKind`.

- **Shape by value kind.** `real-ball` always emits `<mid> +/- <rad>`.
  `complex-ball` always emits `(<mid_re> +/- <rad_re>, <mid_im> +/- <rad_im>)`,
  even when its imaginary part is the point interval `[0, 0]`.
- **Canonical grammar (no `-0`, no `0.0`, no trailing fractional zeros).**
  Zero is always written `0` (never `-0` or `0.0`). Every nonzero number is
  written with a leading `-` iff negative, followed by a canonical positive
  token determined uniquely by its base-10 exponent $e = \lfloor\log_{10}|x|\rfloor$:
  - fixed-point iff $-4 \le e \le 6$: either `[1-9][0-9]{0,6}(\.[0-9]*[1-9])?`
    (for $0 \le e \le 6$) or `0\.0{0,3}[1-9]([0-9]*[1-9])?` (for $-4 \le e \le -1$),
    with trailing fractional zeros stripped;
  - scientific iff $e < -4$ or $e > 6$:
    `[1-9](\.[0-9]*[1-9])?e(\+([7-9]|[1-9][0-9]+)|-([5-9]|[1-9][0-9]+))`
    (one nonzero leading digit, optional fractional digits with trailing
    zeros stripped, lowercase `e`, explicit `+` or `-`, and unsigned decimal
    exponent with no leading zeros).
- **Inputs and fixed rounding (Convention 17 exception).** With
  $C_{27} = 301\,029\,995\,663\,981\,195\,213\,738\,894$, the midpoint
  significant-digit count is
  $d(b) = \max(1, \lfloor b \cdot C_{27} / 10^{27} \rfloor)$,
  where $b$ is the value written after `bits:` in the text field (field 6 of
  an `answer` line, field 7 of a `committed` line), the requested precision
  of the result, without guard bits; both components of a `complex-ball` use
  this $b$ (never read from `Context` or `Limits`).
  Midpoint rounding is always `ties-to-even` on the $d(b)$-th retained digit
  and radius rounding is always toward $+\infty$ to 2 significant digits,
  regardless of `Precision::rounding` (an explicit exception to
  [convention 17](conventions/public-api.md#17-no-implicit-conventions)).
- **Exact pure-integer algorithm (per real component $[lo, hi]$, real part
  before imaginary part for `complex-ball`).**
  Each integer operation that computes this trailing field (field 9 on
  `answer` lines, field 10 on `committed` lines) charges `max_work` as the
  exact numbers charge it (polling cancellation and deadline at each charge
  point), and the scratch integers are not checked against
  `max_integer_bits`; every output byte of this trailing field is charged
  with `charge_output`.
  1. For any positive rational $N/D$ ($N, D \in \mathbb{Z}_{>0}$),
     $e = \lfloor \log_{10}(N/D) \rfloor$ is computed from the bit-length
     difference $\Delta = \operatorname{bit\_len}(N) - \operatorname{bit\_len}(D)$
     via $e_0 = \lfloor \Delta \cdot 301\,029\,995\,663\,981\,195 / 10^{18} \rfloor$
     followed by at most 2 exact integer comparisons against $10^e$ and $10^{e+1}$.
  2. Let $m = (lo + hi)/2$. If $m = 0$, or if $lo < 0 < hi$ and
     $|lo + hi| \cdot 10^{d(b)} < 2(hi - lo)$ (cross-zero zero absorption), set
     $M = 0$ and `mid_str = "0"`. Otherwise compute $e_m = \lfloor\log_{10}|m|\rfloor$,
     scale $|m| \cdot 10^{d(b) - 1 - e_m} = A_m / B_m$, divide $A_m = q B_m + r$, round
     $q$ with `ties-to-even` (increment iff $2r > B_m$, or $2r = B_m$ and $q$ is
     odd), renormalize on carry ($q = 10^{d(b)} \Rightarrow q \leftarrow 10^{d(b)-1}, e_m \leftarrow e_m + 1$),
     and format $(-1)^{\text{neg}} q \cdot 10^{e_m - d(b) + 1}$ by the canonical
     fixed/scientific rule.
  3. Let $R_{\text{exact}} = \max(hi - M, M - lo) \ge 0$. If $R_{\text{exact}} = 0$,
     set $R = 0$ and `rad_str = "0"`. Otherwise compute $e_r = \lfloor\log_{10} R_{\text{exact}}\rfloor$,
     scale $R_{\text{exact}} \cdot 10^{1 - e_r} = A_r / B_r$, take
     $q_r = \lceil A_r / B_r \rceil = \lfloor (A_r + B_r - 1) / B_r \rfloor$,
     renormalize on carry ($q_r = 100 \Rightarrow q_r \leftarrow 10, e_r \leftarrow e_r + 1$),
     and format $q_r \cdot 10^{e_r - 1}$. This guarantees
     $[M - R, M + R] \supseteq [lo, hi]$.
- **Output-byte bounds.** With endpoint numerator/denominator max bit length
  $\ell \ge 1$ and $C_{27}$ as above,
  $D_{\text{dec}}(\ell) = \lfloor \ell \cdot C_{27} / 10^{27} \rfloor + 1$,
  $E_m(\ell) = \lfloor (2\ell+1) \cdot C_{27} / 10^{27} \rfloor + 2$, and
  $E_r(d(b), \ell) = E_m(\ell) + d(b) + D_{\text{dec}}(\ell) + 1$:
  $L_{\text{dec,real}}(d(b), \ell) = d(b) + 14 + \max(3, \operatorname{dig}(E_m(\ell))) + \max(2, \operatorname{dig}(E_r(d(b), \ell)))$,
  $L_{\text{dec,complex}}(d(b), \ell) = 4 + 2 \cdot L_{\text{dec,real}}(d(b), \ell)$,
  $L_{\text{line,real}}(d(b), \ell) = 186 + 4 D_{\text{dec}}(\ell) + L_{\text{dec,real}}(d(b), \ell)$,
  $L_{\text{line,complex}}(d(b), \ell) = 201 + 8 D_{\text{dec}}(\ell) + L_{\text{dec,complex}}(d(b), \ell)$.
  For `committed` lines (`committed` is 9 B vs `answer` 6 B for +3 B, plus
  `committed_context_version` up to 20 decimal digits and 1 tab for +21 B,
  totaling +24 B):
  $L_{\text{line,real}}^{\text{committed}}(d(b), \ell) = 210 + 4 D_{\text{dec}}(\ell) + L_{\text{dec,real}}(d(b), \ell)$,
  $L_{\text{line,complex}}^{\text{committed}}(d(b), \ell) = 225 + 8 D_{\text{dec}}(\ell) + L_{\text{dec,complex}}(d(b), \ell)$.
  Under default `Limits::new()` (`max_integer_bits = 4,096`, `max_output_bytes = 65,536`):
  at $b = 53, \ell \le 69$ ($d(b) = 15$), the trailing decimal field is at
  most 34 B (real) / 72 B (complex), the whole `answer` line at most 304 B
  (real) / 441 B (complex), and the whole `committed` line at most 328 B
  (real) / 465 B (complex); at the default worst case $b = \ell = 4,096$
  ($d(b) = 1,233$), the trailing decimal field is at most 1,255 B (real) /
  2,514 B (complex), the whole `answer` line at most 6,377 B (real) /
  12,587 B (complex), and the whole `committed` line at most 6,401 B (real) /
  12,611 B (complex). Regardless of `Limits`, a line that `serialize` writes
  under the context of its request (an `answer` line with field 9 or a
  `committed` line with field 10 included) is at most the `max_output_bytes`
  that the request has left; a longer line fails and returns no bytes, with
  `ResourceLimit` naming `max_output_bytes` unless another failure comes
  first. A fallback line is at most the bound of the
  [fallback step](components/command/contract.md#the-fallback-line) of the
  command entry, which is at most 65,536 bytes.

**Error lines.** The fields after the versions, the same in an `error` line
and in fields 5 to 11 of an `error-at` line:

| Field | Bytes |
| --- | --- |
| Kind | `ResourceLimit`, `Cancelled` or `DeadlineExceeded` for a request failure; for a fault, the name of its kind: `Syntax`, `UnknownSymbol`, `DivisionByZero`, `NonIntegerExponent`, `NotPolynomial`, `Unsupported`, `Internal`, `OutsideDomain`, `VariableMismatch`, `InvalidInterval`, `ContradictoryAssumptions`, `InvalidBinding`, `StaleEnvironment`, `DimensionMismatch`, `InvalidEncoding` or `VerificationFailure` |
| Span | `start..end`, the half-open range of byte offsets into the text of the operand that the innermost cause frame of the error names, which is the input of the request for an error without a location; `-` when the error has no span |
| Limit | for `ResourceLimit`, `Field(name)` with the name of a field of `Limits`, such as `Field(max_work)`, or `Parameter(name)` with the escaped name of a parameter of the request; otherwise `-` |
| Scope | for `ResourceLimit` on `max_nodes` or `max_storage_bytes`, where the limit was reached: `Value`, `Frame` or `Temporary`; otherwise `-` |
| Allowed | for `ResourceLimit`, the value of the limit in force, or the bound for a fixed bound of the library; otherwise `-` |
| Amount | for `ResourceLimit`, `Used(n)`, `Required(n)` or `Bound(n)`: the total at the check, the amount needed, or an upper bound of it; otherwise `-` |
| Message | the English message of the error, escaped |
| Location | only in an `error-at` line: where the error arose, written from its cause frames as the grammar below states |

- **Kinds.** The kinds are the names of the `result` column of the
  [answer vectors](../vectors/README.md#result-kinds). A kind that a later
  release adds is written by its name.
- **Spans.** A span counts bytes of the text of one operand, never of the
  operation or the variable. With no location, or with the location of the
  input, the operand 0, that text is the input of the request; otherwise it is
  the text of the operand that the innermost frame of the location names. The
  errors of the parser, including the errors of the terms that it builds, have
  the spans that its [contract](components/syntax/contract.md#spans) states, and
  the errors of building the function value of an operand from its text, as
  `fexpr`, `f-refine`, `f-ask`, `f-diff`, `f-series`, `f-subs` and `approx` do,
  have [spans](components/functions/contract.md#fex-r08) as well. In a session
  an error of building an operand, once its text is read, has none at a part of
  the text that holds a name with a stored value, nor anywhere in an operand that
  is read a second time, as
  [the session contract](components/session/contract.md#bound-names-in-operands)
  states, nor in one [with a call of a user
  function](components/session/contract.md#calls-in-operands). An error that has no
  single range of an operand has the span `-`. The
  table groups these errors by the part of the request; the
  [order of a request](components/command/contract.md#the-request-and-its-order)
  decides which of several is reported:

  | Part of the request | Errors with the span `-` |
  | --- | --- |
  | Settings and operation | settings other than the default; an unknown operation; an operation that needs a session, in the stateless entry |
  | Context version, in a session | a version that is not that of the session |
  | Operand table | an entry with an unknown role; a second entry of a role that is not repeatable; an operation that `session-set` does not run; a missing required role |
  | Variable | a variable that is not a symbol name or is reserved |
  | Byte sum | with a nonempty operand table, a sum over `max_input_bytes` |
  | Operands | a name that a session cannot bind; an operand that is read with `literal_input` and whose whole text is one symbol without a binding, also outside a session, unless the operand takes every value; for `session-get`, and for an operand that takes a stored value and no expression, such as a scope, a set or a series, a name that the session does not bind, and for the latter and for an element of a number field also a name bound to a value of another kind; a stored value in another variable, monomial order or number field than the operand must have; a stored relation that is not solved completely, where a set is read; a scope that contradicts the assumptions of the session or, in `assumptions`, a scope before it; a stored function value whose assumptions contradict these or those of another one; for `mdiff`, a variable that is not in its ring; a set of optional roles that the operation does not take; in an expression, a name bound to a value that cannot stand there, and every other error of building the operand at a part of the text that holds a name with a stored value, or of building one that is read a second time |
  | Operation | every error of the work on a term or another value once it is built from its operand, such as `UnknownSymbol` or `NotPolynomial`, since a value has no span; a limit that the copy of a stored value, or the answer of `session-vars`, `session-clear`, `assume` or `assumptions`, exceeds |
  | Commit, in a session | a version that cannot advance; bindings and session-scoped assumptions that exceed `max_nodes` or `max_storage_bytes` |

  The request failure of a charge has the span `-` as well, unless the parser or
  the building of a function value from text charges. This holds for the charge
  of the context version, of an entry of the table, of a required role, of the
  variable, of the name of a binding, of an operand that the command entry reads
  itself, such as `variables`, and of the work on a value. It also holds for a
  charge of building an operand at a part of its text that holds a name with a
  stored value. An `Internal` error of the command entry has the span `-` too.
- **Limits.** The limit, the scope, the allowed value and the amount are
  those of the `LimitExceeded` record of the error.
- **Messages.** The message is text for people. Its bytes depend only on the
  error, so they are the same in every run, but its wording is not part of
  the interface and may change in a later release; programs read the other
  fields.

**Locations.** The location of an `error-at` line names the operand in which
the error arose, by the [cause frames](components/errors/contract.md#cause-frames)
of the error, outer first:

```text
location = operand , { ">" , frame } ;
operand  = decimal ;                (* the operand index of frames()[0]; 0 is input *)
frame    = name , "#" , decimal ;   (* frames()[1..]: a nested operation or step, its operand index *)
name     = ? [a-z][a-z0-9-]* : an operation of the dispatch table
             or a name of the fixed list of nested categories ? ;
decimal  = ? ASCII digits without a sign, separators or leading zeros,
             written as the versions are ? ;
```

The first part is the operand index of the entry frame, whose operation is
the operation of the request and is not written: 0 is the input, and an
index $k \ge 1$ is the entry `operands[k-1]` of the operand table of the
request. Each nested frame follows as `>`, its name, `#` and the index of
the operand of its operation or step. A location holds only decimal
numbers, `>`, `#` and names that the library defines, so it is not
escaped. An error whose location would be `0`, the input without a nested
frame, is written as an `error` line, with the fields of release 0.1.

**Escaping.** In a message and in the name of a parameter, a backslash is
written `\\`, a tab `\t`, a line feed `\n`, a carriage return `\r`, and every
other byte from `0x00` to `0x1F` and the byte `0x7F` as `\x` and two
lowercase hexadecimal digits, such as `\x1b`. Every other byte is written as
it is, so UTF-8 text stays UTF-8. This rule applies to no other field. The
display text of a value can hold a backslash, since a display writes a string
as a [string literal](#extended-scope-masks-literals-strings-and-programs),
with `\u{<hex>}` where a message has `\xHH`; those escapes are part of the
text, and a reader of the line leaves them as they are.

**Examples.** In these lines `⇥` stands for a tab, and the line feed at the
end of each line is not shown:

```text
value⇥0⇥0⇥0⇥1/2
value⇥7⇥0⇥0⇥1 + 5*x + 10*x^2 + 10*x^3 + 5*x^4 + x^5
state⇥0⇥0⇥0⇥IterationLimit
error⇥0⇥0⇥0⇥Syntax⇥0..0⇥-⇥-⇥-⇥-⇥expected a number, an identifier, `-` or `(`
error⇥0⇥0⇥0⇥DivisionByZero⇥3..6⇥-⇥-⇥-⇥-⇥division by zero
error⇥3⇥2⇥1⇥ResourceLimit⇥2..5⇥Field(max_exponent)⇥-⇥256⇥Required(257)⇥resource limit exceeded: max_exponent
error⇥0⇥0⇥0⇥ResourceLimit⇥-⇥Field(max_nodes)⇥Value⇥12⇥Required(17)⇥resource limit exceeded: max_nodes
error⇥0⇥0⇥0⇥UnknownSymbol⇥-⇥-⇥-⇥-⇥-⇥eval requires a closed term, and the input holds a free symbol, which has no value
error⇥0⇥0⇥0⇥Unsupported⇥-⇥-⇥-⇥-⇥-⇥unknown operation: the operations of this release are eval, expand, diff, divrem, gcd, gcdex, resultant, discriminant, compose, squarefree, roots, count-roots, refine, fexpr, simplify, factor, apart, f-refine, ask, f-ask, poly-ring, mpoly, mdiv, mgcd, mfactor, mp-at, msubs, mdiff, f-diff, rat-diff, f-series, alg, alg-root, radical, alg-compare, minpoly, alg-at, f-subs, subs, at, complex, complex-roots, complex-root, conjugate, norm2, principal-root, complex-minpoly, complex-at, complex-equal, complex-real, complex-imag, ineq, interval, set, set-union, set-intersect, set-difference, set-complement, contains, rel-and, rel-or, rel-not, number-field, field-element, field-value, precision, ball, round, approx, session-set, session-get, session-vars, session-clear, assume, assumptions, series-coeff, col-len, col-elem, col-slice, col-concat, col-equal, col-field, col-lookup, col-contains, literal, iter-range, iter-counter, iter-repeat, iter-list, iter-map, iter-filter, iter-zip, iter-product, iter-permutations, iter-combinations, iter-collect, iter-step, encode-value, decode-value, value-digest, program, fn, call, rand-stream, rand-fork, rand-int, rand-permute and deps
error-at⇥0⇥0⇥0⇥Unsupported⇥-⇥-⇥-⇥-⇥-⇥unknown role: the operation reads no operand of this role⇥1
```

They are the lines of `eval` of `1/3 + 1/6`; `expand` of `(x+1)^5` in `x`
with the input version 7; the state of an `approx` whose evaluation reaches
its iteration limit (**State lines** above says which operations end in a
state); `eval` of the empty input, whose operand is missing;
`eval` of `0*(1/0)`; `expand` of `x^257` under `max_exponent = 256`, with the
input, context and settings versions 3, 2 and 1; `expand` of `(x+1)^5` under
`max_nodes = 12`, whose power $(x + 1)^3$ needs 17 nodes; `eval` of `x`;
the operation `solve`, which this release does not have; and `eval` of
`1` with the operand table entry of the role `scope` and the text
`x: real`, a role that `eval` does not read. The messages are those of this
release.

The first two lines below are live `answer` lines produced by `fexpr`
(`kind = function-value`); the last three illustrate operand-table and nested
`error-at` lines, where `<message>` stands for the error message:

```text
answer⇥0⇥0⇥0⇥function-value⇥log(x)⇥x != 0⇥-
answer⇥0⇥0⇥0⇥function-value⇥log(x)⇥x != 0⇥x: positive
error-at⇥0⇥0⇥0⇥Syntax⇥0..3⇥-⇥-⇥-⇥-⇥<message>⇥1
error-at⇥0⇥0⇥0⇥Unsupported⇥-⇥-⇥-⇥-⇥-⇥<message>⇥2
error-at⇥0⇥0⇥0⇥OutsideDomain⇥3..5⇥-⇥-⇥-⇥-⇥<message>⇥0>ineq#0
```

They are, in order: `fexpr` of `log(x)`, yielding the term `log(x)` under the
condition $x \ne 0$, without a scope; `fexpr` of `log(x)` under the `scope`
operand `x: positive`, which its condition does not read; an error at the bytes
`0..3` of the first entry of the operand table; an error of the second
entry without a span, such as an unknown role; and a nested error, a
relation of `rel-and` at the index 0 whose step `ineq` failed in its
operand 0.

## Value kinds

Every kind of value that an answer can have, every shape of a term that has
a display rule, and each sub-value of a structured answer with its own display
rule is a row of this table. The kind is the name that the kind field of an
[answer line](#output-lines) (field 5) or of a `committed` line (field 6)
writes; the level says whether it is
the kind of an answer, a variant of `kalyx::command::Answer`, a shape inside
a term, or a sub-value of an answer. The display rule of each kind is stated in the contract of its
component, and the table links to it. The change that adds a kind that a
request can build adds its row, every variant of `Answer` has exactly one row,
every `TermKind` has at least one row, and the test
`the_table_of_value_kinds_has_a_row_for_every_answer_variant_and_term_shape` in
`src/command/tests.rs` checks that, and that each test that a row names is a
function of the test file that it names. The `Line` column gives the line
kind of a result that does not commit; when a mutating request commits,
every value kind uses a `committed` line instead. The display text (field 5
of a `value` line, field 6 of an `answer` line, field 7 of a `committed`
line) of every kind is read back by the input grammar, with the round-trip
tests that the row names, or by a display grammar that the row names with
its parse test; field 9 of `real-ball` and `complex-ball` `answer` lines
and field 10 of `real-ball` and `complex-ball` `committed` lines are
display-only and exempt from this read-back rule. The text `-` of an
`assumption-scope` without facts is no text of the grammar: the input of
`assume` and the role `scope` of `assumptions` and `approx` read it back. The
text of a `list`, a `tuple`, a `record` or a `map` is read back as the same
value only when a literal without the name of a binding can have every value
in it. The text of an `iterator` can leave out the values that it holds, so
different iterators can have the same text.
The text of a `user-function` names the values that it has captured and leaves
them out, so different functions can have the same text. The definition in it is
a `fn_input` and the text of a `program` a `program_input`, which read back, with
a table of the functions that are called, whenever some text gives the same
unit. A value that only a decoding gives can hold a unit that no text gives; it
has a text too, which another unit can share, though their
[encodings](components/encoding/contract.md) differ.

The release 0.3 [value model](components/value/contract.md) has
an extensible static value-kind registry with 53 constructible value kinds (the
37 kinds of the earlier releases and 16 new kinds of release 0.3, unifying `Boolean`
into `Truth`), which are the rows of the table below, and 4 reserved non-constructible slots (`quantity`, `date`,
`distribution`, and `geometry`), paired with canonical wire tags in
[stable value encoding and digests](components/encoding/contract.md). The four
reserved slots are non-constructible in release 0.3 and receive rows only when
their implementing releases land. The input grammar reads the five collection kinds `text`, `list`,
`tuple`, `record` and `map` through `parse_literal`, as long as their elements
are values that a literal can have.
The last cell of a row links to the contract of the encoding, which covers every kind of
the table.

| Kind | Level | Component | Line | Condition | Scope | Display | Display tests | Reading | Round-trip tests | Value model and encoding |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `term` | the answer `Answer::Term` | [term core](components/terms/contract.md) | `value` | none | none | [display](components/terms/contract.md#display) | `tests/terms.rs::display_bytes_are_the_same_in_two_runs`, `tests/terms.rs::construction_order_does_not_change_the_display_bytes`, `tests/terms.rs::constructions_comparisons_and_displays_charge_fixed_amounts`, `tests/terms.rs::a_display_beyond_max_output_bytes_returns_no_text`, `tests/command.rs::the_display_of_a_value_is_charged_to_the_context_of_the_line` | the input grammar reads it back | `tests/syntax_properties.rs::display_text_reads_back_as_the_same_term`, `tests/syntax.rs::the_display_of_a_term_reads_back` | [encoding](components/encoding/contract.md) |
| `divrem` | the answer `Answer::Divrem` | [rational univariate algebra](components/algebra/contract.md) | `answer` | none | none | [display](components/algebra/contract.md#display) | `tests/command.rs::new_value_kinds_display_deterministically_and_charge_output_bytes` | a display grammar reads it back | `tests/command.rs::new_value_kinds_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `gcdex` | the answer `Answer::Gcdex` | [rational univariate algebra](components/algebra/contract.md) | `answer` | none | none | [display](components/algebra/contract.md#display) | `tests/command.rs::new_value_kinds_display_deterministically_and_charge_output_bytes` | a display grammar reads it back | `tests/command.rs::new_value_kinds_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `squarefree` | the answer `Answer::Squarefree` | [rational univariate algebra](components/algebra/contract.md) | `answer` | none | none | [display](components/algebra/contract.md#display) | `tests/command.rs::new_value_kinds_display_deterministically_and_charge_output_bytes` | a display grammar reads it back | `tests/command.rs::new_value_kinds_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `roots` | the answer `Answer::Roots` | [real root isolation](components/real-roots/contract.md) | `answer` | none | none | [display](components/real-roots/contract.md#display) | `tests/command.rs::roots_and_root_count_display_deterministically_and_charge_output_bytes` | a display grammar reads it back | `tests/command.rs::roots_and_root_count_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `root-count` | the answer `Answer::RootCount` | [real root isolation](components/real-roots/contract.md) | `answer` | none | none | [display](components/real-roots/contract.md#display) | `tests/command.rs::roots_and_root_count_display_deterministically_and_charge_output_bytes` | a display grammar reads it back | `tests/command.rs::roots_and_root_count_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `function-value` | the answer `Answer::FunctionValue` | [function values](components/functions/contract.md) | `answer` | yes (`true` when trivial) | yes (`-` when empty) | [display](components/functions/contract.md#display) | `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | the input grammar reads it back | `tests/syntax_properties.rs::seeded_1000_displayed_terms_and_conditions_parse_back_equal`, `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | [encoding](components/encoding/contract.md) |
| `factorization` | the answer `Answer::Factorization` | [rational univariate algebra](components/algebra/contract.md) | `answer` | none | none | [display](components/algebra/contract.md#display) | `tests/command.rs::factorization_and_rational_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::factorization_and_rational_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `partial-fractions` | the answer `Answer::PartialFractions` | [rational univariate algebra](components/algebra/contract.md) | `answer` | yes (`true` when empty) | none | [display](components/algebra/contract.md#display) | `tests/command.rs::factorization_and_rational_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::factorization_and_rational_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `rational-function` | the answer `Answer::RationalFunction` | [rational univariate algebra](components/algebra/contract.md) | `answer` | yes (`true` when empty) | none | [display](components/algebra/contract.md#display) | `tests/command.rs::factorization_and_rational_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::factorization_and_rational_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `query` | the answer `Answer::Query` | [function values](components/functions/contract.md) / [real root isolation and algebraic numbers](components/real-roots/contract.md) / [real sets and univariate rational inequalities](components/real-sets/contract.md) | `answer` | yes (`-` for `ask`, `complex-equal`, and `contains`, for `f-ask` the condition $C$, joined with $b \ne 0$ for the base $b$ of each negative power that stays in the input, by the rule of [`f-ask`](components/functions/contract.md#f-ask)) | yes (`-` when empty) | [display](components/functions/contract.md#display) | `tests/command.rs::query_truth_and_evidence_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::query_truth_and_evidence_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `multivariate-ring` | the answer `Answer::MultivariateRing` | [rational polynomial algebra](components/algebra/contract.md) | `answer` | none | none | [display](components/algebra/contract.md#display) | `tests/command.rs::multivariate_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::multivariate_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `multivariate-polynomial` | the answer `Answer::MultivariatePolynomial` | [rational polynomial algebra](components/algebra/contract.md) | `answer` | none | none | [display](components/algebra/contract.md#display) | `tests/command.rs::multivariate_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::multivariate_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `multivariate-division` | the answer `Answer::MultivariateDivision` | [rational polynomial algebra](components/algebra/contract.md) | `answer` | none | none | [display](components/algebra/contract.md#display) | `tests/command.rs::multivariate_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::multivariate_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `multivariate-factorization` | the answer `Answer::MultivariateFactorization` | [rational polynomial algebra](components/algebra/contract.md) | `answer` | none | none | [display](components/algebra/contract.md#display) | `tests/command.rs::multivariate_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::multivariate_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `series` | the answer `Answer::Series` | [function values](components/functions/contract.md) | `answer` | yes (`true` when trivial) | yes (`-` when empty) | [display](components/functions/contract.md#display) | `tests/command.rs::series_value_kind_display_and_roundtrip_parse_test` | a display grammar reads it back | `tests/command.rs::series_value_kind_display_and_roundtrip_parse_test` | [encoding](components/encoding/contract.md) |
| `real-algebraic` | the answer `Answer::RealAlgebraic` | [real root isolation and algebraic numbers](components/real-roots/contract.md) | `answer` | none | none | [display](components/real-roots/contract.md#display) | `tests/command.rs::real_algebraic_and_algebraic_constant_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/command.rs::real_algebraic_and_algebraic_constant_roundtrip_via_input_grammar`, `tests/syntax_properties.rs::seeded_1000_real_algebraic_and_term_constants_display_parse_roundtrip` | [encoding](components/encoding/contract.md) |
| `complex-algebraic` | the answer `Answer::ComplexAlgebraic` | [real root isolation and algebraic numbers](components/real-roots/contract.md) | `answer` | none | none | [display](components/real-roots/contract.md#display) | `tests/command.rs::complex_value_kinds_display_determinism_output_bounds_and_roundtrip` | the input grammar reads it back | `tests/command.rs::complex_value_kinds_display_determinism_output_bounds_and_roundtrip`, `tests/syntax_properties.rs::seeded_1000_complex_algebraic_and_term_constants_display_parse_roundtrip` | [encoding](components/encoding/contract.md) |
| `complex-roots` | the answer `Answer::ComplexRoots` | [real root isolation and algebraic numbers](components/real-roots/contract.md) | `answer` | none | none | [display](components/real-roots/contract.md#display) | `tests/command.rs::complex_value_kinds_display_determinism_output_bounds_and_roundtrip` | a display grammar reads it back | `tests/command.rs::complex_value_kinds_display_determinism_output_bounds_and_roundtrip` | [encoding](components/encoding/contract.md) |
| `real-set` | the answer `Answer::RealSet` | [real sets and univariate rational inequalities](components/real-sets/contract.md) | `answer` | none | none | [display](components/real-sets/contract.md#display) | `tests/command.rs::real_set_and_relation_value_kinds_display_and_roundtrip` | the input grammar reads it back | `tests/command.rs::real_set_and_relation_value_kinds_display_and_roundtrip`, `tests/syntax_properties.rs::seeded_1000_real_set_display_parse_roundtrip` | [encoding](components/encoding/contract.md) |
| `relation` | the answer `Answer::RealRelation` | [real sets and univariate rational inequalities](components/real-sets/contract.md) | `answer` | none | none | [display](components/real-sets/contract.md#display) | `tests/command.rs::real_set_and_relation_value_kinds_display_and_roundtrip` | a display grammar reads it back | `tests/command.rs::real_set_and_relation_value_kinds_display_and_roundtrip` | [encoding](components/encoding/contract.md) |
| `number-field` | the answer `Answer::NumberField` | [real root isolation and real algebraic numbers](components/real-roots/contract.md) | `answer` | none | none | [display](components/real-roots/contract.md#display) | `tests/command.rs::number_field_value_kinds_display_determinism_output_bounds_and_roundtrip` | the input grammar reads it back | `tests/command.rs::number_field_value_kinds_display_determinism_output_bounds_and_roundtrip`, `tests/syntax_properties.rs::seeded_1000_number_field_and_field_element_display_parse_roundtrip` | [encoding](components/encoding/contract.md) |
| `field-element` | the answer `Answer::FieldElement` | [real root isolation and real algebraic numbers](components/real-roots/contract.md) | `answer` | none | none | [display](components/real-roots/contract.md#display) | `tests/command.rs::number_field_value_kinds_display_determinism_output_bounds_and_roundtrip` | the input grammar reads it back | `tests/command.rs::number_field_value_kinds_display_determinism_output_bounds_and_roundtrip`, `tests/syntax_properties.rs::seeded_1000_number_field_and_field_element_display_parse_roundtrip` | [encoding](components/encoding/contract.md) |
| `precision` | the answer `Answer::Precision` | [numerical kernel and evaluation framework](components/numerical/contract.md) | `answer` | none | none | [display](components/numerical/contract.md#display) | `tests/command.rs::numerical_value_kinds_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/command.rs::numerical_value_kinds_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `real-ball` | the answer `Answer::RealBall` | [numerical kernel and evaluation framework](components/numerical/contract.md) | `answer` (9 fields) | none | none | [display](components/numerical/contract.md#display) | `tests/command.rs::numerical_value_kinds_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/command.rs::numerical_value_kinds_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `complex-ball` | the answer `Answer::ComplexBall` | [numerical kernel and evaluation framework](components/numerical/contract.md) | `answer` (9 fields) | none | none | [display](components/numerical/contract.md#display) | `tests/command.rs::numerical_value_kinds_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/command.rs::numerical_value_kinds_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `rounded-real` | the answer `Answer::RoundedReal` | [numerical kernel and evaluation framework](components/numerical/contract.md) | `answer` | none | none | [display](components/numerical/contract.md#display) | `tests/command.rs::numerical_value_kinds_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/command.rs::numerical_value_kinds_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `number` | a shape in a term, `TermKind::Number` | [term core](components/terms/contract.md) | `value`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/terms.rs::display_bytes_are_the_same_in_two_runs`, `tests/terms.rs::construction_order_does_not_change_the_display_bytes`, `tests/terms.rs::a_display_beyond_max_output_bytes_returns_no_text` | the input grammar reads it back | `tests/syntax_properties.rs::display_text_reads_back_as_the_same_term`, `tests/syntax.rs::the_display_of_a_term_reads_back` | [encoding](components/encoding/contract.md) |
| `constant` | a shape in a term, `TermKind::Constant` | [term core](components/terms/contract.md) | `value` or `answer`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | the input grammar reads it back | `tests/syntax_properties.rs::seeded_1000_displayed_terms_and_conditions_parse_back_equal`, `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | [encoding](components/encoding/contract.md) |
| `algebraic-constant` | a shape in a term, `TermKind::Constant` (real algebraic constant) | [term core](components/terms/contract.md) / [real root isolation and algebraic numbers](components/real-roots/contract.md) | `value` or `answer`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/command.rs::real_algebraic_and_algebraic_constant_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/command.rs::real_algebraic_and_algebraic_constant_roundtrip_via_input_grammar`, `tests/syntax_properties.rs::seeded_1000_real_algebraic_and_term_constants_display_parse_roundtrip` | [encoding](components/encoding/contract.md) |
| `complex-algebraic-constant` | a shape in a term, `TermKind::Constant` (complex algebraic constant) | [term core](components/terms/contract.md) / [real root isolation and algebraic numbers](components/real-roots/contract.md) | `value` or `answer`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/command.rs::complex_value_kinds_display_determinism_output_bounds_and_roundtrip` | the input grammar reads it back | `tests/command.rs::complex_value_kinds_display_determinism_output_bounds_and_roundtrip`, `tests/syntax_properties.rs::seeded_1000_complex_algebraic_and_term_constants_display_parse_roundtrip` | [encoding](components/encoding/contract.md) |
| `symbol` | a shape in a term, `TermKind::Symbol` | [term core](components/terms/contract.md) | `value`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/terms.rs::display_bytes_are_the_same_in_two_runs`, `tests/terms.rs::construction_order_does_not_change_the_display_bytes`, `tests/terms.rs::a_display_beyond_max_output_bytes_returns_no_text` | the input grammar reads it back | `tests/syntax_properties.rs::display_text_reads_back_as_the_same_term`, `tests/syntax.rs::the_display_of_a_term_reads_back` | [encoding](components/encoding/contract.md) |
| `call` | a shape in a term, `TermKind::Call` (`CallClass::Registered`) | [term core](components/terms/contract.md) | `value` or `answer`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | the input grammar reads it back | `tests/syntax_properties.rs::seeded_1000_displayed_terms_and_conditions_parse_back_equal`, `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | [encoding](components/encoding/contract.md) |
| `piecewise` | a shape in a term, `TermKind::Call` (`CallClass::Formal`, `piecewise`) | [term core](components/terms/contract.md) / [function values](components/functions/contract.md) | `value` or `answer`, in its answer | none (first argument is a condition subterm) | none | [display](components/terms/contract.md#display) | `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | the input grammar reads it back | `tests/syntax_properties.rs::seeded_1000_displayed_terms_and_conditions_parse_back_equal`, `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | [encoding](components/encoding/contract.md) |
| `formal-call` | a shape in a term, `TermKind::Call` (`CallClass::Formal`, `derivative` and `substitute`) | [term core](components/terms/contract.md) / [function values](components/functions/contract.md) | `value` or `answer`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | the input grammar reads it back | `tests/syntax_properties.rs::seeded_1000_displayed_terms_and_conditions_parse_back_equal`, `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | [encoding](components/encoding/contract.md) |
| `power` | a shape in a term, `TermKind::Power` | [term core](components/terms/contract.md) | `value`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/terms.rs::display_bytes_are_the_same_in_two_runs`, `tests/terms.rs::construction_order_does_not_change_the_display_bytes`, `tests/terms.rs::a_display_beyond_max_output_bytes_returns_no_text` | the input grammar reads it back | `tests/syntax_properties.rs::display_text_reads_back_as_the_same_term`, `tests/syntax.rs::the_display_of_a_term_reads_back` | [encoding](components/encoding/contract.md) |
| `product` | a shape in a term, `TermKind::Product` | [term core](components/terms/contract.md) | `value`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/terms.rs::display_bytes_are_the_same_in_two_runs`, `tests/terms.rs::construction_order_does_not_change_the_display_bytes`, `tests/terms.rs::a_display_beyond_max_output_bytes_returns_no_text` | the input grammar reads it back | `tests/syntax_properties.rs::display_text_reads_back_as_the_same_term`, `tests/syntax.rs::the_display_of_a_term_reads_back` | [encoding](components/encoding/contract.md) |
| `sum` | a shape in a term, `TermKind::Sum` | [term core](components/terms/contract.md) | `value`, in its answer | none | none | [display](components/terms/contract.md#display) | `tests/terms.rs::display_bytes_are_the_same_in_two_runs`, `tests/terms.rs::construction_order_does_not_change_the_display_bytes`, `tests/terms.rs::a_display_beyond_max_output_bytes_returns_no_text` | the input grammar reads it back | `tests/syntax_properties.rs::display_text_reads_back_as_the_same_term`, `tests/syntax.rs::the_display_of_a_term_reads_back` | [encoding](components/encoding/contract.md) |
| `condition` | a shape in a term, `TermKind::Condition` | [term core](components/terms/contract.md) | `answer` (`CONDITION` column and `piecewise` first argument) | none | none | [display](components/terms/contract.md#display) | `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | the input grammar reads it back | `tests/syntax_properties.rs::seeded_1000_displayed_terms_and_conditions_parse_back_equal`, `tests/command.rs::new_function_expression_value_kinds_display_and_roundtrip` | [encoding](components/encoding/contract.md) |
| `truth` | the answer `Answer::Truth` | [shared result types](components/shared-results/contract.md) | `answer` | none | none | [display](components/shared-results/contract.md#display) | `tests/command.rs::query_truth_and_evidence_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::query_truth_and_evidence_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `evidence` | the answer `Answer::Evidence`, and a sub-value of `Answer::Query` | [shared result types](components/shared-results/contract.md) | `answer`, and the `evidence` part of a `query` text | none | none | [display](components/shared-results/contract.md#display) | `tests/command.rs::query_truth_and_evidence_value_kinds_display_and_parse_back` | a display grammar reads it back | `tests/command.rs::query_truth_and_evidence_value_kinds_display_and_parse_back` | [encoding](components/encoding/contract.md) |
| `text` | the answer `Answer::Text` | [value model](components/value/contract.md#collection-values) | `answer` | none | none | [display](components/value/contract.md#display-of-collection-values) | `tests/value.rs::text_value_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/value.rs::text_value_display_reads_back` | [encoding](components/encoding/contract.md) |
| `list` | the answer `Answer::List` | [value model](components/value/contract.md#collection-values) | `answer` | none | none | [display](components/value/contract.md#display-of-collection-values) | `tests/value.rs::list_value_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/value.rs::list_value_display_reads_back` | [encoding](components/encoding/contract.md) |
| `tuple` | the answer `Answer::Tuple` | [value model](components/value/contract.md#collection-values) | `answer` | none | none | [display](components/value/contract.md#display-of-collection-values) | `tests/value.rs::tuple_value_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/value.rs::tuple_value_display_reads_back` | [encoding](components/encoding/contract.md) |
| `record` | the answer `Answer::Record` | [value model](components/value/contract.md#collection-values) | `answer` | none | none | [display](components/value/contract.md#display-of-collection-values) | `tests/value.rs::record_value_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/value.rs::record_value_display_reads_back` | [encoding](components/encoding/contract.md) |
| `map` | the answer `Answer::Map` | [value model](components/value/contract.md#collection-values) | `answer` | none | none | [display](components/value/contract.md#display-of-collection-values) | `tests/value.rs::map_value_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/value.rs::map_value_display_reads_back` | [encoding](components/encoding/contract.md) |
| `iterator` | the answer `Answer::Iterator` | [value model](components/value/contract.md#iterators) | `answer` | none | none | [display](components/value/contract.md#display-of-iterators) | `tests/value.rs::iterator_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/value.rs::iterator_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `user-function` | the answer `Answer::UserFunction` | [user functions and programs](components/program/contract.md) | `answer` | none | none | [display](components/program/contract.md#canonical-display-and-wire-encoding) | `tests/value.rs::user_function_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/value.rs::user_function_display_reads_back` | [encoding](components/encoding/contract.md) |
| `program` | the answer `Answer::Program` | [user functions and programs](components/program/contract.md) | `answer` | none | none | [display](components/program/contract.md#canonical-display-and-wire-encoding) | `tests/value.rs::program_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/value.rs::program_display_reads_back` | [encoding](components/encoding/contract.md) |
| `binary64` | the answer `Answer::Binary64Value` | [value model](components/value/contract.md) | `answer` | none | none | [display](components/value/contract.md#canonical-display-of-binary64-values) | `tests/value.rs::binary64_value_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/value.rs::binary64_value_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `random-stream` | the answer `Answer::RandomStream` | [random streams](components/random-stream/contract.md) | `answer` | none | none | [display](components/random-stream/contract.md#canonical-display-and-wire-encoding) | `tests/value.rs::random_stream_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/value.rs::random_stream_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `polynomial` | the answer `Answer::Polynomial` | [value model](components/value/contract.md) | `answer` | none | none | [display](components/value/contract.md#heterogeneous-polynomial-erasure-erasedpolynomial) | `tests/value.rs::erased_polynomial_display_determinism_and_output_bounds` | a display grammar reads it back | `tests/value.rs::erased_polynomial_display_grammar_parses_back` | [encoding](components/encoding/contract.md) |
| `assumption-scope` | the answer `Answer::AssumptionScope` | [assumption system](components/assumptions/contract.md) | `answer` | none | none | [display](components/assumptions/contract.md#text-of-a-scope) | `tests/value.rs::assumption_scope_display_determinism_and_output_bounds` | the input grammar reads it back | `tests/value.rs::assumption_scope_display_reads_back` | [encoding](components/encoding/contract.md) |

## The command-line program

The program `kalyx` runs requests of the command entry and writes the
[output line](#output-lines) of each to standard output, through
`kalyx::command::serialize` only. Its arguments and the fields of its
input lines are not part of the grammar of expressions: the program splits
them into the operation, the variable, the input, the operands by role and
the limits of a request, and only the texts of the input and the operands
are read as each operation states.

**Forms.** The arguments after the program name take one of these forms,
where `[OPTS]` stands for zero or more pre-operation options
`[--limits LIMITS]`, `[--work N]`, `[--deadline DURATION]`, `[--var NAME]`,
and repeatable `[--operand ROLE=TEXT]`:

| Arguments | What the program does |
| --- | --- |
| none | Line mode: one stateless request per line of standard input. |
| `--version` | Writes `kalyx` and the version of the package, such as `kalyx 0.3.0`, and a line feed. |
| `--help` or `-h` | Writes the usage text and, from the dispatch table, each operation with its operands and one line on what it computes. |
| `[--limits LIMITS] [--work N] [--deadline DURATION] repl` | Interactive REPL: dispatches to the companion `kalyx-repl` executable (using Unix `exec` image replacement), running stateful requests through `Session::execute` with the given per-request default limits and deadline. Rejects `--var`, `--operand` and trailing positional arguments as usage errors. |
| `[OPTS] OPERATION INPUT` | Argument mode: the request of `OPERATION` on `INPUT` (with the variable from `--var`, or empty if omitted). |
| `[OPTS] OPERATION VARIABLE INPUT` | Argument mode: the request of `OPERATION` on `INPUT` in `VARIABLE`, such as `expand x '(x+1)^2'`. |
| `[OPTS] OPERATION` | Argument mode for an operation that reads no input: its request, with the empty input. These operations are `poly-ring` and `iter-product`, and `session-get`, `session-vars`, `session-clear` and `assumptions`, which need a session and fail with `Unsupported` here. |

`LIMITS` has the format of the `limits` column of the
[answer vectors](../vectors/README.md#format): `-` for the default limits,
or `field=value` settings separated by `;`, applied on top of the defaults,
where `field` is a field of `Limits` (or `work` as an alias for `max_work`,
rejecting duplicate `work` and `max_work`) and `value` the decimal digits
of a `u64`, without a sign; no field may be set twice. The empty text is
the default limits as well. `--work N` is a shorthand for `max_work=N`, and
the other settings of a `--limits` beside it apply as well, in either order;
combining `--work` with `--limits` setting `work=` or `max_work=` in either
order is a usage error, and every invalid `--work` value reports one
unified usage error. `--var NAME` gives the variable of the request exactly
as a positional `VARIABLE` does: an operation that does not read the
variable ignores it, and a name that is not valid is an error of the
request, not of the usage. Combining `--var NAME` with a positional
`VARIABLE` is a usage error. `--deadline` requires an explicit unsigned
integer and unit suffix (`ns`, `us`, `ms` or `s`, such as `500ms`; a bare
integer is a usage error, and so is a duration beyond the range of a `u64`
in nanoseconds) and is applied via an injected `Clock`/`MonotonicClock`: the
time counts from the creation of the context of the request, and a request
that reaches its deadline fails with `DeadlineExceeded` at the next charge
that reads the clock, with `0s` at its first charge. Repeatable
`--operand ROLE=TEXT` supplies role operands in argument mode, in the order
given; every other option may be given only once.

Options are read only before the operation (or `repl`): every argument
after the operation is an operand, so `kalyx eval -2` evaluates $-2$. Here
a "recognized command" means an operation name in the single dispatch
table, and a "required operand" means positional `INPUT` (when required by
the operation's signature) or any role marked `required` in its signature,
also one that may be repeated, such as `binding` of `subs`.
Starting argument mode or a REPL line with a recognized command name while
omitting a required operand is a usage error (status `2`); note that this
changes release 0.2 argument-mode behavior, where passing a recognized
command with `INPUT` while omitting a required role was sent as a request
and failed at step 4 with `Fault(Syntax)` (status `1`). Release 0.2 line
mode is unchanged (fewer than 4 tab fields on a valid UTF-8 line remains a
request). An unrecognized operation name given in one of the argument-mode
forms with 1 or 2 positional operands (`[OPTS] OPERATION INPUT` or
`[OPTS] OPERATION VARIABLE INPUT`, such as `kalyx solve x`) is passed to
the command entry as a request that fails at step 2 with
`Fault(Unsupported)` (status `1`), never a usage error and never another
operation; an unrecognized operation name with 0 positional operands (such
as `kalyx solve`) or more than 2 positional operands does not match any
argument-mode form and is a usage error (status `2`). Whole-line byte spans
appear only in standard-error diagnostics, never altering `serialize` result
line bytes; the
[command-line interface](components/cli/contract.md#places-in-the-whole-line)
states which diagnostics of line mode have one and what it counts. Any other
form is a usage error: an option other than these, a conflicting or malformed
option, an operation with more than two positional operands, any non-empty
positional argument given to `iter-product` (whose sources come from
`--operand source=TEXT`), or an argument that is not UTF-8.

**Line format.** Line mode stays stateless: every line executes through
stateless `execute` with versions `0` (so session-only operations fail at
step 2 with `Fault(Unsupported)`). In line mode the program reads standard
input as lines, each ended by a line feed; the last line may lack it. A
line, without its line feed and without one carriage return before it,
holds up to four fields separated by tabs, plus an optional fifth tab field
`OPERANDS` in release 0.3 carrying escaped `ROLE=TEXT` operands:

```text
OPERATION⇥VARIABLE⇥INPUT⇥LIMITS[⇥OPERANDS]
```

where `⇥` stands for a tab. The fields are the operation, the variable, the
input, the limits (in the format of `LIMITS` above) and the optional fifth
field `OPERANDS` of the request; a field that the line does not have is
empty, and empty limits are the default limits. The optional fifth field
`OPERANDS`, when omitted or empty, gives an empty operand table; otherwise
it is a `;`-separated sequence of one or more `ROLE=TEXT` entries (in
operand-table order). Each entry is split at its first `=` into a non-empty
`ROLE` (containing no `=`, `;`, or `\`) and an escaped `TEXT` in which `\\`
denotes `\`, `\;` denotes `;`, `\t` denotes tab (`0x09`), `\n` denotes line
feed (`0x0A`), `\r` denotes carriage return (`0x0D`), and an unescaped `;`
ends the entry. Any empty entry, missing `=`, empty or illegal `ROLE`,
trailing `\`, or unrecognized `\X` escape is a malformed fifth field. Since
the tab separates fields, no field of a line holds a literal tab. A line
with fewer than four fields is still a request: `eval` alone is the request
of `eval` with the empty input, which fails with `Syntax` at its end, and
the empty line is the request of the empty operation, which fails with
`Unsupported`. A line that is not UTF-8, has more than five fields (more
than four in release 0.2), has invalid limits or has a malformed fifth
field is not a request: the program writes a diagnostic with its line
number to standard error, writes no line for it on standard output, and
goes on with the next line.

**Requests, lines and the REPL.** For every request in argument mode and
line mode, the program creates a context with the limits of the request, a
cancellation flag of its own and, in argument mode with `--deadline`, the
deadline, runs stateless `execute` under it, and builds the line of the
outcome with `serialize` under the same context. Line mode takes no option,
so its requests have no deadline. In the interactive REPL (`kalyx repl` /
`kalyx-repl`), the program holds a `Session` across lines, creates a fresh
context per request (wiring Ctrl-C to its `CancelProbe`), runs each request
through `Session::execute` passing `session.version()` as
`context_version`, and writes the result line through `serialize` (emitting
`committed` lines on commits, byte-identical to the library entry). When
`serialize` fails and the outcome is an error, both programs build the line
again under a fresh context with the default limits, a fresh flag and no
deadline, the
[fallback step](components/command/contract.md#the-fallback-line) of the
command entry. A value or a state whose line fails under the context of its
request has no line, also when only the deadline passes while the line is
built: the program writes a diagnostic to standard error instead. The line
is complete before its first byte is written, and the program writes it
with one `write!` to the locked standard output and then flushes it, so a
cancellation, a limit or a deadline leaves the whole line or nothing, and a
reader sees each line as soon as its request is done. The versions of every
argument-mode and line-mode request are `0`. Line mode answers its lines in
order, one at a time; each request is independent of the others.

**Terminals.** When standard input is a terminal, line mode writes one
line of guidance to standard error before it reads; standard output is the
same either way.

**Exit statuses.** Argument mode, line mode and the interactive REPL all
follow the single
[unified exit code table](components/command/contract.md#unified-exit-codes)
(`0` success, `1` request failed, `2` usage error, `3` stream failure) in
the command entry contract. In line mode and the REPL, the process status
is the highest status observed across processed lines (`0 < 1 < 2 < 3`),
stopping at once with `3` on any stream failure. Diagnostics go to standard
error and start with `kalyx:` (or `kalyx-repl:` in the standalone REPL); a
failure to write them is ignored. Neither program panics on input or on a
closed stream: each writes with `write!` and `flush` and returns its status
from `main`.
