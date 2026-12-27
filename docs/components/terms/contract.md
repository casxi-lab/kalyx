# Terms

This contract states the term core of kalyx: the one representation of
numbers, constants, symbols, calls, integer powers, products and sums that
parsing, canonicalization, expansion and differentiation produce; the
canonical forms that its constructors keep; the total order and the equality
of terms; their display text; their cost in storage and in work; and the
operation `eval` of the command entry, which evaluates the canonical term of
its input. It applies to the module `src/term.rs` with its submodules in
`src/term/`, and, for `eval`, to its function in `src/command/dispatch.rs`. The
[architecture](../../architecture.md#term-representation) places the
component among the foundations and states its design rules, which this
contract writes out as invariants, and the
[public API conventions](../../conventions/public-api.md) state the rules that
every public interface follows. The limits and the charges belong to the
[context](../context/contract.md), the errors to the
[errors and result states](../errors/contract.md), and the numbers in a term
to the [exact numbers](../numbers/contract.md).

**Status.** Implemented in `src/term.rs` and `src/term/`, at tier A2
(specification checked) for its canonical forms and at tier A1 (tested with a
written contract) for the rest. The Lean specification of the canonical forms
is in `verification/Kalyx/Spec/Terms/`, and `verification/statements.json`
records the state of its statements, as
[requirements and statements](#requirements-and-statements) lists. The
named constants $\pi$ and $i$, real and complex algebraic constants and the
principal roots of rationals of [TRM-R13](#trm-r13), the calls of the
registered functions and formal special forms (`piecewise`, `derivative`,
`substitute`) with free-symbol scoping of [TRM-R14](#trm-r14), and the
conditions of [TRM-R15](#trm-r15) are implemented; the Lean specification
in `verification/Kalyx/Spec/Terms/Eval.lean` is aligned with the
implementation and its registered statements are proved. The term
core is written anew for kalyx after the design rules of the architecture: no
code and no test is taken over from the earlier implementation, so
[PORTING](../../../PORTING.md) has no row for it. Its first caller in the
library is the [parser](../syntax/contract.md), which builds the term of every
input through its constructors; the [command entry](../command/contract.md)
reads the terms of its results and writes their display text, and its
operation `eval`, which [evaluation of a request](#evaluation-of-a-request)
states, evaluates a closed input to its canonical term.

## Scope

- **Included.** The type `Term` and its kinds; the constructors of numbers,
  the named constants $\pi$ and $i$, symbols, calls of the functions of the
  function registry, sums, products and integer powers, and negation,
  difference and quotient built on them; the rules of the call constructor,
  which it reads from the registry, with the principal roots of rationals,
  and the powers of roots; the canonical forms, with the scaling of sums by
  numbers, the primitive parts of sums, the strict evaluation of numbers and
  the witnesses of negative exponents; the total order and
  equality; the set $N(t)$ of the bases other than constants that occur
  with a negative exponent;
  the display text; the accessors of the structure; the storage cost;
  drop; what the operation `eval` of the command entry reads, its steps
  and its result; and the executable specification of the canonical forms
  (tier A2) in Lean, with its statements and the replays of its vectors.
- **Excluded, with their owners.**
  - Reading input text into terms, with the input syntax, its spans,
    function-call syntax and the reserved names in input: the
    [parser](../syntax/contract.md), whose grammar is stated in
    [the input syntax](../../semantics.md).
  - Expansion, differentiation and the conversion between terms and
    polynomials: the [polynomials](../polynomials/contract.md).
  - The request of `eval`, the order of its checks, its operand table and
    the serialization of its outcome as an output line: the
    [command entry](../command/contract.md), whose operation index links
    the section of `eval` here.
  - The algebraic constants, the function values of calls with their
    conditions, assumptions, and the explicit operation that removes negative
    exponents under conditions: the term core extension and the
    function-expression baseline, release 0.2.
  - The records of the functions: the
    [function registry](../registry/contract.md).
  - Simplification beyond the canonical forms: the rewriting engine, release
    0.5.

## Interface

The module `kalyx::term` holds:

- `Term`, with
  - the constructors `Term::number(value, context)`, which takes a
    `Rational`, `Term::constant(name, context)` for `pi` and `i`,
    `Term::from_real_algebraic(value, context)` for canonical real algebraic
    numbers, `Term::from_complex_algebraic(value, context)` for canonical
    complex algebraic numbers, `Term::symbol(name, context)`, `Term::call(name, arguments, context)`,
    which takes the name of a registered function and a slice of terms,
    `Term::sum(terms, context)`, `Term::product(terms, context)`,
    `Term::truth(value, context)`, `Term::comparison(relation, left, right, context)`,
    `Term::property(name, operand, context)`, `Term::defined(operand, context)`,
    `Term::not(operand, context)`, `Term::and(operands, context)`,
    `Term::or(operands, context)`,
    `Term::piecewise(condition, then_branch, else_branch, context)`,
    `Term::derivative(expr, variable, order, context)`,
    `Term::substitute(expr, bindings, context)`, and the
    methods `power(exponent, context)`, with an `i64` exponent,
    `negate(context)`, `subtract(other, context)` and
    `divide(other, context)`, each of which returns `Result<Term>`;
  - the charged traversals `compare(other, context)`, which returns
    `Result<Ordering>`, `equals(other, context)`, `display(context)`, which
    returns `Result<String>`, `negative_bases(context)`, which returns
    $N(\mathrm{self})$ as a sorted `Result<Vec<Term>>`,
    `has_free_symbol(context)`, which returns `Result<bool>`, and
    `free_symbols(context)`, which returns `Result<Vec<String>>`;
  - the accessors `kind()`, `is_condition()`, `call_class()`, `size()`,
    `depth()`, `has_negative_power()`, `children()`, `as_number()`,
    `as_constant()`, `as_real_algebraic()`, `as_complex_algebraic()`, `as_symbol()`, `as_call()`, `as_power()`,
    `as_product()`, `as_sum()`, `as_condition()`, `as_derivative()`,
    `as_substitute_target()`, `substitute_binding_count()` and
    `substitute_binding(index)`, which read the node, take no context,
    charge nothing and return borrowed parts;
  - `Clone`, which only increments a count, a shallow `Debug`, and
    `StorageCost`;
- `TermKind`, `#[non_exhaustive]`, with the variants `Number`, `Constant`,
  `Symbol`, `Call`, `Power`, `Product`, `Sum` and `Condition`, the method
  `rank()`, and
  `Clone`, `Copy`, `Debug`, `PartialEq`, `Eq` and `Hash`;
- `CallClass`, `#[non_exhaustive]`, with the variants `Registered` and `Formal`,
  `Clone`, `Copy`, `Debug`, `PartialEq`, `Eq` and `Hash`;
- `Relation`, `#[non_exhaustive]`, with the variants `Eq`, `Ne`, `Lt`, `Le`,
  `Gt` and `Ge`, the method `symbol()`, and
  `Clone`, `Copy`, `Debug`, `PartialEq`, `Eq` and `Hash`;
- `CondShape`, `#[non_exhaustive]`, with the variants `Truth(bool)`,
  `Comparison(Relation)`, `Predicate(String)`, `Defined`, `Not`, `And` and
  `Or`, and `Clone`, `Debug`, `PartialEq`, `Eq` and `Hash`.

Every constructor and traversal takes the context last
([convention 1](../../conventions/public-api.md#1-request-context-last)).
`Term` implements neither `PartialEq`, `Eq`, `PartialOrd`, `Ord` nor `Hash`
([convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)):
the `compile_fail` documentation test of `Term` checks that `==` does not
compile (`E0369`). `Term` is not `Send`: a compile-time assertion in
`src/term.rs` fails once it is, and a second `compile_fail` documentation test
checks that a term cannot move into a thread (`E0277`).

The accessors give what the parser, the polynomials and the command entry
read: `as_number()` the value of a number, `as_constant()` the name of a
named constant, `as_real_algebraic()` the ascending-degree minimal-polynomial
coefficients and 0-based ascending real-root index of a real algebraic
constant, `as_complex_algebraic()` the ascending-degree minimal-polynomial
coefficients and 0-based ascending `(Re, Im)` all-root index of a non-real
complex algebraic constant, `as_symbol()` the name of a symbol, `as_call()` the head name of a call, `call_class()` its `CallClass`, whose
arguments are its children, `as_power()` the base and the exponent,
`as_product()` the coefficient and the factors, `as_sum()` the constant, the
coefficients and the cores of the monomials, `as_condition()` the `CondShape`
and operands of a condition, `as_derivative()`, `as_substitute_target()`,
`substitute_binding_count()` and `substitute_binding()` the parts of formal
`derivative` and `substitute` calls, and `children()` the children of any
node. They return references and plain values; there is no view type with a
lifetime parameter.

Crate-internal: the shape `TermShape::Constant(ConstantShape)` of a rank-1
constant (`ConstantShape::Named(NamedConstant)` with the `#[non_exhaustive]`
enumeration `NamedConstant` holding `ImaginaryUnit` and `Pi`,
`ConstantShape::RealAlgebraic(AlgebraicId)` holding dense ascending-degree
coefficients and 0-based real-root index, and
`ConstantShape::ComplexAlgebraic(AlgebraicId)` holding dense ascending-degree
coefficients and 0-based `(Re, Im)` all-root index), whose terms are ordered by
name for named constants before real algebraic constants before complex
algebraic constants (each algebraic kind ordered by degree, coefficients and
index), not by the variants; the shape
`TermShape::Call(CallHead { name, class })` of a
call node (`CallClass` is public): `Term::call` builds registered calls,
`Term::piecewise`, `Term::derivative` and `Term::substitute` build formal
special forms, and the test-only constructor `reserved_call` builds a call of
any name and class; the check of an exponent against
`max_exponent` and the width of `i64`, through the crate-internal
`Context::check_width_at` of the [context](../context/contract.md#interface);
and, for the [parser](../syntax/contract.md), the rule of symbol names
(`starts_name`, `continues_name`, `is_digit` and `character_length`),
`is_reserved`, and `integer_exponent`, which reads an integer as an exponent
under the same check, so the parser and the term core cannot disagree on a
name or an exponent; and, for the [polynomials](../polynomials/contract.md),
`check_name`, the check of a whole name that `Term::symbol` makes, with
which a polynomial ring checks its variable; and, for the
[encoding of values](../encoding/contract.md#term-nodes), `TermPart`, the own data
of a node: `TermPart::split` takes a node apart, `TermPart::cost` gives what the
node adds to the [storage cost](#size-depth-and-storage), and `TermPart::join`
calls the constructor of its shape with the children.

The crate root re-exports nothing of the component.

## Rules

### Representation

- **One shared immutable tree.** A `Term` is a reference-counted node,
  `Term(Rc<TermNode>)`, with a private field. A node holds its shape, its
  children and five cached values. The shape is the kind with the data that the
  node holds itself: the value of a number, the constant of a named constant,
  the name of a symbol, the head of a call, the exponent of a power, the
  coefficient of a product, the constant of a sum and the coefficients of its
  monomials, or the shape of a condition. The children, a `Vec<Term>`, are the
  base of a power, the factors of a product, the cores of the monomials of a
  sum, the arguments of a call and the operands of a condition. The cached
  values are the tree size, the depth, the logical bytes, whether $N$ of the
  term is not empty, and whether the term holds a `piecewise` or a `substitute`
  that is a [scoped call](#negative-exponents-and-witnesses). A node never
  changes after it is built.
- **Sharing is invisible.** Cloning a term increments a count, and subterms
  may be shared, but no operation consults whether two terms share a node:
  equality and order compare structure, and every charge is the same for a
  shared and a separate node
  ([convention 8](../../conventions/public-api.md#8-determinism)). There is
  no intern table, no hash container and no global or thread-local state
  ([convention 9](../../conventions/public-api.md#9-no-global-state)): two
  equal terms built apart are two nodes that compare equal.
- **Threads.** `Rc` is not `Send`, and so neither is `Term`. If terms ever
  cross threads, the private pointer becomes an `Arc` and nothing public
  changes.

### Kinds and the total order

| Kind | Rank |
| --- | --- |
| Number | 0 |
| Constant: the named constants $\pi$ and $i$, real algebraic constants, and complex algebraic constants | 1 |
| Symbol | 2 |
| Call: the calls of functions | 3 |
| Power | 4 |
| Product | 5 |
| Sum | 6 |
| Condition | 7 |

A new kind takes a new rank and never changes the relative order of the
existing kinds. `compare` orders terms by rank first, and within a rank:

- numbers by value, through the charged `Rational::compare`;
- constants: named constants precede real algebraic constants, which precede
  complex algebraic constants; named constants order by the bytes of their
  names, so $i$ before $\pi$; algebraic constants of the same type order by
  minimal-polynomial degree, then lexicographically by their ascending-degree
  coefficients through the charged `Rational::compare`, then by their 0-based
  root index (`Term::from_real_algebraic`, `Term::as_real_algebraic`,
  `Term::from_complex_algebraic` and `Term::as_complex_algebraic` fix this
  ascending-degree coefficient order and 0-based root-index convention only in
  their documentation and therefore do not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions));
- symbols by the bytes of their names, a proper prefix first;
- calls by the bytes of the head name, then the class (`Registered` before
  `Formal`), then the arguments one by one, then the number of arguments;
- powers by base, then exponent;
- products by their factors one by one, then the number of factors, then the
  coefficient;
- sums by their monomials one by one, each by its core and then its
  coefficient, then the number of monomials, then the constant;
- conditions by shape (`Truth(false)`, `Truth(true)`, `Comparison`,
  `Predicate`, `Defined`, `Not`, `And`, `Or`), then by `Relation`
  (`Eq`, `Ne`, `Lt`, `Le`, `Gt`, `Ge`) or by the UTF-8 bytes of the property
  name, then by their operands one by one, then by the number of operands.

"One by one" is lexicographic over the common positions: the first pair that
differs decides, and the counts decide only when every common pair is equal.
The order is total on canonical terms, and `compare` gives `Equal` exactly
for structurally equal terms. `equals` is `compare` giving `Equal`; since
canonical forms are unique, structurally equal terms are the same term.
`compare` and `TermKind::rank` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
they state this order, in which `children`, `as_product`, `as_sum` and
`negative_bases` also return their parts, only in their documentation, and
an `Ordering` or a rank does not name it. `equals` does not follow it
either: only its documentation says that it is `compare` giving `Equal`, a
structural test, so that terms of equal value and different structure, such
as $(x + 1)^2$ and $x^2 + 2x + 1$, are not equal, and its result does not
name the test.

### Products

`Term::product` builds the canonical product of its operands; `negate`
multiplies by $-1$ and `divide` multiplies by the power $-1$ of the divisor,
and the power of a product returns its factors here.

1. **Flattening.** The operands are taken from a work list in order. A number
   multiplies into the coefficient, which starts at 1. A product multiplies its
   coefficient into the coefficient and puts its factors on the work list. A
   sum $s$ (unless the operands are only numbers and this one sum, as stated
   after step 8) is taken as $s = c \cdot p$, its content $c$ and its
   primitive part
   $p$ ([scaling and primitive parts](#scaling-and-primitive-parts-of-sums)):
   $c$ multiplies into the coefficient, and $p$ becomes the item $(p, 1)$. A
   [one](#negative-exponents-and-witnesses), which is a power with the exponent
   0, is set aside. A power $b^k$ with $k \ne 0$ becomes the item
   $(b, k)$, whose exponent is checked as an [exponent](#exponents) here, and
   any other operand $t$, a constant, a symbol or a call, the item $(t, 1)$.
   Coefficients are multiplied exactly.
2. **Merging by key.** The key of an item $(b, k)$ is its base $b$ and the sign
   of $k$. Items with equal keys merge by adding their exponents, which have
   one sign, and the sum is checked as an [exponent](#exponents); then the
   exponent of every item after merging is checked as well, an item that merged
   with no other and the exponent 1 of a factor that is not a power included.
   Items of one base whose exponents have opposite signs have different keys
   and are never merged: $x^2 x^{-1}$ and $x x^{-1}$ keep both factors, while
   $x^{-1} x^{-2} = x^{-3}$. A sum is compared by its primitive part, so
   $(2x + 2y)(y + x) = 2 (x + y)^2$. The key of an item whose base is a named
   constant is the constant alone, so its exponents add whatever their signs,
   as exact integers, and only their total is checked as an exponent:
   $\pi \pi^{-1} = 1$, and $\pi^{4000} \pi^{4000} \pi^{-4000}$ is $\pi^{4000}$
   under the default limit 4096 although a partial sum exceeds it. A constant
   comes before every other base in the order of the keys, so the items of the
   constants are merged apart from the others.
3. **Constants and roots.** A total 0 drops its constant, since $c^0 = 1$ for
   a constant $c$, and a power $i^k$ reduces by $k \bmod 4$: the factor $i$
   for an odd $k$, and the sign $-1$ into the coefficient for $k \bmod 4$
   equal to 2 or 3. A power of $\pi$ is not reduced. A merged item $(b, k)$
   whose base is a root of a literal degree $n$, `sqrt(u)` of the degree 2 or
   `rootn(u, n)` whose degree is an integer $n \ge 2$, a registered call,
   reduces for $k \ge n$ by the identity `root_pow` of the
   [function registry](../registry/contract.md#identity-list):
   $(\sqrt[n]{u})^k = u^{\lfloor k/n \rfloor} (\sqrt[n]{u})^{k \bmod n}$.
   The item keeps $k \bmod n$ and is dropped for 0; the power
   $u^{\lfloor k/n \rfloor}$ gives its parts as an operand does in step 1,
   its exponents multiplied by $\lfloor k/n \rfloor$ and checked: its
   coefficient and its ones join those of the product, and its items and
   constants return to the merging, which runs again from step 2 with the
   merged items. A negative exponent leaves a root as it is. The items of a
   round lie inside the radicands of the roots that returned them, so one
   round more than the largest depth of the bases ends the rounds, and
   running out of them is a `Fault(Internal)`. So with $s = \sqrt{x}$,
   $s s s s$ and $(s s)(s s)$ are both $x^2$, $s s y = x y$ and
   $s^5 = x^2 s$, while $s^{-2}$ stays.
4. **Factors.** Each key gives one factor: the base for the exponent 1, and
   the power $b^k$ otherwise.
5. **Zero coefficient.** When the coefficient is 0, the product is the zero
   witness $0 \cdot \prod_{w \in \max P} w$ over the factors and the ones that
   were set aside, or the number 0 when that set is empty
   ([negative exponents](#negative-exponents-and-witnesses)).
6. **Ones.** Otherwise, the open poles that the ones set aside hold and that
   the factors do not hold are kept by the ones $w^0$ of their maximal
   elements $w$, which join the factors; so a one whose open pole the factors
   hold is dropped, and $P$ of the product keeps $P$ of every one.
7. **Order.** The factors are sorted by key: by base in the total order, and
   for one base the key with a nonnegative exponent first. A one $w^0$ has the
   key of its base $w$, which is a reciprocal $b^{-1}$ or a call, with a
   nonnegative exponent, and a power of a constant the key of the constant.
8. **Assembly.** Without factors the product is its coefficient, a number;
   with the coefficient 1 and one factor it is that factor; with another
   coefficient and one factor that is a sum, it is that sum scaled by the
   coefficient, so $2 (x + y) = 2x + 2y$; otherwise it is a product node.

Operands that are numbers and exactly one sum $s$ are not collected. Each
operand is taken and charged in order, the numbers multiply into the
coefficient $a$, and the exponent 1 of the item of $s$ is checked as an
[exponent](#exponents), as step 2 checks it; then the product is the zero
witness of $\max P(s)$ for $a = 0$, $s$ itself for $a = 1$, and otherwise
$s$ [scaled](#scaling-and-primitive-parts-of-sums) by $a$. This is the
term that steps 1 to 8 give, which take $s = c \cdot p$ and scale $p$ by
$a c$, but neither the content nor the primitive part of $s$ is computed:
$-s$, $c s$ and $s / c$ build no primitive part and no sum but their result.
The numbers multiply into $a$ in the order of the operands, each product
checked as every product of numbers is, which changes what fails near the
limits ([scaling](#scaling-and-primitive-parts-of-sums)).

### Powers

`Term::power` builds the canonical power $b^k$:

1. The exponent $k$ is checked as an [exponent](#exponents) before anything
   else, and then one unit is charged.
2. A numeric base is evaluated strictly by `Rational::power`: $0^0 = 1$, a
   negative power of 0 fails with `DivisionByZero`, and the bound on the
   bits of the result is checked before the value is computed, as the
   [exact numbers](../numbers/contract.md#checks-and-charges) state.
3. The exponent 1 gives the base.
4. The exponent 0 gives the number 1 when $N(\mathrm{base})$ is empty, so
   $c^0 = 1$ for a constant $c$, and otherwise the
   [ones](#negative-exponents-and-witnesses) $w^0$ of the elements $w$ of
   $\max P(\mathrm{base})$: the one itself for a single element, and otherwise
   the product of the ones with the coefficient 1.
   `power` does not follow [convention
   17](../../conventions/public-api.md#17-no-implicit-conventions) in this rule
   and in rule 2: it states $0^0 = 1$, and so $t^0 = 1$ also where $t$ is 0,
   only in its documentation, and its result does not name the convention.
5. An integer power distributes over a product:
   $(c \prod f)^k = c^k \prod f^k$, with $c^k$ computed strictly, so a
   product with the coefficient 0 raised to a negative power fails with
   `DivisionByZero`; each $f^k$ follows rule 7, and the canonical product of
   the results is built.
6. A sum $s = c \cdot p$, with its content $c$ and its primitive part $p$,
   gives $c^k p^k$: $c^k$, which is not 0, is computed strictly, $p^k$
   follows rule 7, and their product is assembled as rule 8 of
   [products](#products) states, which is $p^k$ alone when $c^k = 1$. A sum
   whose content is 1 is its own primitive part. So
   $(2x + 2y)^2 = 4 (x + y)^2$ and $(1 - x)^{-1} = -(x - 1)^{-1}$.
7. For any other base, while the base is itself a power $b^j$ for which the
   merge condition holds, $jk \lt 0$, or $j, k \ge 0$, or $j = 0$, the power
   $(b^j)^k$ becomes $b^{jk}$, and the product $jk$ is checked as an exponent.
   Then the exponent 1 gives the base, the exponent 0 the ones of rule 4, and
   any other exponent a power node, except that a power $i^k$ reduces by
   $k \bmod 4$ to the number 1, $i$, the number $-1$ or the product
   $(-1) \cdot i$, as in [products](#products), and that a power $b^k$ of a
   root of a literal degree $n$ with $k \ge n$ is the product of the one
   item $(b, k)$, whose root reduces as step 3 of [products](#products)
   states: $\mathrm{rootn}(x, 3)^6 = x^2$ and $\sqrt{2}^3 = 2 \sqrt{2}$.
   The merge condition holds for
   constants as for any base: $1/(1/\pi)$ is $(\pi^{-1})^{-1}$, not $\pi$.
8. A power of a sum is not expanded.

So $(x^{-1})^2 = x^{-2}$, $(x^2)^{-1} = x^{-2}$ and $(x^2)^3 = x^6$, while
$(x^{-1})^{-1}$ and $(x^{-2})^{-3}$ stay as written; a power of a power merges
only where no base that occurs with a negative exponent is lost. Every integer
power of a one is the one itself, so $((x^{-1})^0)^{-1} = (x^{-1})^0$.

### Sums

`Term::sum` builds the canonical sum of its operands; `subtract` adds the
negation of its operand, which
[scales](#scaling-and-primitive-parts-of-sums) a sum by $-1$.

1. **Flattening.** The operands are taken from a work list in order. A number
   adds into the constant, which starts at 0. A sum adds its constant and puts
   its monomials on the work list. A product $c \cdot F$ becomes the monomial
   of the coefficient $c$ and the core $F$ without its coefficient: the
   product itself when $c = 1$, its only factor when it has one, which is
   never a sum, and otherwise the product of its factors with the
   coefficient 1. Any other term $t$, a constant, a symbol, a call or a
   power, becomes
   the monomial $1 \cdot t$. Constants and coefficients are added exactly.
   No core is therefore a sum.
2. **Merging.** The monomials are sorted by core in the total order, and
   monomials with equal cores add their coefficients.
3. **Cancellation.** Monomials whose coefficient became 0 are removed. The
   [open poles](#negative-exponents-and-witnesses) of their cores that no
   remaining core holds are kept in a single witness monomial with the
   coefficient 0, $0 \cdot \prod_w w$ over the maximal elements $w$ of those
   poles, at its place among the cores; its core is $w$ for one element and the
   product of the elements with the coefficient 1 otherwise.
4. **Assembly.** Without monomials and with the constant 0, the sum is the
   zero witness of the poles of rule 3, or the number 0 when there are none.
   Without monomials it is its constant, a number. With the constant 0 and
   one monomial it is that monomial: its core for the coefficient 1, and
   otherwise the product of the coefficient and the factors of the core.
   Otherwise it is a sum node.

### Scaling and primitive parts of sums

A number does not stay in front of a sum, and a sum that is a factor or a
base is taken in one form, so that scaled copies of one sum merge whatever
their grouping.

- **Scaling.** A number $c$ other than 0 and 1 times a sum $s$ is the sum
  whose constant and coefficients are those of $s$ multiplied by $c$, over
  the cores of $s$ in their order. It is the product of $c$ and $s$, the
  negation of $s$ for $c = -1$, and the quotient of $s$ by $1/c$:
  $2 (x + y) = 2x + 2y$ and $-(x + y) = -x - y$. The cores, their order and
  the witness monomial of $s$ stay, and no other coefficient becomes 0, so
  the scaled sum is canonical as it is built. $1 \cdot s$ is $s$, and
  $0 \cdot s$ follows the witnesses: it is the zero witness of
  $\max P(s)$. A product of numbers and one sum scales the sum itself,
  from its own constant and coefficients, never through its primitive
  part, and the constant 0 times $c$ is 0 after a check of the bits of
  $c$ alone, so a scaling builds and checks no primitive part: it checks
  the products of its numbers, each with the bound of `Rational::multiply`,
  and the numbers and the node of its result.
- **Near the limits.** Scaling a sum directly changes the behaviour of
  release 0.1 near the limits, in both directions; no canonical form
  changes, and where both build a term it is the same. Release 0.1 took the
  content $c$ and the primitive part $p$ of every sum in a product first
  and scaled $p$ by the product of $c$ and the coefficient, so that a
  scaling could fail on numbers or bytes that only $p$ has. Under a
  `max_integer_bits` of 64, $-(2^{63} y + z)$ failed with `IntegerBits` and
  the amount 65, the bounds of $2^{-63} \cdot 0$ and of
  $2^{-63} \cdot 2^{63}$ in $p = y + 2^{-63} z$, and $(y + z) / 2^{63}$
  with the bound 65 of the constant $0 \cdot 2^{-63}$; under a
  `max_storage_bytes` of 49, the negation of $4095 x + y + z$ failed on the
  51 bytes of $p = x + \frac{1}{4095} y + \frac{1}{4095} z$, although its
  result $-4095 x - y - z$ has 49. These now give their results. The
  numbers now multiply in another order, and each product of numbers other
  than 0, 1 and $-1$ keeps the bound of `Rational::multiply`, which ignores
  cancellation and can exceed the bits of the product by more than one, so
  other inputs that release 0.1 built now fail: under a limit of 64,
  $16769025 \cdot (2^{40} + \frac{1}{4095} z)$ fails with the amount 65,
  the bound of $16769025 \cdot 2^{40}$, the coefficient times the constant
  of the sum, and $-2^{62} \cdot (2^{-40} y + 2^{-40} z) \cdot 4095$ with
  the bound 75 of $-2^{62} \cdot 4095$, which has 74 bits, although their
  results fit; release 0.1 multiplied by the content first. As in release
  0.1, a partial product can exceed a limit that the result meets, as the
  $2^{64}$ of $2^{63} \cdot 2 \cdot \frac{1}{2} \cdot (y + z)$ does, while
  $\frac{1}{2} \cdot 2 \cdot 2^{63} \cdot (y + z)$ passes, and
  $2 (2^{62} y + z)$ fails with the amount 65 although $2 \cdot 2^{62}$ has
  64 bits. The work changes in both directions too: most such products
  charge less than before, but a wide number times a sum of narrow
  coefficients whose content is not 1 charges each coefficient with the
  width of the number, so $2^{4000} \cdot (2 x_0 + \dots + 2 x_9)$ charges
  655 where the collection charged 196. With the coefficient 1 the product
  is $s$ itself, passed through as an operand is and not checked again
  against the receiving limits; release 0.1 rebuilt and checked a sum whose
  content is not 1. Any other scaling fails where its result exceeds a
  limit: for `max_nodes` and `max_storage_bytes` with the amount that the
  result needs, such as the 65 bits of $3 (2^{63} - 1)$ in
  $3 ((2^{63} - 1) y + z)$ under a limit of 64, and for `max_integer_bits`
  with the amount of the first product that exceeds it, which can be more
  than the result needs: $16769025 \cdot (2^{41} + \frac{1}{4095} z)$,
  whose result needs 65 bits, fails with the amount 66.
- **Content.** The content of a sum is the coefficient of its first
  monomial, in the order of the cores, whose coefficient is not 0, or its
  constant when its only monomial is the witness monomial. A sum has at
  least two parts and at most one monomial with the coefficient 0, so the
  content is never 0. This content and the scaling above do not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  `product`, `power`, `divide` and `negate` state this normalization of
  sums, which is not the greatest common divisor of the coefficients, only
  in their documentation, and the coefficient of `as_product` and the base
  of `as_power` do not name it.
- **Primitive part.** The primitive part of a sum $s$ with the content $c$
  is $p = s / c$, the scaling of $s$ by $1/c$, whose content is 1; a sum
  whose content is 1 is its own primitive part. Only the division of
  rationals is used, never a greatest common divisor. $p$ has the cores of
  $s$, so $N(p) = N(s)$ and $P(p) = P(s)$, and $p$ is 0 exactly where $s$ is.
- **Sums as factors and bases.** A sum that is a factor of a product with
  other operands than numbers, or the base of a power, is taken as
  $s = c \cdot p$: $c$ joins the coefficient of the product, and
  $s^k = c^k p^k$, by rule 1 of [products](#products) and rule 6 of
  [powers](#powers). So $(2x + 2y) z = 2 (x + y) z$,
  $(2x + 2y)^2 = 4 (x + y)^2$, $(1 - x)^{-1} = -(x - 1)^{-1}$ and
  $(3x + 2y) z = 3 (x + \frac{2}{3} y) z$, written `2*z*(x + y)`,
  `4*(x + y)^2`, `-(-1 + x)^(-1)` and `3*z*(x + 2/3*y)`. The exponent 0 of
  rule 4 of powers agrees: $c^0 = 1$, and $\max P(p) = \max P(s)$.

So with $s = x + y$, $a = 2s$ and $b = -s$, the sums $a + b + b$ and
$(a + b) + b$ are both 0, $(a + b) + (a + b)$ and $a + b + a + b$ are both
$2x + 2y$, and $s - s$ is 0, whose power $-1$ fails with `DivisionByZero`.

### Canonical shape

Every node of every term that the constructors return satisfies these
invariants:

- a number holds a canonical `Rational`, a named constant $\pi$ or $i$, and
  a symbol a valid name that is not reserved;
- a power $b^k$ has a base that is neither a number nor a product, a base that
  is a sum is primitive, and the exponent is not 1; the exponent is 0 only in a
  one $w^0$, whose base $w$ is a [keeper](#negative-exponents-and-witnesses):
  $c^{-1}$ over a base $c$ that is not a constant, or a scoped call;
  when the base is a power $c^j$, the merge condition of rule 7 of
  [powers](#powers) does not hold for $j$ and $k$; the base is not $i$, whose
  powers reduce; and when the base is a root of a literal degree $n$, the
  exponent is below $n$;
- a registered call has the arity of its function, and no rule of the
  [call constructor](#the-call-constructor) rewrites it or rejects it;
- a product has at least one factor, and a single factor only with a
  coefficient other than 1 and only when that factor is not a sum; no factor is
  a number or a product, and a factor that is a sum is primitive; the keys of
  the factors increase strictly in the order of rule 7 of
  [products](#products), so a constant gives at most one factor, whose exponent
  is not 0; with the coefficient 0, every factor is a keeper and none lies
  inside another; with any other coefficient, the base $w$ of a one $w^0$ is an
  open pole of no factor other than the ones, and lies inside the base of no
  other one;
- a sum has at least two parts, its monomials and its constant when that is not
  0; its cores increase strictly in the total order; no core is a number or a
  sum, and a core that is a product has the coefficient 1; and at most one
  monomial has the coefficient 0, the witness monomial of rule 3 of
  [sums](#sums), whose core is a keeper or a product of keepers with the
  coefficient 1, none of them inside another, and no other core holds any of
  them as an open pole.

### Strict numeric evaluation

Numeric subterms are evaluated when they are built, so an invalid numeric
subterm fails at once and cannot be absorbed by the term around it:

- $0^0 = 1$;
- $0^{-1}$ fails with `DivisionByZero`, and so does every negative power of
  zero, and every negative power of a product with the coefficient 0;
- $1/0$ fails with `DivisionByZero` when it is built, since `divide` raises
  the divisor to the power $-1$ first, so $0 \cdot (1/0)$ and $(1/0)^0$ fail
  with it, and so does a quotient by a product with the coefficient 0, such
  as $x / (0 \cdot x^{-1})$;
- under the default limits, $x / x^{2^{32}}$ fails with `ResourceLimit`
  naming `max_exponent`, with the amount $2^{32}$, when $x^{2^{32}}$ is
  built: the exponent is checked before any charge and before any large
  value is built.

### Negative exponents and witnesses

Write $N(t)$ for the set of bases that occur with a negative exponent in a term
$t$: the bases $b$ of every power $b^k$ with $k \lt 0$ in $t$ whose base is not
a constant, nested ones and those inside calls and their conditions included. A
*constant* is here a term of the kind of [rank 1](#kinds-and-the-total-order):
$\pi$, $i$, or an algebraic number whose canonical form is written with `root`
or `croot`. It is an exact number other than 0, so a negative power of it adds
no base: $N$ of $\pi^{-1}$ is empty. Any other base is read as it is written,
also when its value is a number other than 0: $N$ of $(\pi^{-1})^{-1}$ holds
the power $\pi^{-1}$, $N$ of $(1 + \pi)^{-1}$ the sum $1 + \pi$, and $N$ of
$\sqrt{2}^{-1}$ the call $\sqrt{2}$. A base that is a sum is taken by its
[primitive part](#scaling-and-primitive-parts-of-sums), also inside the
witnesses: a power of a sum $s = c \cdot p$ raises $p$, so every base of a
canonical term that is a sum is primitive, and since $c \ne 0$, $s$ and $p$ are
0 at the same points.

A part of a term can cancel, by a factor 0, by the exponent 0 or against
another monomial. A negative power in that part leaves a *witness* in the term,
so that the canonical form stays undefined where the negative power is:
$0 \cdot x^{-1}$ is not 0, since it has no value at $x = 0$. The witness holds
the base of the negative power, or, when the power is inside one of the calls of
the first rule below, that whole call.

- **Scoped calls.** Some calls of the special forms do not evaluate every
  operand at the point where they are evaluated themselves: `piecewise`
  evaluates one branch, `substitute` evaluates its target at other values of the
  bound names, and a `derivative` depends on its first operand near the point
  and not only at it. The base of a negative power inside such an operand can be
  0 where the call is defined, and the other way round, so the base cannot stand
  for the call in a witness. The constructors come first, and what they simplify
  away is no call of the canonical form:
  - a `piecewise` whose condition is `true` or `false` is the branch that it
    selects. The [rules of conditions](#conditions-formal-calls-and-free-symbols)
    apply before that: `or(1/x > 0, true)` is `true`, and `not(not(c))` is `c`,
    while a comparison of two numbers such as `2 > 1` stays as it is;
  - `derivative(u, x, 0)` is $u$;
  - [the call constructor](#the-call-constructor) evaluates registered functions
    at some exact arguments, so $1/\exp(0)$ is 1 and $1/\sin(\pi)$ fails with
    `DivisionByZero`.

  Of the calls that are left, a call is a *scoped call* in exactly these cases:
  - a call `piecewise(c, a, b)` that holds a negative power anywhere, that is,
    whose $N$ is not empty: in a branch, or in the condition, in a side of a
    comparison or in the operand of `is_<property>` or `defined`, also inside
    `not`, `and` and `or`. The condition is not told apart: `and`,
    `or` and `defined` can have a truth value where an operand inside them is
    undefined;
  - a call `substitute(u, x1 = v1, ...)` whose target $u$ holds a negative
    power. The bound values are always evaluated at the point itself, so
    negative powers in them alone do not make the call scoped;
  - a call `derivative(u, x, n)` whose first operand $u$ holds a scoped call, at
    any depth. There the open poles of $u$ do not say where the derivative is
    undefined.

  As in $N$, a negative power of a constant does not count. So
  $\mathrm{piecewise}(x \gt 0, 1, x^{-1})$,
  $\mathrm{piecewise}(x^{-1} \gt 0, 1, 2)$ and
  $\mathrm{substitute}(t^{-1}, t = 2)$ are scoped calls, while
  $\mathrm{piecewise}(x \gt 0, 1, \pi^{-1})$,
  $\mathrm{substitute}(t, t = x^{-1})$ and $\mathrm{derivative}(x^{-1}, x, 1)$
  are not. The last two have the open pole $x^{-1}$ of their operands.
- **Open poles.** The *open poles* $P(t)$ of a term $t$ are what its witnesses
  have to keep, each written as the factor that keeps it, its *keeper*:
  - $b^{-1}$, for every power $b^k$ with $k \lt 0$ in $t$ that lies in no scoped
    call and whose base $b$ is not a constant;
  - $p$ itself, for every scoped call $p$ in $t$ that lies in no other scoped
    call. It is kept whole, and nothing inside it is an open pole of $t$.

  $P(t)$ is empty exactly when $N(t)$ is, and every element of $N(t)$ is the
  base of a keeper $b^{-1}$ of $P(t)$ or belongs to $N(p)$ for a scoped call $p$
  of $P(t)$. A term that holds the open poles of $t$ therefore holds all of
  $N(t)$.
- **Maximal open poles.** A keeper $w$ lies inside a keeper $b^{-1}$ when
  $w \in P(b)$; nothing lies inside a scoped call. $\max P(t)$ is the set of
  those elements of $P(t)$ that lie inside no other element of $P(t)$. A term
  that holds $\max P(t)$ holds all of $P(t)$: for a scoped call $p$,
  $\max P(p^{-1})$ is $\{p^{-1}\}$, although $p$ is an open pole of $p^{-1}$ as
  well.
- **The invariants.** For every constructor of values, except where `piecewise`
  selects a branch on a truth value ([TRM-R15](#trm-r15)), $N$ of each operand
  is contained in $N$ of the result,

  ```math
  N(\mathrm{input}) \subseteq N(\mathrm{output})
  ```

  with a base of an operand that is a sum taken by its primitive part, as the
  operands of a constructor already hold it, and `has_negative_power()` is true
  exactly when $N$ of the term is not empty. `has_negative_power` and
  `negative_bases` state that a constant is no base of $N$ only in their
  documentation; the result does not name it, and they do not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
  in this. For the sum, the product and the power, and what is built from them,
  the open poles of the result are exactly those of the operands and the
  reciprocals of the bases that a negative power introduces, and the call of a
  registered function keeps the open poles of its arguments. Among the special
  forms, a scoped call is its own only open pole and takes the place of all
  those inside it, also of those in the bound values of a `substitute`; a call
  that is not scoped has the open poles of its operands; and where the
  constructor returns a branch of `piecewise`, or $u$ for
  `derivative(u, x, 0)`, the result has the open poles of that term alone.
- **Introduced negative powers.** The negative power that a constructor
  introduces is kept as well: the term that `power` returns for an exponent
  $k \lt 0$, or that `divide` returns, which raises its divisor to the power
  $-1$, is undefined wherever the base or the divisor $b$ is 0, and where $b$
  is the number 0 or a product with the coefficient 0 the construction fails
  with `DivisionByZero` instead. A numeric $b$ is evaluated strictly. For any
  other $b$, $N$ of the result holds $b$ when $b$ is a symbol, a call or a
  power $c^j$ with $j \lt 0$; the primitive part of $b$ when $b$ is a sum,
  which is 0 exactly where $b$ is; $c$ when $b = c^j$ with $j \gt 0$ and $c$ is
  not a constant; nothing when $b$ is a constant or a positive power of a
  constant, which is never 0; and, for a product $b$, these bases for each of
  its factors, of which a one contributes none. A one, which is never 0, raised
  to $k$ is the one itself. With the invariants, the canonical form of an input
  therefore never hides a point where the base of a negative power outside every
  scoped call is 0, also inside the arguments of a call, nor a point where a
  scoped call outside every other one is undefined. For an input without calls,
  these are all the points where it is undefined.
- **Three witnesses.** Where a simplification would lose an open pole, the term
  keeps a witness instead:
  - *The zero witness.* A product whose coefficient is 0 is
    $0 \cdot \prod_{w \in \max P} w$ over the open poles of its factors and of
    the ones set aside, and the number 0 when there are none. The factors stand
    in the order of the factors of a [product](#products).
  - *Ones.* For a term $t$ that is not a number, $t^0$ is
    $\prod_{w \in \max P(t)} w^0$: the number 1 when $P(t)$ is empty, and the
    single *one* $w^0$, which is $(b^{-1})^0$ or $p^0$, for one element. A
    product sets its ones aside; the open poles that they hold and the other
    factors do not hold are kept by the ones of their maximal elements. So $p^0$
    is dropped beside $p$, $p^2$ or $p^{-1}$. Every integer power of a one is
    the one itself. The ones stand in the order of the factors of a product
    too, but there the key of $w^0$ is $w$ itself, while the key of the factor
    $b^{-1}$ of a zero witness is $b$ with a negative exponent. In the [total
    order](#kinds-and-the-total-order) a symbol comes before a call, a call
    before a power and a power before a sum, and two calls are in the order of
    their names first. So with the scoped call $p$ the zero witness is
    $0 \cdot x^{-1} \cdot p$, and the ones are $p^0 \cdot (x^{-1})^0$.
  - *The witness monomial.* In a sum, the open poles of the cores that cancel
    and that no remaining core holds are kept by one monomial with the
    coefficient 0. Its core is the keeper itself for one maximal element, and
    otherwise the product of the keepers with the coefficient 1, again in the
    order of the factors of a product.
- **Minimal witnesses.** The maximal elements are the open poles without the
  inner ones, those found inside the base of a negative power of the same
  operands. Of the open poles that the other factors or the remaining monomials
  do not hold, the same test keeps the maximal ones, since $P$ of a term holds
  every open pole inside each of its elements. A base inside a scoped call is no
  open pole of the term, so $x^{-1}$ beside a call does not stand for an
  $x^{-1}$ inside it, nor the call for the $x^{-1}$ beside it. This holds for a
  bound value of a scoped `substitute` as well, although it is always
  evaluated: $x^{-1} - x^{-1} + p$ with
  $p = \mathrm{substitute}(t^{-1}, t = x^{-1})$ is $p + 0 \cdot x^{-1}$.
- **Limits.** Only negative powers and scoped calls leave a witness. The domain
  of any other call is lost with the call when it cancels, and the canonical
  form can then have a value at a point where the input has none:
  - *A call of a registered function.* The term core takes it as a total atom
    ([calls and reserved names](#calls-and-reserved-names)) whose domain adds
    nothing to $N$ or $P$, so $0 \cdot \log x$ and $\log x - \log x$ are 0 and
    $(\log x)^0$ is 1, each defined at $x = 0$, where $\log x$ is not. Only the
    open poles of its arguments are kept: `0*log(piecewise(x > 1, 1/x, x))` is
    `0*piecewise(x > 1, x^(-1), x)`, which is 0 at $x = 0$, where the input
    takes the logarithm of 0. The call constructor fails for the domain of a
    call only on the exact arguments that steps 2 and 4 of [the call
    constructor](#the-call-constructor) name, such as $\log 0$ and
    $\mathrm{rootn}(x, 0)$.
  - *A special form that is not a scoped call.* A `piecewise` without a negative
    power, a `substitute` whose target has none, and a `derivative` without a
    scoped call leave no witness of their own domain where they are cancelled:
    $0 \cdot \mathrm{piecewise}(x \gt 0, 1, 2)$ is 0, also where the condition
    is undefined. It is the same when a substitution takes the negative powers
    away: $0 \cdot \mathrm{piecewise}(x \gt 0, y^{-1}, 2)$ is kept whole, and
    with $y = 1$ it is 0, so `f-subs` of
    `piecewise(defined(0*piecewise(x > 0, 1/y, 2)), 3, 4)` with $x = i$ and
    $y = 1$ is `piecewise(defined(0), 3, 4)`, which is 3, although $i \gt 0$ has
    no truth value and the input is 4. Likewise
    $0 \cdot \mathrm{substitute}(\mathrm{piecewise}(s \gt 0, 1, 2), s = i)$ is
    0, although the call has no value anywhere;
    $0 \cdot \mathrm{derivative}(x^{-1}, x, 1)$ is $0 \cdot x^{-1}$; and
    $0 \cdot \mathrm{derivative}(\lvert x \rvert, x, 1)$ is 0, also at $x = 0$,
    where $\lvert x \rvert$ has no derivative. The Lean
    specification takes `derivative` as a function of the values of its
    arguments, so it does not see where the derivative itself is undefined.

  The domain of a call belongs to the condition of a
  [function value](../functions/contract.md#fex-r02), as the
  [architecture](../../architecture.md#domains-of-calls) states: `fexpr` of
  `0*log(x)` is 0 with the condition `x != 0`. An operand of `defined`, the
  first operand of a `derivative` and the target of a `substitute` have no
  condition of their own, so a domain that is lost there stays lost. Where the
  input and its canonical form both have a value, the values are equal, unless a
  `defined` reads such a domain: `piecewise(defined(0*log(x)), 3, 4)` is
  `piecewise(defined(0), 3, 4)`, which is 3 at $x = 0$, where the input is 4. In
  the same way `has_negative_power()` reads $N$ alone: it is true for $x^{-1}$,
  and false for $\pi^{-1}$, whose base is a constant and never 0, and for
  $\log x$, so a false result does not mean that the term is defined everywhere
  (`a_negative_power_of_a_nonzero_constant_is_not_a_negative_power`,
  `a_canonical_form_can_hide_a_point_where_a_call_is_undefined`).

So $x^2 x^{-1}$, $x x^{-1}$, $(x^{-1})^{-1}$, $0 \cdot x^{-1}$ and
$(x^{-1})^0$ each stay as written, $x^{-1} - x^{-1} = 0 \cdot x^{-1}$,
$5 + x^{-1} - x^{-1} = 5 + 0 \cdot x^{-1}$ and $x^{-1} x^{-2} = x^{-3}$; a
base that is a sum is kept by its primitive part,
$0 \cdot (2x + 2y)^{-1} = 0 \cdot (x + y)^{-1}$ and
$(2x + 2y)^{-1} (x + y) = \frac{1}{2} (x + y) (x + y)^{-1}$. With calls:

| Input | Canonical form | Reason |
| --- | --- | --- |
| `0*piecewise(x == 0, 1, 1/x)` | `0*piecewise(x == 0, 1, x^(-1))` | a scoped call is kept whole; both sides are 0 at $x = 0$ |
| `piecewise(x == 0, 1, 1/x)^0` | `piecewise(x == 0, 1, x^(-1))^0` | the one $p^0$ |
| `5 + piecewise(x == 0, 1, 1/x) - piecewise(x == 0, 1, 1/x)` | `5 + 0*piecewise(x == 0, 1, x^(-1))` | the witness monomial |
| `0*substitute(1/t, t = x)` | `0*substitute(t^(-1), t = x)` | the target holds a negative power |
| `0*substitute(t, t = 1/x)` | `0*x^(-1)` | a bound value is always evaluated |
| `0*derivative(piecewise(x == 0, 1, 1/x), x, 1)` | `0*derivative(piecewise(x == 0, 1, x^(-1)), x, 1)` | a `derivative` of a scoped call |
| `0*piecewise(x > 0, 1, 1/pi)` | `0` | $\pi$ is a constant, so the call is not scoped |
| `0*piecewise(x > 0, 1, 1/(1 + pi))` | `0*piecewise(x > 0, 1, (1 + pi)^(-1))` | $1 + \pi$ is a sum and no constant |
| `0*piecewise(and(false, 1/x > 0), 1, 2)` | `0` | the condition is `false`, so the call is its second branch |
| `0*piecewise(x > 0, 1, 1/x)*(1/x)` | `0*x^(-1)*piecewise(x > 0, 1, x^(-1))` | two maximal open poles; the factor $x^{-1}$ has the key $x$ |
| `(piecewise(x > 0, 1, 1/x)*(1/x))^0` | `piecewise(x > 0, 1, x^(-1))^0*(x^(-1))^0` | the same two as ones; the one $(x^{-1})^0$ has the key $x^{-1}$ |
| `0*piecewise(x > 1, 1/x, 1) + 1/x` | `0*piecewise(x > 1, x^(-1), 1) + x^(-1)` | the $x^{-1}$ inside the call and the one beside it do not stand for each other |
| `0/(1 + piecewise(x > 1, 1/x, 1)) + 0*piecewise(x > 1, 1/x, 1)` | `0*(1 + piecewise(x > 1, x^(-1), 1))^(-1)` | the call lies inside the base, so only the base is maximal |

Removing negative exponents under conditions is an explicit operation of the
[function values](../functions/contract.md#fex-r05), never part of a
constructor.

`negative_bases()` returns $N$ of the term, the bases inside scoped calls
included, sorted in the total order and without repetitions.

### Exponents

An exponent is an `i64`. Every exponent that the term core takes or computes,
the argument of `power`, the exponent of a power operand of a product, the sum
of the exponents of one key in a product, the exponent of every merged item of
a product, the item of one key and the implicit exponent 1 of a factor that is
not a power included, the product of two exponents in a power of a power and an
integer that the parser reads as the exponent of a power, is checked against
`max_exponent` and against the width of `i64`: the effective bound is the
smaller of `max_exponent` and $2^{63} - 1$, and an exponent of a larger
magnitude fails with `ResourceLimit` naming `max_exponent`, with that effective
value as `allowed`, as the
[errors](../errors/contract.md#bounds-set-by-a-machine-width) state for a bound
set by a machine width. Sums and products of exponents are computed exactly in
`i128` before the check, and an exponent is checked before it is used, without
a charge. So `i64::MIN` is never an exponent, and the negation of an exponent
never overflows. An integer that the parser reads as an exponent and whose
magnitude does not fit in a `u64` fails with the amount
`LimitAmount::Bound(u64::MAX)`, and its error carries the span that the parser
gives. Under the default limits an exponent has a magnitude of at most 4096.
Checking every item of a product after merging, as the specification of the
canonical forms states, changes the behaviour of release 0.1, which checked
only the sums of merged exponents: under a `max_exponent` of 0, `x y`, `-x`,
`8 x`, `0 x` and `x - y` now fail with `ResourceLimit` naming `max_exponent`,
and so do `x^5 y` and `x^-5 y` under a limit of 3 when `x^5` and `x^-5` were
built under a larger one (`exponent_limits_check_every_merged_item` in
`tests/terms.rs`). Under a positive `max_exponent`, the canonical form of a
term whose operands were built under the same limits does not change; an
operand built under a larger limit, such as $x^{5000}$, now makes a product
fail under the default limits where release 0.1 gave a value.

### Calls and reserved names

- **Calls.** A call is `Call(Head { name, class }, args)`: its class is
  `Registered` or `Formal` and `#[non_exhaustive]`, and its arguments are
  canonical terms in their given order, not sorted. Calls are ordered by head
  name, not by a registry index, so registering a function never reorders
  existing calls. A call is an atom of sums, products and powers: it can be a
  base or a core, merges as one, and is never expanded; only the powers of
  roots of step 3 of [products](#products) remove a call. `Term::call` builds
  the registered calls, by the rules of the
  [call constructor](#the-call-constructor), and stores the head name at its
  own length; `Term::piecewise`, `Term::derivative` and `Term::substitute`
  build formal special forms, while test code builds arbitrary formal calls
  through `reserved_call`. The constructors of release 0.1 never
  produce a call from input without calls, so the canonical form and the
  order of a call-free term depend on no rule about calls. A call costs the
  bytes of its head name, its arguments and 4 bytes per argument, as
  [size, depth and storage](#size-depth-and-storage) states.
- **Names that are not symbols.** `pi` and `i` name the constants $\pi$ and
  $i$, which `Term::constant` builds, and `undefined` is not a term.
  `Term::symbol` rejects all three with `Fault(Unsupported)` and the span of
  the whole name, after the form of the name has been checked and before any
  charge, so the canonical form of a symbol never depends on a constant: as a
  symbol, $i \cdot i$ would be $i^2$ and `pi` of rank 2. `Term::constant`
  checks the form of its name in the same way, and rejects every name but `pi`
  and `i` with `Fault(Unsupported)` and the span of the whole name, `undefined`
  included. Names that only resemble them, such as `Pi`, `ii` or `pi2`, are
  symbols and no constants. None of the three names a registered function,
  so `Term::call` rejects them with `Fault(Syntax)`, as every name that the
  registry does not hold.

### The call constructor

`Term::call(name, arguments, context)` builds the call of a function of the
[function registry](../registry/contract.md), `sin`, `cos`, `tan`, `asin`,
`acos`, `atan`, `exp`, `log`, `sqrt`, `rootn` and `abs`, from canonical
arguments in their given order. It applies the rules below in one pass, in
this order, each reading the record of the function: no step is repeated,
the constructor never calls itself, and the result is a canonical term, a
call or the number, product or sum that a rule gives. The rules match the
shape of an argument, never a property, and a rule of the identity list
applies only where its entry is unconditional, without a condition, and
names the record.

1. **Name and arguments.** The name is checked as a symbol name, as
   `Term::constant` checks it, and fails with `Fault(Syntax)` and the span of
   its first character that the form does not allow; a name that the
   registry does not hold, `pi`, `i` and `undefined` included, fails with
   `Fault(Syntax)` and the span of the whole name. A number of arguments
   other than the arity of the record fails with `Fault(Syntax)` without a
   span, before any check of the arguments.
2. **Degree.** The argument of the role `Degree`, the degree $n$ of
   `rootn(u, n)`, is read by its canonical form. A number that is a positive
   integer is a literal degree, checked as an [exponent](#exponents): beyond
   the effective bound of `max_exponent` it fails with `ResourceLimit`
   naming `max_exponent`, with the amount of the exponent check. A degree in
   the classes of the undefined points `ExcludedDegrees` of the record, 0, a
   negative integer, a rational that is not an integer, $\pi$ and $i$, fails
   with `Fault(OutsideDomain)` without a span, before its size is checked.
   Any other degree, such as a symbol, a sum, $-i$, $2 \pi$ or a zero
   witness, builds the call, and no rule on the degree applies to it.
   `sqrt` has no degree argument, so its degree 2 is never checked: under a
   `max_exponent` of 1, `rootn(x, 2)` fails while `sqrt(x)` is built.
3. **The degrees 1 and 2.** A literal degree 1 gives the operand,
   $\mathrm{rootn}(u, 1) = u$, by the entry `rootn_one`, and a literal
   degree 2 continues as $\sqrt{u}$, by the entry `sqrt_eq_rootn`.
4. **Domain.** The operand fails with `Fault(OutsideDomain)` without a span
   where the undefined points of the record name it: $\log 0$, $\tan(q \pi)$
   with $2q$ an odd integer, `asin` and `acos` at a rational $q$ with
   $\lvert q \rvert \gt 1$, and `asin`, `acos` and `atan` at $c i$ with a
   rational $c \ne 0$. A zero witness counts as 0 here, as it does for
   division, so $\log(0 \cdot x^{-1})$ fails. On any other operand, such as
   `asin` at $q \pi$, the call is built.
5. **Parity.** When the operand $u$ is a negative number, a product with a
   negative coefficient or a sum whose content is negative, the parity of
   the record negates it: $f(u)$ becomes $-f(-u)$ for `sin`, `tan`, `asin`
   and `atan`, which are odd, $f(-u)$ for `cos` and `abs`, which are even,
   and $\arccos u$ becomes $\pi - \arccos(-u)$, the reflection of `acos`.
   The call $f(-u)$ continues with steps 6 and 7. So $\sin(1 - x)$ is
   $-\sin(-1 + x)$, written `-sin(-1 + x)`, and
   $\sin(x - y) + \sin(y - x) = 0$. $-i$ is the product $(-1) \cdot i$
   however it is built, so $\sin(-i)$ is $-\sin i$, written `-sin(i)`.
6. **Value tables**, in this order: the point values of the record at the
   numbers 0, 1 and $-1$ and at $i$; the quarter turns of `sin`, `cos` and
   `tan` at $q \pi$ with $2q$ an integer, entry $2q \bmod 4$ of the table of
   the record; the [principal roots of
   rationals](../../architecture.md#principal-roots-of-rationals) of `sqrt`
   and of `rootn` of a literal degree; and the modulus of `abs`:
   $\lvert q \rvert$, $\lvert c \pi \rvert = \lvert c \rvert \pi$ and
   $\lvert c i \rvert = \lvert c \rvert$. A value $q \pi$ is the product of
   the rational $q$ and the single factor $\pi$, written `1/2*pi`, built by
   the constructor of [products](#products), which checks the exponent 1 of
   $\pi$ against `max_exponent` as in every product: under a `max_exponent`
   of 0, $\arcsin 1$ fails as the product of $1/2$ and $\pi$ does. $1 \pi$
   is $\pi$ and $0 \pi$ is the number 0. The roots return their operand at
   their fixed points 0 and 1 only for a literal degree, so
   $\mathrm{rootn}(0, n)$ stays as it is for a symbol $n$.
7. **The absolute value of an absolute value.**
   $\lvert \lvert u \rvert \rvert = \lvert u \rvert$, by the entry `abs_abs`.

Otherwise the call node is built, with the name of the record as its head
and the class `Registered`. The shapes that the tables match are a number,
the constants $\pi$ and $i$, and a product of a rational and the single
factor $\pi$ or $i$ with the exponent 1; a product with another factor, a
zero witness and a sum match none of them, so $\cos(x^{-1} - x^{-1})$ stays
$\cos(0 \cdot x^{-1})$, which would otherwise lose $x$ from $N$, and
$\arcsin(2 + 0 \cdot x^{-1})$ stays as it is. The constructor infers no
property of its arguments: $\lvert \sqrt{2} \rvert$, $\lvert 2 x \rvert$
and $\arcsin \pi$ stay calls. The principal root of a rational is
normalized by the steps of the architecture: for $q \gt 0$ the degree $n$ is
factored into distinct primes by trial division while the trial divisor is below
the bit length of $q$, since a $p$-th power other than 1 has more than $p$ bits;
each prime factor $p$ is stripped completely from the unfactored degree and
tested as long as $p$ divides the remaining degree, $p$ is below the bit length
of $q$, and $q$ is a $p$-th power; a rational is a $p$-th power when its
numerator and its denominator are. Composite divisors are never tested with
integer roots, so `rootn(2^4094 + 1, 4096)` tests only $p = 2$ and completes
under the default limits. The integer $d$-th root of $a$,
the largest $r$ with $r^d \le a$, has exactly $m + 1$ bits, where
$m = \lfloor (\lvert a \rvert - 1) / d \rfloor$. Its highest bit is set,
and the next $s = \min(\lceil \log_2 d \rceil, m)$ bits are chosen from the
highest down: a bit is kept when the number $x$ of the bits chosen with it
has $t \ge x$, that is $x^d \le a$, where
$t = \lfloor a / x^{d-1} \rfloor$ is computed by $d - 1$ divisions rounded
down, so no number beyond $a$ is formed. When bits remain below them,
Newton's method starts from the largest $x$ with the bits chosen, which is
at least $r$ and exceeds it by less than $r / d$; each step computes $t$,
and ends with $r = x$ when $t \ge x$, or continues from
$\lfloor ((d - 1) x + t) / d \rfloor$, which is below $x$ and at least $r$.
The values $c i$ and $i \sqrt{-q}$ of step 4 and $t i$ of step 5 are built
by the constructor of [products](#products), and $t + t i$ by the
constructor of [sums](#sums), so under a `max_exponent` of 0, $\sqrt{-4}$
fails as the product of 2 and $i$ does, while $\sqrt{-1}$ is the constant
$i$. So $\mathrm{rootn}(64, 6) = 2$,
$\mathrm{rootn}(4, 6) = \mathrm{rootn}(2, 3)$, $\sqrt{-12} = i \sqrt{12}$,
$\sqrt{-4} = 2 i$ and $\mathrm{rootn}(-4, 4) = 1 + i$, while
$\mathrm{rootn}(-8, 3)$ stays a call.

The rules of calls, in the order of the
[architecture](../../architecture.md#rules-of-the-call-constructor), and what
this release does with each:

| Rule | Where | In this release |
| --- | --- | --- |
| Names that the registry does not hold and wrong numbers of arguments fail with `Syntax`, the number before the domain | call constructor | step 1 |
| The degree of `rootn` by the class of its value, and its bound `max_exponent` | call constructor | step 2 |
| An argument `undefined` fails with `OutsideDomain` | call constructor | no case: `undefined` is not a term |
| $\mathrm{rootn}(u, 2) = \sqrt{u}$ and $\mathrm{rootn}(u, 1) = u$ for a literal degree | call constructor | step 3 |
| The domain on the listed exact arguments, a zero witness counting as 0 | call constructor | step 4 |
| Parity and the reflection of `acos` | call constructor | step 5 |
| Point values | call constructor | step 6 |
| Quarter turns of `sin`, `cos` and `tan` | call constructor | step 6 |
| Principal roots of rationals | call constructor | step 6 |
| Absolute values, and $\lvert \lvert u \rvert \rvert = \lvert u \rvert$ | call constructor | steps 6 and 7 |
| Powers of roots: $(\sqrt[n]{u})^k = u^{\lfloor k/n \rfloor} (\sqrt[n]{u})^{k \bmod n}$ for a literal degree $n$ and $k \ge 1$, by the entry `root_pow` | term core, triggered by the head names `sqrt` and `rootn` | step 3 of [products](#products) and rule 7 of [powers](#powers) |
| Powers of $i$: $i^k = i^{k \bmod 4}$ | term core, triggered by the constant $i$ | step 3 of [products](#products) and rule 7 of [powers](#powers) |
| $\mathrm{piecewise}(\mathrm{true}, a, b) = a$ and $\mathrm{piecewise}(\mathrm{false}, a, b) = b$ | term core, triggered by the head name `piecewise` | `Term::piecewise` in `src/term/formal.rs` |
| Periodicity, also by literal multiples | `f-refine` | not applied: $\sin(x + 2 \pi)$ stays |
| Rules that need an assumption, such as $\sqrt{u^2} = \lvert u \rvert$ for a real $u$ | `f-refine` | not applied: $\sqrt{x^2}$ stays |
| Rules whose left side has a smaller domain, such as $\exp(\log u) = u$ | `f-refine` | not applied: $\exp(\log x)$ stays |
| The instances of these rules on exact constants, such as $\exp(\log 2) = 2$ | `f-refine` | not applied: $\exp(\log 2)$ stays |
| Merging equal branches, and removing negative exponents under conditions | [function values](../functions/contract.md) | not applied: $\mathrm{piecewise}(x \gt 0, 1, 1)$ and $x^2 x^{-1}$ stay |

The rewritings that the architecture lists as not in the constructors of
release 0.2, such as $\exp a \cdot \exp b = \exp(a + b)$, $\sin(\pi/6)$ and
$\sqrt{8} = 2 \sqrt{2}$, are not applied.

### Conditions, formal calls and free symbols

- **Two-class separation.** Ranks 0 to 6 are value terms and rank 7 is
  conditions. Value constructors (`sum`, `product`, `power`, `negate`,
  `subtract`, `divide`, `call`) reject conditions with `Fault(Syntax)`;
  `comparison`, `property` and `defined` reject condition operands with
  `Fault(Syntax)`; `not`, `and` and `or` reject value operands with
  `Fault(Syntax)` (checked across all top-level operands before any
  short-circuit). `piecewise` requires a condition first and two values, and
  `derivative` and `substitute` require values in all term arguments.
- **Property predicates.** `Term::property(name, operand, context)` validates
  `name` as an identifier via `symbol::invalid_span` (`Fault(Syntax)` with the
  offending character span) and against the nine lowercase assumption property
  names (`complex`, `real`, `integer`, `positive`, `negative`, `nonnegative`,
  `nonpositive`, `zero`, `nonzero`; any other identifier fails with
  `Fault(Syntax)` and span `0..name.len()`).
- **Strong Kleene normalization.** `not(true) = false`, `not(false) = true`,
  `not(not(c)) = c`. `and` and `or` flatten nested nodes of the same
  connective, absorb `false` (for `and`) and `true` (for `or`), skip `true`
  (for `and`) and `false` (for `or`), sort remaining operands in the total
  term order and deduplicate them; empty `and`/`or` reduces to `true`/`false`,
  and a single remaining operand returns that operand. Complementary operands
  `c` and `not(c)` are never cancelled.
- **Formal calls.**
  - `Term::piecewise(c, a, b, context)`: checks classes, reduces `true` to $a$
    and `false` to $b$ (charging 1 unit), and otherwise builds the `Formal`
    call node `piecewise` with `[c, a, b]`.
  - `Term::derivative(u, var, order, context)`: checks classes, validates `var`
    with `symbol::check_name`, checks `order` is a non-negative integer
    (`Fault(OutsideDomain)` otherwise), returns `u` (charging 1 unit) for
    order `0`, checks positive orders against `max_exponent` (`LimitField::Exponent`),
    and builds the `Formal` call node `derivative` with `[u, symbol(var), order]`.
  - `Term::substitute(u, bindings, context)`: checks classes and non-empty
    `bindings` (`Fault(Syntax)`), validates all binding names with
    `symbol::check_name`, sorts bindings by name, rejects duplicate names with
    `Fault(Syntax)`, and builds the `Formal` call node `substitute` with
    `[u, sym1, val1, ...]`.
- **Free symbols.** `has_free_symbol` and `free_symbols` walk the term
  iteratively with an explicit binding stack:
  - `derivative(u, x, n)` skips child index `1` (`x`) only, so occurrences of
    `x` inside `u` remain free;
  - `substitute(u, x1 = v1, ..., xk = vk)` binds `x1..xk` while visiting `u`,
    pops them when leaving `u`, and visits `v1..vk` under the outer bindings.

### Symbol names

A symbol name is an ASCII letter or `_`, followed by ASCII letters, digits and
`_`: the identifiers of the input syntax. Any other name fails with
`Fault(Syntax)`, with the span of its first character that the form does not
allow (the whole character, also when it is not ASCII), or with the empty span
at 0 for the empty name. The name is checked before any charge; an accepted
name is then checked as a node, and its node is charged one unit and one more
per byte of the name.

### Size, depth and storage

- **Size.** The tree size of a term is its number of nodes, a shared subterm
  counted once for each occurrence. Coefficients, the constants of sums and
  exponents stored in a node add no nodes; a named constant is a node. `size`
  does not follow [convention
  17](../../conventions/public-api.md#17-no-implicit-conventions): it states
  this count only in its documentation, and neither its result nor the nodes of
  the `StorageCost` of a term, which `max_nodes` bounds, name it.
- **Depth.** A number, a constant and a symbol have the depth 1, and any other
  node one more than the largest depth of its children. `depth` does not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  it states that a leaf has the depth 1 only in its documentation, and neither
  its result nor the amount of a `max_depth` check names the count.
- **Logical bytes.** The bytes of a term are those of its canonical binary
  rendering, the term formula of the
  [architecture](../../architecture.md#storage-bytes), which this contract
  fixes. Write $\lvert x \rvert$ for the bit length of an integer $x$,
  $\mathrm{rb}(q) = \lvert n \rvert + \lvert d \rvert + 3$ for the bytes of a
  rational $q = n/d$, and $\ell$ for the bytes of a symbol name. A number costs
  $\mathrm{rb}$ of its value, a symbol $\ell$, a named constant the bytes
  of its name, 2 for $\pi$ and 1 for $i$, a real algebraic constant
  $4 + (\lvert k \rvert + 4) + \sum_{i=0}^{d} (\mathrm{rb}(c_i) + 4)$ bytes
  (4 for the `root` head, the 0-based index $k$ written as $k/1$, and
  $\mathrm{rb}(c_i) + 4$ per dense minimal-polynomial coefficient), and a
  complex algebraic constant
  $5 + (\lvert k \rvert + 4) + \sum_{i=0}^{d} (\mathrm{rb}(c_i) + 4)$ bytes
  (5 for the `croot` head, the 0-based index $k$ written as $k/1$, and
  $\mathrm{rb}(c_i) + 4$ per dense minimal-polynomial coefficient). A call costs the bytes of its head
  name, its arguments, and 4 for each argument. A power costs its base, its
  exponent written as the rational $k/1$, $\lvert k \rvert + 4$ bytes, and 4
  for the operator. A product of $m$ factors costs its factors and $4(m - 1)$
  with the coefficient 1, and otherwise its factors, $\mathrm{rb}$ of the
  coefficient and $4m$. A sum costs its cores, $\mathrm{rb}(c) + 4$ for each
  coefficient $c$ other than 1, $\mathrm{rb}$ of the constant when it is not 0,
  and 4 for each of the operators between its parts. A condition node adds
4 bytes for `true`, 5 for `false`, `rel.symbol().len() + 4` for a comparison,
`prop.len() + 7` for `is_<prop>(u)`, 11 for `defined(u)`, 7 for `not(c)`,
`3 + 4 * children` for `and(...)`, and `2 + 4 * children` for `or(...)`.
So $c x^k$ with $c \ne 1$
  and $k \ge 2$ costs $\mathrm{rb}(c) + \ell + \lvert k \rvert + 12$ bytes, and
  $xy$ costs $\ell_x + \ell_y + 4$. Shared subterms count once per occurrence,
  as for the size.
- **Cost.** `StorageCost` for a term is its tree size in nodes and its
  logical bytes, both cached in its node. The formula becomes part of the
  compatibility contract with the release tag of the component; changing it
  changes which limit is reached first, so it is a change of the answer
  vectors, made on purpose.
- **Checks before every node.** Before a node is allocated, its depth is
  compared with `max_depth`, and an excess fails with
  `LimitId::Field(Depth)` and no scope. Then its cost, the tree size and the
  logical bytes of the new term, is checked with
  `check_storage(cost, LimitScope::Value)`: the costs of the open frames,
  the reserved temporaries and the new term together must fit `max_nodes` and
  `max_storage_bytes`, and an excess fails with `LimitId::Field(Nodes)` or
  `LimitId::Field(StorageBytes)` and the scope `Value`, with `Nodes` when both
  are exceeded and `LimitAmount::Bound(u64::MAX)` for a total that does not
  fit in a `u64`. Only then is the node charged and its `Rc` allocated, so a
  rejected node charges nothing and allocates no node; the value, the
  children and the coefficients that its caller computed before the checks
  are dropped with the error. Every node is checked, the intermediate ones
  too: a core, a reciprocal, a one or the primitive part of a sum built along
  the way, and a scaled sum, whose coefficients are each checked against
  `max_integer_bits` when they are computed. The size of one
  term is a special case of the retained total; there is no separate limit
  on a single term.
- **Scaling.** A product of numbers and one sum builds no primitive part
  and no sum but its result, whose numbers are checked as they are computed,
  the products of the numbers with the bound of `Rational::multiply`, and
  whose node is checked as every node
  ([scaling and primitive parts](#scaling-and-primitive-parts-of-sums)).
  Under a `max_integer_bits` of 64, $-(2^{63} y + z)$ is $-2^{63} y - z$,
  while $3 ((2^{63} - 1) y + z)$, whose operands fit the limit and whose
  coefficient $3 (2^{63} - 1)$ has 65 bits, fails with `IntegerBits` and
  the amount 65 (`scaling_a_sum_near_the_integer_bit_limit`); the negation
  of $4095 x + y + z$ passes under a `max_storage_bytes` of 49, the bytes of
  its result, and fails under 48 with `StorageBytes` and the amount 49, and
  $(y + z) / 2^{63}$ passes under a `max_integer_bits` of 64, while
  $16769025 \cdot (2^{40} + \frac{1}{4095} z)$ fails there with the bound
  65 of $16769025 \cdot 2^{40}$, the coefficient times the constant of the
  sum, although its result fits, and the order of the numbers decides
  whether $2^{63} \cdot 2 \cdot \frac{1}{2} \cdot (y + z)$ fails
  (`scaling_a_sum_builds_no_primitive_part`).
- **Receiving limits.** A term built under one context and used under
  another is checked against the receiving context: its numbers against
  `max_integer_bits` where they take part in arithmetic, in a comparison that
  forms cross products (Comparison in the
  [exact numbers](../numbers/contract.md#checks-and-charges); equal numbers
  are never checked) or in a display, and its tree size, its bytes and its
  depth as a part of every node built on it.

### Charges

Every step of the term core is charged to the context, including the scans
of monomials and the collection loops, which are charged per monomial or item
that they pass.
The amounts depend only on the operands, never on the limits, the remaining
work or the sharing of nodes, so the same construction charges the same work
in every run.

| Step | Charge |
| --- | --- |
| A node, after its checks | 1, and 1 per child |
| A symbol node, after its checks | 1, and 1 per byte of the name |
| A named constant node, after its checks | 1 |
| An algebraic constant node (real or complex), after its checks | 1, and 1 per minimal-polynomial coefficient (plus 1 per degree position during dense expansion) |
| A number node, after the bit check of its value | 1 |
| An operand taken from the work list of a sum or a product | 1 |
| A sum of two constants or coefficients | as `Rational::add`; with an operand 0, the bits of the other are checked, then 1 |
| A product of two coefficients | as `Rational::multiply`; with an operand 1, the bits of the other are checked, then 1; with an operand $-1$, as `Rational::negate`; with an operand 0, the bits of the other are checked, then 1 |
| Sorting items | each comparison, and 1 per item placed in each pass of a bottom-up merge sort |
| Merging sorted items | 1 per item, the comparison with the last item kept, and for monomials with equal cores the sum of their coefficients |
| The removal of zero monomials, the collection of the remaining cores when a cancelled monomial holds a negative power, and the split of the monomials into coefficients and cores | 1 per monomial each |
| The items of a product whose base is a constant | sorted as other items are, then 1 per item to add its exponent into the total of its constant (comparing named constants by discriminant without charging, and comparing two algebraic constants structurally via `compare`); and when the powers of $i$ give the sign $-1$, the negation of the coefficient as `Rational::negate` |
| The factors of the merged items and of the constants, and the keys of the factors when ones join them | 1 per factor each |
| The content of a sum that is a factor or a base | 1 |
| The primitive part of a sum whose content $c$ is not 1 | the inverse $1/c$ as `Rational::inverse`, then the scaling of the sum by $1/c$ |
| The scaling of a sum by a number $c$ | the product of $c$ and the constant, then for each monomial 1 and the product of $c$ and its coefficient, each as a product of two coefficients |
| A sum taken as a factor of a product that is collected | its content, its primitive part, then the product of the content and the coefficient |
| A coefficient other than 0 and 1 times a single factor that is a sum | the scaling of the sum by the coefficient, in place of a product node |
| A product of numbers and one sum | 1 per operand and the product of the coefficient and each number; then for the coefficient 0 the zero witness of the sum, for 1 nothing, and otherwise the scaling of the sum by the coefficient; no content and no primitive part |
| A power | 1 after the exponent check; for a numeric base `Rational::power`; for a product the power of the coefficient and 1 per factor; for a sum its content and its primitive part, and when the content $c$ is not 1, $c^k$ as `Rational::power`; 1 per merge of a power of a power |
| $N$ of a list of terms | 1 per node visited (the roots, and the children of the nodes that hold a negative power), then sorting and merging the bases found |
| The open poles of a list of terms | as $N$, but the children of a scoped call are not visited, and the bases and the calls found are sorted and merged each on their own; telling a scoped call reads the cached values of the node and of its operands and charges nothing; for the maximal open poles of a witness, the inner ones, those found inside the base of a negative power, are collected in the same traversal, sorted and merged as well, and removed by a set difference |
| A set difference of open poles | for the bases and for the calls, 1 per element and the comparisons of a binary search |
| The factors of a zero witness and of the core of a witness monomial | the comparisons that merge the bases and the calls into the order of the factors, and the nodes of the reciprocals |
| A comparison | 1 per step, where the cursor that walks the children or the monomials of two nodes takes one step at each common position it reaches and one past the last; 1 per byte of the shorter of two compared names; and `Rational::compare` for two numbers |
| A display | 1 per step, and `charge_output` of each piece of text before it is written: 1 output byte and 1 unit per byte |
| The checks of a call: its name, its number of arguments, its degree and the shapes of its arguments | nothing, but the domain check of `asin` and `acos` at a negative number, which takes the magnitude of its numerator as `Integer::absolute` |
| The terms that a rule of a call builds | as their constructors: the negation of the operand and of the value of an odd function as a product with $-1$, the reflection $\pi - \arccos(-u)$ as a constant node, that negation and a sum, a value $q \pi$ as `Rational::new` of $q$, a constant node and the product of the two by the constructor of [products](#products), and the numbers and constants of the tables as their nodes |
| A quarter turn | nothing for the index $2q \bmod 4$, which reads the low bits of the numerator of $q$ |
| A principal root of a rational | 1 per trial-division step while an unfactored part of $n$ remains and the trial divisor is below the bit length of $q$, 1 per division stripping a prime factor from the unfactored degree, and 1 per prime-power test of each prime factor $p$ dividing the remaining degree with $p$ below the bit length of $q$; for each integer root of $a$, with $m$, $s$, $x$ and $t$ as [the call constructor](#the-call-constructor) states, its highest bit $2^m$ as $m$ doublings, each as `Integer::add`; 1 per bit chosen, with the halving of the bit as `Integer::divide_with_remainder`, the sum of the candidate as `Integer::add` and the divisions of $t$, which stop at the quotient 0, as `Integer::divide_with_remainder`; when bits remain, the start of Newton's method as `Integer::subtract` and `Integer::add`, and 1 per step, with the divisions of $t$ as `Integer::divide_with_remainder`, and for a step that continues, the difference $t - x$, its quotient by $d$ and the sum with $x$ as `Integer::subtract`, `Integer::divide_with_remainder` and `Integer::add`; then the exact divisions of the check as `Integer::exact_quotient`; `Rational::new` of a rational root; the negation of a negative rational and its quotient by $-4$ as `Rational::negate` and `Rational::divide`; and the result: the nodes of a number or a call, the constant node of $i$, which $i$, $c i$, $i \sqrt{-q}$ and $t i$ hold, the product $c i$ or $i \sqrt{-q}$ by the constructor of [products](#products), and $t + t i$ as the node of $t$, the product $t i$ and their sum by the constructors of products and [sums](#sums) |
| A merged item of a product whose base is a root of a literal degree $n$ and whose exponent is $k \ge n$ | 1, then the parts of $u^{\lfloor k/n \rfloor}$: the power of a number or of a coefficient as `Rational::power`, the content of a sum, the products of coefficients, and the product of two exponents checked as an exponent; then each further round of the merging, charged as the first |
| `truth`, `comparison`, `property`, `defined` | as node (`1 + children`) |
| `not` | 1, then `truth` or node |
| `and`, `or` | 1 per item popped from worklist, then `unique_sorted` and node or `truth` |
| `piecewise`, `derivative`, `substitute` | 1 for truth reduction of `piecewise` or order 0 of `derivative`; otherwise symbol nodes, binding sort (`sort::sorted_order`), duplicate check (1 per binding plus `compare` for each entry after the first) and call node |
| `has_free_symbol`, `free_symbols` | 1 per traversal stack step, 1 + byte comparison per bound entry checked at a symbol, and `unique_sorted` for `free_symbols`; `starts_with_truth_keyword` in comparison display charges 1 per leftmost step |

The exponent and name checks, the checks of a call that this table does not
name, and the accessors charge nothing. Drop is not
charged: it has no context, and its work is bounded by the nodes that were
built and charged. When a charge fails, the construction stops with the
request failure of the charge, and nothing that it built is returned.

**Deep nesting of scoped calls.** A witness that keeps a whole call keeps
everything inside it, and the operations on
[function values](../functions/contract.md) compute its domain again. Where
such calls are nested in the conditions of one another, the work of these
operations grows faster than the number of layers, and they reach the default
limits at a small depth. Write $q_0 = x^{-1}$ and
$q_{n+1} = \mathrm{piecewise}(q_n \gt n, (x - n - 1)^{-1}, (y - n)^{-1})$, so
$q_n$ holds $n$ calls of `piecewise`. Under the default limits,

- `f-refine` of $0 \cdot q_n$ with the scope `x: positive` has an answer for
  $n = 4$ and fails with `ResourceLimit` naming `max_work` for $n = 5$;
- `f-subs` with the binding `y = 1/2` has an answer whose line can be written
  for $n = 4$, and for $n = 5$ the line runs out of `max_work`;
- `fexpr`, `f-ask`, `f-diff` and `f-series` first fail between 14 and 16 layers;
- `simplify` and `subs` have an answer for $n = 30$.

Under larger limits, doubling the number of layers multiplies the work by at
most about 16, for these shapes and up to 32 layers. The same calls nested in
the branches of one another stay within the default limits at 30 layers in all
these operations.

A request without any nesting of scoped calls can reach a limit too, when the
call stands in the condition of another call whose domain an operation computes:
`f-subs` of
`piecewise(or(0*piecewise(t > 0, 1, 1/t) > 0, y > 0), 3, 4)` with the binding
`x = 0` fails under the default limits with `ResourceLimit` naming `max_nodes`.

Two kinds of nesting are heavier. An `and` or an `or` in a condition repeats the
conditions of its operands in its own domain, and a layer can write the inner one
more than once, for example in its condition and in a branch. There each layer
multiplies the work by a factor, also where nothing cancels, so no power of the
number of layers bounds it. For `f-refine` and `f-subs` the factor is about 8
with one `and` or one `or` in every condition, and about 40 with an `or` in an
`and`; for `f-diff` and `f-series` without a scope it is about 4 in the last
case ([FEX-R08](../functions/contract.md#fex-r08) names what makes it larger).
With $(q_n \gt n \lor y \gt n) \land x \gt n$ in the place of the condition
$q_n \gt n$, `f-subs` of $0 \cdot q_n$ fails under the default limits for
$n = 2$, `f-refine` for $n = 3$, and `fexpr`, `f-ask`, `f-diff` and `f-series`
for $n = 4$.

### Traversal and drop

- **No native recursion.** Comparison, display, free-symbol collection and the
  collection of negative-exponent bases are each one loop over a stack on the heap. Their
  frames hold owned terms, whose clones only increment a count, and copied
  scalars, never borrowed references; a field inside a node, such as a
  coefficient or a head, is read when the frame that holds both nodes is
  taken from the stack. A comparison walks the children or the monomials of
  two nodes with a cursor frame that pushes one pair at a time and then the
  cursor of the next position, so every step does a bounded amount of work
  and a comparison that a pair decides never touches the pairs after it.
  The constructors keep their work lists on the heap and read the cached
  values of their operands, and no function of the component calls itself,
  directly or through another.
- **Drop.** `Drop` for a node moves its children onto a stack of its own and
  releases them one at a time with `Rc::try_unwrap`: a child that the node
  owns alone gives its children to the stack before it is freed, and a
  shared child only loses a count.
- **Depth.** The native stack use of every operation of the component
  therefore does not grow with the depth of a term
  ([convention 15](../../conventions/public-api.md#15-depth)); a term is
  rejected by `max_depth` only when a node is built.
- **Debug.** `Debug` for a term is shallow: it shows the kind, the value of a
  number, the name of a named constant or a symbol, the degree and 0-based root
  index of an algebraic constant (with `complex: true` for complex algebraic
  constants), the exponent of a power or the shape of a
  condition, the number of children, the size and the depth, and never the
  children.

### Display

`display()` writes the text of a term in this grammar, with parentheses only
where the grammar needs them:

- **Number.** Its numerator in decimal, with `-` when it is negative, and `/`
  and its denominator unless that is 1: `-3/4`, `5`, `0`.
- **Named constant.** Its name, `pi` or `i`.
- **Real algebraic constant.** `root(m, k)` where `m` is the canonical display
  of the monic irreducible minimal polynomial in variable `x` (ascending degree
  order) and `k` is the 0-based unsigned decimal real-root index, e.g.
  `root(1 - 3*x + x^3, 1)`. It is an atom of powers, so `root(1 - 3*x + x^3, 1)^2`
  carries no extra parentheses.
- **Complex algebraic constant.** `croot(m, k)` where `m` is the canonical
  display of the monic irreducible minimal polynomial in variable `x` (ascending
  degree order) and `k` is the 0-based unsigned decimal `(Re, Im)` all-root
  index, e.g. `croot(-2 + x^3, 0)` or `croot(1 + x^4, 0)`. It is an atom of
  powers, so `croot(-2 + x^3, 0)^2` carries no extra parentheses.
- **Symbol.** Its name.
- **Power.** Its base, `^` and its exponent. The base is in parentheses unless
  it is a constant, a symbol or a call: `pi^(-1)`, `(pi^(-1))^(-1)`. A
  nonnegative exponent is its decimal digits, and a negative exponent is `(-`,
  its magnitude and `)`: `x^2`, `x^(-1)`, `(x + y)^(-2)`, `(x^(-1))^0`,
  `(-1 + x)^(-1)`.
- **Product.** The prefix of its coefficient, which is nothing for 1, `-` for
  $-1$ and otherwise the number and `*`, then its factors in their stored
  order joined by `*`, each sum among them in parentheses: `x*y`, `-x*y`,
  `-2*x`, `1/2*x^(-1)*y^(-1)`, `-z*(x + y)`, `2*z*(x + y)`,
  `3*z*(x + 2/3*y)`, `4*(x + y)^2`, `0*x^(-1)`.
- **Sum.** Its constant when that is not 0, then its monomials in their
  stored order. Each monomial is written as a separator, then the magnitude of
  its coefficient and `*` when that magnitude is not 1, then its core, which
  is never a sum. The separator is ` - ` for a negative coefficient and
  ` + ` otherwise, the coefficient 0 of a witness monomial included; the
  first part of the text, a monomial when the constant is 0, has no separator
  and only `-` for a negative coefficient: `2 + x + y`, `1 - x`, `-x + y`,
  `-2*x - y`, `2*x + 2*y`, `x - z*(x + y)`, `5 + 0*x^(-1)`.
- **Call.** Its name, `(`, its arguments joined by `, `, and `)`:
  `sin(x)`, `rootn(x, 3)`, `sqrt(x)^(-2)`, `i*sqrt(12)`. For a formal
  `substitute` call, bindings are written `x1 = v1` after the target:
  `substitute(x + y, x = 1, y = 2)`.
- **Condition.** `true` or `false`; `left REL right` with one space on each
  side of `==`, `!=`, `<`, `<=`, `>` or `>=` (wrapping `left` in `(...)` when
  its leftmost display token is `true` or `false`, as in `(true + x) == y`);
  `is_<property>(u)`; `defined(u)`; `not(c)`; and `and(c1, c2, ...)` or
  `or(c1, c2, ...)`.

The order of the factors and of the monomials is their stored, canonical
order, so the constant of a sum comes first and its monomials follow in the
total order of their cores. The text is ASCII and depends only on the term,
which by [uniqueness](#trm-r01) is the same for every grouping and every
order of the same operands: the text is byte for byte the same for every way
of building the term, in every run and on every host, so $2 (x + y)$,
$(x + y) + (x + y)$ and $(2x + y) + y$ are all written `2*x + 2*y`. As
[convention 10](../../conventions/public-api.md#10-bounded-output) asks,
`display()` takes the context, charges one unit per step and charges each
piece of text with `charge_output` before it writes it; when a charge fails,
it returns the error and no text. There is no `impl Display` for a term.
`display` checks every number that it writes against `max_integer_bits` by
the larger bit length of its numerator and its denominator, the actual size
of the number and not a bound of it. This check does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
only the documentation of the term core states the measure, and the amount
of the error does not name it.

### Evaluation of a request

The operation `eval` of the [command entry](../command/contract.md#the-dispatch-table)
evaluates a closed input to its canonical term. Its signature reads no role of
the operand table: it reads `input`, which is required, with the start symbol
`input`, and does not read the variable of the request. It returns
`Answer::Term` and has been an operation since `v0.1.0`.

1. **Reading.** The entry reads `input` with `parse`, as its order of a
   request states; an error of the parser or of canonical term construction
   fails `eval` with that error, with its span into the input and the entry
   frame of the index 0.
2. **Closed-term check.** A canonical term that is a number is returned
   directly as `Settled::Value(Answer::Term(term))` without further traversal.
   Any other canonical term is checked with `Term::has_free_symbol(context)`:
   if it holds no free symbol, `eval` returns `Settled::Value(Answer::Term(term))`
   (written as a `value` line, never `Settled::State(MathState::Unevaluated)`);
   if it holds a free symbol, `eval` fails with `Fault(UnknownSymbol)`, without
   a span and with the entry frame of the index 0. Under the free-symbol rules
   of [TRM-R14](#trm-r14), names bound by `substitute(u, x_1 = v_1, ...)` are
   not free inside `u` while symbols in the right-hand sides `v_i` remain free,
   and in `derivative(u, x, n)` only the variable slot `1` is skipped while `x`
   inside `u` stays free. A [witness](#negative-exponents-and-witnesses) that
   keeps a whole call holds the free symbols of that call:
   `0*piecewise(y > 0, 1/(1 + pi), 1) + 1` fails with `UnknownSymbol` at $y$,
   while `0*substitute(1/t, t = 3) + 1` is closed and gives
   `1 + 0*substitute(t^(-1), t = 3)`.

Since the canonical form decides, `x - x` and `0*x` are `0`, while `x/x` and
`0*x^(-1)` keep their witness of $x^{-1}$ and `(x+1)^2 - x^2 - 2*x - 1`,
whose power of a sum the term core does not expand, holds $x$; all three
fail with `UnknownSymbol`. `eval` of `0^0` is `1`, since a power with the
exponent 0 is `1` when its base has no open pole, as the
[command entry](../command/contract.md#the-dispatch-table) states for this
example; `(1/x)^0` keeps the witness `(x^(-1))^0`. The earlier implementation
evaluated the syntax of the input and failed at its first symbol with the span
of the symbol; a term has no span.

With constants, registered calls and formal special forms in the grammar:
`eval` of `i*i` gives `-1`, of `i^3` `-i`, of `(1+i)^2` the canonical term
`(1 + i)^2`, and of `sqrt(2)` and `sin(1)` those canonical terms;
`piecewise(true, 7, 1/0)` reduces to `7`; closed formal nodes such as
`substitute(x^2, x = 2)`, `piecewise(pi > 0, 1, 2)` and
`derivative(pi, x, 1)` return their canonical terms; `log(0)` fails with
`OutsideDomain`; and `true` (a symbol in value position), `derivative(x^2, x, 1)`
and `substitute(x + y, x = 2)` fail with `UnknownSymbol`.

## Requirements

The earlier implementation has no requirement identifiers for its terms, so
this component numbers its own, `TRM-R01` to `TRM-R15`, which are never
renumbered or reused; the six canonical-form invariants come first.
[TRM-R13](#trm-r13) to [TRM-R15](#trm-r15) state the constants, the calls and
the conditions of release 0.2, all of which are implemented. The Lean
specification states every requirement, as
[requirements and statements](#requirements-and-statements) lists. Tests are in `tests/terms.rs` unless the entry names
`tests/term_properties.rs`, `tests/term_call_properties.rs`,
`tests/scoped_calls.rs`, `src/term/tests.rs`, `src/term/exponent.rs`,
`src/term/product.rs`, `src/term/root.rs` or `tests/command.rs`. Each
canonical-form invariant also
has a property test of 1,000 cases in `tests/term_properties.rs`, as
[testing obligation 2](#testing-obligations) states, which its evidence
names.

### TRM-R01

**Uniqueness.** Every canonical term has one form: `compare` gives `Equal` for
two canonical terms exactly when their structure is equal, and the
constructors give the same canonical term, with the same display bytes, for
every grouping and every order of the same operands of a sum or a product. A
number distributes over a sum, and a sum that is a factor beside other
operands than numbers, or a base, is taken by its primitive part, so scaled
copies of one sum merge in every grouping: with $s = x + y$, $a = 2s$ and
$b = -s$, the sums $a + b + b$ and $(a + b) + b$ are both 0, and
$(a + b) + (a + b)$ and $a + b + a + b$ are both $2x + 2y$; and $s - s$ is 0,
whose power $-1$ fails with `DivisionByZero`.
With opposite signs never merged, $(x \cdot x^{-2}) \cdot x^2$ and
$x \cdot (x^{-2} \cdot x^2)$ are both $x^3 x^{-2}$.

- **Implemented here.** The work lists, the merging by key and by core, and
  the sorting of `src/term/product.rs` and `src/term/sum.rs`, with the
  scaling and the primitive parts of sums in `src/term/sum.rs`, which
  `src/term/product.rs` and `src/term/power.rs` use.
- **Evidence.** Negative example:
  `uniqueness_scaled_copies_of_one_sum_give_one_form_in_every_grouping`.
  Property: `uniqueness_every_order_and_grouping_of_the_operands_gives_one_term`
  in `tests/term_properties.rs`. Also
  `a_sum_minus_itself_is_zero_and_has_no_reciprocal`,
  `uniqueness_every_grouping_of_opposite_signs_gives_one_form`,
  `sums_as_factors_and_bases_are_primitive`,
  `construction_order_does_not_change_the_display_bytes`,
  `sums_built_in_different_orders_merge_as_bases_and_cores`, in
  `src/term/tests.rs`, `equal_terms_built_apart_are_separate_nodes`, and, in
  `src/term/product.rs`,
  `the_scaling_of_a_lone_sum_is_the_product_that_the_collection_gives`, which
  compares the direct scaling of a sum by numbers with the collection of the
  same operands. For terms that hold
  [scoped calls](#negative-exponents-and-witnesses),
  `a_canonical_form_with_scoped_calls_does_not_depend_on_the_writing` in
  `tests/scoped_calls.rs`.

### TRM-R02

**Idempotence.** Rebuilding a canonical term through the constructors from its
parts, as the accessors give them, gives a structurally equal term with the
same display bytes: every node satisfies the
[canonical shape](#canonical-shape), and in particular no monomial core of a
sum is a sum, every sum that is a factor or a base is primitive, and a content
that cancels against a coefficient leaves no product with the coefficient 1:
$\frac{1}{2} (2x + 2y) = x + y$ and $(1 - x)^2 = (x - 1)^2$. Rebuilding
needs a positive `max_exponent` that admits every exponent of the term,
since every merged item is checked: under a limit of 0, rebuilding $8x$ or
$x + y$ fails with `ResourceLimit` naming `max_exponent`, and a term that
holds $x^{5000}$, built under a larger limit, cannot be rebuilt under the
default limits.

- **Implemented here.** The scaling and the primitive parts of sums in
  `src/term/sum.rs`, and the assembly of every constructor.
- **Evidence.** Negative example:
  `idempotence_a_content_that_cancels_leaves_no_product`. Property:
  `idempotence_rebuilding_a_term_from_its_parts_gives_the_term` in
  `tests/term_properties.rs`. Also, in `src/term/tests.rs`,
  `sample_terms_keep_the_local_rules_of_the_canonical_form` and
  `scaling_keeps_the_cores_and_the_primitive_part_has_the_content_1`;
  `exponent_limits_check_every_merged_item` in `tests/terms.rs`, the
  rebuilding under a limit of 0; and, in `tests/scoped_calls.rs`,
  `a_canonical_form_with_scoped_calls_does_not_depend_on_the_writing`, which
  also rebuilds every form.

### TRM-R03

**Order of terms in sums and products.** The monomials of a sum are sorted by
core and the factors of a product by key, both in the
[total order](#kinds-and-the-total-order), whatever the order of the operands;
the order ranks numbers, symbols, calls, powers, products and sums in this
order.

- **Implemented here.** `src/term/order.rs` and the merge sort of
  `src/term/sort.rs`.
- **Evidence.** Negative example: `order_sums_and_products_sort_their_terms`,
  which also orders symbols whose names are prefixes of each other. Property:
  `order_of_terms_factors_and_monomials_increase_strictly` in
  `tests/term_properties.rs`. Also, in `src/term/tests.rs`,
  `calls_sort_after_symbols_and_before_powers` and
  `calls_order_by_head_name_class_and_arguments`.

### TRM-R04

**Merging of like terms and coefficients.** Numbers multiply into one
coefficient and add into one constant, exactly; monomials with equal cores add
their coefficients; factors with equal keys add their exponents. Cores and
bases are compared by structure, never by identity, and a sum among the
factors by its primitive part, so $2 z (x + y) + 3 z (y + x) = 5 z (x + y)$
and $(2x + 2y)(y + x) = 2 (x + y)^2$.

- **Implemented here.** The merging steps of `src/term/product.rs` and
  `src/term/sum.rs`.
- **Evidence.** Negative example: `merging_like_terms_and_coefficients`.
  Property: `merging_leaves_no_like_terms_and_keeps_the_value` in
  `tests/term_properties.rs`. Also
  `a_power_of_a_product_leaves_no_nested_product_and_no_repeated_key` and, in
  `src/term/tests.rs`, `calls_are_atoms_of_sums_products_and_powers`.

### TRM-R05

**Elimination of 0 and 1.** A summand 0, a factor 1 and the exponent 1
disappear; the empty sum is 0 and the empty product 1; a sum or a product left
with one part is that part; a product with the coefficient 0 and a sum of
cancelled monomials are 0, and $t^0$ is 1, unless an
[open pole](#negative-exponents-and-witnesses) needs a witness.

- **Implemented here.** The assembly of products and sums and the rules of
  the exponents 0 and 1 in `src/term/power.rs`.
- **Evidence.** Negative example: `elimination_of_zero_and_one`. Property:
  `elimination_no_zero_and_no_one_is_left_but_a_witness` in
  `tests/term_properties.rs`. Also
  `a_sum_minus_itself_is_zero_and_has_no_reciprocal` and, in
  `src/term/tests.rs`, `a_one_stays_only_where_no_factor_has_its_pole`.

### TRM-R06

**Integer powers and the negative-exponent invariant.** Powers follow the
rules of [powers](#powers), and every constructor keeps
$N(\mathrm{input}) \subseteq N(\mathrm{output})$, a base that is a sum taken
by its primitive part. The sums, the products, the powers and the calls of
registered functions keep the open poles of their operands as well, a scoped
call as a whole, with the minimal witnesses of
[negative exponents](#negative-exponents-and-witnesses).

- **Implemented here.** `src/term/power.rs`, `src/term/exponent.rs` and
  `src/term/witness.rs`, with the witnesses of products and sums.
- **Evidence.** Negative examples: `integer_powers_keep_every_negative_base`
  and `exponent_limits_check_every_merged_item`, which checks the exponent
  of every item of a product after merging.
  Properties, in `tests/term_properties.rs`:
  `integer_powers_merge_distribute_and_keep_their_values` and, as
  [testing obligation 3](#testing-obligations) asks,
  `negative_exponents_every_constructor_keeps_the_negative_bases_of_its_operands`.
  Also `witnesses_keep_only_the_maximal_bases`,
  `witnesses_keep_a_sum_base_by_its_primitive_part`,
  `sums_as_factors_and_bases_are_primitive`,
  `negation_difference_and_quotient_are_canonical`,
  `exponents_beyond_the_width_of_i64_are_resource_limits`; in
  `src/term/exponent.rs`, `the_merge_condition_never_hides_a_negative_exponent`,
  `magnitudes_cover_the_whole_range_of_i64` and
  `integers_become_exponents_under_the_same_check`; and, for scoped calls, the
  tests of [testing obligation 17](#testing-obligations).

### TRM-R07

**Strict evaluation of numbers.** The rules of
[strict numeric evaluation](#strict-numeric-evaluation).

- **Implemented here.** `src/term/power.rs` with `Rational::power`, and
  `Term::divide`.
- **Evidence.** `zero_times_one_over_zero_is_division_by_zero`,
  `one_over_zero_to_the_zero_is_division_by_zero`,
  `zero_to_the_minus_one_is_division_by_zero`, `zero_to_the_zero_is_one` and
  `x_over_x_to_the_two_to_the_32_exceeds_max_exponent`. Also
  `a_sum_minus_itself_is_zero_and_has_no_reciprocal`.

### TRM-R08

**Accounting under the request context.** Every step is charged as
[charges](#charges) state, an exhausted budget ends a construction with
`ResourceLimit` naming `max_work`, every node is checked before it is
allocated as [size, depth and storage](#size-depth-and-storage) state, and a
broken internal invariant is a `Fault(Internal)`, never a panic
([convention 12](../../conventions/public-api.md#12-no-panic)).

- **Implemented here.** `src/term/node.rs` and every charge of the
  component.
- **Evidence.** `an_exhausted_work_budget_is_a_resource_limit`,
  `nodes_storage_bytes_and_depth_are_checked_before_a_node_is_built`,
  `shared_subterms_count_once_per_occurrence_against_max_nodes`,
  `scaled_sums_and_primitive_parts_are_checked_before_they_are_built`,
  `the_storage_formula_of_terms`, `terms_are_checked_against_the_receiving_limits`,
  `numbers_of_max_integer_bits_pass_through_sums_and_products`,
  `constructions_comparisons_and_displays_charge_fixed_amounts`,
  `construction_steps_charge_the_amounts_of_the_charge_table`,
  `scaling_and_primitive_parts_charge_the_amounts_of_the_charge_table`,
  `scaling_a_sum_near_the_integer_bit_limit`, which checks one scaling on
  each side of `max_integer_bits`, close to it,
  `scaling_a_sum_builds_no_primitive_part`,
  `a_call_node_is_checked_as_a_result`,
  `representative_calls_and_constants_succeed_at_exact_limits_and_fail_one_below`,
  `cancellation_at_every_charge_point_of_calls_and_constants`,
  `seeded_random_calls_and_constants_do_not_panic`,
  `a_display_beyond_max_output_bytes_returns_no_text` and, in
  `src/term/tests.rs`, `cached_measures_match_a_recursive_count`,
  `the_cost_of_a_call_counts_its_name_and_arguments` and
  `a_broken_invariant_is_an_internal_fault`.

### TRM-R09

**Depth and drop.** Terms of any depth that the limits admit are built,
compared, displayed and dropped with a native stack that does not grow with
their depth.

- **Implemented here.** The loops of `src/term/order.rs`,
  `src/term/display.rs` and `src/term/witness.rs`, and `Drop` in
  `src/term/node.rs`.
- **Evidence.** `depth_100000_terms_build_compare_display_and_drop_on_a_2_mib_stack`
  and `deeply_nested_calls_build_on_a_two_mebibyte_stack`, with `max_depth`
  raised above the tested depth, and
  `dropping_a_term_keeps_its_shared_subterms` in `src/term/tests.rs`.

### TRM-R10

**Deterministic display.** The text of a term follows the [display](#display)
grammar and is the same, byte for byte, for every way of building the term and
in every run.

- **Implemented here.** `src/term/display.rs`.
- **Evidence.** `display_bytes_are_the_same_in_two_runs`,
  `construction_order_does_not_change_the_display_bytes` and
  `the_display_follows_its_grammar`.

### TRM-R11

**Symbols and reserved names.** Symbol names follow the rule of
[symbol names](#symbol-names), and the names that are not symbols fail as
[calls and reserved names](#calls-and-reserved-names) state.

- **Implemented here.** `src/term/symbol.rs`.
- **Evidence.** Positive: `symbol_names_are_identifiers`. Negative:
  `reserved_names_are_unsupported` and
  `the_reserved_name_undefined_is_not_a_term`.

### TRM-R12

**Evaluation reads the canonical term.** `eval` gives the canonical term of its
input and fails with `UnknownSymbol` when this term holds a free symbol, as
[evaluation of a request](#evaluation-of-a-request) states. The result does not
have to be a rational number: `eval` of `pi` is `pi`.

- **Implemented here.** `eval` in `src/command/dispatch.rs`.
- **Evidence.** Positive: `eval_gives_the_exact_number_of_the_input` and
  `eval_handles_constants_calls_and_closed_formal_nodes`. Negative:
  `eval_of_a_term_with_a_symbol_is_an_unknown_symbol`. All are in
  `tests/command.rs`.

### TRM-R13

**Constants.** The named constants and real and complex algebraic constants are
implemented: rank 1 holds
the named constants $\pi$ and $i$ and the algebraic constants, each of which
holds the [identity](../../architecture.md#identity) $(m, k)$ of an algebraic
number, and `undefined` is not a term. Every constant is an exact number other
than 0 ([constants](../../architecture.md#constants)): it never enters $N$, the
factors of one constant base add their exponents whatever their signs, a power
of a power of a constant merges by the merge condition of a power of a power
with no exception for constants, so that $1/(1/\pi)$ is $(\pi^{-1})^{-1}$ and
not $\pi$, $i^k$ is $1$, $i$, $-1$ or $(-1) \cdot i$ by $k \bmod 4$ for every
integer $k$, a power of $\pi$ or of an algebraic constant is not reduced, and
no constructor folds arithmetic between algebraic constants. Within rank 1 the
named constants come first, by the bytes of their names, and then the algebraic
constants, real before complex, then by degree, by the coefficients of $m$ and
by the index. The principal root of a rational is normalized as [principal
roots of rationals](../../architecture.md#principal-roots-of-rationals) states,
and an algebraic number becomes a term by the rules of [algebraic numbers as
terms](../../architecture.md#algebraic-numbers-as-terms), so a canonical term
holds an algebraic constant only for a number that no closed form covers.

- **Implemented here.** The named constants $\pi$ and $i$:
  `Term::constant` in `src/term.rs` with the name check in
  `src/term/symbol.rs`; the constant node, its bytes and $N$ without
  constants, the negative flag of a power of a constant, in
  `src/term/node.rs`; their order in `src/term/order.rs` and their text in
  `src/term/display.rs`; constants as cores of monomials in
  `src/term/sum.rs`; the merging, the key without sign and the powers of $i$
  in `src/term/product.rs`, `src/term/power.rs` and `src/term/exponent.rs`.
  The real and complex algebraic constants: `Term::from_real_algebraic`,
  `Term::as_real_algebraic`, `Term::from_complex_algebraic` and
  `Term::as_complex_algebraic` in `src/term.rs`; the five-rule embedding in
  `src/term/algebraic.rs`; `ConstantShape::RealAlgebraic`,
  `ConstantShape::ComplexAlgebraic` and `AlgebraicId` in `src/term/node.rs`;
  coefficient-cursor ordering in `src/term/order.rs`; iterative `root(m, k)`
  and `croot(m, k)` display in `src/term/display.rs`; and constant-product
  merging in `src/term/product.rs`. The principal roots of rationals:
  `src/term/root.rs`, through the [call constructor](#the-call-constructor).
- **Evidence.** Positive, in `tests/terms.rs`:
  `pi_and_i_are_constants_of_rank_one`, `powers_of_i_reduce_modulo_four`,
  `exponents_of_a_constant_merge_whatever_their_signs`,
  `a_constant_is_a_leaf_of_the_bytes_of_its_name`,
  `constants_charge_the_amounts_of_the_charge_table`,
  `principal_roots_of_rationals_are_calls`,
  `term_real_algebraic_embedding_follows_five_rules_and_rank_one`,
  `term_complex_algebraic_embedding_follows_five_rules_and_rank_one` and
  `rootn_prime_factor_reduction_completes_for_2_pow_4094_plus_1_deg_4096_under_default_limits`;
  in `src/term/tests.rs`, `values_c_i_are_built_by_the_product_constructor`,
  `real_algebraic_constant_recount_invariants_and_debug` and
  `complex_algebraic_constant_recount_invariants_and_debug`; in
  `tests/term_call_properties.rs`,
  `term_algebraic_constants_preserve_canonical_order_and_properties`; and in
  `src/term/root.rs`, `integer_roots_are_the_largest_whose_power_fits`,
  `integer_roots_stay_within_the_bits_of_the_radicand` and
  `reduce_root_matches_divisor_search_on_small_grid`. Negative:
  `powers_of_constant_powers_follow_the_power_rule`,
  `a_negative_power_of_a_nonzero_constant_is_not_a_negative_power` and
  `the_reserved_name_undefined_is_not_a_term`. The statements of the
  specification are those of
  [requirements and statements](#requirements-and-statements).

### TRM-R14

**Calls.** A call `Call(Head { name, class }, args)` of rank 3, with the
shape and the order that [calls and reserved names](#calls-and-reserved-names)
fixes, is a total uninterpreted atom of sums, products and powers
([call nodes](../../architecture.md#call-nodes)): they compare calls by
structure, merge equal calls as one, and never enter, distribute over or
rewrite a call. Where a call cancels, a
[witness](#negative-exponents-and-witnesses) keeps it whole when it is a scoped
call, a `piecewise`, a `substitute` or a `derivative` that holds a negative
power in the way that section states; of any other call it keeps the open poles
of the operands, and the domain of the call itself is lost. The call constructor
applies to the registered calls the
rules that it reads from the function registry, in the order of
[the call constructor](#the-call-constructor)
([rules of the call constructor](../../architecture.md#rules-of-the-call-constructor));
each rule is an identity with the same domain on both sides. The powers of a
root of a literal degree $n$, $\sqrt{u}$ of the degree 2 or
$\mathrm{rootn}(u, n)$, are a rule of the term core: for $k \ge n$,
$(\sqrt[n]{u})^k = u^{\lfloor k/n \rfloor} (\sqrt[n]{u})^{k \bmod n}$, whose
factors return to the merging of the product, and a negative power of a root
is not reduced. The formal special forms `piecewise`, `derivative` and
`substitute` enforce two-class separation, the rule `piecewise(true/false, a, b)`,
non-negative integer order checks for `derivative`, and sorted non-duplicate
bindings for `substitute`, while `has_free_symbol` and `free_symbols` track
free symbols with `substitute` binding scope and `derivative` variable-slot
skipping.

- **Implemented here.** `Term::call`, `Term::piecewise`, `Term::derivative`,
  `Term::substitute`, `Term::has_free_symbol`, `Term::free_symbols`,
  `call_class`, `as_call`, `as_derivative`, `as_substitute_target`,
  `substitute_binding_count`, `substitute_binding` and `CallClass` in
  `src/term.rs`; the call constructor in `src/term/call.rs`; formal calls in
  `src/term/formal.rs`; free-symbol traversal in `src/term/free.rs`; the
  principal roots of rationals and the roots of a literal degree in
  `src/term/root.rs`; the powers of roots in the rounds of
  `src/term/product.rs` and in `src/term/power.rs`; the call node, its order
  and its text in `src/term/node.rs`, `src/term/order.rs` and
  `src/term/display.rs`.
- **Evidence.** In `src/term/tests.rs`:
  `calls_order_by_head_name_class_and_arguments`,
  `calls_are_atoms_of_sums_products_and_powers`,
  `the_cost_of_a_call_counts_its_name_and_arguments`,
  `the_call_constructor_reads_its_rules_from_the_registry`,
  `values_q_pi_are_built_by_the_product_constructor`,
  `calls_charge_the_amounts_of_the_charge_table`,
  `formal_calls_order_after_registered_calls_of_same_name`,
  `conditions_and_formal_calls_match_recount_storage_and_debug`,
  `condition_and_formal_call_storage_formulas_and_negative_flags`,
  `conditions_and_formal_calls_complete_rank_order`,
  `conditions_and_formal_calls_charge_table` and
  `every_parent_passes_on_that_it_holds_a_scoped_call`. Positive, in
  `tests/terms.rs`: `a_call_is_an_atom_of_sums_products_and_powers`,
  `rule_results_return_to_the_merging_worklist`,
  `powers_of_roots_reduce_by_the_degree`, `rootn_of_degree_one_or_two`,
  `parity_and_the_reflection_of_acos`,
  `point_values_quarter_turns_and_absolute_values`,
  `principal_roots_of_rationals_are_calls`,
  `formal_calls_piecewise_derivative_and_substitute`,
  `free_symbols_and_has_free_symbol_scope_rules`,
  `representative_conditions_and_formal_calls_succeed_at_exact_limits_and_fail_one_below`,
  `cancellation_at_every_charge_point_of_conditions_formal_calls_and_free_symbols`,
  `deep_conditions_and_formal_calls_run_on_two_mebibyte_stack` and
  `assumptions_and_polynomial_expansions_handle_conditions_and_formal_calls`.
  Negative, in `tests/terms.rs`:
  `powers_of_roots_apply_only_to_positive_exponents`,
  `rule_boundary_examples_hold`,
  `unknown_names_and_wrong_arities_fail_with_syntax_before_the_domain`,
  `rootn_degrees_outside_the_positive_integers_fail`,
  `rootn_degree_beyond_max_exponent_is_a_resource_limit`,
  `calls_outside_their_domain_on_exact_arguments_fail`,
  `rules_outside_the_constructor_are_not_applied`,
  `minus_i_built_in_the_library_gives_one_sine`,
  `parsed_sin_minus_i_equals_constructed_sin_neg_one_times_i`,
  `conditions_two_class_separation_rejects_mixed_operands`, and the recorded examples
  of the [defects of the earlier
  implementation](#defects-of-the-earlier-implementation),
  `products_stay_flat_with_distinct_operands` and
  `frozen_tree_defects_do_not_recur`. Properties, in
  `tests/term_call_properties.rs`: the seven tests of
  [testing obligation 12](#testing-obligations), and
  `condition_terms_normalize_under_strong_kleene_and_rank_7_order`. The
  statements of the specification are those of
  [requirements and statements](#requirements-and-statements).

### TRM-R15

**Conditions.** The conditions are a kind of rank 7,
after the sums ([conditions](../../architecture.md#conditions)): the truth
values, the comparisons, the property predicates, `defined`, `not`, `and` and
`or`, ordered within the rank by shape, then by the relation or the property,
then by their operands. Values and conditions are two classes: the operands
of the connectives and the first argument of `piecewise` are conditions,
every other operand and argument is a value, and an operand of the wrong
class fails with `Fault(Syntax)`. No rule of sums, products and powers takes a
condition as an operand or takes a base out of one: a witness only asks whether
the condition of a `piecewise` holds a negative power, and then keeps the whole
call. `piecewise(c, a, b)` is a formal call whose first
argument is a condition: it is $a$ for `true` and $b$ for `false`, a rule of
the term core that selects a branch and is the one exception to the
negative-exponent invariant of [TRM-R06](#trm-r06), which the constructors of
values keep. At each assignment a condition is true, false or undefined.

- **Implemented here.** `Term::truth`, `Term::comparison`, `Term::property`,
  `Term::defined`, `Term::not`, `Term::and`, `Term::or`, `is_condition`,
  `as_condition`, `Relation` and `CondShape` in `src/term.rs`; condition
  constructors, property validation and strong Kleene normalization in
  `src/term/condition.rs`; `piecewise` branch selection in
  `src/term/formal.rs`; and condition storage, ordering and display in
  `src/term/node.rs`, `src/term/order.rs` and `src/term/display.rs`.
- **Evidence.** In `src/term/tests.rs`:
  `conditions_rank_seven_and_order_within_rank`,
  `conditions_and_formal_calls_match_recount_storage_and_debug`,
  `property_names_match_assumptions_property_all_one_to_one`,
  `condition_and_formal_call_storage_formulas_and_negative_flags`,
  `conditions_and_formal_calls_complete_rank_order` and
  `conditions_and_formal_calls_charge_table`. In `tests/terms.rs`:
  `conditions_two_class_separation_rejects_mixed_operands`,
  `condition_property_validation_accepts_nine_names_and_rejects_others`,
  `condition_strong_kleene_normalization_and_no_complement_cancellation`,
  `condition_display_and_truth_keyword_parentheses`,
  `representative_conditions_and_formal_calls_succeed_at_exact_limits_and_fail_one_below`,
  `cancellation_at_every_charge_point_of_conditions_formal_calls_and_free_symbols`,
  `deep_conditions_and_formal_calls_run_on_two_mebibyte_stack` and
  `assumptions_and_polynomial_expansions_handle_conditions_and_formal_calls`.
  Property, in `tests/term_call_properties.rs`:
  `condition_terms_normalize_under_strong_kleene_and_rank_7_order`. The
  statements of the specification are those of
  [requirements and statements](#requirements-and-statements).

### Requirements and statements

The Lean specification in
[`verification/Kalyx/Spec/Terms/`](../../../verification/Kalyx/Spec/Terms)
states the requirements above, written from them and from the design rules of
the architecture, not from the code: the terms and their kinds, the total
order, the constructors and the canonical-form predicate, the display text,
what `eval` reads, and the meaning of a term as a partial function from the
assignments of its symbols to the complex numbers. Its terms and constructors
are computable definitions, and the limits that a construction reads,
`maxExponent` and `maxIntegerBits`, are explicit parameters. What the design
leaves open is a parameter: the precedence of the shapes of conditions, of
their relations and of their properties, and the order of the coefficient lists
of the minimal polynomials of algebraic constants, of which the statements
assume only that they are total; the rules that the call constructor reads from
the registry, assumed to keep the meaning of a call and to return canonical
values that keep the bases of $N$; the values of the calls of registered
functions, of `derivative` and of algebraic constants, and the truth of
conditions, of which only the truth values are fixed, while the architecture
states what `piecewise` means under [branches](../../architecture.md#branches)
and what `substitute` means under [call nodes](../../architecture.md#call-nodes)
and the
[negative exponent invariant](../../architecture.md#negative-exponent-invariant);
the answer of `eval` for a term without free symbols that holds a formal call;
and the bytes and text of algebraic constants and conditions. Both the bytes and
the text of named constants, and the bytes of calls, are fixed by the
specification. The bounds on the bits of numbers are those of the [exact
numbers](../numbers/contract.md#requirements-and-statements), whose
specification this one imports. [TRM-R08](#trm-r08) is stated for the tree
size, the depth and the logical bytes, [TRM-R09](#trm-r09) for the depth,
[TRM-R10](#trm-r10) for the text of numbers, symbols, named constants, calls,
powers, products and sums, [TRM-R12](#trm-r12) for the canonical term that
`eval` reads, and [TRM-R15](#trm-r15) for the place, the order, the classes and
the atomicity of conditions and the rule of `piecewise`; the charges, the
checks of nodes, the native stack, drop and the structural normalization of
conditions are not stated. Neither is the list of the nine property names: the
specification takes any identifier for the name of a property, and
`condition_property_validation_accepts_nine_names_and_rejects_others` in
`tests/terms.rs` checks the list.

The propositions of
[`verification/Kalyx/Statements/Terms.lean`](../../../verification/Kalyx/Statements/Terms.lean)
are its registered statements: twelve properties (nine properties of the
canonical forms, plus free-symbol binding scope, closed-vs-open evaluation
scope, and fixed logical bytes for named constants and calls), and a positive
and a negative example of each requirement.
`verification/statements.json` registers them with the theorems of the
modules in
[`verification/Kalyx/Proofs/Terms/`](../../../verification/Kalyx/Proofs/Terms)
and records the state of each.
[`verification/Kalyx/SpecTests/Terms.lean`](../../../verification/Kalyx/SpecTests/Terms.lean)
replays through the specification, with `#guard`, the 152 vectors of
[`vectors/r02.tsv`](../../../vectors/r02.tsv),
[`vectors/cli_cases.tsv`](../../../vectors/cli_cases.tsv),
[`vectors/library.tsv`](../../../vectors/library.tsv) and
[`vectors/root_calls.tsv`](../../../vectors/root_calls.tsv) whose answers the
term core alone decides.

Four of the properties depend on what a witness keeps:
`CanonicalFormsAreClosedAndIdempotent`, `MergingAddsCoefficientsAndExponents`,
`ConstructorsKeepNegativeBases` and `ConstructorsKeepMeanings`. In
`Statements/Terms.lean` they have the witnesses of release 0.2, which name only
the bases of negative powers. The library does not follow the first three there
in two cases: where a scoped call is cancelled, since it keeps the call and not
the bases inside it, and where a base is cancelled beside a scoped call that
holds it, since it keeps a witness of the base as well. The fourth takes
`substitute` there as a function of the values of its arguments at the
assignment of the call, which was a mistake of the specification and not a rule
of the library.
[`Statements/Terms/Constructors.lean`](../../../verification/Kalyx/Statements/Terms/Constructors.lean)
states them again, in the namespace `OpenPoles`, for the open poles of
[negative exponents and witnesses](#negative-exponents-and-witnesses) and for a
`substitute` that reads its target at the updated assignment. The library
implements these rules; `verification/statements.json` records the statements as
planned until their proofs are complete, and
[`SpecTests/Terms/OpenPoles.lean`](../../../verification/Kalyx/SpecTests/Terms/OpenPoles.lean)
and [`SpecTests/Terms/Meaning.lean`](../../../verification/Kalyx/SpecTests/Terms/Meaning.lean)
check their definitions on examples.

| Requirement | Properties | Positive example | Negative example |
| --- | --- | --- | --- |
| [TRM-R01](#trm-r01) | `SumsAndProductsIgnoreOrderAndGrouping`, `TermOrderIsTotal` | `ScaledCopiesOfOneSumMergeInEveryGrouping` | `OppositeSignsNeverMergeInAnyGrouping` |
| [TRM-R02](#trm-r02) | `CanonicalFormsAreClosedAndIdempotent` | `ContentThatCancelsLeavesNoProduct` | `NonCanonicalNodesFailTheShape` |
| [TRM-R03](#trm-r03) | `SumsAndProductsIgnoreOrderAndGrouping`, `TermOrderIsTotal`, `ComparisonUnderBitLimit` | `SumsAndProductsSortTheirTerms` | `UnsortedCoresAndTheByteOrder` |
| [TRM-R04](#trm-r04) | `SumsAndProductsIgnoreOrderAndGrouping`, `MergingAddsCoefficientsAndExponents`, `ConstructorsKeepMeanings`, `CallsAreAtoms` | `LikeTermsAndCoefficientsMerge` | `OppositeSignsKeepTwoFactors` |
| [TRM-R05](#trm-r05) | `CanonicalFormsAreClosedAndIdempotent`, `MergingAddsCoefficientsAndExponents`, `ConstructorsKeepNegativeBases`, `ConstructorsKeepMeanings`, `StrictEvaluationFaults` | `ZeroAndOneDisappear` | `WitnessesKeepCancelledBases` |
| [TRM-R06](#trm-r06) | `CanonicalFormsAreClosedAndIdempotent`, `ConstructorsKeepNegativeBases`, `ConstructorsKeepMeanings`, `StrictEvaluationFaults` | `PowersMergeAndDistribute` | `PowersThatWouldHideBasesStay` |
| [TRM-R07](#trm-r07) | `StrictEvaluationFaults` | `ZeroToTheZeroIsOne` | `StrictEvaluationFailures` |
| [TRM-R08](#trm-r08) | `ComparisonUnderBitLimit`, `LogicalBytesOfConstantsAndCalls` | `LogicalBytesOfProducts` | `SharedSubtermsCountOncePerOccurrence` |
| [TRM-R09](#trm-r09) | None | `DepthOfLeavesAndProducts` | `DepthIsNotSize` |
| [TRM-R10](#trm-r10) | None | `DisplayIsTheSameForEveryConstruction` | `DisplayOfANegatedReciprocal` |
| [TRM-R11](#trm-r11) | None | `SymbolNames` | `ReservedAndMalformedNames` |
| [TRM-R12](#trm-r12) | `FreeSymbolsRespectBindings`, `EvalRespectsFreeScope` | `EvalGivesTheCanonicalTerm` | `EvalOfFreeSymbolsFails` |
| [TRM-R13](#trm-r13) | `SumsAndProductsIgnoreOrderAndGrouping`, `CanonicalFormsAreClosedAndIdempotent`, `TermOrderIsTotal`, `MergingAddsCoefficientsAndExponents`, `ConstructorsKeepNegativeBases`, `ConstructorsKeepMeanings`, `FreeSymbolsRespectBindings`, `LogicalBytesOfConstantsAndCalls` | `ConstantsMergeAndOrder` | `ConstantsAreNotNegativeBases` |
| [TRM-R14](#trm-r14) | `SumsAndProductsIgnoreOrderAndGrouping`, `CanonicalFormsAreClosedAndIdempotent`, `TermOrderIsTotal`, `ConstructorsKeepNegativeBases`, `ConstructorsKeepMeanings`, `CallsAreAtoms`, `FreeSymbolsRespectBindings`, `EvalRespectsFreeScope`, `LogicalBytesOfConstantsAndCalls` | `CallsMergeAsAtoms` | `CallsAreNotExpanded` |
| [TRM-R15](#trm-r15) | `CanonicalFormsAreClosedAndIdempotent`, `TermOrderIsTotal`, `ConstructorsKeepMeanings`, `FreeSymbolsRespectBindings` | `ConditionsRankLastAndSelectBranches` | `ConditionsInValuePositionsFail` |

## Defects of the earlier implementation

The terms of the earlier implementation had two recorded defects that the
term core does not have. Their recorded examples use roots and calls, so the
tests here state each defect with integer powers and with its recorded
examples.

- **Normal forms of products.** The product builder raised each collected base
  to its exponent and kept the power that this gave without collecting again,
  so a product could hold a nested product or two equal operands
  (`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/rewriting/contract.md:958`).
  Here the factors of a power of a product return to the merging of the
  product: $x (xy)^2 = x^3 y^2$, with no nested product and no two factors of
  one key (`a_power_of_a_product_leaves_no_nested_product_and_no_repeated_key`).
  So do the factors that a power of a root returns, in every order and
  grouping: the recorded $\sqrt{ab} \cdot \sqrt{ab} \cdot c$, which the
  earlier builder kept as the nested product $(ab) \cdot c$, is the flat
  product $a b c$, and $\sqrt{x} \cdot \sqrt{x} \cdot x$, kept as
  $x \cdot x$, is $x^2$ (`products_stay_flat_with_distinct_operands`).
- **Order of sums in the expansion.** The expansion of function expressions
  did not order a sum that served as a base or a core, so equal products did
  not cancel
  (`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/symbolic/functions/expansion.rs:199`).
  Here sums built in different orders are equal and merge as bases and as
  cores: $(x + y)^2 (y + x)^3 = (x + y)^5$ and $(x + y) z - z (y + x) = 0$
  (`sums_built_in_different_orders_merge_as_bases_and_cores`). The argument
  of a call is a canonical sum as well, so the recorded examples hold:
  $\sin(x + y) \cdot \sin(y + x) = \sin(x + y)^2$ and
  $\exp(x + y) - \exp(y + x) = 0$ (`frozen_tree_defects_do_not_recur`).

## Testing obligations

1. **Negative examples.** Each of the six canonical-form invariants has a test
   with a fixed input that an implementation which breaks the invariant gets
   wrong, as each requirement names it.
2. **Properties.** Each of the six canonical-form invariants has a property
   test of 1,000 cases from a fixed seed, over terms from a generator written
   in the test, through the public interface only: the first six tests of
   `tests/term_properties.rs`, with the seeds `0x5EED_0000_0000_0001` to
   `0x5EED_0000_0000_0006`. The generator writes several scaled copies of one
   sum $s$ among the operands of a sum, such as $[2s, -s, -s]$ and
   $[2s, -s, 2s, -s]$.
3. **The negative-exponent invariant.** A second property test of 1,000 cases
   from a fixed seed,
   `negative_exponents_every_constructor_keeps_the_negative_bases_of_its_operands`
   in `tests/term_properties.rs` with the seed `0x5EED_0000_0000_0007`,
   checks that $N$ of every operand is contained in $N$ of the result, for
   sums, products, powers, negations, differences and quotients, with a
   generator that covers the shapes $x^2 \cdot x^{-1}$, $x \cdot x^{-1}$,
   $0 \cdot x^{-1}$ and $(x^{-1})^0$, each in at least 100 inputs. It also
   checks the negative powers that the input introduces: every base of a
   negative power and every divisor of the input whose canonical form is a
   symbol, or a sum by its primitive part, is in $N$ of the result, and at
   sample points where the input is undefined, the result is undefined too.
4. **Strict evaluation.** $0 \cdot (1/0)$, $(1/0)^0$ and $0^{-1}$ fail with
   `DivisionByZero`, $0^0 = 1$, and $x / x^{2^{32}}$ fails with
   `ResourceLimit` naming `max_exponent` under the default limits.
5. **Limits.** An exhausted work budget, `max_nodes`, `max_storage_bytes` and
   `max_depth` each fail with their own field, the storage fields with the
   scope `Value`; the open frames and the reserved temporaries count.
6. **Depth.** Two chains of depth at least 100,000, $t_{i+1} = x t_i + 1$ and
   nested negative powers, are built, compared, displayed and dropped on a
   thread with a stack of 2 MiB, with `max_depth` set above their depth, as
   [convention 15](../../conventions/public-api.md#15-depth) asks.
7. **Display.** The same term built in two runs, and built in different
   orders under associativity and commutativity, has the same display bytes.
8. **Defects.** Each defect of the earlier implementation above has a test.
9. **Constants.** $i \cdot i = -1$ and $i^n$ for the four classes of
   $n \bmod 4$, a negative $n$ among them; the rank 1 and the order of the
   constants; the exponents of a constant merged across signs with only
   their total checked; $1/(1/\pi) = (\pi^{-1})^{-1}$; no base of $N$ for a
   negative power of a constant; `undefined` neither a symbol nor a
   constant; and the bytes and charges of the constants, as
   [TRM-R13](#trm-r13) and [TRM-R11](#trm-r11) name the tests.
10. **Work.** Tests assert the charges that this contract fixes, that a
    rejected node charges nothing and that a construction charges the same
    under different limits; they assert no other amount.
11. **No message text.** No test asserts the message of an error; tests
    compare the kind, the span and the exceeded limit.
12. **Calls and constants.** The seven properties of the canonical forms are
    tested again over terms that hold $\pi$, $i$ and the calls of the
    registered functions, with negative arguments, roots and their powers
    and powers of $i$ among them, in `tests/term_call_properties.rs`, each
    with 1,000 cases from a fixed seed, through the public interface only:
    `calls_and_constants_uniqueness_every_order_and_grouping_gives_one_term`,
    `calls_and_constants_idempotence_rebuilding_gives_the_term`,
    `calls_and_constants_order_increases_strictly`,
    `calls_and_constants_merging_leaves_no_like_terms`,
    `calls_and_constants_elimination_leaves_only_witnesses`,
    `calls_and_constants_integer_powers_merge_and_keep_values` and
    `calls_and_constants_keep_the_negative_bases_of_operands`, with the seeds
    `0x5EED_0000_0000_0011` to `0x5EED_0000_0000_0017`. The properties of
    values take their values over $\mathbb{Q}(i)$, with $\pi$ and the calls
    that no rule rewrites as atoms valued by their structure; the arguments
    that a rule rewrites or rejects and the roots enter only the structural
    properties. The files of release 0.1, `tests/term_properties.rs` and the
    vectors of `vectors/r02.tsv`, are unchanged.
13. **Rules of calls.** Each rule of the
    [call constructor](#the-call-constructor) has a positive and a negative
    example, the call constructor reads its rules from the records of the
    registry, and the rules outside the constructor are not applied, as
    [TRM-R14](#trm-r14) names the tests.
14. **Resource bounds of calls and constants.** In `tests/terms.rs`, seven
    representative inputs of the call constructor and of the products and
    powers that hold constants or roots, $\sin(-2x)$,
    $\mathrm{rootn}(64, 6)$, $\sqrt{-12}$, $\mathrm{rootn}(-4, 4)$,
    $i \cdot i \cdot x$, $(\pi x)^3$ and $\sqrt{x}^5$, each run on inputs
    built beforehand while the context holds a temporary. With exactly the
    work, the nodes and the bytes that it needs, which the test measures in
    the run, each passes, and with one unit, node or byte less it fails with
    `ResourceLimit` naming that limit with the amount that it needed
    (`representative_calls_and_constants_succeed_at_exact_limits_and_fail_one_below`);
    a cancellation injected at each of its charge points in turn stops it
    there with `Cancelled`
    (`cancellation_at_every_charge_point_of_calls_and_constants`); and after
    every failure its inputs and `Context::retained()` are unchanged. 100,000
    nested calls of $\sin$ around $\pi x$ are built, compared, displayed and
    dropped on a thread with a stack of 2 MiB, with `max_depth` set above
    their depth, and under a `max_depth` one below it the last call fails
    with the depth that it needs
    (`deeply_nested_calls_build_on_a_two_mebibyte_stack`). 1,000 cases from
    the fixed seed `0x5EED_0000_0000_0018`, each two random terms with calls
    and constants built through the public constructors, compared and
    displayed under the default limits or with one limit lowered, do not
    panic, repeat their outcomes and fail only with the errors that their
    draws admit (`seeded_random_calls_and_constants_do_not_panic`). A call
    node fails as a result under limits one below its own
    (`a_call_node_is_checked_as_a_result`).
15. **Scaling near the limits.** A number times a single sum builds no
    primitive part, with one example on each side of
    `max_integer_bits`, close to it: under a limit of 64, $-(2^{63} y + z)$
    is $-2^{63} y - z$, and $3 ((2^{63} - 1) y + z)$ fails with
    `IntegerBits` and the amount 65 that its coefficient needs
    (`scaling_a_sum_near_the_integer_bit_limit`). A negation whose sum has a
    primitive part of more bytes than its result passes under a
    `max_storage_bytes` equal to the bytes of the result and fails one byte
    below with that amount, the constant 0 of a sum scaled by $2^{-63}$
    passes under a limit of 64, a product whose bound exceeds the limit
    fails although the result fits, and the numbers multiply in the order of
    the operands (`scaling_a_sum_builds_no_primitive_part`).

16. **Conditions, formal calls and free symbols.** Two-class separation across
    all value and condition constructors, the nine property names, strong
    Kleene normalization without complement cancellation, display of `(true...) REL ...`,
    `piecewise`, `derivative`, `substitute`, free-symbol scoping, exact
    resource bounds and cancellation, `Assumptions::query`, and deep
    conditions and formal calls on a 2 MiB stack are tested in
    `tests/terms.rs`, `src/term/tests.rs` and `tests/term_call_properties.rs`
    as [TRM-R14](#trm-r14) and [TRM-R15](#trm-r15) list.
17. **Scoped calls in witnesses.** In `src/term/tests.rs`, each kind of scoped
    call stays whole in each of the three witnesses
    (`the_three_kinds_of_scoped_calls_stay_whole`), a call that is not scoped
    leaves only its open poles
    (`a_witness_keeps_a_scoped_call_and_takes_other_calls_apart` and
    `a_call_that_is_not_scoped_leaves_only_its_open_poles`), a call that is
    simplified away leaves no witness
    (`a_call_that_is_simplified_away_leaves_no_witness`), and the order of
    the factors, the ones that a product drops and the poles that a sum covers
    follow the rules (`the_factors_of_a_witness_have_the_order_of_a_product`,
    `a_one_stays_only_where_no_factor_has_its_pole` and
    `a_sum_keeps_the_poles_that_no_other_monomial_has`). In
    `tests/scoped_calls.rs`, 4,000 pairs of writings of random expressions
    from the fixed seed `0x5EED_0000_0000_0301`, which differ in the order, the
    grouping and the way in which a part cancels, have one canonical form,
    rebuilding the form gives it again, and each of its witnesses keeps maximal
    open poles that no other part has
    (`a_canonical_form_with_scoped_calls_does_not_depend_on_the_writing`);
    doubling the layers of nested scoped calls multiplies the work by at most
    16, up to 32 layers
    (`the_work_of_the_heaviest_nesting_grows_at_most_like_a_fourth_power` and
    `the_work_of_nested_scoped_calls_grows_at_most_like_a_fourth_power`); with
    `and` and `or` in the conditions the work of a few layers stays below a
    fixed bound
    (`the_work_of_conditions_with_connectives_stays_below_a_bound`); a chain of
    60 derivatives has an answer
    (`a_chain_of_derivatives_is_not_walked_again_in_every_layer`); and the
    nestings that [charges](#charges) states to exceed the default limits are
    fixed
    (`the_default_limits_allow_a_few_layers_of_conditions`), and so is one
    call in the condition of another
    (`one_cancelled_call_in_a_condition_can_exceed_a_default_limit`).

## Extractability

The canonical forms are at tier A2, and the term core has been written in the
provable subset of Rust from its first change, as the
[architecture](../../architecture.md#verification-tiers) requires; no proof
target is registered for it yet, and none of its code has been extracted. The
subset is that of the krepi convention on the provable subset of Rust: the
constructs R1 to R7, the provable design rules 1 to 9 and the loop shapes.

- **Constructs.** No function item is passed as a value (R1), no
  `Iterator::any` (R2) or `Iterator::flatten` (R3) is called, and no closure is
  given to a combinator or an adapter (R4): searches and walks are index loops
  or loops over an explicit stack, and the sort is generic over the
  crate-private trait `SortItem`, whose `&self` methods it calls. A mutable
  borrow of the last merged item is taken by `last_mut`, and of the first
  argument of a call whose operand parity negates by `first_mut`, each after
  the new value is computed and in a `match` whose arms both end the
  function, and no mutable borrow is held across a write to another value
  (R5). The enumerations have names that are unique in kalyx:
  `TermKind`, `CallClass`, `Relation`, `CondShape`, `TermShape`,
  `ConstantShape`, `NamedConstant`, `TermOrderStep`, `TermDisplayStep`,
  `TermDisplayToken`, `SumOperand`, `ProductRound`, `FreeStep` and `TermPart`
  (R6). R7 concerns Lean
  code, which the component does not have.
- **Loop shapes.** A function has at most one loop, at the top level of its
  body. A function with a loop has no `?` and no `return` before the loop: a
  check or a call with `?` that comes first, such as the sort that orders the
  items of a collection or the power of the coefficient of a product, is in a
  loopless function that then calls the helper with the loop, so no value that
  needs dropping is held at a `?` before a loop, whatever the number of `?` in
  the loop. The helpers `factor_powers`, `unique_in_order`, `ordered_factors`
  and the two `merge_in_order` of products and sums were given this shape by a
  rewrite of merged code, which changed no behaviour: the bodies from before it
  are copied into `#[cfg(test)]` modules of their files, and differential tests
  compare each copy with the rewritten code under every work budget. Slices are
  walked by index loops, work lists by `while let` over `Vec::pop`, and the
  merges of a power of a power by `while let` over a step function called with
  `?`; the content of a sum reads its first two coefficients without a loop; no
  loop condition is a macro.
- **Traversal frames.** The frames of comparison and display,
  `TermOrderStep`, `TermDisplayStep` and `FreeStep`, and the stacks of the collection of
  bases and of drop hold owned terms and copied scalars; no frame has a
  lifetime parameter.
- **Integer conversions.** Conversions that cannot lose information are `as`
  casts; the magnitude of an `i64` is computed in translated arithmetic by
  `exponent::magnitude`; exponents are summed and multiplied in `i128` and
  converted back with an `as` cast after a bound check. An integer that the
  parser reads as an exponent becomes a `u64` magnitude through
  `Integer::magnitude_u64`, an operation of the exact numbers outside the
  subset, and an `i64` by an `as` cast after the bound check of
  `integer_exponent`. No `unsigned_abs`, `try_from` or `From` conversion
  between machine integers is used.
- **Design rules.** Every check of a node, of an exponent and of a name comes
  before the charge and the allocation (1). Each node is allocated on the heap
  at run time, only after its checks of `max_depth`, `max_nodes` and
  `max_storage_bytes`; the work lists, the children and shape data that a
  constructor prepares for a node, and the stacks of comparison, display and the
  collection of bases are allocated at run time without a check, bounded by the
  operands and by the charged steps that fill them; rules 2 and 3 are written
  for kernels and do not apply. Every loop step is charged or bounded by charged
  steps: a step that pushes the children of a node onto a work list or a stack
  has each of them charged when it is taken, and a comparison, which stops at
  the first pair that differs, takes the pairs of children one at a time through
  its cursor. So `max_work` bounds the work of every entry, also where the
  collection of bases and the witness rules take more than linear work in the
  size of a term, except the check of a symbol, constant or function name, which
  reads the name before any charge, so a rejected name charges nothing (4). The
  loops of the principal roots and of the rounds of a product take each step
  through a charge or through an operation of the exact numbers, which charges;
  the loops over the roles of a record and over the records of an entry of the
  identity list are bounded by the constants of the registry.
  The size, the depth, the logical bytes and the two flags that the witnesses
  read are fields of the node (5). The fields of `Term` and of its node are
  private, and a compile-time assertion keeps `Term` from being `Send` (6). The
  only `cfg` is `#[cfg(test)]` on the test modules, one of which holds
  `reserved_call` (7). There is no `Cell` or `RefCell`; the count of an `Rc` is
  visible only to the `Rc::try_unwrap` of drop, which a model treats with value
  semantics (8). The library forbids `unsafe` code (9).
- **External declarations.** No code has been extracted, so this list follows
  the records of the qualification of the earlier implementation
  (`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/formal-verification.md:432-434`
  and the Code shapes section at
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/formal-verification.md:1452`).
  An extraction needs `Rc` with `Rc::new`, `Rc::try_unwrap`, its clone and its
  dereference, through a structure model of `Rc` like the one the earlier
  implementation used for `Arc`. Of `Vec` and slices, `pop`, `truncate`,
  `is_empty`, `append`, `std::mem::take` with `Default` for `Vec`, and
  `slice::from_ref` are recorded as external; `push`, indexing and `len` are
  recorded as translated with library models; and `new`, `with_capacity`,
  `extend_from_slice`, `insert`, `clone`, `swap`, `reverse`, `first`,
  `first_mut`, `last`, `last_mut`, `get`, `to_vec` and the `vec!` macro are
  not recorded.
  `usize::saturating_mul`, with which the merge sort doubles the width of its
  runs, is recorded as external, while the other machine-integer operations of
  the term core, such as `checked_add`, `checked_mul`, `saturating_add` and
  `saturating_sub` on `u64`, are not. The list also needs `str::len` and
  `str::as_bytes`, which are recorded as external, and `Box<str>` from a
  `&str`, which is not recorded; `==` and `!=` on `Ordering`, which are
  recorded as external, while a `match` on an `Ordering` translates; `==` and
  `!=` on the fieldless enumeration `NamedConstant`, derived, which the records
  treat as a comparison of discriminants that translates, and on the
  identifiers `FunctionId` of the function registry, in the same way;
  `str::from_utf8`, with which the call constructor reads the name of a
  record as the head of a call, which is not recorded; the accessors
  `lookup`, `resolve`, `record`, `items` and `identity` of the function
  registry, which are code of the module list of its
  [contract](../registry/contract.md#extractability); `i128::checked_add`,
  with which the exponents of a constant are summed, which is not recorded; the
  operations of `Rational` and `Integer`, which wrap num-bigint and
  num-rational, with the crate-internal `residue_remainder` of the exact
  numbers, with which the quarter turns read the residue of a numerator
  modulo 4; the methods of the context; and `Error::new`, which copies its
  message into a `String`. Every string literal of an error message adds a
  `decide +native` axiom, and no qualification case covers the byte-string
  literals of the reserved names or the string literals of the names of the
  constants. Display and `Debug` also use `String`, `str::strip_prefix`,
  `str::is_empty`, `fmt::Formatter::debug_struct` and the formatting of
  `Rational`, `u64` and `i64`; they are not part of the canonical forms.

The module list of the component, the files that the `subset` step of
`cargo xtask check` checks against the provable subset and that
`cargo xtask formal check` inventories, holds the term core with its
submodules:

```paths
src/term.rs
src/term
```

## Current deviations

None.
