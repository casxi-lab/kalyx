# Polynomials

This contract states the univariate polynomials of kalyx: the ring $K[x]$ of
one variable over a coefficient ring $K$ and its polynomials; their
representation, operations, limits, storage cost and charges; and over
$\mathbb{Q}$ the expansion of a term into a polynomial, the conversion of a
polynomial back into a term and differentiation by the variable, with the
order of their failures and their tests; and the operations `expand` and
`diff` of the command entry, which expand and differentiate the input of a
request. It applies to the module `src/polynomial.rs` with its submodules in
`src/polynomial/`, and, for `expand` and `diff`, to their functions in
`src/command/dispatch.rs`. The
[architecture](../../architecture.md#coefficient-field-trait) places the
component among the components of release 0.1 and its extension of release
0.2 among the [later foundations](../../architecture.md#later-foundations),
and states the design rules of the coefficient-field trait that the
polynomials are built on, and the
[public API conventions](../../conventions/public-api.md) state the rules that
every public interface follows. The limits and the charges belong to the
[context](../context/contract.md), the errors to the
[errors and result states](../errors/contract.md), the coefficient-field
trait and $\mathbb{Q}$ to the [exact numbers](../numbers/contract.md), and the
terms to the [term core](../terms/contract.md).

**Status.** Implemented in `src/polynomial.rs` and `src/polynomial/`, at tier
A0 (tested), with the parts of release 0.2 at tier A1 (tested with a written
contract): the polynomial ring as a coefficient ring, which
[POL-R15](#pol-r15), [FLD-R05](#fld-r05) and [FLD-R20](#fld-r20) state, the
maps of polynomials coefficient by coefficient, which [FLD-R11](#fld-r11)
states, and division with remainder, the GCDs, modular powers and
evaluation, which [FLD-R08](#fld-r08), [FLD-R09](#fld-r09) and
[POL-R12](#pol-r12) to [POL-R14](#pol-r14) state. The polynomials are planned
for tier A2 in release 0.2. Their Lean specification is in
`verification/Kalyx/Spec/Polynomials/`, and `verification/statements.json`
records the state of its statements, as
[requirements and statements](#requirements-and-statements) lists. The
polynomials are written anew for kalyx after the design rules of the
architecture: no code and no test is taken over from the earlier
implementation, which served as a reference.
[PORTING](../../../PORTING.md) records the two test fixtures of their
algorithms that are taken over, `tests/fixtures/polynomial_algorithms.tsv`
and `tests/fixtures/coefficients.tsv`, whose rows are unchanged, and the
parts of their Lean specification that are taken over from the
specification of the earlier implementation. Their first caller in the
library is the [command entry](../command/contract.md), with its operations
`expand` and `diff`, which
[expansion and differentiation of a request](#expansion-and-differentiation-of-a-request)
states. The parts of release 0.2 have no caller in the library yet: their
first production callers are planned to be the GCD, the resultant and the
Berlekamp factorization of polynomials over $\mathbb{Q}$, in release 0.2.

## Scope

- **Included.** The parent structure `PolynomialRing<K>` and the polynomial
  `Polynomial<K>`, generic over the coefficient ring, with `Rationals`, the
  field $\mathbb{Q}$, as the default, and the prime fields `PrimeField` of
  the [exact numbers](../numbers/contract.md#prime-fields) as the other
  coefficient fields of the library, and the integers and the residue rings
  as coefficient rings that are not fields; the constructor of a ring and its
  accessors; zero, one, the variable $x$, constants, negation, sums,
  differences, products, powers by repeated squaring, the derivative and
  evaluation at an element of the coefficient ring, generic over the
  coefficient ring; division with remainder, the remainder alone, the monic
  form, the monic GCD, the extended GCD and modular powers, generic over the
  coefficient field, with the results `PolynomialDivision` and
  `PolynomialBezout`; the degree and the terms of a polynomial; the storage
  cost; the implementation of `CoefficientRing` for `PolynomialRing<K>`,
  whose `same_parent` compares the coefficient rings and the names of the
  variables and whose `measure` is the storage cost; the map of a
  polynomial along a `CoefficientMap`, coefficient by coefficient; and over
  $\mathbb{Q}$ the expansion of a term into a polynomial, including
  coefficients that cancel to 0, the conversion back to a term and the
  derivative of a term; and the executable specification of the polynomials
  (tier A2) in Lean, with its statements and the replays of its vectors, which
  also states the shared algorithms over a coefficient field and evaluation.
- **Excluded, with their owners.**
  - Multivariate rings and monomial orders:
    [the multivariate polynomials](../multivariate/contract.md).
  - The coefficient rings and fields other than $\mathbb{Q}$, $\mathbb F_p$,
    the integers, the residue rings and the polynomial rings over them: the
    coefficient fields of release 0.2.
  - A value that stores a ring together with a polynomial, and the check of
    such pairs, which fails with `VariableMismatch` when two rings differ:
    `ErasedPolynomial` of the [value model](../value/contract.md).
  - The multimodular GCD over $\mathbb{Q}$, subresultants and resultants,
    factorization and the operations of the command entry that call the
    shared algorithms: the basic polynomial algorithms over $\mathbb{Q}$,
    release 0.2.
  - Rational function fields $K(t)$ and the other coefficient-field
    extensions: release 0.4.
  - Fast multiplication and division and the half-GCD: the fast arithmetic
    of release 0.4.
  - The output of a polynomial: the component has no display of a
    polynomial, and a result is shown through its term. The request of
    `expand` and `diff`, the order of its checks and its operand table, the
    serialization of outcomes, the one output format of the library, and the
    replay of all the [answer vectors](../../../vectors/README.md) through it
    belong to the [command entry](../command/contract.md), whose operation
    index links the section of `expand` and `diff` here.
  - Reading input text and the canonical forms of terms: the
    [parser](../syntax/contract.md) and the [term core](../terms/contract.md).

## Interface

The module `kalyx::polynomial` holds:

- `PolynomialRing<K: CoefficientRing = Rationals>`, with `Clone` and `Debug`
  where `K` has them, and
  - for every coefficient ring: the constructor
    `PolynomialRing::new(coefficients, variable, context)`, which returns
    `Result<Self>`, the accessors `coefficient_ring()` and `variable()`, and
    `storage(polynomial)`, which returns a `Storage`;
  - for every coefficient ring `K: CoefficientRing<Undecided = Infallible>`,
    with no other bound: `zero(context)`, `one(context)`,
    `generator(context)`, the polynomial $x$, `constant(value, context)`,
    `negate(a, context)`, `add(a, b, context)`, `subtract(a, b, context)`,
    `multiply(a, b, context)`, `power(a, exponent, context)` with a `u64`
    exponent and `derivative(a, context)`, each of which returns
    `Result<Polynomial<K>>`; `evaluate(a, value, context)`, for an element
    `value` of `K`, which returns `Result<K::Element>`;
    `map(map, polynomial, context)`, for a map
    `M: CoefficientMap<Target = K>` and a `Polynomial<M::Source>`, which
    returns `Result<MapResult<Polynomial<K>>>`; and the implementation of
    `CoefficientRing` with `Element = Polynomial<K>` and
    `Undecided = Infallible`, whose methods `zero`, `one`, `negate`, `add`,
    `subtract` and `multiply` are the operations of the same names, one
    implementation, while `same_parent`, `from_integer`, `zero_test` and
    `measure` exist only as methods of the trait;
  - for every coefficient field `K: CoefficientField<Undecided = Infallible>`,
    with no other bound: `divide_with_remainder(a, b, context)`, which
    returns `Result<PolynomialDivision<K>>`; `remainder(a, b, context)`,
    `monic(a, context)`, `gcd(a, b, context)` and
    `power_mod(a, exponent, modulus, context)` with a `u64` exponent, each
    of which returns `Result<Polynomial<K>>`; and
    `extended_gcd(a, b, context)`, which returns
    `Result<PolynomialBezout<K>>`;
  - for `PolynomialRing<Rationals>`: `expand(term, context)`, which returns
    `Result<Polynomial>`, and `to_term(polynomial, context)` and
    `differentiate(term, context)`, which return `Result<Term>`;
- `Polynomial<K: CoefficientRing = Rationals>`, with the accessors
  `degree()`, which returns `Option<u64>`, `is_zero()`, `degrees()`, which
  returns `&[u64]`, and `coefficients()`, which returns `&[K::Element]`;
  `Clone`, which copies the terms, as the coefficient-field trait requires of
  the elements of the polynomial ring; and a shallow `Debug`, which shows the
  degree and the number of terms;
- the results `PolynomialDivision<K: CoefficientRing = Rationals>`, with the
  accessors `quotient()` and `remainder()`, and
  `PolynomialBezout<K: CoefficientRing = Rationals>`, with the accessors
  `left()`, `right()` and `gcd()`, each of which returns `&Polynomial<K>`;
  each with `Clone`, which copies its polynomials, and a shallow `Debug`,
  which shows their shallow views.

Every method that may allocate or iterate takes the context last, and every
operation takes the ring as `&self`
([convention 1](../../conventions/public-api.md#1-request-context-last)); the
accessors read stored values in constant time, take no context and charge
nothing. `Polynomial` implements neither `PartialEq`, `Eq`, `PartialOrd`,
`Ord` nor `Hash`, since comparing two polynomials walks their terms: the
`compile_fail` documentation test of `Polynomial` checks that `==` does not
compile (`E0369`), and tests compare the slices that the accessors return. A
second `compile_fail` documentation test, on `zero`, checks that code generic
over every `K: CoefficientRing` cannot call the operations (`E0599`), and a
third, on the implementation of `CoefficientRing` in
`src/polynomial/ring.rs`, that a polynomial ring is not a `CoefficientField`
(`E0277`). The two results implement no comparison either, and no
`StorageCost`, since the cost of a polynomial needs the variable of its
ring. Two more `compile_fail` documentation tests check that a ring over a
coefficient ring that is not a field, the integers, cannot call
`divide_with_remainder` (`E0599`), and, on `power_mod`, that a prime field
has no `power_mod` of its own (`E0599`): the modular power of the prime
fields is the method of their polynomial ring. With the trait in scope,
method syntax on a ring still reaches
the inherent operations, which share their names, checks and charges with
the methods. The crate root re-exports nothing of the component.

Crate-internal items of other components that the polynomials use:
`check_name`, the rule of symbol names of the term core, which also rejects
the reserved names; and `check_width_at` and `check_bound_at` of the context,
for amounts bounded by a machine width or beyond `u64::MAX`. The seal of the
coefficient traits is private to the coefficient fields, so
`src/coefficient.rs` implements it for `PolynomialRing<K>`.

## Rules

### The two types and the receiver rule

- **The parent is the receiver.** A `PolynomialRing<K>` holds the
  coefficient ring, a parent structure of the
  [coefficient-field trait](../../architecture.md#coefficient-field-trait),
  and the name of the variable. A `Polynomial<K>` holds only its terms: it
  stores neither the coefficient ring nor the variable, its fields are
  private, and only the methods of a ring build one. Every operation takes the
  ring as its receiver.
- **Polynomials belong to their ring.** The methods assume that the
  polynomials they are given belong to the receiver: built by it, or by a
  ring with the same coefficient ring and variable. They never compare rings
  and never call `same_parent`, which only the implementation of the trait
  offers, to a caller that compares two rings; the map takes the coefficient
  ring of its receiver to be the target of its map of coefficients and does
  not compare them either. No value of this component stores a parent
  together with an element: the conversions take the ring as their receiver
  and a term or a polynomial as their argument, and `expand` and `diff`
  convert their polynomial back to a term with the ring that built it.
  [`ErasedPolynomial`](../value/contract.md#heterogeneous-polynomial-erasure-erasedpolynomial)
  of the value model stores a ring together with a polynomial. It compares
  the two rings before it combines two such pairs, and a mismatch fails with
  `VariableMismatch`, the fault of the pair check of the
  [coefficient fields](../numbers/contract.md#the-coefficient-field-trait).
- **One public type.** `Polynomial<K>` is the type of the polynomials of
  every coefficient ring: the polynomials of $\mathbb{Q}[x]$ are
  `Polynomial<Rationals>`, which is `Polynomial` through the default
  parameter, and the coefficient rings of later releases use the same type,
  not a type of their own. `PolynomialRing<Rationals>` is the entry of this
  release.
- **The coefficient ring.** The operations reach the coefficients only through
  the methods of the coefficient-field trait: the element operations, the
  zero test, and `measure`, which gives the cost of each coefficient, a part
  of the storage cost of a polynomial. They need a zero test that always
  decides, so that no term keeps a zero coefficient: they are bounded by
  `CoefficientRing<Undecided = Infallible>`, and by nothing else, neither on
  the ring nor on its elements, so the elements need no trait of their own,
  not even an equality. A coefficient ring whose zero test can be undecided
  needs a result state for an undecided coefficient, and arrives with its own
  operations.

### Representation and invariants

A polynomial is two lists of the same length: the degrees, a `u64` each, in
strictly increasing order, and the coefficients, one element of $K$ for each
degree, none of which is zero by the zero test of $K$. The zero polynomial has
no term, and the degree of any other polynomial is its last degree. Every
polynomial that a method returns keeps these invariants, so a polynomial over
a coefficient ring with canonical elements, such as $\mathbb{Q}$, has a
unique representation. The lists have one writer, which appends a term only
above the last degree and adds the cost of its coefficient, the `measure` of
the coefficient ring, to the cost of the polynomial; a term at or below the
last degree is a broken invariant, reported as `Fault(Internal)` with nothing
appended. The algorithms write a term only
after the zero test has found its coefficient not zero.

The variable of a ring is a symbol name: an ASCII letter or `_`, followed by
ASCII letters, digits and `_`, and not one of the names `pi`, `i` and
`undefined`, which the [term
core](../terms/contract.md#calls-and-reserved-names) keeps for its constants
and for no term. `PolynomialRing::new` checks it with the check of
`Term::symbol`, so the errors are the same: `Fault(Syntax)` with the span of
the first character that a name does not allow, or an empty span at 0 for the
empty name, and `Fault(Unsupported)` with the span of the name for a reserved
name. Then it charges one unit and one per byte of the name.

### Limits

Every polynomial is checked before a method returns it, and so is every
partial sum of the rows of a product:

1. **Degree.** The degree is checked against `max_exponent`, the field that
   bounds degrees, and against the width of `i64`, the width of the exponents
   of terms, so that every degree is the exponent of a term: the effective
   bound is the smaller of `max_exponent` and $2^{63} - 1$, and an excess
   fails with `ResourceLimit`, `LimitId::Field(Exponent)`, that bound as
   `allowed`, no scope, and `LimitAmount::Required` of the degree. A product
   checks $\deg a + \deg b$, a power its exponent $k$ and then $k \deg a$, and
   the variable $x$ its degree 1, before any charge of the operation; these
   amounts are computed in checked arithmetic, and one beyond `u64::MAX`
   exceeds every limit with `LimitAmount::Bound(u64::MAX)`.
2. **Storage.** Then the storage cost of the polynomial, below, is checked
   with `check_storage(cost, LimitScope::Value)`: together with the open
   frames and the reserved temporaries it must fit `max_nodes` and
   `max_storage_bytes`, or it fails with `LimitId::Field(Nodes)` or
   `LimitId::Field(StorageBytes)` and the scope `Value`, with `Nodes` when
   both are exceeded. A component of the cost beyond `u64::MAX` exceeds every
   limit, with `LimitAmount::Bound(u64::MAX)`. The number of terms is bounded
   through this cost, at least one node per term, as the
   [architecture](../../architecture.md#limits) derives the counts of
   elements from `max_nodes`; there is no other bound on the number of terms.

The [map coefficient by coefficient](#maps-coefficient-by-coefficient) is
also checked while it builds its image. It enters a frame of the context,
which fails with `ResourceLimit`, `LimitId::Field(Frames)`, no scope, when
`max_frames` frames are open. After each term that it writes, it records the
storage cost of the terms written so far, by the formula below with the
variable name, as the cost of the frame with `set_frame_cost`, which checks
that cost together with the other open frames and the reserved temporaries
and fails with `LimitId::Field(Nodes)` or `LimitId::Field(StorageBytes)` and
the scope `Frame`. So an image whose cost does not fit fails at scope
`Frame`, at the first term that does not fit, unless the map of a
coefficient fails first. An image without terms, the zero polynomial,
records no cost, and its cost is checked only as a result, at scope
`Value`. The image is then checked as every result, its degree only there:
the map keeps the degrees of its source.

The operands of a division are checked on entry. Division with remainder
and the remainder alone test the divisor for the zero polynomial first,
before any check or charge, and then check the dividend and then the
divisor as a result is checked, its degree and then its storage cost at
scope `Value`, before any charge. The GCD, the extended GCD and modular
powers check their operands through their first division, after the
charges that come before it: the unit of the first round of a GCD, the
polynomials one and zero and then the unit of the first round of an
extended GCD, and the one of a modular power with the exponent 0. A GCD or an
extended GCD whose second operand is zero makes no division, and its result
is checked; a modular power with the exponent 0 checks the polynomial one
and the modulus, and does not read the base. These algorithms are composed
of the checked operations, so every remainder, product, difference and
scaled polynomial that they form is checked and charged as a result is. A
modular power modulo $m$ forms products of degree up to $2 \deg m - 2$ and
fails with `ResourceLimit` naming `max_exponent` when such a product
exceeds it, also when its result, of degree below $\deg m$, would fit. Its
exponent is a `u64` that is not checked against `max_exponent`: the degree
of its result does not grow with the exponent, and each bit of the
exponent is charged.

There is no hidden cap
([convention 6](../../conventions/public-api.md#6-no-hidden-caps)). A
polynomial built under one context and used under another is checked against
the receiving context: its degree and its cost as part of every result built
from it, and on entry as an operand of a division, and its coefficients
against `max_integer_bits` where they take part
in arithmetic, by the coefficient operations; a coefficient that is only
copied, from a term or an operand, is checked as part of the storage cost and
against `max_integer_bits` when a term is built from it.

### Storage cost

The cost of a polynomial follows the univariate formula of the
[architecture](../../architecture.md#storage-bytes), with the variable of its
ring. Write $\ell$ for the bytes of the variable name, $(n_c, b_c)$ for the
cost of a coefficient $c$, its `measure` in the coefficient ring, which is
$(1, \mathrm{rb}(c))$ for a rational,
$\mathrm{rb}(n/d) = \lvert n \rvert + \lvert d \rvert + 3$, and
$\lvert k \rvert$ for the bit length of $k$:

| Part | Nodes | Bytes |
| --- | --- | --- |
| The zero polynomial, in place of every other part | 1 | 4 |
| A term of degree 0 | $n_c$ | $b_c$ |
| A term of degree 1 | $n_c + 2$ | $b_c + \ell + 4$ |
| A term of degree $k \ge 2$ | $n_c + 4$ | $b_c + \ell + \lvert k \rvert + 12$ |
| Each addition between two terms | 1 | 4 |
| A polynomial other than zero without a term of positive degree, a constant | 0 | $\ell$ |

Over $\mathbb{Q}$ these are the parts of the architecture: a constant term
$(1, \mathrm{rb}(c))$, a linear term $(3, \mathrm{rb}(c) + \ell + 4)$ and a
term of degree $k \ge 2$ $(5, \mathrm{rb}(c) + \ell + \lvert k \rvert + 12)$,
the parts of the term $c x^k$ written out. So $x^{256} - 1$ in $x$ costs
$(7, 36)$, and a polynomial of $n \ge 2$ terms of degree at least 2 costs at
least $6n - 1$ nodes.

`storage(polynomial)` is the storage cost of a polynomial: a method of the
ring, since the cost needs the variable name, which, like `measure`, takes no
context and charges nothing. A polynomial keeps the nodes,
the bytes without the variable name and the number of names of its terms,
updated with each term as it is built, so the method takes constant time; it
stops at `u64::MAX`. The formula becomes part of the compatibility contract
with the release tag of the component.

### Operations

All operations are generic over the coefficient ring, or over the
coefficient field for the algorithms that divide. Each charges as the
[charges](#charges) state, and each polynomial that it returns is checked as
the [limits](#limits) state and then charged one unit.

- **Zero, one, the variable and constants.** `zero` has no term. `one` and
  `generator` take the one of $K$ for the degree 0 or 1, and `constant` takes
  a copy of the element it is given, for the degree 0; each is the zero
  polynomial when the zero test finds its coefficient zero, as in a ring
  where $1 = 0$.
- **Negation** negates each coefficient. A coefficient that is not zero has a
  negation that is not zero in every ring, so there is no zero test.
- **Sums and differences** merge the terms of both operands in increasing
  degree. Each step takes the term of lower degree, or the two terms of the
  same degree, whose coefficients are added or subtracted and tested for zero;
  a term of the subtrahend alone is negated.
- **Products.** After the degree check, the operand with fewer terms, the
  left one when they have as many, gives the rows: each of its terms $c x^d$
  forms the row $c x^d \cdot q$ of the other operand $q$, whose products of
  coefficients are tested for zero, as they can be zero in a ring with zero
  divisors. The first row is the total. A later row whose degrees all lie
  above the degree of the total is appended to it; any other is merged into it
  as a sum is. Every total is checked as a result is, without the charge of a
  result; the last total is the product.
- **Powers.** After the checks of the exponent and the degree, $a^0$ is the
  polynomial 1 for every $a$, also $0^0 = 1$. For $k \ge 1$ the power starts
  from a copy of $a$, and each bit of $k$ below its highest one, from the top,
  squares the power and, when the bit is set, multiplies it by $a$, each as a
  product. So $0^k = 0$ for $k \ge 1$. `power` does not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  it states $0^0 = 1$ only in its documentation, and its result does not
  name it.
- **The derivative** by the variable takes each term $c x^d$ with $d \ge 1$ to
  $(d \cdot 1) \, c \, x^{d - 1}$, where $d \cdot 1$ is the image of the
  integer $d$ by `from_integer` and the product is that of $K$, tested for
  zero; constant terms vanish. Integers enter only as $n \cdot 1$ and no
  coefficient is divided, so the derivative holds in every characteristic.
- **Evaluation** at an element $c$ of the coefficient ring forms
  $\sum_i c_i c^{d_i}$ with the operations of the coefficient ring: from its
  `zero`, each term $c_i x^{d_i}$, in increasing degree, adds the product of
  $c_i$ and the power $c^{d_i}$, which is the `one` of the coefficient ring
  for $d_i = 0$, also for $c = 0$, and otherwise starts from a copy of $c$,
  which is not charged, and squares as a power of a polynomial does, each
  bit below the highest one squaring
  it and, when the bit is set, multiplying it by $c$. The value is an
  element, so no polynomial is checked and there is no zero test. `evaluate`
  does not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  it states $c^0 = 1$ for $c = 0$ only in its documentation, and its result
  does not name it.

The operations below exist for every coefficient field `K` whose zero test
always decides, bounded by `CoefficientField<Undecided = Infallible>`: the
shared algorithms over a coefficient field, one implementation each, which
reach the coefficients only through the methods of the coefficient-field
traits. The only division of coefficients is the `inverse` of a leading
coefficient, which the field computes, and no coefficient is divided by an
integer.

- **Division with remainder.** `divide_with_remainder(a, b)` returns the
  quotient $q$ and the remainder $r$, with $a = q b + r$ and
  $\deg r \lt \deg b$. The divisor is tested for the zero polynomial first,
  which fails with `Fault(DivisionByZero)`, without a span, before any check
  or charge; then the operands are checked as the [limits](#limits) state,
  and the inverse $u$ of the leading coefficient of $b$ is computed once.
  The working remainder $w$ starts as $a$. While $w$ is not zero and its
  degree $d$ is at least $m = \deg b$, a step takes the leading term
  $c x^d$ of $w$, forms the quotient coefficient $c u$, tests it for zero,
  and replaces $w$ by $w - (c u) x^{d - m} b$, formed in one loop over the
  terms of $w$ and those of $b$ shifted by $d - m$, in increasing degree, as
  a difference is merged: a term of $w$ alone is copied, and a term
  $b_i x^e$ of the shifted divisor gives the product $(c u) b_i$, tested
  for zero, which is negated when it is alone and otherwise subtracted from
  the term of $w$ of the same degree, the difference tested for zero. The
  leading term cancels, and a step that does not lower the degree of $w$, or
  a quotient coefficient that tests zero, is a broken invariant,
  `Fault(Internal)`, which ends the division under any work budget over a
  ring that breaks the field laws
  (`long_division_over_a_ring_without_the_field_laws_is_an_internal_fault`).
  The first step reads $a$; when there is no step, for
  $\deg a \lt \deg b$ or $a = 0$, the remainder is a copy of $a$. The
  quotient coefficients come in decreasing degree and are written in
  increasing degree after the last step; then the quotient and the remainder
  are checked and charged as results, in this order.
- **The remainder alone.** `remainder(a, b)` is the $r$ of
  `divide_with_remainder`, by the same tests, checks and steps; the quotient
  coefficients are formed, since the steps need them, but are neither
  written nor checked.
- **The monic form.** `monic(a)` is the zero polynomial for the zero
  polynomial, returned as `zero` returns it, and otherwise $a$ times the
  inverse $u$ of its leading coefficient, each term multiplied by $u$ and
  tested for zero, as a row of a product with the factor $u x^0$; its
  leading coefficient is 1. `monic` does not follow convention 17: it states
  that the zero polynomial is its own monic form only in its documentation,
  and its result does not name it.
- **The monic GCD.** `gcd(a, b)` runs the Euclidean algorithm on two
  remainders, which start as $a$ and $b$: while the second is not zero, a
  round replaces them by the second and the `remainder` of the first by the
  second, with its checks and charges. The GCD is the `monic` form of the
  last remainder that is not zero; so $\gcd(0, 0) = 0$, $\gcd(p, 0)$ is the
  monic form of $p$, and the GCD with a nonzero constant is 1. A round
  divides only by a remainder that is not zero, so a GCD never fails with
  `DivisionByZero`. `gcd` does not follow convention 17: it states its
  normalization only in its documentation, and its result does not name it.
- **The extended GCD.** `extended_gcd(a, b)` returns $(s, t, g)$ with
  $s a + t b = g$, $g$ the GCD of `gcd` and the cofactors of lowest degree
  that [POL-R12](#pol-r12) states. It builds the polynomials one and zero,
  as `one` and `zero` build them, and runs the extended Euclidean algorithm
  from the states $(1, 0, a)$ and $(0, 1, b)$, each a remainder with its two
  cofactors: while the remainder $r_1$ of the second state
  $(s_1, t_1, r_1)$ is not zero, a round divides the remainder $r_0$ of the
  first state $(s_0, t_0, r_0)$ by it with `divide_with_remainder`, giving
  $(q, r)$, and goes on with the second state and
  $(s_0 - q s_1, t_0 - q t_1, r)$, each cofactor a `multiply` and a
  `subtract`, the left one first. The last state whose remainder is not zero
  is multiplied by the inverse of the leading coefficient of its remainder:
  its left cofactor, its right cofactor and its remainder, in this order, are
  each multiplied as the monic form multiplies and then checked and charged
  as a result. When both operands are zero the result is $(0, 0, 0)$, three
  zero polynomials, each checked and charged. `extended_gcd` does not follow
  convention 17: it states its choice of the cofactors only in its
  documentation, and its result does not name it.
- **Modular powers.** `power_mod(a, k, m)` is the remainder of $a^k$ by $m$.
  The modulus is tested for the zero polynomial first, which fails with
  `DivisionByZero` before any check or charge, whatever $k$. For $k = 0$ the
  result is the `remainder` by $m$ of the polynomial one, built as `one`
  builds it, and $a$ is not read; so $a^0$ is the remainder of 1 by $m$,
  also for $a = 0$, and zero for a constant $m$. For $k \ge 1$ the power
  starts from the remainder $a'$ of $a$ by $m$, and each bit of $k$ below
  its highest one, from the top, squares the power with `multiply` and takes
  its `remainder` by $m$ and, when the bit is set, multiplies it by $a'$ and
  takes the remainder by $m$. `power_mod` does not follow convention 17: it
  states $a^0$ only in its documentation, and its result does not name it.

A failure of a coefficient operation, such as `ResourceLimit` naming
`max_integer_bits`, ends the operation with that error.

**Deviations of the earlier implementation.** The contract of the coefficient
fields of the earlier implementation,
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/coefficient-fields/contract.md`,
recorded three deviations of its code from its rules for these algorithms.
Two are corrected here, each with a test that rejects it:

- *One implementation per univariate algorithm.* Its derivative and its
  evaluation existed once for each field, and its prime field had a modular
  power with a loop of its own. Here each algorithm is one generic function:
  the `compile_fail` documentation test of `power_mod` fails to name a
  modular power of a prime field (`E0599`), and
  `shared_algorithms_reach_coefficients_only_through_the_trait` in
  `tests/polynomial_algorithms.rs` runs the one derivative, the one
  evaluation and the one modular power over $\mathbb{Q}$ and over
  $\mathbb F_7$.
- *Subtracting a shifted multiple runs in one loop over the coefficients.*
  Its division over the number fields formed the product of the divisor and
  the quotient term and then the difference, each comparing the parents,
  charging per term and checking the storage. Here a step subtracts in one loop:
  `division_subtracts_each_shifted_multiple_in_one_loop` pins the work of a
  division over $\mathbb F_7$ to the [charges](#charges) of one loop, which
  is less than the work of a product and a difference for each quotient
  term.

Its division over the prime fields kept the degrees of dense coefficient
lists in 32 bits and rejected a dividend or a divisor of more than $2^{32}$
coefficients with `ResourceLimit` before any charge. The terms here are
sparse, and a division takes memory by the number of its
terms, not by its degrees: a division whose degrees lie on both sides of
$2^{32}$, with few terms, returns its quotient and remainder
(`sparse_division_across_two_to_the_thirty_two_allocates_by_terms` in
`src/polynomial/tests.rs`), and a divisor whose cost stands for more than
$2^{32}$ coefficients fails with `ResourceLimit` naming `max_nodes` at the
scope `Value` on entry, before any charge
(`prime_field_division_by_more_than_two_to_the_thirty_two_coefficients_does_not_panic`
in `src/polynomial/tests.rs`). The third deviation, the order of the domain
errors and the checks of the size of a result, concerns the rational
function fields $K(t)$, which are planned for release 0.4.

### The polynomial ring as a coefficient ring

For every coefficient ring `K` whose zero test always decides,
`PolynomialRing<K>` implements the trait `CoefficientRing` of the
[coefficient fields](../numbers/contract.md#the-coefficient-field-trait),
with the polynomials as its elements, so a polynomial ring is the
coefficient ring of another polynomial ring: `PolynomialRing` over
`PolynomialRing<Rationals>` is $\mathbb{Q}[x][y]$, whose coefficients are
polynomials of $\mathbb{Q}[x]$.

- **The ring operations.** `zero`, `one`, `negate`, `add`, `subtract` and
  `multiply` are the [operations](#operations) of the same names, one
  implementation: each method calls the shared algorithm that the operation
  calls, with the same checks and charges.
- **`from_integer`.** The image $n \cdot 1$ of an integer is the
  `from_integer` of $K$, with its checks and charges, and then the constant
  of that element, as `constant` takes it: the zero test of $K$, the checks
  of a result and its charge. So over $\mathbb F_7$ the image of 7 is the
  zero polynomial.
- **`zero_test`** reads the stored form, `Zero` exactly for the zero
  polynomial, which has no term, and `Nonzero` otherwise; it takes constant
  time and charges nothing.
- **`measure`** is `storage`, the [storage cost](#storage-cost) of a
  polynomial, the univariate formula of the
  [architecture](../../architecture.md#storage-bytes) with the `measure` of
  $K$ for each coefficient; it takes no context and charges nothing.
- **`same_parent`** compares the coefficient rings with the `same_parent` of
  $K$, with its charges, then charges one unit per byte of the shorter of
  the two variable names, whatever the coefficient rings gave, and then
  compares the names byte by byte, as the expansion compares a symbol with
  the variable. It is `true` exactly when both are the same. A ring whose
  variable is also the variable of its coefficient ring, such as
  $(\mathbb{Q}[x])[x]$, is allowed, and nothing checks for it.
- **Not a field.** A polynomial ring is a ring and not a field: it
  implements neither `CoefficientField` nor `ExactDivision` nor
  `UnitInverse`.

### Maps coefficient by coefficient

`map(map, polynomial, context)` maps a polynomial over the source of a
`CoefficientMap` into the ring that receives it, whose coefficient ring is
taken to be the target of the map; neither the parents nor the variables
are compared, as no operation compares them.

1. **Entry.** The map takes a `mark()` of the context and enters a frame,
   which charges one unit and fails at `max_frames`.
2. **Walk.** The terms of the polynomial are mapped in increasing degree.
   The map of each coefficient checks and charges as that map states; a
   coefficient outside the domain of the map ends the walk. The image of
   every other coefficient is tested for zero by the coefficient ring of the
   receiver and, when it is not zero, written at the degree of its term;
   after each term written, the storage cost of the terms written so far is
   recorded as the cost of the frame with `set_frame_cost`, which charges one
   unit and checks that cost as the [limits](#limits) state.
3. **Exit.** When a coefficient lies outside the domain, the map restores
   the mark of its entry, which closes its frame, and returns
   `MapResult::NotInDomain`; when the map of a coefficient, a zero test or
   the cost of the frame fails, it restores the mark and returns that error.
   Otherwise it leaves its frame, checks the image as every result is
   checked, charges one unit for it and returns `MapResult::Mapped` of the
   image.

So after every outcome of the map, `retained()` of the context is what it
was on entry, and a reservation made before the call is kept, as the
[context](../context/contract.md#frames-and-temporaries) states for a
restore. Where it is defined, the map of polynomials preserves sums and
products, and a total map gives the image of every polynomial
([FLD-R11](#fld-r11)).

### Expansion

`expand(term, context)` returns the polynomial of a term in $\mathbb{Q}[x]$,
for the variable $x$ of the ring.

1. **Entry.** The depth of the term is compared with `max_depth` with
   `check(Depth, depth)` before any charge, so a term built under wider
   limits fails at once, with `LimitId::Field(Depth)`, no scope and
   `LimitAmount::Required` of its depth.
2. **Walk.** The term is walked with a stack on the heap, the children of a
   node in their stored order, which is the canonical order of the term core:
   the base of a power, the factors of a product, the cores of the monomials
   of a sum. Every occurrence of a node is entered before its children and
   charges one unit when it is entered; its polynomial is formed after those
   of its children.
3. **Polynomials of the nodes.**
   - A number is the constant of its value.
   - A symbol is compared with the variable name byte by byte, after a charge
     of one unit per byte of the shorter of the two names: the variable is the
     polynomial $x$, and any other symbol fails with `Fault(UnknownSymbol)`.
   - A power with an exponent $k \ge 0$ is the power $p^k$ of the polynomial
     $p$ of its base. A power with a negative exponent fails with
     `Fault(NotPolynomial)` when it is reached, after its base.
   - A product builds the constant of its coefficient when it is opened,
     before its first factor, and multiplies it by the polynomial of each
     factor in turn.
   - A sum builds the constant of its constant when it is opened, before its
     first core, and after each core adds to it the product of the constant
     of the coefficient of the monomial and the polynomial of its core. The
     addition takes the other when one of the two is zero, appends the
     product when all its degrees lie above the degree of the total, and
     merges as a sum otherwise; the total is a result and checked as one.
   - A call fails with `Fault(NotPolynomial)`, before its arguments, and so do
     a named constant, which the term core builds, and a condition, which it
     plans for release 0.2: a constant is not a rational number, and a
     condition is not a value (`constants_are_not_polynomials`). A call is
     built by `Term::call`, as [POL-R05](#pol-r05) tests it; no term of this
     release is a condition.
4. **Cancellation.** Coefficients that cancel leave no term, so
   $(x + 1)^2 - x^2 - 2x - 1$, which the term core keeps as a sum of a
   constant and three monomials, expands to the zero polynomial.

**Negative powers.** A base is never a number, so a base whose expansion
succeeds holds the variable and no other symbol. Every power with a negative
exponent whose base holds the variable and no other symbol therefore fails
with `NotPolynomial`, unless an earlier failure in the order below ends the
walk: the witnesses of the term core among them, $x \cdot x^{-1}$,
$0 \cdot x^{-1}$, $(x^{-1})^0$ and the witness monomial of
$x^{-1} - x^{-1} + x$, and a base whose polynomial is a constant, such as
$((x + 1)^2 - x^2 - 2x)^{-1}$. A base that holds another symbol, with the
variable or without it as in $y^{-1}$, fails with `UnknownSymbol` first, at
that symbol. A `piecewise`, `substitute` or `derivative` that a
[witness](../terms/contract.md#negative-exponents-and-witnesses) keeps whole
fails with `NotPolynomial` as every call does, before its arguments, so
`3 + 0*substitute(1/t, t = 2)` fails with `NotPolynomial` in $x$ although it
holds $t$.

**Order of failures.** The expansion reports the first failure in this
order, and only that one: the depth of the term; then the steps of the walk
as they occur. On entering a node comes its charge of one unit, and then for
a number its constant; for a symbol the charge of its bytes, then
`UnknownSymbol` or the polynomial $x$; for a call, a constant or a condition
`NotPolynomial`, before the arguments of a call or the operands of a
condition; and for a product or a sum the constant of its coefficient or of
its constant. Its children follow in their stored order: a product multiplies
its total by the polynomial of each factor after that factor, and a sum,
after each core, builds the constant of the coefficient of that monomial,
multiplies the polynomial of the core by it and adds the result to its total;
a power, after its base, fails with `NotPolynomial` for a negative exponent
and otherwise forms the power. Each operation of the ring makes its checks
and charges in its own order. So, in $x$:

- under `max_work = 2`, $y^2$ fails with `ResourceLimit` naming `max_work`,
  since the power is charged before its base, while $y$ fails with
  `UnknownSymbol` after the charges of its node and of its byte;
- under `max_nodes = 0`, $2y$ and $y + 1$ fail with `ResourceLimit` naming
  `max_nodes` at the constant of their coefficient or of their constant,
  before $y$;
- $(x + y)^{-1}$ fails with `UnknownSymbol`, at $y$ in its base;
- $y / x = x^{-1} y$ fails with `NotPolynomial`, since its factors are
  sorted by their bases and $x^{-1}$ comes first, while $x / y = x y^{-1}$
  fails with `UnknownSymbol`;
- $x^{-1} + y$ fails with `UnknownSymbol`, since the symbol $y$ comes before
  the power $x^{-1}$ among the cores, while $y^2 + x^{-1}$ fails with
  `NotPolynomial`;
- under `max_exponent = 50`, $x^{100} z$ fails with `ResourceLimit` naming
  `max_exponent` at the power of its first factor, and $z + x^{100}$ with
  `UnknownSymbol`.

The errors of the expansion carry no span: a term has none.

### Conversion back to terms

`to_term(polynomial, context)` returns the canonical term of a polynomial of
$\mathbb{Q}[x]$, built only through the public constructors of the term core,
which check and charge every node and keep the term canonical. Each term
$c x^k$ of the polynomial, in increasing degree, is the number $c$ for
$k = 0$, the product of $c$ and the symbol $x$ for $k = 1$, and the product
of $c$ and the power $x^k$ for $k \ge 2$; the term of the polynomial is the
sum of these, so the zero polynomial is the number 0 and a polynomial of one
term is that term. The symbol is built once, with `Term::symbol`, when the
polynomial has a term of positive degree.

The term core displays a sum with its constant first and its monomials in the
term order, so the text of `to_term` of $x^2 - 1$ is `-1 + x^2`. Results are
compared with the answers of the vectors by their canonical terms, never by
text. A term of degree beyond the width of `i64` cannot occur, since every
admitted polynomial has its degree within it; the conversion reports one as
`Fault(Internal)`.

### Differentiation

`differentiate(term, context)` returns the derivative of a term by the
variable of the ring as a term: the expansion of the term, the
[derivative](#operations) of its polynomial and the conversion of the result
back to a term, in that order, each with its checks, charges and errors.

### Charges

Every step is charged to the context. The amounts depend only on the
operands, never on the limits or the remaining work, so the same operation
charges the same work under every limits that admit it. A failed charge ends
the operation with the request failure of the charge, and nothing that it
built is returned. As the
[architecture](../../architecture.md#coefficient-field-trait) asks, the shared
algorithms charge only for their own steps, the steps of their loops and the
step that builds their result, and every operation on a coefficient charges
for itself, as its coefficient ring states; an algorithm never charges on
behalf of a coefficient operation.

| Step | Charge |
| --- | --- |
| A new ring | 1, and 1 per byte of the variable name, after the name check |
| A polynomial that an operation returns, after its checks | 1 |
| A term negated, a step of a merge, a term appended, a term of a row, a term of a derivative | 1 |
| A row of a product | 1 |
| A bit of the exponent of a power, of a modular power or of the power of an element in evaluation, below its highest one | 1 |
| The copy with which a power $k \ge 1$ starts | 1 per term, then its result |
| The test of a divisor or a modulus for the zero polynomial, and the checks of the operands of a division | none |
| The inverse of a leading coefficient: once for a long division, for a monic form and at the end of an extended GCD | as the coefficient field charges it; over $\mathbb{Q}$ one unit, over $\mathbb F_p$ 32 |
| A step of long division | 1, the quotient coefficient $c u$, a product, and its zero test |
| A position of the subtraction of a shifted divisor | 1; for a term of the divisor, its product with the quotient coefficient and the zero test of the product, then its negation, or its difference with the term of the working remainder and the zero test of the difference |
| The copy of the dividend when a long division has no step | 1 per term |
| A term of a quotient, written after the last step | 1 |
| A term of a monic form, or of a polynomial scaled at the end of an extended GCD | 1, a product and its zero test |
| A round of the Euclidean or of the extended Euclidean algorithm | 1, then the operations of the round, each as itself |
| A term of an evaluated polynomial | 1, then the power, the product and the sum; the value is not charged as a result |
| The operations of the coefficient ring: `zero`, `one`, `from_integer`, `negate`, `add`, `subtract`, `multiply` and `zero_test` | as the coefficient ring charges them; over $\mathbb{Q}$ one unit each, except `multiply`, which charges the product of the machine words of its operands, one unit for coefficients of at most 64 bits, and the zero test nothing |
| The checks of a degree, an exponent, a depth or a storage cost, and `measure` of the coefficient ring | none |
| `same_parent` of two rings | the `same_parent` of the coefficient ring, then 1 per byte of the shorter of the two variable names, whatever the coefficient rings gave |
| `from_integer` of the ring | the `from_integer` of the coefficient ring and its zero test, then the result |
| `zero_test` and `measure` of the ring | none |
| The frame of a map coefficient by coefficient, on entry | 1 |
| A coefficient of a map, and the zero test of its image | as the map and the coefficient ring charge them |
| A term written by a map, recording the cost of its frame | 1 |
| The mark that a map restores, or the frame that it leaves | none |
| A node entered by the expansion, before its children | 1 |
| A symbol entered by the expansion | 1 more per byte of the shorter of its name and the variable name |
| A term of a polynomial that is converted back | 1, then the constructors of the term core |

So, over $\mathbb{Q}$: `zero` and a constant charge 1, `one` and `generator`
2, the negation of a polynomial of $n$ terms $2n + 1$; $(x + 1) + (x + 1)$
charges 5, two steps, two additions and the result; $(x + 1)(x + 1)$ charges
15, two rows, four terms of the rows with their products, the merge of the
second row, three steps and one addition, and the result; $(x + 1)^2$ charges
19, the copy 3, the bit 1 and the squaring 15; the derivative of
$x^2 + 2x + 1$ charges 8; and the expansion of `x + 1` charges 13. Drop is
not charged.

Over $\mathbb{Q}$, $x^2 \div (x - 1)$ charges 21: the inverse 1; two steps
of 8, each 1, the quotient coefficient 1 and two positions of 3 with a
product and a negation or a difference; the two terms of the quotient 2;
and the two results. The remainder alone charges 18. Over $\mathbb F_7$, the
division of $x^4 + 3x^3 + 2x + 1$ by $x^2 + 2x + 3$ charges 73: the inverse
32, three steps of 13, 12 and 11, the three terms of the quotient and the two
results. The monic form of $2x + 1$ charges 6;
$\gcd(2x^2 - 2, x^2 + 2x + 1)$ charges 40, two rounds of 14 and 20 and the
monic form 6; $x^5$ modulo $x^2 + 1$ charges 33, the remainder of $x$ 3 and
two bits of 15; the extended GCD of 0 and 0 charges 6 and that of $2x$ and
0 charges 11; and the value of $x^2 + 1$ at 2 charges 10: the zero 1, the
term 1 with 4, its step, the one, the product and the sum, and the term
$x^2$ with 5, its step, the bit with its square, the product and the sum.

`same_parent` of $\mathbb{Q}[x]$ and another $\mathbb{Q}[x]$, of
$\mathbb{Q}[x]$ and $\mathbb{Q}[y]$, and of $\mathbb F_5[x]$ and
$\mathbb F_7[x]$ charges 1 each, and of $\mathbb{Q}[ab]$ and
$\mathbb{Q}[abc]$, and of two rings $\mathbb{Q}[x][y]$, 2 each.
`from_integer` charges 2 in $\mathbb{Q}[x]$ for every integer, 3 in
$\mathbb F_7[x]$ for an integer of at most 64 bits, since its
`from_integer` divides by 7, and 3 in $\mathbb{Q}[x][y]$ for every
integer. Along the map of the integers into $\mathbb F_7$, the
map of $x^2 + 9$ into $\mathbb F_7[x]$ charges 8: 1 for the frame; for each
of the coefficients 9 and 1, 2 for its map and 1 for the cost of the frame;
and 1 for the result. That of $7x + 1$ charges 7, since the image 0 of 7
writes no term and records no cost. Along the reduction of the rationals
into $\mathbb F_7$, the map of $x + 1/7$ charges 3: 1 for the frame and 2
for the reduction of the denominator 7 of $1/7$, its first coefficient,
which ends it with `NotInDomain`.

### Traversal and stack

- **No native recursion.** The expansion is one loop over its stack. A frame
  holds owned terms, whose clones only increment a count, copied scalars, and
  the owned total of an open product or sum, never a borrowed reference; a
  register carries the polynomial of the last finished subterm to the frame
  that waits for it. The arithmetic, the algorithms over a coefficient field,
  evaluation, the conversion and the map coefficient by coefficient are
  loops over the terms of their operands, over the steps of a long division,
  the rounds of a GCD or the bits of an exponent, and no function
  of the component calls itself, directly or through another; a ring over a
  polynomial ring calls the operations of its coefficient ring, another
  instance, to the depth of the nesting of its type. The frame that
  the map enters is a frame of the context, which accounts for its image,
  not a frame of a stack.
- **Depth.** The stack holds one frame for each node whose children are
  being visited, and at most one more, so at most one more frame than the
  depth of the term, which the entry bounds by `max_depth`. The native stack
  use of the expansion does not grow with the depth of a term
  ([convention 15](../../conventions/public-api.md#15-depth)): a term of depth
  100,004 expands on a stack of 2 MiB. The totals on the stack are not
  retained against the limits, as the work lists of the term core are not;
  each was checked when it was built.

### Expansion and differentiation of a request

The operations `expand` and `diff` of the
[command entry](../command/contract.md#the-dispatch-table) expand the input
of a request as a polynomial in the variable of the request and return it,
or its derivative by the variable, as a term. The signature of each reads no
role of the operand table: it reads `input`, which is required, with the
start symbol `input`, and the typed field `variable`. Each returns
`Answer::Term` and has been an operation since `v0.1.0`.

1. **The variable**, step 5 of the order of a request, is checked by
   `PolynomialRing::new` with the rule of symbol names of the term core before
   the input is read: a name that is not an ASCII letter or `_` followed by
   ASCII letters, digits and `_`, the empty name included, fails with
   `Fault(Syntax)`, and a name kept for a constant or for no term, `pi`, `i` or
   `undefined`, with `Fault(Unsupported)`, both without a span, without a cause
   frame and before any charge. Then the ring $\mathbb{Q}[x]$ of the variable
   charges one unit and one per byte of the name. Names are case-sensitive, so
   `X` is not the variable `x`.
2. **Reading.** The entry reads `input` with `parse`; an error of the parser
   fails the operation with that error, with its span into the input and the
   entry frame of the index 0.
3. **`expand`** expands the term in the ring and converts the polynomial back
   to a term with the same ring; the result is the canonical term of the
   polynomial. **`diff`** calls `differentiate`: the expansion, the
   derivative by the variable and the conversion back to a term; the result
   is the canonical term of the derivative. Both fail as the
   [expansion](#expansion) states, in its order of failures:
   `Fault(UnknownSymbol)` for a symbol other than the variable,
   `Fault(NotPolynomial)` for a negative power, and the limits of the degree
   and of the storage of every polynomial; all without a span and with the
   entry frame of the index 0.

The result is `Settled::Value` of `Answer::Term`; neither operation ends in
a state, except in that of a call of a user function
[in its input](../session/contract.md#calls-in-operands).

### Parents and elements

`expand` and `diff` build their ring from the variable of the request and
convert the polynomial that the ring returns back to a term with that same
ring, before the operation returns; no polynomial outlives its operation,
and the outcome of either holds terms only. So neither stores a parent
together with an element, and no check of parents applies to them. The value
model has a value that stores such a pair, `ErasedPolynomial`, and checks it
as [the receiver rule](#the-two-types-and-the-receiver-rule) states.

## Requirements

The identifiers `FLD-R` are those of the coefficient fields of the earlier
implementation of the casξ computer algebra system, and each such entry states
the part of the requirement that applies to the polynomials. The other
requirements of the component have no identifier there: the component numbers
them `POL-R01` to `POL-R15`, each with a name of what it states. No identifier
is ever renumbered or reused. Each entry states the requirement as kalyx
implements it, and the tests that are its evidence. [FLD-R08](#fld-r08),
[FLD-R09](#fld-r09) and [POL-R12](#pol-r12) to [POL-R14](#pol-r14) state the
shared algorithms over a coefficient field and evaluation. The Lean
specification states
every requirement, as
[requirements and statements](#requirements-and-statements) lists.
[FLD-R05](#fld-r05) states the comparison of the parents and the pair check
for the polynomial rings, but no value of the component stores a parent
together with an element, as
[the two types](#the-two-types-and-the-receiver-rule) state, so no pair
check applies inside the component. Tests are in
`tests/polynomials.rs` unless the entry names `src/polynomial/tests.rs`,
`tests/polynomial_properties.rs`, `tests/polynomial_algorithms.rs`,
`tests/coefficient.rs`,
`src/term/tests.rs`, `tests/command.rs` or a documentation test in
`src/polynomial.rs` or `src/polynomial/ring.rs`.

### FLD-R01

**Canonical forms.** The stored form of a polynomial is canonical: the degrees
are strictly increasing, no stored coefficient is zero, the zero polynomial
has no term, and the last degree is the degree of the polynomial, whose
coefficient is the leading coefficient. Every polynomial that a method returns
has this form, so over $\mathbb{Q}$ two polynomials are equal exactly when
their degrees and coefficients are.

- **Implemented here.** `PolynomialTerms` in `src/polynomial/terms.rs`, whose
  only writer appends a term above the last degree, and the zero tests of
  `src/polynomial/arithmetic.rs`.
- **Evidence.** Positive: `terms_expand_into_their_polynomials`. Negative:
  `coefficients_that_cancel_leave_no_term`, whose results an implementation
  that kept a zero coefficient, or did not drop a cancelled one, gets wrong.
  Also `polynomials_are_opaque_and_their_debug_view_is_shallow`,
  `powers_agree_with_repeated_products`, and in `src/polynomial/tests.rs`
  `a_term_not_above_the_last_degree_is_an_internal_fault`.

### FLD-R03

**Integer powers.** $a^0 = 1$ for every polynomial $a$, including
$0^0 = 1$, and $0^k = 0$ for $k \ge 1$. An exponent above `max_exponent`, or
a degree $k \deg a$ above it, fails with `ResourceLimit` naming it, before any
charge, and the result is checked as every result is.

- **Implemented here.** `power` in `src/polynomial/arithmetic.rs`.
- **Evidence.** Positive: `powers_agree_with_repeated_products`. Negative:
  `the_degree_is_checked_against_max_exponent_before_the_work`, with the
  exponent and the degree beyond the limit and nothing charged.

### FLD-R04

**Zero tests.** The operations rely on the zero test of the coefficient ring
to drop every term whose coefficient is zero, so they take only a coefficient
ring whose zero test always decides: `Undecided = Infallible`, as for
$\mathbb{Q}$.

- **Implemented here.** The bounds of the operations in `src/polynomial.rs`
  and `is_zero` in `src/polynomial/arithmetic.rs`.
- **Evidence.** Positive: `coefficients_that_cancel_leave_no_term`, and
  `residue_ring_polynomials_satisfy_the_ring_laws` in
  `tests/polynomial_properties.rs`, whose products of nonzero coefficients over
  $\mathbb{Z}/4$, $\mathbb{Z}/6$ and $\mathbb{Z}/12$ are zero and leave no
  term. Negative: the `compile_fail` documentation test of `zero`, which fails
  to call an operation for every `K: CoefficientRing` (`E0599`).

### FLD-R12

**Accounting under the request context.** The effect of every operation on
the context is a sequence of charges that stops at the first failure; the
amounts depend only on the operands, as [charges](#charges) state; an
operation that succeeds with work $w$ succeeds with the same result and work
under every budget of at least $w$, and fails with `ResourceLimit` naming
`max_work` under every smaller budget. Every result passes the checks of
[limits](#limits).

- **Implemented here.** Every charge of the component.
- **Evidence.** Positive:
  `operations_charge_the_amounts_of_the_charge_table` and
  `the_expansion_charges_its_nodes_and_the_operations_of_the_ring`.
  Negative: `every_operation_is_charged_step_by_step`, under every budget
  below the work of each operation and under wider limits. Also
  `a_cancelled_request_ends_an_operation_at_its_first_charge` and
  `products_take_their_rows_from_the_operand_with_fewer_terms`; for the
  algorithms over a coefficient field,
  `division_subtracts_each_shifted_multiple_in_one_loop`, which pins the work
  of a division, and `division_by_the_zero_polynomial_fails_without_a_charge`;
  and in `tests/coefficient.rs`
  `polynomial_rings_are_charged_exactly_and_roll_back` and
  `polynomial_rings_are_cancelled_at_every_charge_point`, which run the
  remainder alone, the monic form, the extended GCD and evaluation under the
  work and cancellation checks of the property-testing tool. For division
  with remainder, the GCD and the map coefficient by coefficient, on
  representative inputs,
  `representative_polynomial_algorithms_succeed_at_exact_limits_and_fail_one_below`
  and `cancellation_at_every_charge_point_of_polynomial_algorithms`, and on
  random ones `seeded_random_polynomial_algorithms_do_not_panic`
  ([testing obligation 15](#testing-obligations)).

### POL-R01

**The ring and its variable.** A ring holds its coefficient ring and a
variable that follows the rule of symbol names; a reserved or malformed name
fails as `Term::symbol` fails, and charges nothing.

- **Implemented here.** `PolynomialRing::new` in `src/polynomial.rs`, with
  `check_name` of the term core.
- **Evidence.** `the_variable_follows_the_rule_of_symbol_names`.

### POL-R02

**The variable of a request.** The variable of `expand` and `diff` follows the
rule of symbol names and is checked before the input; `eval` does not read it.

- **Implemented here.** `ring` and `variable_error` in
  `src/command/dispatch.rs`.
- **Evidence.** `the_variable_of_expand_and_diff_follows_the_rule_of_symbol_names`,
  `names_are_case_sensitive` and
  `the_charge_of_the_variable_fails_as_a_resource_limit`, in
  `tests/command.rs`.

### POL-R03

**Limits of the degree and of the number of terms.** Every result and every
partial sum of a product is checked against `max_exponent` and, through its
storage cost, against `max_nodes` and `max_storage_bytes`, as
[limits](#limits) and [storage cost](#storage-cost) state; a polynomial is
checked against the receiving context.

- **Implemented here.** `check` and `check_degree` in
  `src/polynomial/terms.rs`, and the degree checks of products and powers in
  `src/polynomial/arithmetic.rs`.
- **Evidence.** The degree:
  `the_degree_is_checked_against_max_exponent_before_the_work`, a negative
  case with `(x^100 + 1)*(x^100 - 1)` under `max_exponent = 150`. The number
  of terms: `the_number_of_terms_is_bounded_through_the_storage_cost`, a
  negative case with $1 + x + \dots + x^9$ under `max_nodes = 40`, and the
  bytes, the reserved temporaries and a partial sum of a product. A partial
  sum above every row and the product:
  `a_product_fails_at_a_partial_sum_above_every_row_and_the_product`, with
  $(1 + x + x^2)(1 - x^2 + x^4)$ under `max_nodes = 28`. A product with zero:
  `a_product_with_zero_is_checked_as_every_result`. Also
  `the_storage_formula_of_polynomials`,
  `polynomials_are_checked_against_the_receiving_limits`, and in
  `src/polynomial/tests.rs` `the_measure_is_the_storage_formula`,
  `a_measure_beyond_u64_max_exceeds_every_limit` and
  `degrees_are_bounded_by_the_width_of_i64`.

### POL-R04

**Expansion of terms.** A term expands into its polynomial in the variable as
[expansion](#expansion) states: numbers, the variable, sums, products and
nonnegative powers; coefficients that cancel leave no term; another symbol
fails with `UnknownSymbol`, and a negative power whose base holds the variable,
the witnesses included, with `NotPolynomial`. A named constant, which the term
core builds, and the conditions that it plans for release 0.2 fail with
`NotPolynomial`, as a call does.

- **Implemented here.** `src/polynomial/expansion.rs`.
- **Evidence.** Positive: `terms_expand_into_their_polynomials`. Negative:
  `negative_powers_whose_base_holds_the_variable_are_not_polynomials` and
  `rational_function_1_and_unknown_symbol_1_fail_with_their_faults`, the two
  cases of the vectors converted from the profiles fixture of the earlier
  implementation; and `constants_are_not_polynomials`.

### POL-R05

**Order of failures.** A term with more than one failure fails with the first
in the [order of failures](#expansion).

- **Implemented here.** The loop of `src/polynomial/expansion.rs`, which
  enters each node before its children and charges it on entry, and the
  check of the depth before the loop.
- **Evidence.** `failures_come_in_the_order_of_the_visit`, and in
  `src/term/tests.rs` `the_expansion_into_polynomials_rejects_a_call`, which
  builds a registered call with the call constructor and a formal call,
  which only the tests of the term core can build.

### POL-R06

**Conversion back to terms.** A polynomial converts into its canonical term
through the constructors of the term core, which expands back into the same
polynomial under limits that admit the polynomial and the depth of its term.

- **Implemented here.** `src/polynomial/conversion.rs`.
- **Evidence.** `polynomials_convert_back_to_canonical_terms`, and in
  `src/polynomial/tests.rs`
  `a_degree_beyond_the_width_of_i64_is_an_internal_fault`.

### POL-R07

**Differentiation.** The derivative by the variable, of a polynomial and of a
term.

- **Implemented here.** `derivative` in `src/polynomial/arithmetic.rs` and
  `differentiate` in `src/polynomial.rs`.
- **Evidence.** `the_derivative_is_taken_by_the_variable`, and the
  derivatives of the answer vectors. Also `the_derivative_follows_leibniz`
  in `tests/polynomial_algorithms.rs`, over $\mathbb{Q}$ and five prime
  fields, and `the_polynomial_fixtures_agree_at_the_library_level`, with the
  derivatives of `tests/fixtures/coefficients.tsv`.

### POL-R08

**The answer vectors.** The 27 cases of `vectors/r02.tsv` whose operation is
`expand` or `diff` pass as host tests: the 21 expansions, 18 with an answer
and three errors, one each of `NotPolynomial`, `UnknownSymbol` and
`ResourceLimit`, and the 6 derivatives. Each runs as one request under its
limits: the input is parsed, the ring of its variable is built, and the input
is expanded and converted back, or differentiated; the result is compared with
the parsed answer through `Term::equals`, and an error by its kind and, for
`ResourceLimit`, by the field that the limits column sets.

- **Implemented here.** The whole component, with the parser and the term
  core.
- **Evidence.** `the_expand_and_diff_vectors_of_r02`.

### POL-R09

**Deep terms on a small stack.** Terms of any depth that `max_depth` admits
are expanded and differentiated with a native stack that does not grow with
their depth, and a deeper term is rejected at the entry.

- **Implemented here.** The loop and the entry check of
  `src/polynomial/expansion.rs`.
- **Evidence.** `depth_100000_chains_expand_and_differentiate_on_a_2_mib_stack`
  and `the_entry_rejects_a_term_deeper_than_max_depth`.

### POL-R10

**One shared implementation.** The arithmetic, the derivative and
evaluation exist once, generic over the coefficient ring, and division with
remainder, the remainder alone, the monic form, the GCDs and modular powers
once, generic over the coefficient field, all reaching the coefficients only
through the coefficient-field traits: their element operations, the zero
test, `measure` for the cost of a coefficient and, over a field, `inverse`.
No coefficient field has an algorithm of its own. No operation places a
bound on the elements beyond the traits; the only bounds beyond
`CoefficientRing` are the reason type `Infallible` of the zero test and, for
the algorithms over a coefficient field, `CoefficientField`. The polynomials
of every coefficient ring have the one type `Polynomial<K>`, and later
coefficient rings use it, not a type of their own.

- **Implemented here.** `src/polynomial/arithmetic.rs`,
  `src/polynomial/division.rs`, `src/polynomial/evaluation.rs` and the
  writer of the terms in `src/polynomial/terms.rs`.
- **Evidence.** `the_shared_algorithms_are_generic_over_the_coefficient_trait`,
  whose helpers are generic over every coefficient ring whose zero test
  decides, with no bound on the elements, and are instantiated with
  $\mathbb{Q}$; the generic helpers of `tests/polynomial_properties.rs`,
  instantiated with $\mathbb{Q}$ and with residue rings $\mathbb{Z}/n$,
  which compare coefficients only by `subtract` and `zero_test` of the
  coefficient ring; and
  `shared_algorithms_reach_coefficients_only_through_the_trait` in
  `tests/polynomial_algorithms.rs`, whose generic helpers run the
  derivative and evaluation, and modular powers, division with remainder
  and the GCDs, over $\mathbb{Q}$ and over $\mathbb F_7$. Negative: the
  `compile_fail` documentation tests of
  `divide_with_remainder`, which fails to divide in a ring over the
  integers, and of `power_mod`, which fails to name a modular power of a
  prime field (`E0599`).

### POL-R11

**Arithmetic against an independent reference.** Products are commutative and
associative, the product distributes over the sum, and the derivative is
linear and follows the product rule; the binomial powers $(x + 1)^n$ have the
binomial coefficients.

- **Implemented here.** `src/polynomial/arithmetic.rs`.
- **Evidence.** The property tests of
  [testing obligation 5](#testing-obligations) in
  `tests/polynomial_properties.rs`, and
  `the_polynomial_fixtures_agree_at_the_library_level`, with the expansions
  of `tests/fixtures/coefficients.tsv`.

### FLD-R08

**Univariate division with remainder.** Over a coefficient field, the
division of $a$ by $b$ fails with `DivisionByZero` when
$b$ is the zero polynomial, and otherwise returns the quotient $q$ and the
remainder $r$, both canonical, with $a = q b + r$ and $\deg r \lt \deg b$, two
conditions that determine them uniquely. The remainder alone is the same $r$,
and fails with `DivisionByZero` for the zero polynomial too. Like the
operations of [POL-R10](#pol-r10), the division exists once, for every
coefficient field, $\mathbb{Q}$, $\mathbb F_p$ and the number fields among
them, and reaches the coefficients only through the coefficient-field trait.
The checks and the charges of the division under the request context, which
[limits](#limits), [operations](#operations) and [charges](#charges) state,
and the division of multivariate polynomials are not part of this entry.

- **Implemented here.** `divide_with_remainder` and `remainder` in
  `src/polynomial/division.rs`, with `PolynomialDivision` in
  `src/polynomial/results.rs`.
- **Evidence.** Positive:
  `division_with_remainder_satisfies_its_identity_and_degree_bound` in
  `tests/polynomial_algorithms.rs`, over $\mathbb{Q}$ and five prime fields,
  and `the_polynomial_fixtures_agree_at_the_library_level`, with the 320
  divisions of `tests/fixtures/polynomial_algorithms.tsv`. Negative:
  `division_by_the_zero_polynomial_fails_without_a_charge`;
  `division_subtracts_each_shifted_multiple_in_one_loop`, whose work a
  division that forms a product and then a difference exceeds; and in
  `src/polynomial/tests.rs`
  `sparse_division_across_two_to_the_thirty_two_allocates_by_terms` and
  `prime_field_division_by_more_than_two_to_the_thirty_two_coefficients_does_not_panic`.
  Also `monic_forms_and_gcd_conventions_hold` in
  `tests/polynomial_algorithms.rs`, whose remainders alone are those of the
  division.

### FLD-R09

**Monic GCDs.** For the polynomials of one variable over a coefficient
field: the GCD of the Euclidean algorithm is monic, with
leading coefficient 1, unless both inputs are zero; $\gcd(0, 0) = 0$,
$\gcd(p, 0)$ is the monic form of $p$, which is $p$ multiplied by the inverse
of its leading coefficient, and the GCD with a nonzero constant is 1. The GCD
divides both inputs and is divisible by every common divisor, and these
conditions determine it uniquely; two inputs are coprime exactly when their
GCD is 1. The multivariate GCD, the checks and the charges under the request
context, and the multimodular GCD over $\mathbb{Q}$, which these conditions
determine as well, are not part of this entry. `monic` and `gcd` do not
follow [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
the monic form of the zero polynomial and the normalization of the GCD are
stated only in their documentation, and their results do not name them.

- **Implemented here.** `monic` and `gcd` in `src/polynomial/division.rs`.
- **Evidence.** Positive: `greatest_common_divisors_are_monic_and_satisfy_bezout`
  in `tests/polynomial_algorithms.rs`, over $\mathbb{Q}$ and five prime
  fields, and `the_polynomial_fixtures_agree_at_the_library_level`, with the
  320 monic GCDs of `tests/fixtures/polynomial_algorithms.tsv`. Negative:
  `monic_forms_and_gcd_conventions_hold` in `tests/polynomial_algorithms.rs`,
  with the zero polynomial, constants, symmetry, divisibility and
  $\gcd(a c, b c)$.

### POL-R12

**Extended GCD.** Over a coefficient field, the
extended Euclidean algorithm returns cofactors $s$ and $t$ and the GCD $g$ of
[FLD-R09](#fld-r09) with $s a + t b = g$, and the cofactors are those of
lowest degree:

- when $b$ is zero, $t = 0$, and $s = 0$ too when $a$ is zero, so the extended
  GCD of $0$ and $0$ is $(0, 0, 0)$ and that of $2x$ and $0$ is $(1/2, 0, x)$;
- when $b$ is a nonzero constant multiple of $g$, $s = 0$, whatever $a$ is, so
  the extended GCD of $x^2 - 1$ and $x - 1$ is $(0, 1, x - 1)$ and that of
  $2x + 2$ and $x + 1$ is $(0, 1, x + 1)$;
- when $a$ is a nonzero constant multiple of $g$ and $b$ is not, $t = 0$, so
  the extended GCD of $x + 1$ and $x^2 - 1$ is $(1, 0, x + 1)$;
- otherwise, $\deg s \lt \deg b - \deg g$ and $\deg t \lt \deg a - \deg g$.

In the first three cases $s a + t b = g$ determines the other cofactor, and in
the last the bound on $\deg s$ determines both, so the extended GCD is unique.
A variant that returns one cofactor only, the charges of the cofactors and the
operation `gcdex` of the command entry are not part of this entry.
`extended_gcd` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
the choice of the cofactors is stated only in its documentation, and its
result does not name it.

- **Implemented here.** `extended_gcd` in `src/polynomial/division.rs`, with
  `PolynomialBezout` in `src/polynomial/results.rs`.
- **Evidence.** `greatest_common_divisors_are_monic_and_satisfy_bezout` in
  `tests/polynomial_algorithms.rs`, over $\mathbb{Q}$ and five prime
  fields, with $s a + t b = g$, the GCD of `gcd` and the degrees of the
  cofactors in the four cases above, $(0, 0)$ among the operands; and the
  documentation test of `extended_gcd`, with $x^2 - 1$ and $x - 1$.

### POL-R13

**Modular powers.** Over a coefficient field, the
power of $a$ to the exponent $k \ge 0$ modulo $m$ fails with `DivisionByZero`
when $m$ is the zero polynomial, and is otherwise the remainder of $a^k$ by
$m$ of [FLD-R08](#fld-r08), canonical and of degree below $\deg m$. For
$k = 0$ it is the remainder of 1, so every modular power modulo a nonzero
constant is the zero polynomial. The order of the squarings affects only the
charges; the limits of the exponent and the charges are not part of this
entry. `power_mod` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
it states $a^0$ only in its documentation, and its result does not name it.

- **Implemented here.** `power_mod` in `src/polynomial/division.rs`, the
  one modular power of polynomials in the library; the prime fields have
  none of their own.
- **Evidence.** Positive: `powers_agree_with_repeated_products` in
  `tests/polynomial_algorithms.rs`, over $\mathbb{Q}$ and five prime
  fields. Negative: `division_by_the_zero_polynomial_fails_without_a_charge`,
  with the zero modulus, and the `compile_fail` documentation test of
  `power_mod`, which fails to name a modular power of a prime field
  (`E0599`).

### POL-R14

**Evaluation.** Over a coefficient ring, the value of
the polynomial $\sum_i c_i x^{d_i}$ at an element $c$ is $\sum_i c_i c^{d_i}$,
formed by the operations of the coefficient ring, with $c^0 = 1$, also for
$c = 0$. Evaluation at a point is a ring homomorphism: the value of a sum is
the sum of the values, the value of a product is the product of the values,
and the value of the polynomial 1 is 1. Evaluation at a polynomial, which is
composition, evaluation through a map into another ring, and the charges are
not part of this entry. `evaluate` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
it states $c^0 = 1$ for $c = 0$ only in its documentation, and its result
does not name it.

- **Implemented here.** `evaluate` in `src/polynomial/evaluation.rs`.
- **Evidence.** `evaluation_is_a_ring_homomorphism` and
  `evaluation_agrees_with_the_coefficient_model`, the latter against the
  coefficient model of the property-testing tool, both in
  `tests/polynomial_algorithms.rs` over $\mathbb{Q}$ and five prime fields.

### FLD-R11

**Homomorphisms.** A polynomial is mapped along a map of coefficients, each
edge of the homomorphism graph of the
[exact numbers](../numbers/contract.md#fld-r11), coefficient by coefficient.
When every coefficient lies in the domain of the map, the result is the
polynomial of the images, without the terms whose image is zero; otherwise it
is the result state `notInDomain`, which is not an error. Where it is defined,
the map of polynomials preserves sums and products, and a total map gives the
exact image of every polynomial. The map of an element is that of
[FLD-R11](../numbers/contract.md#fld-r11) of the exact numbers; the checks and
the charges under the request context, which
[maps coefficient by coefficient](#maps-coefficient-by-coefficient) and
[charges](#charges) state, and the maps of multivariate polynomials are not
part of this entry.

- **Implemented here.** `PolynomialRing::map` in `src/polynomial.rs` and
  `src/polynomial/maps.rs`, with `Context::mark` and `Context::restore`.
- **Evidence.** Positive: `coefficient_maps_extend_to_polynomials`, along
  the four maps of the exact numbers, whose images keep sums and products.
  Negative: the same test, with a coefficient outside the domain in the
  first, a middle and the last place, and in `src/polynomial/tests.rs`
  `a_map_stopped_outside_its_domain_restores_the_entry_mark`. Also, in
  `tests/coefficient.rs`, `polynomial_rings_are_charged_exactly_and_roll_back`
  and `polynomial_rings_are_cancelled_at_every_charge_point`; and, for the
  maps of a polynomial from $\mathbb{Q}$ into $\mathbb F_7$, one to its image
  and one that ends outside its domain after it has written two terms,
  `representative_polynomial_algorithms_succeed_at_exact_limits_and_fail_one_below`,
  `cancellation_at_every_charge_point_of_polynomial_algorithms` and
  `seeded_random_polynomial_algorithms_do_not_panic`
  ([testing obligation 15](#testing-obligations)).

### POL-R15

**The polynomial ring as a coefficient ring.** `PolynomialRing<K>`
implements the trait `CoefficientRing` of the [exact
numbers](../numbers/contract.md#the-coefficient-field-trait), with
`Polynomial<K>` as its elements and the reason `Infallible` of an undecided zero
test, over every coefficient ring $K$ whose zero test always decides; so a
polynomial ring is the coefficient ring of another polynomial ring, as
$\mathbb{Q}[x]$ is that of $\mathbb{Q}[x][y]$. `zero`, `one` and `from_integer`
are the operations `zero`, `one` and `constant` of the ring, the last on the
`from_integer` of $K$, and give the polynomials $0$, $1$ and $n \cdot 1$ of
degree at most 0; `negate`, `add`, `subtract` and `multiply` are the
[operations](#operations) of the ring; all with their checks: the methods and
the operations are one implementation. Over a coefficient ring that is exact,
the methods are exact: on canonical polynomials they return the canonical
polynomials that denote the results in the polynomials of Mathlib over the
interpretation of the coefficients, so they satisfy the ring laws of the trait,
and the zero test answers zero exactly for the zero polynomial. `measure` is the
[storage cost](#storage-cost) of the polynomials, with the `measure` of $K$ for
each coefficient; it reads no limits and cannot fail, and the checks of every
result read the same cost. A polynomial ring is a ring and not a field: $x$ is
not a unit, and the ring implements neither `CoefficientField` nor exact
division nor the inverse of a unit. The charges of the methods, which
[charges](#charges) states, are not part of this entry.

- **Implemented here.** `src/polynomial/ring.rs`, whose methods call the
  shared algorithms of `src/polynomial/arithmetic.rs` that the operations
  call, with the seal of the trait in `src/coefficient.rs`.
- **Evidence.** Positive:
  `polynomial_rings_satisfy_the_ring_axioms_under_the_tool` in
  `tests/coefficient.rs`, `polynomial_rings_measure_by_the_storage_formula`
  and `polynomial_rings_charge_their_trait_methods_as_the_contract_states`,
  with a product in $\mathbb{Q}[x][y]$ whose coefficient cancels in
  $\mathbb{Q}[x]$. Negative: the
  `compile_fail` documentation test in `src/polynomial/ring.rs`, which fails
  to pass a polynomial ring where a `CoefficientField` is required
  (`E0277`). Also, in `tests/coefficient.rs`,
  `polynomial_rings_are_charged_exactly_and_roll_back` and
  `polynomial_rings_are_cancelled_at_every_charge_point`.

### FLD-R05

**Parents of the polynomial rings.** The part of
[FLD-R05](../numbers/contract.md#fld-r05) of the exact numbers that applies to
the polynomial ring as a coefficient ring: `same_parent` of two polynomial
rings is `true` exactly when their coefficient rings are the same parent, by
the `same_parent` of the coefficient ring, and their variables have the same
name. The pair check of the coefficient fields then fails with
`VariableMismatch` for the sum, the difference and the product of two
polynomials of different rings, whatever the polynomials, and only for those.
No value of the component stores a parent together with an element
([parents and elements](#parents-and-elements)), so the pair check does not
apply inside the component. How the implementation compares the
names of the variables, and what `same_parent` charges, which [the
polynomial ring as a coefficient
ring](#the-polynomial-ring-as-a-coefficient-ring) and [charges](#charges)
state, are not part of this entry.

- **Implemented here.** `same_parent` in `src/polynomial/ring.rs`, with the
  comparison of names of `src/polynomial/expansion.rs`.
- **Evidence.** Positive:
  `polynomial_rings_compare_their_coefficient_rings_and_variables`, with
  rings built apart that are the same parent. Negative: the same test, with
  rings whose variables, whose coefficient rings or whose inner variables
  differ.

### FLD-R20

**Identity of the polynomial rings.** The part of
[FLD-R20](../numbers/contract.md#fld-r20) of the exact numbers that applies to
the polynomial ring as a coefficient ring: a polynomial ring is determined by
its defining data, the parent of its coefficient ring and the name of its
variable, and not up to isomorphism. So $\mathbb{Q}[x]$ and $\mathbb{Q}[y]$
are different parents, as are $\mathbb F_5[x]$ and $\mathbb F_7[x]$, and
$\mathbb{Q}[x][y]$ and $\mathbb{Q}[z][y]$; where the coefficient ring compares
its parents by their defining data, so does the polynomial ring. The maps of
polynomials are those of [FLD-R11](#fld-r11).

- **Implemented here.** `same_parent` in `src/polynomial/ring.rs`.
- **Evidence.** Positive:
  `polynomial_rings_compare_their_coefficient_rings_and_variables`, with
  rings of the same defining data built apart. Negative: the same test, with
  $\mathbb{Q}[x]$ and $\mathbb{Q}[y]$, $\mathbb F_5[x]$ and
  $\mathbb F_7[x]$, and $\mathbb{Q}[x][y]$ and $\mathbb{Q}[z][y]$.

### Requirements and statements

The Lean specification in
[`verification/Kalyx/Spec/Polynomials/`](../../../verification/Kalyx/Spec/Polynomials)
states the requirements above, written from them and from the design rules of
the architecture, not from the code: the representation with its one writer,
the storage cost and the checks of the limits, the ring operations and the
derivative, the shared algorithms over a coefficient field, evaluation, the
maps of polynomials coefficient by coefficient, the polynomial ring as a
coefficient ring, and over $\mathbb{Q}$ the ring
of a variable, the expansion of a term, the conversion back to terms,
differentiation and the operations `expand` and `diff` of a request. Its
polynomials and algorithms are computable definitions over the coefficient
rings and fields of the
[specification of the exact numbers](../numbers/contract.md#requirements-and-statements),
and its terms are those of the
[specification of the term core](../terms/contract.md#requirements-and-statements);
it imports both and restates neither. The limits that its checks read,
`max_exponent`, `max_nodes`, `max_storage_bytes` and `max_depth`, are explicit
parameters, and a result is a value, a fault or `ResourceLimit`. The meaning
of a polynomial is its interpretation in the polynomials of Mathlib over the
interpretation of its coefficients; the meaning of a term, as the term core
states it, is compared with the value of a polynomial of $\mathbb{Q}[x]$ at
the value of the variable.

The properties hold for every coefficient ring of the specification of the
exact numbers whose ring laws hold and whose zero test is exact under its
interpretation, the value of evaluation already when its ring laws hold; and
those of the shared algorithms over a coefficient field, [FLD-R08](#fld-r08),
[FLD-R09](#fld-r09), [POL-R12](#pol-r12) and [POL-R13](#pol-r13), for every
coefficient field whose interpretation is a field and whose field laws hold as
well, as for $\mathbb{Q}$, $\mathbb F_p$ and the number fields. These four
and [POL-R14](#pol-r14), evaluation, are stated for the outcome of the
domain layer of the shared algorithms only: the checks of the operands of a
division on entry, the checks of the polynomials that the algorithms form
and of their results, and their charges are not stated, and the operations
of a ring that the statement of [FLD-R12](#fld-r12) names do not include
them.
[FLD-R12](#fld-r12) is stated for the limits that the checks read: under every
limits, an operation of a ring returns its canonical result or fails with
`ResourceLimit` naming one of them, and its examples show the same result
under wider limits and the limit that a narrower one names; the charges,
`max_work`, cancellation and the deadline are not stated. [POL-R03](#pol-r03)
is stated for the degree and the storage cost of every result and partial sum,
without the open frames and the reserved temporaries of the context and
without the saturation at `u64::MAX`; [POL-R05](#pol-r05) for the failures of
the walk and the checks, not for the charges; and [POL-R09](#pol-r09) for the
check of the depth at the entry, not for the native stack. The expansion keeps
the meaning of a term under every interpretation of its calls, conditions and
constants, and the conversion back to terms under every total order of the
term core and every lawful interpretation, the parameters of the statements
about the term core.

[POL-R15](#pol-r15), [FLD-R05](#fld-r05) and [FLD-R20](#fld-r20) are stated
for the methods of the trait that the polynomial ring implements, as the
specification of the exact numbers states its methods: the outcome of the
domain layer of each, without the request context. Over every coefficient
ring whose ring laws hold and whose zero test is exact, the methods are exact
under the interpretation of the polynomials in the polynomials of Mathlib;
under every limits, the operations of a ring are the methods with the checks
of the polynomials; two rings are the same parent exactly when their
coefficient rings are, by the `same_parent` of the coefficient ring, and
their variables have the same name; and `measure` is the storage cost. The
charges of the methods and of `same_parent` are not stated. The operations of
a ring take the outcome of the domain layer of each method of its coefficient
ring: so where a polynomial ring is the coefficient ring, as $\mathbb{Q}[x]$
is that of $\mathbb{Q}[x][y]$, the checks that its methods make on each
coefficient, of the degree and of the storage cost, are not stated, as the bit
checks of the coefficient operations of $\mathbb{Q}$ are not.

The propositions of
[`verification/Kalyx/Statements/Polynomials.lean`](../../../verification/Kalyx/Statements/Polynomials.lean)
are its registered statements: twelve properties, and a positive and a
negative example of each requirement, which fix the default limits and the
sample order of terms unless they name others; [FLD-R05](#fld-r05) and
[FLD-R20](#fld-r20) share theirs. `verification/statements.json` registers
them with the theorems of the modules in
[`verification/Kalyx/Proofs/Polynomials/`](../../../verification/Kalyx/Proofs/Polynomials)
and records the state of each.
[`verification/Kalyx/SpecTests/Polynomials.lean`](../../../verification/Kalyx/SpecTests/Polynomials.lean)
replays through the specification, with `#guard`, the 27 cases of
[POL-R08](#pol-r08) in [`vectors/r02.tsv`](../../../vectors/r02.tsv) and 20
vectors of [`vectors/cli_cases.tsv`](../../../vectors/cli_cases.tsv) and
[`vectors/library.tsv`](../../../vectors/library.tsv) whose answers the
polynomials decide: their operations `expand` and `diff`, and `divrem`, `gcd`
and `gcdex` through the shared algorithms over $\mathbb{Q}$ on the expansions
of their operands.

| Requirement | Properties | Positive example | Negative example |
| --- | --- | --- | --- |
| [FLD-R01](#fld-r01) | `RingOperationsAreExact` | `SumsKeepOneTermOrNone` | `NonCanonicalTermLists` |
| [FLD-R03](#fld-r03) | `RingOperationsAreExact` | `PowersOfZeroAndOfABinomial` | `PowersCheckTheExponentFirst` |
| [FLD-R04](#fld-r04) | `RingOperationsAreExact` | `BinomialCoefficientsVanishModuloSeven` | `ZeroDivisorsLeaveNoTerm` |
| [FLD-R12](#fld-r12) | None | `PowersAgreeUnderWiderLimits` | `ExceededLimitsNameTheirField` |
| [POL-R01](#pol-r01) | None | `RingOfAVariableName` | `ReservedAndMalformedVariables` |
| [POL-R02](#pol-r02) | None | `DerivativeByANamedVariable` | `TheVariableIsCheckedBeforeTheInput` |
| [POL-R03](#pol-r03) | None | `StorageOfASparsePolynomial` | `NodesBoundTermsAndPartialSums` |
| [POL-R04](#pol-r04) | `ExpansionKeepsMeanings` | `TermsExpandIntoPolynomials` | `ForeignSymbolsAndNegativePowersFail` |
| [POL-R05](#pol-r05) | None | `FailuresFollowTheWalk` | `OnlyTheFirstFailureIsReported` |
| [POL-R06](#pol-r06) | `ExpansionKeepsMeanings` | `PolynomialsConvertBackToTerms` | `ConversionBuildsCanonicalTerms` |
| [POL-R07](#pol-r07) | `DerivativeFollowsTheProductRule` | `DerivativesOfPolynomialsAndTerms` | `DerivativesThatVanishOrFail` |
| [POL-R08](#pol-r08) | None | `BinomialVectorExpands` | `DegreeLimitVectorFails` |
| [POL-R09](#pol-r09) | None | `TermsWithinTheDepthExpand` | `DeeperTermsFailAtTheEntry` |
| [POL-R10](#pol-r10) | `RingOperationsAreExact`, `DerivativeFollowsTheProductRule` | `OneProductForEveryCoefficientRing` | `CrossTermsVanishModuloTwo` |
| [POL-R11](#pol-r11) | `RingOperationsAreExact`, `DerivativeFollowsTheProductRule` | `BinomialCoefficientsOfAFourthPower` | `ProductOfXAndXPlusOne` |
| [FLD-R08](#fld-r08) | `DivisionWithRemainderIsUnique` | `DivisionsWithRemainder` | `DivisionByZeroAndByAHigherDegree` |
| [FLD-R09](#fld-r09) | `MonicGcdIsUnique` | `GcdsOfCommonFactors` | `GcdsWithZeroAndConstants` |
| [POL-R12](#pol-r12) | `ExtendedGcdHasLowestCofactors` | `ExtendedGcdOfAMultiple` | `ExtendedGcdsWithZero` |
| [POL-R13](#pol-r13) | `ModularPowersAreRemainders` | `ModularPowerOfX` | `ModularPowersByZeroAndConstants` |
| [POL-R14](#pol-r14) | `EvaluationIsAHomomorphism` | `EvaluationAtTwo` | `EvaluationVanishesOnAllOfSeven` |
| [FLD-R11](#fld-r11) | `MapsActOnEachCoefficient` | `IntegerPolynomialsReduceModuloSeven` | `ReductionOutsideTheDomain` |
| [POL-R15](#pol-r15) | `PolynomialRingAxioms`, `PolynomialMeasureIsStorage` | `PolynomialRingExamples` | `PolynomialRingIsNotAField` |
| [FLD-R05](#fld-r05) | `PolynomialParentsCompareRingAndVariable` | `PolynomialParentExamples` | `PolynomialParentsDiffer` |
| [FLD-R20](#fld-r20) | `PolynomialParentsCompareRingAndVariable` | `PolynomialParentExamples` | `PolynomialParentsDiffer` |

## Testing obligations

1. **Requirements.** One positive and one negative test for each of FLD-R01,
   FLD-R03, FLD-R04 and FLD-R12, and the tests that each other entry names.
2. **Limits.** One negative case each for the degree and the number of
   terms, each a `ResourceLimit` with its `LimitId`, the storage case with the
   scope `Value`.
3. **Faults of the vectors.** `rational_function_1` fails with
   `NotPolynomial` and `unknown_symbol_1` with `UnknownSymbol`, under their
   limits.
4. **Vectors.** The 27 `expand` and `diff` cases of `vectors/r02.tsv` pass as
   host tests, compared by canonical terms through `Term::equals`, never by
   text.
5. **Properties.** Property tests from fixed seeds in
   `tests/polynomial_properties.rs`, written by an author other than the
   author of the polynomials, through the public interface and against a
   reference written in the test code that does not call the polynomials of
   kalyx: five families of 1,000 cases each, the commutativity and the
   associativity of products, distributivity, the linearity of the derivative
   and the product rule; and $(x + 1)^n$ for $n = 0, \dots, 224$, 225 cases,
   compared coefficient by coefficient with binomial coefficients computed in
   the test. Over the composite residue rings $\mathbb{Z}/4$,
   $\mathbb{Z}/6$ and $\mathbb{Z}/12$, whose coefficients have zero
   divisors, products commute, associate and distribute over sums on 1,000
   cases from a fixed seed for each modulus, in canonical form and against a
   reference of residues written in the test, and the cases meet products of
   two nonzero coefficients that are zero
   (`residue_ring_polynomials_satisfy_the_ring_laws`).
6. **Depth.** On a thread with a stack of 2 MiB and `max_depth` above the
   depth, a chain of depth above 100,000 whose polynomial stays small expands
   and differentiates to its result, and a chain of that depth whose
   polynomial grows with it runs out of `max_work` in the middle of the
   visit; and a term deeper than `max_depth` fails at the entry before any
   charge.
7. **Generic algorithms.** A test instantiates helpers written for every
   coefficient ring whose zero test decides with $\mathbb{Q}$, and the
   generic functions of the products in `tests/polynomial_properties.rs`
   are instantiated with residue rings $\mathbb{Z}/n$ as well.
   `shared_algorithms_reach_coefficients_only_through_the_trait` in
   `tests/polynomial_algorithms.rs` instantiates helpers written for every
   coefficient ring or field whose zero test decides, for the derivative,
   evaluation, modular powers, division with remainder and the GCDs, with
   $\mathbb{Q}$ and $\mathbb F_7$, and those of the derivative and
   evaluation also with $\mathbb{Q}[x]$. The generic helpers of the tests
   take no bound on the elements beyond the traits and compare coefficients
   only by `subtract` and `zero_test` of the coefficient ring, never by
   `==`.
8. **Work.** Tests pin the charges of a few operations and expansions,
   among them the division with remainder and the remainder alone over
   $\mathbb{Q}$ and $\mathbb F_7$
   (`division_subtracts_each_shifted_multiple_in_one_loop`), and check that
   the charges do not depend on the limits and that a smaller budget fails.
   Beyond these, the tests assert only the charge of the replay that the
   division is compared with, the bound of a division across $2^{32}$, the
   work before a failed check of an operand, and the work before an
   internal fault of long division; they pin no other amount of the charge
   table.
9. **No message text.** No test asserts the message of an error; tests
   compare the kind, the span and the exceeded limit.
10. **The polynomial ring as a coefficient ring.**
    `polynomial_rings_compare_their_coefficient_rings_and_variables` checks
    the results and the charges of `same_parent`,
    `polynomial_rings_measure_by_the_storage_formula` that `measure` is the
    storage cost, and
    `polynomial_rings_charge_their_trait_methods_as_the_contract_states` the
    amounts of `zero_test` and `from_integer` that the
    [charges](#charges) state, the order of the charges of `same_parent` and
    a product in $\mathbb{Q}[x][y]$ whose coefficient cancels. In
    `tests/coefficient.rs`, the property-testing tool of
    the coefficient fields runs the methods of the trait on
    $\mathbb{Q}[x]$ and on $\mathbb F_p[x]$ for its five primes, with
    elements built only through the operations of the ring: the ring axioms
    and the zero test, 1,000 cases from fixed seeds for each ring, against a
    model of coefficient tables over the model of the coefficient ring
    (`polynomial_rings_satisfy_the_ring_axioms_under_the_tool`), and its
    work and cancellation checks, 1,000 runs for each ring on fixed inputs
    and on pairs from fixed seeds, with `same_parent`, the map coefficient
    by coefficient, and the remainder alone, the monic form, the extended
    GCD and evaluation on 50 cases of each ring, the four fixed pairs of
    the tool and 46 pairs from a fixed seed, each with a point of the
    coefficient field, whose remainders by the zero polynomial fail
    before any charge
    (`polynomial_rings_are_charged_exactly_and_roll_back`,
    `polynomial_rings_are_cancelled_at_every_charge_point`). The samples of
    $\mathbb{Q}[x]$ are small, so that the model, whose rationals are
    fractions of `i128`, does not overflow.
11. **Maps.** `coefficient_maps_extend_to_polynomials` maps polynomials
    along the four maps of the exact numbers, and
    `a_map_stopped_outside_its_domain_restores_the_entry_mark` in
    `src/polynomial/tests.rs` reads `retained()` of the context at each step
    of a map that stops outside its domain after it has written terms, and
    after it.
12. **Algorithms over a coefficient field.** Property tests from fixed
    seeds in `tests/polynomial_algorithms.rs`, through the public interface
    and the adapters, views and generator of the property-testing tool of
    the coefficient fields, over $\mathbb{Q}$ and $\mathbb F_p$ for its five
    primes, 1,000 cases for each field and each property: the identity and
    the degree bound of division with remainder
    (`division_with_remainder_satisfies_its_identity_and_degree_bound`);
    monic GCDs that divide both operands and are $s a + t b$ for the
    cofactors of the extended GCD, with the degrees of
    [POL-R12](#pol-r12) in each of its four cases
    (`greatest_common_divisors_are_monic_and_satisfy_bezout`); the product
    rule (`the_derivative_follows_leibniz`); powers and modular powers, over
    $\mathbb F_p$ also to exponents up to `u64::MAX`
    (`powers_agree_with_repeated_products`); evaluation as a ring
    homomorphism and against Horner's rule
    (`evaluation_is_a_ring_homomorphism`,
    `evaluation_agrees_with_the_coefficient_model`), at points among which
    every eighth is zero; and the monic form, the GCDs with zero and with
    constants, symmetry, divisibility, $\gcd(a c, b c)$ and the remainder
    alone (`monic_forms_and_gcd_conventions_hold`). The expected values come
    from the model of the coefficient field of the tool applied to tables of
    coefficients that the test writes, with its own sums, products,
    derivatives, long division, modular powers and Horner's rule, which do
    not call the polynomials of kalyx, except the identities that compare two
    operations of kalyx, and $\gcd(a c, b c)$, whose expected value is the
    product of the monic form of $c$ and $\gcd(a, b)$; each of these is also
    checked against the model. The inputs over $\mathbb{Q}$ are
    small, with degrees of at most 6, and less for modular powers and the
    GCDs, so that the model, whose rationals are fractions of `i128`, does
    not overflow, as the file states.
13. **Division.** `division_subtracts_each_shifted_multiple_in_one_loop`
    pins the work of two divisions to the [charges](#charges) of one loop
    for each step, and checks that a replay that forms the product of the
    divisor and each quotient term and then the difference counts more;
    `division_by_the_zero_polynomial_fails_without_a_charge` divides by the
    zero polynomial over $\mathbb{Q}$ and $\mathbb F_p$ for the five primes
    under a budget of no work, under limits that no operand fits and in a
    cancelled request, and raises the exponent of a modular power to
    `u64::MAX`; and, in `src/polynomial/tests.rs`,
    `sparse_division_across_two_to_the_thirty_two_allocates_by_terms` reads
    the room of the lists of terms of sparse divisions whose degrees lie on
    both sides of $2^{32}$, and
    `prime_field_division_by_more_than_two_to_the_thirty_two_coefficients_does_not_panic`
    divides by a polynomial whose cost, written with `push_with_cost`,
    stands for more than $2^{32}$ coefficients.
14. **Fixtures.** `the_polynomial_fixtures_agree_at_the_library_level`
    computes every row of `tests/fixtures/polynomial_algorithms.tsv` and
    `tests/fixtures/coefficients.tsv` through the polynomial API, under
    limits wide enough for every row, and compares the results with the
    answers by their terms; it also checks the readers, which reject a file
    whose first line is not the header row, a comment or empty line after
    it and a row of another number of columns.
15. **Resource bounds, cancellation and rollback.** Three operations stand
    for the algorithms over a coefficient field and the maps: division with
    remainder over $\mathbb{Q}$, the monic GCD over $\mathbb F_7$ and the
    map coefficient by coefficient from $\mathbb{Q}$ into $\mathbb F_7$
    along the reduction of the rationals. Their representative inputs are
    the division of $x^5 - 3x^2 + 1/2$ by $2x^2 + 1$, the GCD of $x^4 - 1$
    and $x^3 + 2x^2 + 2x + 1$, and the maps of $x^3/2 + x/3 + 5$, to its
    image, and of $5 + x/3 + x^2/7$, which ends with `NotInDomain` after it
    has written the images of its first two terms; each runs while the
    context holds a temporary.
    `representative_polynomial_algorithms_succeed_at_exact_limits_and_fail_one_below`
    measures the work of each run and the least `max_nodes`,
    `max_storage_bytes` and `max_frames` under which it passes, compares the
    storage with the peak computed from the contracts apart from the run,
    which for the map to an image is the cost of the image once, so that its
    check after the frame is left does not count the cost of the frame
    again, and checks that each passes at exactly these limits and fails
    with one unit, node, byte or frame less (the maps; division and the GCD
    need no frame), with the exceeded limit, `allowed`, the amount needed
    and the scope.
    `cancellation_at_every_charge_point_of_polynomial_algorithms` cancels
    each run at its $k$-th charge point for every $k$ from 1 to its number
    $K$ of charge points, and the run fails with `Cancelled` after $k$ polls
    and less work than the whole run.
    `seeded_random_polynomial_algorithms_do_not_panic` runs the three
    operations on 1,000 random cases from a fixed seed, under the default
    limits or with one of `max_work`, `max_nodes`, `max_storage_bytes`,
    `max_integer_bits`, `max_exponent` and `max_frames` lowered: none panics,
    a second run gives the same outcome and work, every result is checked,
    the errors are `ResourceLimit` and, for a zero divisor only,
    `DivisionByZero`, and values, `NotInDomain`, both errors and each of the
    six limits all occur. Each `ResourceLimit` names the lowered limit, or a
    limit that the inputs exceed under the default limits too, where the
    same case fails with the same limit, allowance and amount. After every
    run, failed or cancelled, the inputs, the open frames and
    `Context::retained()` are unchanged. The operations have no recursion,
    so there is no case of depth.

## Extractability

The polynomials are planned for tier A2 in release 0.2. They are written in
the style of the provable subset of Rust that the term core follows, the krepi
convention on the provable subset, so that they can join a proof target
without a rewrite; no proof target is registered for them yet, and none of
their code has been extracted.

- **Constructs.** No function item is passed as a value (R1), no
  `Iterator::any` (R2) or `Iterator::flatten` (R3) is called, and outside the
  unit tests no closure is given to a combinator, an adapter or a parameter
  (R4): `match` takes the
  place of combinators, and the generic algorithms call the `&self` methods of
  the coefficient-field trait directly. No mutable borrow of an element is
  held across a write to another value; a merge step writes the merged list
  and then the cursor, through two separate parameters (R5). The enumerations
  have names that are unique in kalyx: `PolynomialSign`, `PolynomialFrame`
  and `PolynomialQuotient` (R6). R7 concerns Lean code, which the component
  does not have.
- **Loop shapes.** A function has at most one loop, at the top level of its
  body. A function whose loop uses `?` leaves before the loop only through
  `?`, and the one such `?`, the copy with which `raise` starts, comes when
  the function owns no value that needs dropping; checks and shortcuts that
  return early, such as the exponent 0 of a power or the choice of the rows of
  a product, are in loopless functions that call the helper with the loop.
  The terms are walked by index loops and the expansion by `while let` over
  `Vec::pop`; no loop condition is a macro. The loop of the map coefficient
  by coefficient is in a helper of its own, which returns from inside the
  loop at the first coefficient outside the domain; the function that holds
  the frame of the map has no loop and no `?` between entering the frame and
  the `match` on the result of the walk, which restores the mark or leaves
  the frame on every path. The loops of the algorithms over a coefficient
  field and of evaluation are helpers of their own too: the steps of a long
  division, the positions of the subtraction of a shifted divisor, the terms
  of a quotient, written by `while let` over `Vec::pop`, the rounds of the
  Euclidean and of the extended Euclidean algorithm, the bits of a modular
  power, the terms of an evaluation and the bits of the power of an
  element. The first step, round or bit, which reads the operands, and
  every check and shortcut come in loopless functions before the helper,
  which receives what they formed, so none of these helpers has a `?` or a
  `return` before its loop. The zero test unwraps the uninhabited reason of
  an undecided answer with an empty `match`, the shape that the records
  cover.
- **Frames and state.** The frames of the expansion, `PolynomialFrame`, hold
  owned terms, copied scalars and owned polynomials, and the register is an
  owned `Option`; no frame and no structure has a lifetime parameter, and the
  parent `PolynomialRing` has none either. The states of the extended
  Euclidean algorithm and the results `PolynomialDivision` and
  `PolynomialBezout` hold owned polynomials, and a long division owns the
  coefficients of its quotient, in a `Vec` of pairs of a degree and a
  coefficient.
- **Integer conversions.** `usize` to `u64` is an `as` cast, which loses
  nothing on the 64-bit targets that the library supports; a nonnegative
  `i64` exponent becomes a `u64` by an `as` cast after its sign test, and a
  degree becomes an `i64` exponent by an `as` cast after the check against the
  width of `i64`. Sums and products of degrees use `checked_add` and
  `checked_mul`, and the bit length of a degree is a `const fn` loop. No
  `try_from`, `unsigned_abs` or `From` conversion between machine integers is
  used; a degree enters the coefficient ring as `Integer::from` of a `u64`.
- **Design rules.** The checks of a degree, an exponent, a depth and the
  name of the variable, and the zero test of a divisor and the checks of the
  operands of a division, come before the charges of their operation, the checks
  of a result before its charge and before it is returned, and the order
  check of a term before the term is appended; the map writes a term to its
  image before it records the cost of its frame, which is the measure of the
  image with the term, and drops the image when that check fails, and it
  leaves its frame before the check of the image, so that the check does
  not count the image twice (1). The lists of terms, the rows, the totals
  and the stack of the expansion are allocated at run time, bounded by the
  operands and by charged steps; rules 2 and 3 are written for kernels and
  do not apply.
  Every loop step is charged, the bytes of the comparison of a name before
  the comparison runs, except the loops of `bit_length` and `highest_bit`,
  of at most 64 steps, and the check of the variable name in
  `PolynomialRing::new`, which reads the name before its charge, so that a
  rejected name charges nothing, as in the term core; a step of the map
  coefficient by coefficient is charged by the map of its coefficient,
  since every map of the library charges at least one unit for each
  element, and a term that it writes also by the cost of its frame (4). The
  measure of the storage cost is a field of the list of terms (5). The
  fields of both types and of the two results are private to the module,
  and a `compile_fail` documentation
  test keeps `Polynomial` without `==` (6). The only `cfg` is `#[cfg(test)]`
  on the unit-test module and on the module that holds `push_with_cost`, the
  writer of terms with a given cost with which the unit tests reach amounts
  beyond `u64::MAX`, and `capacity`, which reads the room of the lists of
  terms (7). Outside the unit tests, one of which reads the
  context through a `RefCell` from the closure of a test map, there is no
  `Cell` or `RefCell` (8), and the library forbids `unsafe` code (9).
- **External declarations.** No code has been extracted, so this list follows
  the records that the [term core](../terms/contract.md#extractability)
  cites. Recorded as external: `Vec::pop`, `Vec::is_empty`, `str::len` and
  `str::as_bytes`. Recorded as translated with library models: `Vec::push`,
  slice indexing and `len` of `Vec` and slices. The machine-integer
  operations, `checked_add`, `checked_mul` and `saturating_add` on `u64` and
  `saturating_add` on `usize`, are not recorded as external, as for the term
  core. Not recorded: `Vec::new`, `Vec::with_capacity`, `Vec::clone`,
  `slice::get`, `slice::first`, the `vec!` macro, `Option::take`,
  `Option::replace`, `Box<str>` from a `&str`, and `std::convert::Infallible`,
  where the recorded empty `match` unwraps an empty enumeration of its own
  crate. An extraction also needs the methods of the coefficient-field
  traits, `measure` and `inverse` among them, `map` of `CoefficientMap`, `Clone` of the
  elements, `Integer::from`, the context methods `charge`, `check`,
  `check_storage`, `check_width_at`, `check_bound_at`, `mark`, `restore`,
  `enter_frame`, `set_frame_cost` and `leave_frame` with `Storage::new`, the
  constructors and accessors of the term core and its `check_name`; `Clone`
  and `Drop` of `Term`, a handle to a shared node that the expansion clones
  and its frames own, through the
  structure model of `Rc` that the term core names; and `Error::new`, whose
  string literals each add a `decide +native` axiom. `Debug` uses
  `fmt::Formatter::debug_struct`; it is not part of the arithmetic.

The module list of the component, the files that the `subset` step of
`cargo xtask check` checks against the provable subset and that
`cargo xtask formal check` inventories, holds the polynomials with their
submodules:

```paths
src/polynomial.rs
src/polynomial
```

## Current deviations

None: the code and the tests follow every rule above.
