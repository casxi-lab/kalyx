# Multivariate polynomials

This contract states the multivariate polynomials of kalyx and their
monomial orders: the ring $K[x_1, \ldots, x_n]$ of finitely many variables
over a coefficient ring $K$ with a monomial order, and its polynomials; the
monomial orders `lex`, `grlex`, `grevlex` and the block elimination orders;
the canonical form of a polynomial, its leading term, its total degree and
whether it is monic; the normalization of a list of terms; the storage cost,
checks and charges; the ring operations and powers, partial derivatives,
evaluation, simultaneous substitution, and `CoefficientRing` for multivariate
rings; and over $\mathbb{Q}$ the expansion of a term into a polynomial and the
conversion of a polynomial back into a term. The
[architecture](../../architecture.md#later-foundations) places the component
among the later foundations and states the design rules of the
[coefficient-field trait](../../architecture.md#coefficient-field-trait) that
the polynomials are built on, and the
[public API conventions](../../conventions/public-api.md) state the rules that
every public interface follows. The coefficient-field trait, $\mathbb{Q}$ and
the prime fields belong to the [exact numbers](../numbers/contract.md), the
terms to the [term core](../terms/contract.md), the errors to the
[errors and result states](../errors/contract.md), and the polynomials of one
variable to the [polynomials](../polynomials/contract.md).

**Status.** Implemented in `src/multivariate.rs` and `src/multivariate/`, with
the seal of `CoefficientRing` in `src/coefficient.rs`, at tier A2
(specification checked) for the multivariate polynomial ring and operations,
and at tier A3 (implementation proved) for the monomial-order comparison core
in `src/multivariate/order.rs` (registered formal proof target
`monomial-orders` in `verification/targets.json`), as the
[architecture](../../architecture.md#later-foundations) lists. Their Lean
specification is in `verification/Kalyx/Spec/Multivariate/`, the
monomial-order refinement statements and proofs are in
`verification/Kalyx/Statements/MonomialOrders/` and
`verification/Kalyx/Proofs/MonomialOrders/Orders.lean`, and
`verification/statements.json` records the state of all statements, as
[requirements and statements](#requirements-and-statements) lists. The
specification is written anew for kalyx; the strict orders of `grevlex` and
of the block orders, as well as `Monomial::cmp` and its six comparison helper
functions in `src/multivariate/order.rs`, are taken over from the earlier
implementation, as [PORTING](../../../PORTING.md) records. The first production
caller for `lex`, `grlex`, `grevlex` and multivariate rings is planned to be
multivariate GCD and factorization over $\mathbb{Q}$, in release 0.2; block
elimination orders are the second [exception](../../architecture.md#components)
in the architecture, with their first production caller in ideals and
polynomial systems in release 0.4.

## Scope

- **Included.** The multivariate rings over a coefficient ring, with the
  monomial orders `lex`, `grlex`, `grevlex` and the block elimination orders
  whose two blocks are both ordered by `grevlex`; the canonical form of a
  polynomial, its leading term, its total degree and whether it is monic;
  the normalization of a list of terms (`from_terms`), `zero`, `one`,
  `constant`, `generator` and the storage cost `storage`; negation, sums,
  differences, products, powers by repeated squaring, partial derivatives,
  evaluation, simultaneous substitution, and `CoefficientRing` for
  `MultivariateRing<K>` (including `same_parent` and `measure`, and the
  crate-internal pair check `require_same_parent` failing with
  `VariableMismatch`), generic over `CoefficientRing<Undecided = Infallible>`;
  and over $\mathbb{Q}$ the expansion of a term into a polynomial (`expand`)
  and the conversion of a polynomial back into a term (`to_term`), together
  with the executable specification (tier A2) in Lean, its statements and the
  replays of its vectors, and the tier A3 refinement proofs of the
  monomial-order comparison core in `src/multivariate/order.rs` (target
  `monomial-orders` in `verification/targets.json`).
- **Excluded, with their owners.**
  - `Display::fmt` on `MonomialOrder`, which formats order names outside the
    extracted comparison core (`start_from` of `monomial-orders`) and is an
    open obligation, deferred to release 0.4.
  - Reading the roles `variables` and `monomial_order` of a request into a
    ring, the names of the orders, the display text of rings and
    polynomials, the monic form, ordered multivariate polynomial division, the
    multivariate GCD and factorization: the [algebra](../algebra/contract.md)
    and command-entry operations over $\mathbb{Q}$, release 0.2. Coefficients
    other than $\mathbb{Q}$ in a request, and the expansion of terms over them:
    release 0.4.
  - Block orders with other orders in their blocks, the elimination of
    variables with a Gröbner basis, the restriction of an order to the
    remaining variables, and Gröbner bases: release 0.4 (`MonomialOrder` and
    `Block` are `#[non_exhaustive]` so general within-block orders can be added
    without breaking callers). Multivariate rational functions: release 0.4.
  - Formal integration (`integral`): release 0.5.
  - A distinct `DimensionMismatch` fault kind for an exponent vector whose
    length is not the number of variables, a block split above the number of
    variables, or an evaluation value count that differs from the number of
    variables: the Lean specification excludes wrong vector lengths and block
    splits above $n$ by their types, the implementation reuses the existing
    `FaultKind::OutsideDomain` (for `Block { first > n }`, wrong exponent
    vector lengths, `generator` indices $\ge n$, and `evaluate` value counts
    $\ne n$, to be followed by subsequent command-entry callers), and
    `DimensionMismatch`, new in release 0.3, is returned by controlled
    iteration, as the
    [errors and result states](../errors/contract.md#kinds-of-the-earlier-implementation)
    list.
  - The faults of an exponent that is not a constant or not an integer: the
    exponents of the [term core](../terms/contract.md) are integers, so the
    expansion meets neither. The canonical form of a single coefficient: the
    coefficient ring, such as the rationals of the
    [exact numbers](../numbers/contract.md#fld-r01).

## Requirements

The identifiers `FLD-R` are those of the coefficient fields of the earlier
implementation of the casξ computer algebra system, and each such entry
states the part of the requirement that applies to the multivariate
polynomials. The other requirements of the component have no identifier
there: the component numbers them `MVP-R01` to `MVP-R07`, each with a name of
what it states. No identifier is ever renumbered or reused. All ten
requirements (`FLD-R06`, `FLD-R01`, `MVP-R01` through `MVP-R07`, and `FLD-R03`)
are implemented here. The Lean specification states every requirement, as
[requirements and statements](#requirements-and-statements) lists.

### FLD-R06

**Monomial orders.** A monomial in $n$ variables is
its exponent vector, $n$ natural numbers, the first variable the most
significant, and the product of two monomials is the sum of their vectors.
`lex` compares the exponents from the first variable; `grlex` compares the
total degree first and then as `lex`; `grevlex` compares the total degree
first and then lets the smaller exponent at the last variable where the
exponents differ belong to the greater monomial. The block order of the
split $k$, with $0 \le k \le n$, compares the first $k$ variables by
`grevlex` and, when they are equal, the last $n - k$ variables by `grevlex`;
for $k = 0$ and $k = n$ it compares monomials as `grevlex` does.
Elimination property: under the block order of the split $k$, a monomial
that contains one of the first $k$ variables is greater than every monomial
in the last $n - k$ variables alone. Each order is a strict total order,
compatible with multiplication and well founded, the constant monomial is
the least, and each is the order of a monomial order of Mathlib on the
variables. The comparison of each order is computable. In
$\mathbb{Q}[x, y, z]$ the leading term of $x^2 + x z^2 + y^2 z$ is $x^2$
under `lex`, $x z^2$ under `grlex` and $y^2 z$ under `grevlex`; under the
block order of the split 1 the leading term of $x y + x z^2 + y^4$ is
$x z^2$.

- **Implemented here.** `MonomialOrder`, `MonomialOrder::block`,
  `MonomialOrder::compare_exponents`, `Display`, and `Monomial::cmp` with the
  six comparison helpers (`compare_lex`, `compare_reverse`, `compare_blocks`,
  `compare_graded_reverse`, `partial_degree`, `compare_reverse_range`) in
  `src/multivariate/order.rs`.
- **Evidence.** `monomial_order_cmp_and_six_helpers_match_ported_spec` in
  `src/multivariate/tests.rs`,
  `monomial_orders_satisfy_total_order_compatibility_least_and_elimination` and
  `fld_r06_leading_term_examples_match_expected` in `tests/multivariate.rs`,
  and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### FLD-R01

**Canonical forms.** The part of the multivariate
polynomials: a polynomial is stored as the list of its terms, each the
exponent vector of a monomial with a coefficient of the coefficient ring.
The stored form is canonical when the vectors increase strictly under the
order of the ring, so that the last term is the leading term and no
monomial repeats, and every coefficient is a canonical element of the parent
of the coefficient ring that is not zero, which its zero test decides; so
the zero polynomial has no term. A polynomial means the polynomial of
Mathlib in its variables over the interpretation of the coefficient ring,
the sum of the monomials of its terms. Canonical forms are unique under this
interpretation, and when every element of the coefficient ring has a
canonical form, so does every polynomial. The length of an exponent vector
is the number of variables of the ring.

- **Implemented here.** `MultivariatePolynomial<K>` and `MultivariateTerms`
  in `src/multivariate.rs` and `src/multivariate/terms.rs`, with private
  fields and ring-only construction.
- **Evidence.** `multivariate_canonical_forms_normalization_is_monic_and_storage_hold`
  and `multivariate_ring_and_dimension_faults_report_expected_kinds` in
  `tests/multivariate.rs`,
  `multivariate_rings_satisfy_ring_axioms_under_property_tool` in
  `tests/coefficient.rs`, and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### MVP-R01

**The ring.** A ring holds the parent of its
coefficient ring, the names of its variables in their order, the first
variable the most significant, and its monomial order. The list of names may
be empty, which is the ring without variables, whose only monomial is the
constant one, and the split of a block order is at most the number of
variables. Building a ring checks the names one after the other, in their
order: each name first follows the rule of
[symbol names](../terms/contract.md#symbol-names), and a malformed or
reserved name fails as the symbol constructor of the term core fails, with
`Syntax` or `Unsupported` and its span; then a name equal to an earlier one
fails with `Syntax`, without a span. The first failure is the result, so in
the names `x`, `x`, `pi` the repeated `x` fails before the reserved `pi`.
Names are compared byte by byte, so they are case-sensitive. Two rings are
the same exactly when their parents of the coefficient ring, their names in
their order and their orders, a block order with its split, are equal: the
rings of the variables $x, y$ and $y, x$ differ, and so do the rings of
`grevlex` and of the block orders of the splits $0$ and $n$, which compare
monomials alike. The operations of a ring take it as their receiver and
assume that their operands belong to it; they never compare rings.

- **Implemented here.** `MultivariateRing<K>::new`, `coefficient_ring`,
  `variables`, `order` and `storage` in `src/multivariate.rs` and
  `src/multivariate/ring.rs`, and `CoefficientRing::same_parent` for
  `MultivariateRing<K>` in `src/multivariate/coefficient_ring.rs`.
- **Evidence.** `multivariate_ring_and_dimension_faults_report_expected_kinds`,
  `multivariate_canonical_forms_normalization_is_monic_and_storage_hold` and
  `multivariate_measure_matches_frozen_storage_formula` in
  `tests/multivariate.rs`,
  `multivariate_rings_charge_exactly_and_cancel_at_every_point` in
  `tests/coefficient.rs`,
  `different_multivariate_rings_fail_with_variable_mismatch` in
  `src/coefficient/tests.rs`, and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### MVP-R02

**Leading terms, degree and monic polynomials.**
The leading term of a nonzero polynomial is the term of its greatest
monomial under the order of the ring, the last term of its canonical form.
Under every monomial order of Mathlib that agrees with the order of the
ring, its exponent vector and its coefficient are the degree and the leading
coefficient of the polynomial of Mathlib that the polynomial means. The
total degree is the largest total degree of the monomials of its terms, that
of the polynomial of Mathlib. The zero polynomial has no leading term and no
total degree. A polynomial is monic when its leading coefficient is 1, which
the zero test of the difference of the leading coefficient and 1 decides; so
whether it is monic depends on the order: $x - 2y^2$ is monic under `lex`,
with the leading term $x$, and not under `grlex`, with the leading term
$-2y^2$. The zero polynomial is not monic, also over the zero ring, where
the zero polynomial of Mathlib is monic.

- **Implemented here.** `leading_term`, `total_degree`, `is_zero`, `terms`,
  `monomials` and `coefficients` on `MultivariatePolynomial<K>`, and
  `MultivariateRing<K>::is_monic` in `src/multivariate.rs` and
  `src/multivariate/ring.rs`.
- **Evidence.** `fld_r06_leading_term_examples_match_expected` and
  `multivariate_canonical_forms_normalization_is_monic_and_storage_hold` in
  `tests/multivariate.rs`, and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### MVP-R03

**Normalization of term lists.** The polynomial of
a list of terms, each a pair of an exponent vector and a coefficient, not a
term of the term core, in any order and possibly with repeated monomials.
The terms are sorted by the order of the ring, the coefficients of each
monomial are added by the coefficient ring, and then every term whose
coefficient the zero test finds zero is dropped. When every coefficient of
the list is a canonical element of the parent of the coefficient ring, the
result is the canonical form of the sum of the terms, and every permutation
of the list gives the same polynomial: under `lex`, $x z^2$, $x^2$, $y^2 z$,
$x^2$ give $y^2 z$, $x z^2$, $2x^2$, and $x y$, $-x y$ give the zero
polynomial, with no term. Normalization does not bring a coefficient to its
canonical form; what it gives on a coefficient that is not a canonical
element of the parent is not part of this entry.

- **Implemented here.** `MultivariateRing<K>::from_terms` in
  `src/multivariate.rs` and `src/multivariate/ring.rs`.
- **Evidence.** `multivariate_canonical_forms_normalization_is_monic_and_storage_hold`
  and `multivariate_ring_and_dimension_faults_report_expected_kinds` in
  `tests/multivariate.rs`,
  `multivariate_rings_satisfy_ring_axioms_under_property_tool` in
  `tests/coefficient.rs`, and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### MVP-R04

**One implementation for every coefficient ring.**
The stored form, the canonical forms, normalization, the leading term and
the ring operations of [MVP-R05](#mvp-r05) and [FLD-R03](#fld-r03) exist
once, for every coefficient ring of the coefficient-field trait whose zero
test always decides, $\mathbb{Q}$ and the prime fields among them. They take
the coefficient ring as a parameter, reach the coefficients only through its
methods, obtain an integer only as $n \cdot 1$ and divide no coefficient, so
they hold in every characteristic, and a polynomial means its
interpretation through that of the coefficient ring. The same normalization
gives $5xy$ for $3xy$ and $2xy$ over $\mathbb{Q}$, and the zero polynomial
over $\mathbb F_5$. The expansion of terms and the conversion back to terms,
[MVP-R06](#mvp-r06) and [MVP-R07](#mvp-r07), are over $\mathbb{Q}$ only.

- **Implemented here.** `MultivariatePolynomial<K>`, `zero`, `one`,
  `constant`, `generator`, `from_terms`, `is_monic`, `negate`, `add`,
  `subtract`, `multiply`, `power`, `derivative`, `evaluate`, `substitute` and
  `CoefficientRing for MultivariateRing<K>` exist once, generic over
  `K: CoefficientRing<Undecided = Infallible>`, in `src/multivariate.rs` and
  `src/multivariate/`.
- **Evidence.** `multivariate_canonical_forms_normalization_is_monic_and_storage_hold`
  and `multivariate_operations_conversions_and_single_impl_hold` in
  `tests/multivariate.rs` (covering $\mathbb{Q}$, $\mathbb F_2$,
  $\mathbb F_5$ and $\mathbb{Z}/6$ and $\mathbb{Z}/1$),
  `multivariate_rings_satisfy_ring_axioms_under_property_tool` in
  `tests/coefficient.rs`, and the statements
  of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### MVP-R05

**Ring operations.** Zero, one, the variable at a
position below the number of variables, the constant of an element of the
coefficient ring, negation, sums, differences and products of a ring. A
constant that the zero test finds zero is the zero polynomial. A sum or a
difference merges the terms of its operands by increasing monomials under
the order of the ring, adds or subtracts the coefficients of a monomial that
both operands have and drops the term when the zero test finds the result
zero; a product multiplies every term of its left operand by every term of
its right one and normalizes the products as [MVP-R03](#mvp-r03) does. On
canonical operands, whose coefficients are canonical elements of the parent
of the coefficient ring, the result is canonical and means the same
operation of Mathlib on the polynomials that the operands mean: in
$\mathbb{Q}[x, y]$ under `lex`, $(x + y)(x - y)$ is $x^2 - y^2$, stored as
$-y^2$, $x^2$, and $x - x$ is the zero polynomial, with no term, not a term
with the coefficient 0.

- **Implemented here.** `zero`, `one`, `constant` and `generator` in
  `src/multivariate/ring.rs`, `negate`, `add`, `subtract` and `multiply` in
  `src/multivariate/arithmetic.rs`, and the `CoefficientRing` implementation
  in `src/multivariate/coefficient_ring.rs`.
- **Evidence.** `multivariate_canonical_forms_normalization_is_monic_and_storage_hold`,
  `multivariate_operations_conversions_and_single_impl_hold`,
  `multivariate_ring_and_dimension_faults_report_expected_kinds`,
  `multivariate_fixture_ninety_six_rows_match_library`,
  `representative_multivariate_ops_succeed_at_exact_limits_and_fail_one_below`,
  `cancellation_at_every_charge_point_of_multivariate_ops`, and
  `seeded_random_multivariate_library_calls_never_panic` in
  `tests/multivariate.rs`,
  `multivariate_rings_satisfy_ring_axioms_under_property_tool` and
  `multivariate_rings_charge_exactly_and_cancel_at_every_point` in
  `tests/coefficient.rs`, and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### FLD-R03

**Integer powers.** The part of the multivariate
polynomials: the power of a polynomial to a natural exponent $k$, by
repeated squaring from the highest binary digit of $k$, with $a^0 = 1$ for
every polynomial $a$, including $0^0 = 1$, and $0^k = 0$ for $k \ge 1$. On
a canonical operand, as in [MVP-R05](#mvp-r05), the result is canonical and
means the power of Mathlib, so over $\mathbb F_2$ the square of $x + y$ is
$x^2 + y^2$. A ring of polynomials has no inverses, so there are no negative
powers; a negative power in a term fails its expansion, as
[MVP-R06](#mvp-r06) states.

- **Implemented here.** `power` in `src/multivariate/arithmetic.rs`.
- **Evidence.** `multivariate_operations_conversions_and_single_impl_hold`,
  `representative_multivariate_ops_succeed_at_exact_limits_and_fail_one_below`,
  `cancellation_at_every_charge_point_of_multivariate_ops`, and
  `seeded_random_multivariate_library_calls_never_panic` in
  `tests/multivariate.rs`,
  `multivariate_rings_charge_exactly_and_cancel_at_every_point` in
  `tests/coefficient.rs`, and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### MVP-R06

**Expansion of terms.** A canonical term of the
[term core](../terms/contract.md) is expanded into a polynomial of a ring
over $\mathbb{Q}$. The nodes are walked from the root, each node before its
children and the children in their stored order, and the first failure is
the result: a number is the constant of its value; a symbol whose name is
the name of a variable of the ring is that variable, and any other symbol
fails with `UnknownSymbol`; sums, products and powers with a nonnegative
exponent are the sums, the products and the powers of the polynomials of
their parts, by the operations of [MVP-R05](#mvp-r05) and
[FLD-R03](#fld-r03). A power expands its base first, so $z^{-1}$ in
$\mathbb{Q}[x, y]$ fails with `UnknownSymbol`, and then fails with
`NotPolynomial` when its exponent is negative, so $x / y$ fails with
`NotPolynomial`. A constant, a call and a condition of the term core fail
with `NotPolynomial`, a call before its arguments, as in the expansion of
the [polynomials](../polynomials/contract.md#expansion), also a call that a
[witness](../terms/contract.md#negative-exponents-and-witnesses) keeps, as in
`x + 0*substitute(1/t, t = 2)`. Coefficients that
cancel leave no term. When a term expands into a polynomial, the term is
defined at every assignment, and its value is the value of the polynomial
at the values of the names of the variables.

- **Implemented here.** `expand` in `src/multivariate/expansion.rs`.
- **Evidence.** `multivariate_operations_conversions_and_single_impl_hold`,
  `multivariate_fixture_ninety_six_rows_match_library`, and
  `deep_multivariate_ops_run_on_two_mib_thread_stack` in
  `tests/multivariate.rs`, and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### MVP-R07

**Conversion back to terms.** A polynomial of a
ring over $\mathbb{Q}$ is converted back into a term of the term core only
through the constructors of the term core, those of symbols, powers,
products and sums. Each term of the polynomial, in its stored order, becomes
the product of the number of its coefficient and the powers of the variables
whose exponents are positive, in the order of the variables, a variable
with the exponent 1 being its symbol, or the number of its coefficient alone
for the constant monomial; their sum is the term of the polynomial, so the
zero polynomial is the number 0, a polynomial of one term is the term of
that term, and $3xy$ is a product, not a sum. The order of terms of the term
core and the limit `max_exponent` that the constructors read are parameters
of the conversion, and it reads no other limit. Its failures are those of
the constructors: when the names of the variables pass the check of
[MVP-R01](#mvp-r01), the conversion of a canonical polynomial returns a term
or fails with `ResourceLimit` naming `max_exponent`. The term that it
returns is canonical and has the value of the polynomial at every
assignment, and when the names of the variables are distinct, as in every
ring that [MVP-R01](#mvp-r01) builds, it expands back into the polynomial by
[MVP-R06](#mvp-r06).

- **Implemented here.** `to_term` in `src/multivariate/conversion.rs`.
- **Evidence.** `multivariate_operations_conversions_and_single_impl_hold`,
  `multivariate_fixture_ninety_six_rows_match_library`, and
  `deep_multivariate_ops_run_on_two_mib_thread_stack` in
  `tests/multivariate.rs`, and the statements of the specification that
  [requirements and statements](#requirements-and-statements) lists.

### Requirements and statements

The tier A2 Lean specification in
[`verification/Kalyx/Spec/Multivariate/`](../../../verification/Kalyx/Spec/Multivariate)
covers `FLD-R06`, `FLD-R01`, `MVP-R01` through `MVP-R07`, and `FLD-R03`—the
exponent vectors and the four monomial orders, each as a strict order and as
a computable comparison; the ring; the stored form, the canonical forms and
normalization; the ring operations and powers; and over $\mathbb{Q}$ the
expansion of terms and the conversion back to terms—written from the
requirements above and from the design rules of the architecture, not from
code. It excludes partial derivatives, evaluation, substitution, the storage
cost formula, limit checks and step charging, and the `CoefficientRing`
methods `measure`, `same_parent` and pair checks failing with
`VariableMismatch` (whose A2 coverage is deferred to release 0.4). Its
polynomials and operations are computable definitions over the coefficient
rings of the
[specification of the exact numbers](../numbers/contract.md#requirements-and-statements),
and its terms are those of the
[specification of the term core](../terms/contract.md#requirements-and-statements);
it imports both and restates neither, and it imports nothing of the
specification of the polynomials of one variable. Its operations read no
limits: each is a total function of its operands but for the outcomes of the
methods of the coefficient ring and of the constructors of the term core,
which it passes on, and a result is a value, a fault (of the coefficient
fields, of the term core, or `NotPolynomial`) or `ResourceLimit`, which only
such a method or constructor reports. The only limit that appears is the
`max_exponent` of the constructors of the term core, a parameter of the
conversion back to terms; the checks of the limits, the storage cost and the
charges are not stated. The meaning of a polynomial is its interpretation in
the polynomials `MvPolynomial (Fin n)` of Mathlib over the interpretation of
its coefficients. The specification builds no monomial order of Mathlib: one
statement says that each of its orders is the order of a monomial order of
Mathlib, and the statement about leading terms holds for every monomial
order of Mathlib that agrees with the order of the ring.

The properties of the polynomials hold for every coefficient ring of the
specification of the exact numbers whose ring laws hold and whose zero test
is exact under its interpretation, as for $\mathbb{Q}$ and $\mathbb F_p$.
The operations and normalization are stated on coefficients that are
canonical elements of the parent of the coefficient ring, and the existence
of canonical forms for coefficient rings whose every element has one. The
expansion keeps the meaning of a term under every interpretation of its
calls, conditions and constants, and the conversion back to terms under
every total order of the term core and every lawful interpretation, the
parameters of the statements about the term core, with the rules of calls
that keep every call; that the converted term expands back into the
polynomial is stated for rings whose names are distinct, and that the
conversion fails only with `ResourceLimit` naming `max_exponent` for rings
whose names pass the check of [MVP-R01](#mvp-r01).

The propositions of
[`verification/Kalyx/Statements/Multivariate.lean`](../../../verification/Kalyx/Statements/Multivariate.lean)
are its registered statements: ten properties, and a positive and a negative
example of each requirement, which fix the sample order of terms and the
default `max_exponent` of the term core where they convert back to terms; an
example in $\mathbb F_p$ names the field that `PrimeField.new p` builds.
`verification/statements.json` registers them with the theorems of the
modules in
[`verification/Kalyx/Proofs/Multivariate/`](../../../verification/Kalyx/Proofs/Multivariate)
and records the state of each.
[`verification/Kalyx/SpecTests/Multivariate.lean`](../../../verification/Kalyx/SpecTests/Multivariate.lean)
replays through the specification, with `#guard`, the four examples of the
monomial orders in the requirements of the coefficient fields of the earlier
implementation that [FLD-R06](#fld-r06) states, `ex1-lex`, `ex1-grlex`,
`ex1-grevlex` and `ex7-block1`, and the three vectors of
[`vectors/cli_cases.tsv`](../../../vectors/cli_cases.tsv) whose answers the
specification decides: `algebra/mpoly-expands-square`, the expansion of
$(x + y)^2$ and its conversion back to a term,
`algebra/poly-ring-rejects-repeated-variable` and
`algebra/poly-ring-with-grevlex-order`. Reading the arguments of a vector
into a ring and a term, and the display of rings and polynomials, belong to
the command surface.

| Requirement | Properties | Positive example | Negative example |
| --- | --- | --- | --- |
| [FLD-R06](#fld-r06) | `MonomialOrdersAreStrictTotalOrders`, `MonomialOrdersRespectProducts`, `MonomialOrdersAreWellFounded`, `TheConstantMonomialIsLeast`, `BlockOrdersEliminateTheirFirstBlock`, `MonomialOrdersAreThoseOfMathlib` | `ComparisonsUnderGrevlexAndABlockOrder` | `ComparisonsOfOtherOrdersDoNotHold` |
| [FLD-R01](#fld-r01) | `RingOperationsAreExact` | `CanonicalFormOfThreeTerms` | `NonCanonicalTermLists` |
| [MVP-R01](#mvp-r01) | None | `RingsAreBuiltFromTheirData` | `RepeatedNamesAndDifferentRings` |
| [MVP-R02](#mvp-r02) | `LeadingTermsAreThoseOfMathlib` | `LeadingMonomialsDependOnTheOrder` | `MonicDependsOnTheOrder` |
| [MVP-R03](#mvp-r03) | `NormalizationGivesCanonicalForms` | `NormalizationSortsAndAddsTerms` | `CancellingTermsLeaveNoTerm` |
| [MVP-R04](#mvp-r04) | `RingOperationsAreExact`, `NormalizationGivesCanonicalForms` | `OneNormalizationForEveryCoefficientRing` | `TermsVanishingModuloTwoLeaveNoTerm` |
| [MVP-R05](#mvp-r05) | `RingOperationsAreExact` | `SumsAndProductsOfBinomials` | `ZeroCoefficientsLeaveNoTerm` |
| [FLD-R03](#fld-r03) | `RingOperationsAreExact` | `PowersOfABinomialAndOfZero` | `PowersModuloTwoAndPowersOfZero` |
| [MVP-R06](#mvp-r06) | `ExpansionAndConversionKeepMeanings` | `TermsExpandIntoPolynomials` | `ForeignSymbolsAndNegativePowersFail` |
| [MVP-R07](#mvp-r07) | `ExpansionAndConversionKeepMeanings` | `PolynomialsConvertBackToTerms` | `ConversionBuildsCanonicalTerms` |

## Interface

The module `kalyx::multivariate` holds:

- `MonomialOrder`, `#[non_exhaustive]`, with `Clone`, `Copy`, `Debug`, `Eq`,
  `PartialEq`, `Ord`, `PartialOrd` and `Display`:
  - `Lex`, `GradedLex`, `GradedReverseLex`, and `#[non_exhaustive] Block { first: usize }`;
  - `MonomialOrder::block(first)`, which returns `MonomialOrder::Block { first }`;
  - `compare_exponents(&self, a: &[u32], b: &[u32]) -> Ordering`.
- `MultivariateRing<K: CoefficientRing = Rationals>`, with `Clone` and
  `Debug` where `K` has them:
  - for every coefficient ring: `MultivariateRing::new(coefficients, variables, order, context)`
    returning `Result<Self>`, the constant-time accessors `coefficient_ring()`,
    `variables()` and `order()`, and `storage(polynomial)` returning `Storage`;
  - for every coefficient ring `K: CoefficientRing<Undecided = Infallible>`:
    - builders and inspection: `zero(context)`, `one(context)`,
      `constant(value, context)`, `generator(index, context)`,
      `from_terms(terms, context)`, and `is_monic(polynomial, context)`;
    - ring arithmetic and powers: `negate(a, context)`, `add(a, b, context)`,
      `subtract(a, b, context)`, `multiply(a, b, context)`, and
      `power(a, exponent, context)` with a `u64` exponent, each returning
      `Result<MultivariatePolynomial<K>>`;
    - calculus, evaluation and substitution: `derivative(a, variable, context)`
      returning `Result<MultivariatePolynomial<K>>`,
      `evaluate(a, values, context)` for `&[K::Element]` returning
      `Result<K::Element>`, and `substitute(a, values, context)` for
      `&BTreeMap<String, MultivariatePolynomial<K>>` returning
      `Result<MultivariatePolynomial<K>>`;
    - the implementation of `CoefficientRing` in
      `src/multivariate/coefficient_ring.rs` with
      `Element = MultivariatePolynomial<K>` and `Undecided = Infallible`,
      where `zero`, `one`, `negate`, `add`, `subtract` and `multiply` share
      the inherent implementations, `zero_test` reads `is_zero` without
      charging, `measure` delegates to `storage`, and `same_parent` compares
      coefficient rings, variable lists in order and monomial orders;
  - for `MultivariateRing<Rationals>`: `expand(term, context)` returning
    `Result<MultivariatePolynomial<Rationals>>`, and
    `to_term(polynomial, context)` returning `Result<Term>`;
- `MultivariatePolynomial<K: CoefficientRing = Rationals>`, with `Clone`,
  a shallow `Debug` showing `total_degree` and `terms`, and constant-time
  accessors `is_zero()`, `total_degree()` (`Option<u32>`),
  `leading_term()` (`Option<(&[u32], &K::Element)>`), `terms()`
  (`impl DoubleEndedIterator<Item = (&[u32], &K::Element)>`),
  `monomials()` (`&[Vec<u32>]`) and `coefficients()` (`&[K::Element]`).

`MultivariatePolynomial` implements neither `PartialEq`, `Eq`, `PartialOrd`,
`Ord` nor `Hash`: the `compile_fail` documentation test on
`MultivariatePolynomial` checks that `==` does not compile (`E0369`), another
`compile_fail` documentation test on `zero` checks that code generic over
`K: CoefficientRing` cannot call the operations (`E0599`), and a third on
the `CoefficientRing` implementation in `src/multivariate/coefficient_ring.rs`
checks that `MultivariateRing` does not implement `CoefficientField`
(`E0277`). The seal of the coefficient traits is private to `src/coefficient.rs`,
so `src/coefficient.rs` implements `sealed::Sealed` for `MultivariateRing<K>`.
The ring constructor and operations that may allocate or charge take
`context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last));
`MonomialOrder::compare_exponents` and `MultivariateRing::storage`, like the
polynomial inspectors, perform pure bounded reads and omit `context`.

## Rules

- **Ring validation and domain faults.** `MultivariateRing::new` checks
  `variables.len()` against `max_nodes`, rejects `Block { first }` with
  `first > variables.len()` using `FaultKind::OutsideDomain` (without a span
  or charge), checks cumulative variable-name bytes against
  `max_input_bytes`, checks each name in order via `check_name` (`Syntax` or
  `Unsupported` with span) before checking for duplicate names (`Syntax`
  without span), and charges $1 + \sum_i (\lvert x_i \rvert + 1)$ work units.
  `generator(index, context)` rejects `index >= variables.len()` with
  `FaultKind::OutsideDomain`. `from_terms` rejects any term whose exponent
  vector length differs from `variables.len()` with `FaultKind::OutsideDomain`.
  `evaluate` checks `values.len() == variables.len()` first before any charge
  and rejects any mismatch with `FaultKind::OutsideDomain` (without a span),
  which subsequent command-entry callers follow. `derivative`, `substitute`
  and `expand` reject any variable name not in `variables()` with
  `FaultKind::UnknownSymbol` (without a span): `substitute` checks every key
  in `values` first even when the polynomial is zero or omits that variable,
  and `expand` expands the base of a `Power` before checking for a negative
  exponent (so $z^{-1}$ in $\mathbb{Q}[x, y]$ fails with `UnknownSymbol`),
  while negative exponents, constants, calls and conditions fail with
  `FaultKind::NotPolynomial`.
- **Exponent bounds and storage cost.** Every exponent and total degree of
  a polynomial term (and the product/power degree sums checked before
  coefficient arithmetic in `multiply` and `power`) is checked against
  $\min(\mathrm{max\_exponent}, 2^{32} - 1)$ as `LimitField::Exponent`.
  `MultivariateRing::storage` and `CoefficientRing::measure` follow the
  [storage-bytes rules](../../architecture.md#storage-bytes): `(1, 4)` for
  the zero polynomial; otherwise summing `K::measure(c)` for each of the $m$
  nonzero terms, adding `(2, len(x_i) + 4)` per variable with exponent $1$
  and `(4, len(x_i) + |e_i| + 12)` per variable with exponent $e_i \ge 2$,
  adding $(m - 1) \cdot (1, 4)$ between terms, and adding
  $(0, \sum_{i=1}^n \mathrm{len}(x_i))$ when no term has positive total
  degree. At $n = 1$ this agrees identically with `PolynomialRing::storage`;
  at $n = 0$ zero is `(1, 4)` and a nonzero constant costs `K::measure(c)`.
  `CoefficientRing::measure` reads `storage` without charging.
- **Storage cost of a ring and of a stored polynomial.** A `MultivariateRing` of
  $n$ variables stored as a value (`multivariate-ring`, wire tag `0x0B`) costs
  $(n + 1, \sum_{i=1}^n \mathrm{len}(x_i) + 1)$: a node for each name and one for
  the ring with its order. A polynomial stored together with its ring
  (`multivariate-polynomial`, `0x0C`) costs
  $(n, \sum_{i=1}^n \mathrm{len}(x_i))$ for the names plus
  `MultivariateRing::storage` of the polynomial. `MultivariateRing<Rationals>` and
  `MultivariatePolynomialAnswer` implement `StorageCost` with these formulas; the
  trait method of the ring gives the cost of the ring, and its own method `storage`
  that of a polynomial.
- **Powers, evaluation and parent checks.** `power` sets $a^0 = 1$ for every
  polynomial $a$, including $0^0 = 1$, and $0^k = 0$ for $k \ge 1$;
  `evaluate` sets $c^0 = 1$ for every coefficient element $c$, including
  $0^0 = 1$; both document this convention. `CoefficientRing::same_parent`
  first calls `self.coefficients.same_parent(&other.coefficients, context)?`,
  then charges 1 unit for length/order comparison regardless of whether the
  coefficient rings matched, then compares variable pairs up to
  $\min(n_1, n_2)$ charging $\min(\lvert a_i \rvert, \lvert b_i \rvert) + 1$
  per pair, and returns `true` iff the coefficient rings, variable lists in
  order, and `MonomialOrder` values all agree (`Block { first: 0 }` differs
  from `GradedReverseLex`). The crate-internal `require_same_parent` fails
  with `FaultKind::VariableMismatch` when `same_parent` returns `false`.
- **Traversal and charges.** `expand` checks `term.depth()` against
  `LimitField::Depth` before any charge and traverses the term on an explicit
  heap stack (`Vec`) with zero native recursion, charging 1 unit per node on
  entry and $\min(\lvert x \rvert, \lvert v_i \rvert) + 1$ per variable
  compared. `to_term` charges 1 unit per term and builds strictly through
  `Term` constructors (`0` for zero, `Product` for a single multi-factor term
  such as $3xy$, ring variable order). Arithmetic, `derivative`, and
  `substitute` charge 1 unit per loop step and polynomial result, plus variable
  lookup in `derivative`/`substitute` and `CoefficientRing` operations;
  `evaluate` charges 1 unit per term and squaring step plus `CoefficientRing`
  operations and returns a `K::Element` without polynomial admission.
- **Block orders.** `MonomialOrder::Block { first }` orders the first
  `first` variables by `grevlex` and breaks ties with `grevlex` on the
  remaining variables. Both `MonomialOrder` and `Block` are
  `#[non_exhaustive]` so general within-block monomial orders can be added in
  a future release without breaking callers.
- **Property checks, resource bounds, cancellation and rollback.** In
  `tests/coefficient.rs` and `tests/field_properties/multivariate_rings.rs`,
  `multivariate_rings_satisfy_ring_axioms_under_property_tool` verifies the
  ring axioms, model agreement against an independent sparse polynomial model,
  characteristic (including additive Frobenius), and exact `ZeroTest` across
  1,000 seeded cases each on $\mathbb{Q}[x, y]$ and $\mathbb F_p[x, y]$ for
  the five primes (`GradedReverseLex`, `Lex`, and `Block { first: 1 }`), and
  `multivariate_rings_charge_exactly_and_cancel_at_every_point` verifies
  work accounting and every-point cancellation across 1,000 seeded runs per
  ring covering `CoefficientRing` methods, `same_parent`, `power`,
  `derivative`, `evaluate`, and `substitute`. In `tests/multivariate.rs`,
  `representative_multivariate_ops_succeed_at_exact_limits_and_fail_one_below`
  and `cancellation_at_every_charge_point_of_multivariate_ops` check exact
  limits (`max_work`, `max_nodes`, `max_storage_bytes`, `max_exponent`),
  one-below failures, and every-point cancellation ($1..=K$) on `multiply`,
  `power`, and `substitute` while preserving inputs and `Context::retained()`,
  `deep_multivariate_ops_run_on_two_mib_thread_stack` verifies 2,504-layer
  nested `expand` followed by `substitute` and `to_term` on a 2 MiB stack (and
  `LimitField::Depth` rejection below depth), and
  `seeded_random_multivariate_library_calls_never_panic` executes 1,000
  fixed-seed random calls across `multiply`, `power`, and `substitute` with
  mixed limits and zero panics.

## Extractability

The multivariate component is written in the provable subset of Rust that
the [polynomials contract](../polynomials/contract.md#extractability)
describes, so that its modules can join a proof target without a rewrite. The
monomial-order comparison core in `src/multivariate/order.rs` (excluding
`Display::fmt`) is extracted and registered as formal proof target
`monomial-orders` in `verification/targets.json`, with refinement proofs in
`verification/Kalyx/Proofs/MonomialOrders/Orders.lean`; the remaining modules
under `src/multivariate/` have no proof target registered yet.

- **Constructs.** No function item is passed as a value (R1), no
  `Iterator::any` (R2) or `Iterator::flatten` (R3) is called, and outside
  tests no closure is given to a combinator, adapter or parameter (R4).
  `terms()` returns a named index-based iterator `TermsIter` without
  closures, `from_terms` uses bottom-up merge sort over position indices,
  `expand` uses an explicit heap stack (`Vec<MultivariateFrame>`), and
  `substitute` iterates `values.keys()` with a `for` loop without
  closures. `CoefficientRing for MultivariateRing<K>` lives in its own
  module `src/multivariate/coefficient_ring.rs` so trait methods never
  collide with inherent methods in the proof-tooling inventory.
  No mutable borrow of an element is held across a write to another value
  (R5), and public and private types carry unique names across kalyx (R6).
- **Loop shapes.** Each function has at most one loop at the top level of
  its body, and no function with a loop returns early via `?` before its
  loop. Ring validation finds a repeated name with a sorted set of the names
  before it, and `lookup_variable` compares names with `same_name`;
  `from_terms` splits input validation (`prepare_terms`), merge sort
  (`sorted_order`, `merge_pass`, `merge_runs`), and sorted term coalescing
  (`merge_sorted_terms`, `step_merge`, `flush_pending`); arithmetic, calculus, evaluation, substitution, expansion,
  conversion and `same_parent` each isolate loops into single-loop helpers
  without `?` before the loop (`copy_terms`, `negated_terms`, `append`,
  `merge`, `product_rows`, `scaled_terms`, `sum_exponent_entries`, `raise`,
  `highest_bit`, `derived_terms`, `sum_of_terms`, `multiply_evaluated_powers`,
  `raise_element`, `validate_bindings`, `substitute_terms`,
  `multiply_substituted_factors`, `visit`, `monomial_terms`,
  `collect_factors`, `compare_variable_lists`); and storage accounting splits
  `term_cost`, `variable_bytes` and `bit_length`. `is_zero` unwraps
  `ZeroTest::Undecided(Infallible)` with an empty `match`.
- **Integer conversions.** `usize` to `u64` widens via `as` on 64-bit
  targets; `u32` total degrees are checked against `min(max_exponent, u32::MAX)`
  in `u64` before narrowing via `as u32`; `partial_degree` sums `u32`
  exponents in `u64`. Storage additions use `checked_add` and `saturating_add`.
- **Design rules.** Domain and syntax checks precede charges where
  specified; `validate_variables` charges per variable in ring construction
  and compares a name with logarithmically many of the names before it,
  `lookup_variable` and `compare_variable_lists` charge per comparison, and
  arithmetic, calculus, evaluation, substitution, expansion and conversion
  charge per step, while `same_name`, `copy_variables`,
  `prepare_terms`, `identity`, `term_cost`, `variable_bytes`, `bit_length`
  (at most 64 steps) and the monomial comparison helpers run without context
  charges (bounded by `max_nodes`, `max_input_bytes` or 64 bits); fields of
  `Monomial`, `MultivariateRing`, `MultivariatePolynomial` and
  `MultivariateTerms` are private; no interior mutability, threads, hash
  containers, floats or `unsafe` code are used; and the only `cfg` is
  `#[cfg(test)]` on `src/multivariate/tests.rs` and the test-only
  access/writer submodules `test_access` and `test_writer`.

```paths
src/multivariate.rs
src/multivariate
```

### Generated source mutants of the comparison core

Besides the 10 mutants that the target `monomial-orders` registers,
`cargo xtask formal mutants` makes small edits of its own, such as another
operator, another literal or `false` for a condition, in the 13 functions that
the target lists in `proves`
([source mutants](../../formal-verification.md#source-mutants)). The list
`verification/mutants/monomial-orders.json` records the hosted run `52093740730`
on commit `8fc33980e73cf03ef0a396830f1303aab35a40dc`: 40 edits, all rejected,
which means that an error of each build falls inside a theorem that the
obligations of the target list in `verification/targets.json`. No place was left
out: `not_unique` is 0.

The edits are in `compare_exponents`, `compare_lex`, `compare_reverse`,
`compare_blocks`, `partial_degree` and `compare_reverse_range`. The bodies of
the other seven functions hold nothing that the tool edits. A registered mutant
edits one of them, `Monomial::cmp`. No mutant of either kind edits
`MonomialOrder::block`, `compare_graded_reverse`, or `new`, `powers`, `degree`
and `partial_cmp` of `Monomial`.

One of the 40 rejected edits changes no result: `first <= end` for `first < end`
in `compare_blocks`, where the two branches agree when the two are equal. The
proofs reject it because they follow the text of the extracted code.

## Open obligations

The monomial-order comparison core (`src/multivariate/order.rs`) is proved at
tier A3 under the registered formal target `monomial-orders`
(`verification/targets.json`), covering all 13 comparison functions in
`start_from` and the derived `MonomialOrder::cmp`. Only `Display::fmt` on
`MonomialOrder` remains open, deferred to release 0.4.

| Obligation | Kind | Verified state | Carrier | Stage |
| --- | --- | --- | --- | --- |
| `src/multivariate/order.rs#MonomialOrder::fmt` | `code` | Neither | `Display::fmt` on `MonomialOrder` is outside the `monomial-orders` comparison core: no start item of that target reaches it. It writes its text through `fmt::Formatter`, and the proof of this formatting code is deferred to release 0.4. | `0.4` |

## Current deviations

None: the code and the tests follow every rule above.
