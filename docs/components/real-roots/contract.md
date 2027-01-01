# Real root isolation and algebraic numbers

This contract states exact real root isolation, closed-interval root counting,
interval refinement, mathematical root comparison, real algebraic number
arithmetic and evaluation, and complex root isolation, complex algebraic number
arithmetic, principal roots, dedicated projections, and evaluation over
$\mathbb{Q}$ in kalyx. It applies to the module `src/real_roots.rs` and its
submodules in `src/real_roots/`.

The [architecture](../../architecture.md#later-foundations) places this
component among the later foundations of release 0.2, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. The limits and charges belong to the
[context](../context/contract.md), errors and result states to
[errors and result states](../errors/contract.md), shared completeness to
[shared result types](../shared-results/contract.md), exact integers and
rationals to [exact numbers](../numbers/contract.md), univariate polynomials to
[polynomials](../polynomials/contract.md), and square-free decomposition and
multimodular GCD to [rational univariate algebra](../algebra/contract.md).

**Status.** Implemented in `src/real_roots.rs` and `src/real_roots/` at tier
A1 (tested with a written contract), covering real root isolation (with
command-entry integration and single-line `answer` serialization in
`kalyx::command` for `roots`, `count-roots`, and `refine`), the
`RealAlgebraic` library core, resultant arithmetic, exact `Evidence` zero test,
display, polynomial, rational-function, and ground algebraic term evaluation,
term-core level-1 algebraic constant embedding, `root(p, k)` input syntax,
command-entry integration (`Answer::RealAlgebraic` and the six operations
`alg`, `alg-root`, `radical`, `alg-compare`, `minpoly`, and `alg-at`, with
nested `algebraic-evaluation` cause frames on `alg-at` evaluation failures),
and the `ComplexAlgebraic` / `ComplexRoot` / `ComplexRoots` library core
(complex root isolation via the argument principle and signed subresultant
Sturm sequences, three-grade `(Re, Im)` ordering, resultant arithmetic,
principal roots, dedicated projections, display, and complex evaluation,
together with term-core complex constant embedding, `croot(p, k)` input
syntax, and command-entry integration via `Answer::ComplexAlgebraic`,
`Answer::ComplexRoots`, `Answer::Query`, and the eleven complex operations
`complex`, `complex-roots`, `complex-root`, `conjugate`, `norm2`,
`principal-root`, `complex-minpoly`, `complex-at`, `complex-equal`,
`complex-real`, and `complex-imag`).

## Scope

- **Included.**
  - Library types `RootCount`, `RealRoot`, `RealRoots`, `RealAlgebraic`,
    `ComplexAlgebraic`, `ComplexRoot`, `ComplexRoots`, and `FieldElement` in
    `kalyx::real_roots`.
  - Library operations `isolate_real_roots`, `count_real_roots`,
    `RealRoot::from_rational`, `RealRoot::compare`, `RealRoot::refine`,
    `RealRoots::refine`, `RealRoots::format_display`,
    `RootCount::format_display`, `RealAlgebraic::from_rational`,
    `RealAlgebraic::from_root`, `RealAlgebraic::minimal_polynomial`,
    `RealAlgebraic::is_zero`, `RealAlgebraic::equals`, `RealAlgebraic::compare`,
    `RealAlgebraic::negate`, `RealAlgebraic::reciprocal`, `RealAlgebraic::add`,
    `RealAlgebraic::subtract`, `RealAlgebraic::multiply`,
    `RealAlgebraic::divide`, `RealAlgebraic::power`, `RealAlgebraic::nth_root`,
    `RealAlgebraic::format_display`, `evaluate_polynomial`,
    `evaluate_rational_function`, `evaluate_algebraic_term`,
    `isolate_complex_roots`, `ComplexAlgebraic::from_rational`,
    `ComplexAlgebraic::from_real`, `ComplexAlgebraic::from_root`,
    `ComplexAlgebraic::minimal_polynomial`, `ComplexAlgebraic::is_zero`,
    `ComplexAlgebraic::equals`, `ComplexAlgebraic::conjugate`,
    `ComplexAlgebraic::negate`, `ComplexAlgebraic::reciprocal`,
    `ComplexAlgebraic::add`, `ComplexAlgebraic::subtract`,
    `ComplexAlgebraic::multiply`, `ComplexAlgebraic::divide`,
    `ComplexAlgebraic::power`, `ComplexAlgebraic::principal_root`,
    `ComplexAlgebraic::real_part`, `ComplexAlgebraic::imag_part`,
    `ComplexAlgebraic::norm2`, `ComplexAlgebraic::format_display`,
    `ComplexRoots::format_display`, `evaluate_complex_polynomial`,
    `evaluate_complex_rational_function`, `evaluate_complex_term`,
    `resolve_number_field_embedding`, `number_field_from_polynomial`,
    `number_field_from_embedding`, `number_field_embedding`,
    `evaluate_field_element`, `format_number_field`, and `FieldElement`
    construction, arithmetic, inversion, power, equality, zero test, complex
    embedding evaluation, and display.
  - Primitive integer Sturm remainder sequences, homogeneous integer Horner
    sign evaluation, iterative Cauchy-bound bisection with exact dyadic midpoint
    deflation, strict pairwise hull separation, complex root isolation on
    irreducible factors via Cauchy bounds, Mahler–Landau separation bands, and
    signed subresultant Sturm winding counts with root-free split-line shifting,
    three-grade `(Re, Im)` ordering without $d^2$-degree projections, resultant
    arithmetic via `kalyx::algebra::subresultant_resultant`, square-free
    reduction via `kalyx::algebra::yun_squarefree`, and minimal-polynomial
    canonicalization via `kalyx::algebra::factor_univariate`.
  - Command-entry `Answer::Roots`, `Answer::RootCount`, `Answer::RealAlgebraic`,
    `Answer::ComplexAlgebraic`, and `Answer::ComplexRoots` variants (plus
    `Answer::Query` for `complex-equal`), single-line `answer` display grammars
    (`roots`, `root-count`, `real-algebraic`, `complex-algebraic`,
    `complex-roots`), and command dispatch for `roots`, `count-roots`,
    `refine`, `alg`, `alg-root`, `radical`, `alg-compare`, `minpoly`, `alg-at`,
    `complex`, `complex-roots`, `complex-root`, `conjugate`, `norm2`,
    `principal-root`, `complex-minpoly`, `complex-at`, `complex-equal`,
    `complex-real`, and `complex-imag` in
    [the command entry](../command/contract.md).
- **Excluded, with their owners.**
  - Algebraic number field extensions in the command layer: the number fields
    component of release 0.2.
  - Real sets and interval arithmetic (`RealSet`, `Icc`, `Ioo`, `ineq`): the
    real sets and inequalities component of release 0.2.

## Interface

The module `kalyx::real_roots` exports:

- `RootCount`, deriving `Clone`, `Copy`, `Debug`, `PartialEq`, and `Eq`, and
  implementing `StorageCost`, with:
  - `distinct(&self) -> usize`
  - `with_multiplicity(&self) -> usize`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `RealRoot`, deriving `Clone` and `Debug` (without `PartialEq` or `Eq`, per
  [convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)),
  with:
  - `rational(&self) -> Option<&Rational>`
  - `defining_polynomial(&self) -> Option<&Polynomial<Rationals>>`
  - `interval(&self) -> (&Rational, &Rational)`
  - `multiplicity(&self) -> u64`
  - `refine(&self, max_width: &Rational, context: &mut Context) -> Result<Self>`
  - `from_rational(value: &Rational, context: &mut Context) -> Result<Self>`
  - `compare(&self, other: &Self, context: &mut Context) -> Result<Ordering>`
- `RealRoots`, deriving `Clone` and `Debug` (without `PartialEq` or `Eq`,
  implementing `StorageCost`), with:
  - `variable(&self) -> &str`
  - `roots(&self) -> &[RealRoot]`
  - `count(&self) -> RootCount`
  - `completeness(&self) -> Completeness`
  - `storage(&self) -> Storage`
  - `refine(&self, max_width: &Rational, context: &mut Context) -> Result<Self>`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `isolate_real_roots(ring: &PolynomialRing<Rationals>, polynomial: &Polynomial<Rationals>, context: &mut Context) -> Result<RealRoots>`
- `count_real_roots(polynomial: &Polynomial<Rationals>, lower: Option<&Rational>, upper: Option<&Rational>, context: &mut Context) -> Result<RootCount>`
- `RealAlgebraic`, deriving `Clone` and `Debug` (without `PartialEq`, `Eq`,
  `Ord`, or `Hash`, per
  [convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality),
  not `Send`, implementing `StorageCost`), with:
  - `from_rational(value: &Rational, context: &mut Context) -> Result<Self>`
  - `from_root(polynomial: &Polynomial<Rationals>, index: u64, context: &mut Context) -> Result<Self>`
  - `as_rational(&self) -> Option<&Rational>`
  - `degree(&self) -> u64`
  - `root_index(&self) -> usize`
  - `isolating_interval(&self) -> (&Rational, &Rational)` and `interval(&self) -> (&Rational, &Rational)`
  - `storage(&self) -> Storage`
  - `is_zero(&self) -> Evidence`
  - `minimal_polynomial(&self, ring: &PolynomialRing<Rationals>, context: &mut Context) -> Result<Polynomial<Rationals>>`
  - `equals(&self, other: &Self, context: &mut Context) -> Result<bool>`
  - `compare(&self, other: &Self, context: &mut Context) -> Result<Ordering>`
  - `negate(&self, context: &mut Context) -> Result<Self>`
  - `reciprocal(&self, context: &mut Context) -> Result<Self>`
  - `add(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `subtract(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `multiply(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `divide(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `power(&self, exponent: i64, context: &mut Context) -> Result<Self>`
  - `nth_root(&self, degree: u64, context: &mut Context) -> Result<Self>`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `evaluate_polynomial(polynomial: &Polynomial<Rationals>, point: &RealAlgebraic, context: &mut Context) -> Result<RealAlgebraic>`
- `evaluate_rational_function(function: &RationalFunction, point: &RealAlgebraic, context: &mut Context) -> Result<RealAlgebraic>`
- `evaluate_algebraic_term(term: &Term, context: &mut Context) -> Result<RealAlgebraic>`
- `ComplexAlgebraic`, deriving `Clone` and `Debug` (without `PartialEq`, `Eq`,
  `Ord`, or `Hash`, implementing `StorageCost`, and not `Send`), with:
  - `from_rational(value: &Rational, context: &mut Context) -> Result<Self>`
  - `from_real(value: &RealAlgebraic, context: &mut Context) -> Result<Self>`
  - `from_root(polynomial: &Polynomial<Rationals>, index: u64, context: &mut Context) -> Result<Self>`
  - `as_real(&self) -> Option<&RealAlgebraic>`
  - `as_rational(&self) -> Option<&Rational>`
  - `degree(&self) -> u64`
  - `root_index(&self) -> usize`
  - `isolating_rectangle(&self) -> (&Rational, &Rational, &Rational, &Rational)`
  - `storage(&self) -> Storage`
  - `is_zero(&self) -> Evidence`
  - `minimal_polynomial(&self, ring: &PolynomialRing<Rationals>, context: &mut Context) -> Result<Polynomial<Rationals>>`
  - `equals(&self, other: &Self, context: &mut Context) -> Result<Evidence>`
  - `conjugate(&self, context: &mut Context) -> Result<Self>`
  - `negate(&self, context: &mut Context) -> Result<Self>`
  - `reciprocal(&self, context: &mut Context) -> Result<Self>`
  - `add(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `subtract(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `multiply(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `divide(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `power(&self, exponent: i64, context: &mut Context) -> Result<Self>`
  - `principal_root(&self, degree: u64, context: &mut Context) -> Result<Self>`
  - `real_part(&self, context: &mut Context) -> Result<RealAlgebraic>`
  - `imag_part(&self, context: &mut Context) -> Result<RealAlgebraic>`
  - `norm2(&self, context: &mut Context) -> Result<RealAlgebraic>`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `ComplexRoot`, deriving `Clone` and `Debug` (without `PartialEq` or `Eq`),
  with:
  - `value(&self) -> &ComplexAlgebraic`
  - `multiplicity(&self) -> u64`
  - `storage(&self) -> Storage`
- `ComplexRoots`, deriving `Clone` and `Debug` (without `PartialEq` or `Eq`,
  implementing `StorageCost`), with:
  - `variable(&self) -> &str`
  - `roots(&self) -> &[ComplexRoot]`
  - `count(&self) -> RootCount`
  - `completeness(&self) -> Completeness`
  - `storage(&self) -> Storage`
  - `format_display(&self, context: &mut Context) -> Result<String>`
- `isolate_complex_roots(ring: &PolynomialRing<Rationals>, polynomial: &Polynomial<Rationals>, context: &mut Context) -> Result<ComplexRoots>`
- `evaluate_complex_polynomial(polynomial: &Polynomial<Rationals>, point: &ComplexAlgebraic, context: &mut Context) -> Result<ComplexAlgebraic>`
- `evaluate_complex_rational_function(function: &RationalFunction, point: &ComplexAlgebraic, context: &mut Context) -> Result<ComplexAlgebraic>`
- `evaluate_complex_term(term: &Term, context: &mut Context) -> Result<ComplexAlgebraic>`
- `resolve_number_field_embedding(polynomial: &Polynomial<Rationals>, embedding: &ComplexAlgebraic, context: &mut Context) -> Result<u64>`
- `number_field_from_polynomial(polynomial: &Polynomial<Rationals>, embedding: u64, context: &mut Context) -> Result<NumberField>`
- `number_field_from_embedding(polynomial: &Polynomial<Rationals>, embedding: &ComplexAlgebraic, context: &mut Context) -> Result<NumberField>`
- `number_field_embedding(field: &NumberField, context: &mut Context) -> Result<ComplexAlgebraic>`
- `evaluate_field_element(field: &NumberField, element: &NumberFieldElement, context: &mut Context) -> Result<ComplexAlgebraic>`
- `format_number_field(field: &NumberField, context: &mut Context) -> Result<String>`
- `FieldElement`, deriving `Clone` and `Debug` (without `PartialEq`, `Eq`,
  `Ord`, or `Hash`, implementing `StorageCost`), with:
  - `new(field: NumberField, element: NumberFieldElement, context: &mut Context) -> Result<Self>`
  - `from_term(field: NumberField, term: &Term, context: &mut Context) -> Result<Self>`
  - `field(&self) -> &NumberField`
  - `element(&self) -> &NumberFieldElement`
  - `is_zero(&self) -> Evidence`
  - `storage(&self) -> Storage`
  - `equals(&self, other: &Self, context: &mut Context) -> Result<Evidence>`
  - `negate(&self, context: &mut Context) -> Result<Self>`
  - `inverse(&self, context: &mut Context) -> Result<Self>`
  - `add(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `subtract(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `multiply(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `divide(&self, other: &Self, context: &mut Context) -> Result<Self>`
  - `power(&self, exponent: i64, context: &mut Context) -> Result<Self>`
  - `to_complex(&self, context: &mut Context) -> Result<ComplexAlgebraic>`
  - `format_display(&self, context: &mut Context) -> Result<String>`

Every public function and fallible method takes `context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last)). All
record fields remain private
([convention 11](../../conventions/public-api.md#11-no-unchecked-constructors)).
No item of `kalyx::real_roots` is re-exported at the crate root.

## Operations

### RLR-R01

**Domain, square-free decomposition, and failure mapping.** Both
`isolate_real_roots` and `count_real_roots` reject the identically zero
polynomial with `FaultKind::OutsideDomain` (including point intervals
`[a, a]`). Nonzero constant polynomials produce an empty `RealRoots` with
`Completeness::Complete` or `RootCount { distinct: 0, with_multiplicity: 0 }`.
Positive-degree polynomials decompose into monic square-free components via
`kalyx::algebra::yun_squarefree`, preserving the positive multiplicity of each
component. Broken internal invariants map to `FaultKind::Internal` rather than
panicking ([convention 12](../../conventions/public-api.md#12-no-panic)), while
any legitimate algorithmic give-up maps to `Settled::State(MathState::NotApplicable)`
([convention 2](../../conventions/public-api.md#2-errors-separate-from-result-states)).

### RLR-R02

**Ordering and root representation (`isolate_real_roots`).** `isolate_real_roots`
returns all distinct real roots in strictly increasing mathematical order with
pairwise strictly disjoint hulls (`upper_i < lower_{i+1}`) and
`Completeness::Complete`. Roots from degree-1 square-free components and exact
dyadic midpoints hit during bisection (which deflate the component by `(x - mid)`
before continuing) are represented as exact rational point intervals `[r, r]`
with `defining_polynomial() == None`. Remaining roots are represented as strict
open intervals `(lower, upper)` (`lower < upper`, neither endpoint a root) with
a monic square-free defining polynomial of degree at least `2`.
`isolate_real_roots` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
this ordering and representation choice: it is stated only in documentation and
is not named in the result.

### RLR-R03

**Closed-interval root counting (`count_real_roots`).** `count_real_roots`
counts distinct and multiplicity-weighted roots in the closed interval
`[lower, upper]`, where equal endpoints `[a, a]` count the root at `a` when
`polynomial(a) == 0`, `lower == None` denotes $-\infty$, and `upper == None`
denotes $+\infty$. When both bounds are present and `lower > upper`,
`count_real_roots` fails with `FaultKind::InvalidInterval`. `count_real_roots`
does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
closed-endpoint inclusion and bound omission.

### RLR-R04

**Interval refinement (`RealRoot::refine` and `RealRoots::refine`).**
Refinement requires `max_width > 0` and fails with `FaultKind::InvalidInterval`
when `max_width <= 0`. Receivers and `max_width` are re-validated against
`context` before work. Rational point roots `[r, r]` remain unchanged.
Open-interval roots whose width already satisfies `upper - lower <= max_width`
pass without shrinking; otherwise iterative bisection narrows `(lower, upper)`
until `upper - lower <= max_width`, caching the left-endpoint sign locally and
promoting any exact midpoint hit to `[mid, mid]`. Failure or cancellation
leaves `&self` and `context.retained()` unchanged. Refinement does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
the inclusive width bound `<= max_width` and preservation of point roots.

### RLR-R05

**Embedding and mathematical comparison (`RealRoot::from_rational` and
`RealRoot::compare`).** `RealRoot::from_rational` validates `value` against
`max_integer_bits` and `Value` storage and embeds `[value, value]` with
multiplicity `1`. `RealRoot::compare` defines a mathematical total order over
roots that is independent of multiplicity, defining-polynomial variable name,
and interval width: disjoint intervals decide immediately by endpoint comparison,
rational points inside an open interval decide by sign evaluation, and
overlapping open intervals test equivalence via shared polynomial Sturm counting
or `multimodular_gcd` Sturm counting before iteratively bisecting until
separated.

### RLR-R06

**Primitive integer Sturm sequences and iterative execution.** For every
component of degree at least `2`, `Sturm` converts the polynomial to primitive
integer form using a strictly positive scale factor (`lcm_den / content > 0`) so
all signs are preserved, computes each remainder using strictly positive leading
multipliers `|lc(b)| > 0`, and normalizes remainders by `-rem / content` with
strictly positive `content = gcd > 0`. Point signs are evaluated by homogeneous
exact integer Horner evaluation. All algorithms are strictly iterative without
native call-stack recursion ([convention 15](../../conventions/public-api.md#15-depth)).

### RLR-R07

**Canonical real algebraic identity, construction, and order (`RealAlgebraic`).**
Every `RealAlgebraic` value is stored in canonical form: degree-$1$ values fold
to an exact `Rational`, and every irrational real algebraic number is uniquely
identified by `(minpoly, index)` where `minpoly` is its monic irreducible
minimal polynomial over $\mathbb{Q}$ of degree at least `2` (certified by
`kalyx::algebra::factor_univariate`) and `index` is its 0-based ascending index
among the distinct real roots of `minpoly`, paired with a cached strict open
isolating interval `(lower, upper)` (`lower < upper`, neither endpoint a root).
`RealAlgebraic::from_root` rejects zero and constant polynomials and
out-of-range indices with `FaultKind::OutsideDomain` and bounds `index` against
`max_exponent`. `minimal_polynomial` returns $x - q$ for a rational $q$ and the
rebuilt monic irreducible minimal polynomial in the requested `ring` for an
irrational value. `equals` decides mathematically by charged structural
comparison of `(minpoly, index)` without interval refinement. `compare` defines
the exact real total order, deciding immediately for equal or shared minimal
polynomials and iteratively bisecting local interval copies for distinct
irreducible minimal polynomials without mutating either operand. `RealAlgebraic`
does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
its canonical `(minpoly, index)` representation and fixed `"x"` display variable
convention: both are stated only in documentation and are not named in the
result.

### RLR-R08

**Resultant arithmetic, powers, and real $n$-th roots.** Rational operands use
exact rational fast paths; irrational-with-rational sums and products shift or
scale the minimal polynomial directly without factoring. General irrational sums
and products build the composed resultant polynomial
$R_+(x) = \mathrm{Res}_y(p(y), q(x - y))$ or
$R_\times(x) = \mathrm{Res}_y(p(y), y^e q(x / y))$ via
`kalyx::algebra::subresultant_resultant` and exact Newton interpolation over
$\mathbb{Q}$, reduce to square-free form via `kalyx::algebra::yun_squarefree`,
adaptively refine operand intervals until a single real root of $\mathrm{sqf}(R)$
lies strictly inside the resulting interval, and canonicalize via
`kalyx::algebra::factor_univariate`. `reciprocal`, `divide`, and negative
powers of zero reject zero with `FaultKind::DivisionByZero` before charging
work. Integer powers satisfy $0^0 = 1$ and bound $|e|$ against `max_exponent`.
`nth_root` uses the real branch: `degree == 0` fails with
`FaultKind::OutsideDomain`, `degree` is checked against `max_exponent`, odd
degrees preserve the sign of the radicand, and even degrees return the unique
nonnegative real root for $\alpha \ge 0$ and fail with
`FaultKind::OutsideDomain` for $\alpha < 0$. `power` and `nth_root` do not
follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
the $0^0 = 1$ and real-branch odd/even root conventions.

### RLR-R09

**Exact zero test via `Evidence` (`RealAlgebraic::is_zero`).**
`RealAlgebraic::is_zero(&self) -> Evidence` returns `Evidence::Proved` for
rational `0` and `Evidence::Refuted` for every nonzero rational and every
irrational real algebraic number (since an irreducible polynomial of degree at
least `2` over $\mathbb{Q}$ never has `0` as a root). It never returns
`Evidence::NumericEvidence` or `Evidence::Unknown`, takes no `Context`, and
charges nothing.

### RLR-R10

**Polynomial, rational-function, and ground algebraic term evaluation.**
`evaluate_polynomial` reduces $p \bmod m$ when evaluating at an irrational point
with minimal polynomial $m$ (so $p(\alpha) = 0 \iff m \mid p$ decides without
resultants) and evaluates nonzero positive-degree remainders $r$ via the
degree-$\deg m$ characteristic resultant $\mathrm{Res}_y(m(y), x - r(y))$ and
exact rational interval Horner enclosure. `evaluate_rational_function` checks
every preserved condition in `RationalFunction::conditions()` first, rejecting
any pole or removable hole whose condition evaluates to `Evidence::Proved` zero
with `FaultKind::OutsideDomain`, and rejects a zero denominator with
`FaultKind::DivisionByZero`. `evaluate_algebraic_term` traverses ground terms
iteratively on an explicit heap stack, evaluates zero-coefficient product and
sum witnesses strictly, rejects unbound symbols with `FaultKind::UnknownSymbol`,
and rejects non-algebraic constants, conditions, or unsupported calls with
`FaultKind::OutsideDomain`. A `piecewise`, `substitute` or `derivative` that a
[witness](../terms/contract.md#negative-exponents-and-witnesses) keeps is an
unsupported call, as in `2 + 0*piecewise(2 > 1, 1, 1/sqrt(2))`; the same holds
for complex evaluation and for number-field elements.

When command-entry evaluation attaches a nested `algebraic-evaluation` step
frame for rational-function algebraic evaluation, its step operand indices are:

| Index | Operand |
| --- | --- |
| `0` | Rational function expression |
| `1` | Real algebraic evaluation point |

### RLR-R11

**Canonical complex algebraic identity and representation (`ComplexAlgebraic`).**
Every `ComplexAlgebraic` value is stored in canonical minimal-polynomial form:
real values fold into `RealAlgebraic`, and non-real values carry a single monic
irreducible minimal polynomial $m \in \mathbb{Q}[x]$ of degree at least `2`,
their 0-based `(Re, Im)` ascending index among all distinct complex roots of
$m$, and a cached dyadic isolating rectangle `(re_lo, re_hi, im_lo, im_hi)`
lying strictly in the upper half-plane (`im_lo > 0`) or as the exact conjugate
mirror in the lower half-plane (`im_hi < 0`). A `ComplexAlgebraic` is never
stored as a pair of `RealAlgebraic` values, keeps all fields private, omits
`PartialEq`, `Eq`, `Ord`, and `Hash` ([convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)),
and is not `Send`. `ComplexAlgebraic::from_root` rejects zero and constant
polynomials and out-of-range indices with `FaultKind::OutsideDomain` and bounds
`index` against `max_exponent`. `ComplexAlgebraic` and `isolate_complex_roots`
do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
their canonical `(minpoly, index)` identity in `(Re, Im)` order and fixed `"x"`
display variable convention.

The [encoding of values](../encoding/contract.md#erased-polynomials-0x4e-and-algebraic-numbers)
writes the identity without the isolating data. The crate-internal `RootIdentity`
holds it: the nonzero coefficients of $m$ and an index. The two `from_identity`
functions build the number again; they return no number for a reducible polynomial
or an index without a root. `ComplexAlgebraic::index_among_all_roots` gives the index
among all roots of $m$ also for a real value, whose own index counts the real roots;
for an irrational one it isolates all roots of $m$.

### RLR-R12

**Complex root isolation (`isolate_complex_roots`, `ComplexRoot`, `ComplexRoots`).**
`isolate_complex_roots` rejects the zero polynomial with
`FaultKind::OutsideDomain`, returns an empty `Completeness::Complete` list for
nonzero constants, and otherwise factors the polynomial into monic irreducible
factors over $\mathbb{Q}$ via `kalyx::algebra::factor_univariate`. Real roots
of each factor come from `isolate_real_roots`; upper-half-plane non-real roots
are isolated inside $[-B, B] \times [c_0, B]$ (where $B = 2^m$ is a strict
Cauchy root bound and $c_0 = 2^{-k}$ is a Mahler–Landau separation band with
$3 \cdot 4^k \ge 4 d^{d+2} \|f\|_2^{2(d-1)}$, with the least such $k$ under
every limit, so that the rectangles and their storage cost depend on the
polynomial alone) by iterative quadtree subdivision
using Eisermann's algebraic winding number computed from signed subresultant
Sturm sequences along each edge, with root-on-line detection via $\gcd(A, B)$
and deterministic dyadic split-line shifting (`mid`, `mid +/- w/4`, ...).
Lower-half-plane roots take the exact conjugate mirror of their
upper-half-plane rectangles. Distinct roots across all factors are ordered
strictly ascending by `(Re, Im)` with pairwise strictly disjoint isolating
regions. Isolation builds no polynomial of degree above $\deg m$, uses no
floating-point operations, and isolates all three complex roots of $x^3 - 2$
within default limits.

### RLR-R13

**Three-grade `(Re, Im)` ordering and no-projection invariant.**
Ordering two complex roots compares real parts first and imaginary parts
second. When real-part intervals overlap, three grades decide equality of real
parts without mutating operands and without building any polynomial of degree
above $\max(d_1, d_2)$: (1) conjugate pair with the same minimal polynomial and
mirrored rectangles; (2) simplest rational vertical line $a$ in the real-part
overlap tested via $\gcd(A, B)$ on $\mathrm{Re}(z) = a$; (3) iterative local
refinement until real-part intervals separate or the sum of their widths falls
below the exact separation bound
$\delta_{\mathrm{Re}} = \frac{1}{2\ell_1\ell_2}(2\ell_1\ell_2(B_1+B_2))^{-(d_1^2 d_2^2 - 1)}$,
reporting `ResourceLimit` rather than an approximate answer when limits are too
tight. The number of bits at which the refinement stops follows from the two
polynomials alone and does not depend on `max_integer_bits`. Neither representation, isolation, equality, nor ordering calls any
$d^2$-degree projection; a `#[cfg(test)]` thread-local call counter verifies
that `projection_call_count()` remains `0` across those paths and increments
only inside `real_part`, `imag_part`, and `norm2`.

### RLR-R14

**Exact `Evidence` zero test and equality (`is_zero`, `equals`).**
`ComplexAlgebraic::is_zero(&self) -> Evidence` returns `Evidence::Proved` for
rational `0` and `Evidence::Refuted` for every nonzero real and every non-real
value without charging `Context`. `ComplexAlgebraic::equals(&self, other, context) -> Result<Evidence>`
decides equality by charged structural comparison of canonical identities,
returning `Evidence::Proved` or `Evidence::Refuted` without rectangle
refinement or $d^2$-degree projections, and never returns `NumericEvidence` or
`Unknown`.

### RLR-R15

**Complex resultant arithmetic, conjugation, powers, and principal roots.**
`conjugate` preserves real values and maps non-real values to their exact
mirrored conjugate of the same minimal polynomial. Real/real operands delegate
to `RealAlgebraic`; non-real with rational shifts or scales the minimal
polynomial directly. General sums and products build the composed resultant
$R_+(x) = \mathrm{Res}_y(p(y), q(x - y))$ or
$R_\times(x) = \mathrm{Res}_y(p(y), y^e q(x/y))$ via `subresultant_resultant`
and exact Newton interpolation, reduce to square-free form via
`yun_squarefree`, adaptively refine operand boxes until a single root of
$\mathrm{sqf}(R)$ lies inside the enclosing box, fold real results into
`RealAlgebraic`, and canonicalize non-real results via `factor_univariate`.
`reciprocal`, `divide`, and negative powers of zero reject zero with
`FaultKind::DivisionByZero` before charging work; integer powers satisfy
$0^0 = 1$, bound $|e|$ against `max_exponent`, and reduce $x^{|e|} \bmod m(x)$
for non-real bases. `principal_root` uses the principal branch
$\mathrm{Arg} \in (-\pi, \pi]$ (so negative reals take $+\pi$ and
`principal_root(-8, 3) = 1 + i*sqrt(3)`), rejects `degree == 0` with
`FaultKind::OutsideDomain`, and bounds `degree` against `max_exponent`.
`ComplexAlgebraic::power` and `ComplexAlgebraic::principal_root` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
the $0^0 = 1$ and principal-argument branch conventions.

### RLR-R16

**Dedicated projections and complex evaluation (`real_part`, `imag_part`, `norm2`, `evaluate_complex_*`).**
`real_part`, `imag_part`, and `norm2` are the only operations permitted to
compute $d^2$-degree projections: real and degree-$2$ non-real values take
closed-form fast paths, and higher-degree non-real values compute
$\mathrm{Res}_y(m(y), m(2x - y))$, $\mathrm{Res}_y(m(y), m(y - t))/(-t)^d$
evaluated at $t^2 = -4 x^2$ (purely rational coefficients), and
$\mathrm{Res}_y(m(y), y^d m(x/y))$ respectively. `evaluate_complex_polynomial`
reduces $p \bmod m$ and uses the degree-$d$ characteristic resultant with
complex interval Horner enclosure; `evaluate_complex_rational_function` checks
every preserved condition in `RationalFunction::conditions()` first (rejecting
poles and removable holes with `FaultKind::OutsideDomain` and zero denominators
with `FaultKind::DivisionByZero`); `evaluate_complex_term` evaluates ground
terms iteratively on an explicit heap stack with `i`, real and complex
algebraic constants, principal-branch `sqrt`/`rootn`, and strict
zero-coefficient witnesses,
rejecting unbound symbols with `FaultKind::UnknownSymbol` and non-algebraic
constants or unsupported calls with `FaultKind::OutsideDomain`.

### RLR-R17

**Complex embeddings of algebraic number fields.**
`resolve_number_field_embedding` validates that `polynomial` has degree at least
`1` and that `evaluate_complex_polynomial(polynomial, embedding, context)` is
`Evidence::Proved` zero (rejecting zero/constant polynomials and non-root
candidates with `FaultKind::OutsideDomain`), and returns the unique 0-based
canonical complex root index of `embedding` among all distinct complex roots of
`polynomial` ordered strictly ascending by `(Re, Im)` (so real roots of degree
at least `2`, such as $\sqrt[3]{2}$ of $x^3 - 2$, receive their all-complex-root
index rather than their real-root index). `number_field_from_polynomial` and
`number_field_from_embedding` certify irreducibility through
`kalyx::algebra::factor_univariate` (rejecting zero, constant, reducible, and
repeated-factor polynomials with `FaultKind::OutsideDomain`) and construct the
parent exclusively through `NumberField::with_embedding` from the certified
`IrreducibleCertificate`. `number_field_embedding` and `evaluate_field_element`
require a selected embedding (`field.embedding().is_some()`, else
`FaultKind::OutsideDomain`) and evaluate via `ComplexAlgebraic::from_root` and
`evaluate_complex_polynomial` without $d^2$-degree projections or floating-point
arithmetic. `resolve_number_field_embedding`, `number_field_from_polynomial`,
`number_field_from_embedding`, `number_field_embedding`, and
`format_number_field` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
their 0-based `(Re, Im)` root indexing and `"x"` minimal-polynomial display
variable convention.

### RLR-R18

**Paired number-field elements (`FieldElement`).** `FieldElement` pairs an owned
`NumberField` parent with its reduced `NumberFieldElement`, keeps both fields
private, and omits `PartialEq`, `Eq`, `Ord`, and `Hash`. Every binary operation
(`add`, `subtract`, `multiply`, `divide`, `equals`) calls `require_same_parent`
first, rejecting elements from fields with different minimal polynomials or
different selected embeddings with `FaultKind::VariableMismatch` (before testing
for a zero divisor in `divide`). `FieldElement::from_term` evaluates rational
expressions in the fixed local generator symbol `"a"` iteratively on an explicit
heap stack (no native recursion), rejecting any symbol other than `"a"` with
`FaultKind::UnknownSymbol`, constants/conditions/calls with
`FaultKind::OutsideDomain`, and zero inverses with `FaultKind::DivisionByZero`.
`FieldElement::power` bounds $|e|$ against `max_exponent`, defines $0^0 = 1$,
and rejects negative powers of zero with `FaultKind::DivisionByZero`.
`FieldElement::to_complex` delegates to `evaluate_field_element`, forming an
exact field homomorphism into `ComplexAlgebraic` (commuting with `+`, `-`, `*`,
`/`, `inverse`, and `negate`). `FieldElement` and `evaluate_field_element` do
not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
the fixed local generator symbol `"a"` and $0^0 = 1$ power convention.

## Display

The seven answer value kinds (`roots`, `root-count`, `real-algebraic`,
`complex-algebraic`, `complex-roots`, `number-field`, and `field-element`) are
serialized as 8-field `answer` lines by `kalyx::command::serialize`, with
condition `-` and assumptions `-`, as [the output lines](../../semantics.md#output-lines) state:

- **`roots`** (`RealRoots::format_display`): single-line printable ASCII
  ```text
  roots-text   = "[]"
               | root-entry , { "; " , root-entry } ;
  root-entry   = rational-text , "; multiplicity: " , multiplicity
               | "root(" , poly-text , ", (" , rational-text , ", " , rational-text , ")); multiplicity: " , multiplicity ;
  ```
  where empty `roots` produces `"[]"`, an exact rational root `[r, r]`
  (`defining_polynomial() == None`) writes `<rational>; multiplicity: <N>`,
  and an open-interval root `(l, u)` with defining polynomial `p` writes
  `root(<poly>, (<lower>, <upper>)); multiplicity: <N>`, formatting `<poly>` via
  `PolynomialRing::new(Rationals, self.variable(), context)?.to_term(p, context)?.display(context)?`
  and each rational via `Term::number(..., context)?.display(context)?`.
- **`root-count`** (`RootCount::format_display`): single-line printable ASCII
  ```text
  root-count-text = "distinct: " , count , "; with multiplicity: " , count ;
  ```
- **`real-algebraic`** (`RealAlgebraic::format_display`): single-line printable
  ASCII
  ```text
  real-algebraic-text = rational-text
                      | "root(" , poly-text , ", " , root-index , ")" ;
  ```
  where a degree-$1$ value writes its canonical rational text via
  `Term::number(..., context)?.display(context)?`, and an irrational value
  writes `root(<poly>, <index>)` with `<poly>` formatted in canonical variable
  `"x"` via `PolynomialRing::new(Rationals, "x", context)?.to_term(minpoly, context)?.display(context)?`
  and `<index>` written as a 0-based unsigned decimal integer.
- **`complex-algebraic`** (`ComplexAlgebraic::format_display`): single-line
  printable ASCII
  ```text
  complex-algebraic-text = real-algebraic-text
                         | "croot(" , poly-text , ", " , root-index , ")" ;
  ```
  where real values delegate to `RealAlgebraic::format_display` and non-real
  values write `croot(<poly>, <index>)` with `<poly>` formatted in canonical
  variable `"x"` and `<index>` written as the 0-based unsigned decimal all-root
  `(Re, Im)` index.
- **`complex-roots`** (`ComplexRoots::format_display`): single-line printable
  ASCII
  ```text
  complex-roots-text = "[]"
                     | complex-root-entry , { "; " , complex-root-entry } ;
  complex-root-entry = complex-algebraic-text , "; multiplicity: " , multiplicity ;
  ```
- **`number-field`** (`format_number_field`): single-line printable ASCII
  ```text
  number-field-text = "field(" , poly-text , ", " , root-index , ")" ;
  ```
  where `<poly-text>` is the canonical term display of the monic minimal
  polynomial in canonical variable `"x"` and `<root-index>` is the 0-based
  unsigned decimal all-root `(Re, Im)` embedding index. Fails with
  `FaultKind::OutsideDomain` (charging zero output bytes) when the field has no
  selected embedding.
- **`field-element`** (`FieldElement::format_display`): single-line printable
  ASCII
  ```text
  field-element-text = "field_element(" , number-field-text , ", " , elem-text , ")" ;
  ```
  where `<elem-text>` is the canonical term display of the reduced element
  polynomial in canonical generator `"a"`. Fails with `FaultKind::OutsideDomain`
  (charging zero output bytes) when the parent field has no selected embedding.

Every delimiter, label, parenthesis, and decimal count, index, or multiplicity
is charged to `context` via `Context::charge_output` before being appended, and
each polynomial or rational segment charges its own bytes through
`Term::display`, so `Context::output_used()` equals the exact byte count
written. Exceeding `max_output_bytes` or `max_work`, or hitting cancellation or
a deadline, fails and returns no partial output
([convention 10](../../conventions/public-api.md#10-bounded-output)).

## Command interface

Each operation is registered in the single dispatch table of
[the dispatch table](../command/contract.md#the-dispatch-table) and follows
[the request and its order](../command/contract.md#the-request-and-its-order).
In a session an operand may also be the
[name of a stored value](../session/contract.md#bound-names-in-operands) or hold
such names; the rest of this section is about a text without them:

| Operation | Signature | Result |
| --- | --- | --- |
| `roots` | `input`; no table roles; `variable` | `Answer::Roots` (`answer` line, kind `roots`) |
| `count-roots` | `input`; optional roles `lower` and `upper` (start symbol `input`, defaulting to $-\infty$ and $+\infty$); `variable` | `Answer::RootCount` (`answer` line, kind `root-count`) |
| `refine` | `input`; required role `width` (start symbol `input`); `variable` | `Answer::Roots` (`answer` line, kind `roots`) |
| `alg` | `input`; no table roles; `variable` ignored | `Answer::RealAlgebraic` (`answer` line, kind `real-algebraic`) |
| `alg-root` | `input`; required role `index` (start symbol `input`); `variable` | `Answer::RealAlgebraic` (`answer` line, kind `real-algebraic`) |
| `radical` | `input`; required role `degree` (start symbol `input`); `variable` ignored | `Answer::RealAlgebraic` (`answer` line, kind `real-algebraic`) |
| `alg-compare` | `input`; required role `right` (start symbol `input`); `variable` ignored | `Answer::Term` (`value` line: `-1`, `0`, or `1`) |
| `minpoly` | `input`; no table roles; `variable` | `Answer::Term` (`value` line: monic irreducible polynomial in `variable`) |
| `alg-at` | `input`; required role `point` (start symbol `input`); `variable` | `Answer::RealAlgebraic` (`answer` line, kind `real-algebraic`) |
| `complex` | `input`; no table roles; `variable` ignored | `Answer::ComplexAlgebraic` (`answer` line, kind `complex-algebraic`) |
| `complex-roots` | `input`; no table roles; `variable` | `Answer::ComplexRoots` (`answer` line, kind `complex-roots`) |
| `complex-root` | `input`; required role `index` (start symbol `input`); `variable` | `Answer::ComplexAlgebraic` (`answer` line, kind `complex-algebraic`) |
| `conjugate` | `input`; no table roles; `variable` ignored | `Answer::ComplexAlgebraic` (`answer` line, kind `complex-algebraic`) |
| `norm2` | `input`; no table roles; `variable` ignored | `Answer::RealAlgebraic` (`answer` line, kind `real-algebraic`) |
| `principal-root` | `input`; required role `degree` (start symbol `input`); `variable` ignored | `Answer::ComplexAlgebraic` (`answer` line, kind `complex-algebraic`) |
| `complex-minpoly` | `input`; no table roles; `variable` | `Answer::Term` (`value` line: monic irreducible polynomial in `variable`) |
| `complex-at` | `input`; required role `point` (start symbol `input`); `variable` | `Answer::ComplexAlgebraic` (`answer` line, kind `complex-algebraic`) |
| `complex-equal` | `input`; required role `right` (start symbol `input`); `variable` ignored | `Answer::Query` (`answer` line, kind `query`, condition `-`, scope `-`) |
| `complex-real` | `input`; no table roles; `variable` ignored | `Answer::RealAlgebraic` (`answer` line, kind `real-algebraic`) |
| `complex-imag` | `input`; no table roles; `variable` ignored | `Answer::RealAlgebraic` (`answer` line, kind `real-algebraic`) |
| `number-field` | `input`; required role `embedding` (start symbol `input`); `variable` | `Answer::NumberField` (`answer` line, kind `number-field`) |
| `field-element` | `input`; required role `field` (start symbol `field_input`); `variable` ignored | `Answer::FieldElement` (`answer` line, kind `field-element`) |
| `field-value` | `input`; required role `field` (start symbol `field_input`); `variable` ignored | `Answer::ComplexAlgebraic` (`answer` line, kind `complex-algebraic`) |

- **Step order and errors.** After checking settings, operation name, operand
  table entries, and required roles (`width` for `refine`, `index` for
  `alg-root` and `complex-root`, `degree` for `radical` and `principal-root`,
  `right` for `alg-compare` and `complex-equal`, `point` for `alg-at` and
  `complex-at`, `embedding` for `number-field`, `field` for `field-element`
  and `field-value`), operations that read `variable` (`roots`, `count-roots`,
  `refine`, `alg-root`, `minpoly`, `alg-at`, `complex-roots`, `complex-root`,
  `complex-minpoly`, `complex-at`, and `number-field`) validate and charge
  `variable` via `PolynomialRing::new(Rationals, &request.variable, context)`
  (reporting `Syntax`, `Unsupported`, or variable-charge resource/interrupt
  failures without a span or cause frame); `alg`, `radical`, `alg-compare`,
  `complex`, `conjugate`, `norm2`, `principal-root`, `complex-equal`,
  `complex-real`, `complex-imag`, `field-element`, and `field-value` ignore
  `variable`. Next, `execute` checks `max_input_bytes`
  across all operands when the table is nonempty, parses `input` (operand `0`,
  attaching `CauseFrame::new(operation, 0)`) and any present role operands in
  signature order (attaching `CauseFrame::new(operation, k)` on parse failure),
  and runs the operation:
  - `roots`, `count-roots`, and `refine` expand `input` in the ring (attaching
    `CauseFrame::new(operation, 0)` on `UnknownSymbol`, `NotPolynomial`, or
    resource/interrupt failures), extract rational values from role operands
    (`lower`/`upper`/`width`, failing with `FaultKind::UnknownSymbol` and
    `CauseFrame::new(operation, k)` when a role term is not a number: when it
    holds a symbol, or is a closed term that does not reduce to a number, such
    as `pi`, `sqrt(2)` or `cos(pi/3)`), and run
    `isolate_real_roots`, `count_real_roots`, or `isolate_real_roots` followed
    by `RealRoots::refine` (attaching `CauseFrame::new(operation, 0)` on
    failure, including `OutsideDomain` for zero polynomials and
    `InvalidInterval` for `lower > upper` or `width <= 0`).
  - `alg` evaluates `input` via `evaluate_algebraic_term` (attaching
    `CauseFrame::new("alg", 0)`).
  - `alg-root` expands `input` in `variable`, validates `index` as an exact
    nonnegative integer bounded by `max_exponent` (capped by `i64::MAX`,
    matching `RealAlgebraic::from_root`, reporting `OutsideDomain` for
    negative, non-integer, or non-numeric terms and `ResourceLimit(Exponent)`
    above the bound, framed at `index`), and calls `RealAlgebraic::from_root`
    (framed at `0`, reporting `OutsideDomain` for zero/constant polynomials or
    out-of-range indices).
  - `radical` evaluates `input` via `evaluate_algebraic_term` (framed at `0`),
    validates `degree` as an exact positive integer bounded by `max_exponent`
    (capped by `i64::MAX`, matching `RealAlgebraic::nth_root`, reporting
    `OutsideDomain` for zero, negative, non-integer, or non-numeric terms and
    `ResourceLimit(Exponent)` above the bound, framed at `degree`), and calls
    `RealAlgebraic::nth_root` (framed at `0`, using the real branch: odd roots
    preserve sign; even roots of negative values fail with `OutsideDomain`).
  - `alg-compare` evaluates `input` (framed at `0`) and `right` (framed at
    `right`), compares them via `RealAlgebraic::compare`, and encodes
    `Ordering::Less`, `Ordering::Equal`, and `Ordering::Greater` as the
    canonical `Term` numbers `-1`, `0`, and `1`. `alg-compare` does not follow
    [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
    for this `-1`/`0`/`1` encoding: it is stated only in documentation and is
    not named in the result.
  - `minpoly` evaluates `input` via `evaluate_algebraic_term` and converts
    `RealAlgebraic::minimal_polynomial(&ring, context)` to a canonical `Term`
    in `variable` (all framed at `0`).
  - `alg-at` constructs `RationalFunction::from_term(&ring, &input, context)`
    (framed at `0`), evaluates `point` via `evaluate_algebraic_term` (framed at
    `point`), and enters the nested step `algebraic-evaluation` by calling
    `evaluate_rational_function(&function, &point, context)`: any failure
    during evaluation (including excluded removable holes and poles,
    `FaultKind::OutsideDomain`, or resource/interrupt failures) attaches the
    nested frame `CauseFrame::new("algebraic-evaluation", 0)` inside the entry
    frame `CauseFrame::new("alg-at", 0)`, serializing as an `error-at` line
    with location `0>algebraic-evaluation#0`.
  - `complex`, `conjugate`, `norm2`, `complex-real`, and `complex-imag`
    evaluate `input` via `evaluate_complex_term` (framed at `0`) and return
    either the `ComplexAlgebraic`, its conjugate, or the dedicated
    `RealAlgebraic` projection (`norm2`, `real_part`, `imag_part`).
  - `complex-roots` expands `input` in `variable` and calls
    `isolate_complex_roots` (framed at `0`, reporting `OutsideDomain` for the
    zero polynomial).
  - `complex-root` expands `input` in `variable`, validates `index` as an exact
    nonnegative integer bounded by `max_exponent` (capped by `i64::MAX`,
    reporting `OutsideDomain` for negative, non-integer, or non-numeric terms
    and `ResourceLimit(Exponent)` above the bound, framed at `index`), and
    calls `ComplexAlgebraic::from_root` (framed at `0`, reporting
    `OutsideDomain` for zero/constant polynomials or out-of-range indices).
  - `principal-root` evaluates `input` via `evaluate_complex_term` (framed at
    `0`), validates `degree` as an exact positive integer bounded by
    `max_exponent` (capped by `i64::MAX`, reporting `OutsideDomain` for zero,
    negative, non-integer, or non-numeric terms and `ResourceLimit(Exponent)`
    above the bound, framed at `degree`), and calls
    `ComplexAlgebraic::principal_root` (framed at `0`, using the principal
    argument $\mathrm{Arg} \in (-\pi, \pi]$).
  - `complex-minpoly` evaluates `input` via `evaluate_complex_term` and
    converts `ComplexAlgebraic::minimal_polynomial(&ring, context)` to a
    canonical `Term` in `variable` (all framed at `0`).
  - `complex-at` constructs `RationalFunction::from_term(&ring, &input, context)`
    (framed at `0`), evaluates `point` via `evaluate_complex_term` (framed at
    `point`), and calls `evaluate_complex_rational_function(&function, &point, context)`
    carrying only the entry frame `CauseFrame::new("complex-at", 0)` (no nested
    category frame; excluded removable holes and poles fail with
    `FaultKind::OutsideDomain`, and strict zero denominators with
    `FaultKind::DivisionByZero`).
  - `complex-equal` evaluates `input` (framed at `0`) and `right` (framed at
    `right`) via `evaluate_complex_term`, compares them via
    `ComplexAlgebraic::equals` (zero $d^2$ projections), and wraps the
    resulting `(Truth, Evidence)` (`(True, Proved)` or `(False, Refuted)`) in
    `Answer::Query` with no condition (`-`) and empty scope (`-`). `complex-equal`
    does not follow
    [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
    for its canonical representation-equality convention, which is documented
    here rather than selected by an explicit parameter.
  - `number-field` validates `request.variable`, expands `input` as a univariate
    rational polynomial in `variable` (framed at `0`), evaluates `embedding`
    via `evaluate_complex_term` (framed at `embedding`), certifies
    irreducibility and resolves the 0-based `(Re, Im)` canonical complex root
    index via `number_field_from_embedding` (framed at `0`), and returns
    `Answer::NumberField`.
  - `field-element` ignores `request.variable`, parses `input` (`input`, framed
    at `0`) and required `field` (`field_input` via `parse_number_field`, framed
    at `field`), reduces `input` in local generator `"a"` via
    `FieldElement::from_term` (framed at `0`), and returns
    `Answer::FieldElement`.
  - `field-value` performs the same operand reading and reduction as
    `field-element`, then evaluates the reduced `FieldElement` via
    `FieldElement::to_complex` inside the nested `complex-embedding` category
    frame at the `field` operand's index (`CauseFrame::new("complex-embedding", 1)`
    inside `CauseFrame::new("field-value", 0)`, serializing as
    `0>complex-embedding#1`), returning `Answer::ComplexAlgebraic`.
- **Canonical term embedding vs. exact algebraic evaluation.** Because
  `Term::from_real_algebraic` embeds closed-form quadratics and binomial
  radicals as `sqrt`/`rootn` calls while keeping higher-degree non-binomial
  roots as `TermKind::Constant` values, syntactically distinct canonical `Term`s
  such as `sqrt(2) + sqrt(3)` and `root(1 - 10*x^2 + x^4, 3)` remain distinct
  as `Term`s under `Term::equals`. Exact mathematical evaluation and equality
  over real algebraic numbers are performed by `alg`, `radical`, `minpoly`, and
  `alg-compare` on `RealAlgebraic` values.
- **Omitted bounds in `count-roots`.** Omitting `lower` defaults the lower
  endpoint to $-\infty$, and omitting `upper` defaults the upper endpoint to
  $+\infty$. Command-entry inputs accept only finite rational expressions in
  `lower` and `upper`.

## Semantics

- **Non-uniqueness of open defining polynomials.** Because isolation decomposes
  only to square-free factors via `yun_squarefree`, an open-interval root's
  `defining_polynomial()` is guaranteed to be monic, square-free, and of degree
  at least `2`, and to have a unique root inside `(lower, upper)`; it is not
  required to be irreducible over $\mathbb{Q}$.
- **Cauchy enclosure.** Every component of degree at least `2` starts from a
  power-of-two Cauchy enclosure `(-B, B)` where every real root lies strictly
  inside `(-B, B)`, so initial endpoints are never roots.
- **Pairwise hull separation.** After isolating all square-free components,
  roots are ordered by mathematical comparison and overlapping or touching hulls
  (`upper_i >= lower_{i+1}`) are narrowed iteratively until every adjacent pair
  satisfies `upper_i < lower_{i+1}`.

## Resource bounds

- **Integer bit bounds (`LimitField::IntegerBits`).** Input coefficients,
  interval bounds, refinement widths, Cauchy power-of-two bounds, Sturm
  products, additions, divisions, GCD reductions, and homogeneous Horner powers
  and sums pre-check `max_integer_bits` before growing integers.
- **Degree and multiplicity bounds (`LimitField::Exponent`).** Polynomial degrees
  are checked against `max_exponent` (capped by `i64::MAX`).
- **Storage bounds (`LimitField::Nodes`, `LimitField::StorageBytes`).**
  Constructed values (`RealRoot`, `RealRoots`, `RootCount`, `RealAlgebraic`)
  and checked inputs (including interval bounds and `max_width`) are admitted at
  `LimitScope::Value`: `RealRoots::storage()` is `1` node plus `variable.len()`
  bytes plus the sum of `RealRoot::storage()` (`1` header node, endpoint
  storage, multiplicity byte cost, and any defining-polynomial storage) over its
  roots. `RootCount::storage()` is
  `(1, bit_length(distinct) + bit_length(with_multiplicity) + 8)`.
  `RealAlgebraic::storage()` is `(1, 4) + q.storage()` for a rational
  $q$, and `(1, bit_length(index) + 4) + polynomial_storage_no_var(minpoly) + lower.storage() + upper.storage()`
  for an irrational value. `ComplexAlgebraic::storage()` is `r.storage()` for a
  real value `r`, and
  `(1, bit_length(index) + 4) + polynomial_storage_no_var(minpoly) + re_lo.storage() + re_hi.storage() + im_lo.storage() + im_hi.storage()`
  for a non-real value; `ComplexRoot::storage()` is
  `(1, bit_length(multiplicity) + 4) + value.storage()`, and
  `ComplexRoots::storage()` is `(1, variable.len())` plus the sum over its
  roots. `FieldElement::storage()` is
  `(1, 4) + field.storage() + field.measure(element)`, with the
  [storage of a number field and the measure of its elements](../numbers/contract.md#number-fields).
  Temporary Sturm remainder sequences, isolation
  worklists, interpolation tables, bisection bounds, and iterative evaluation
  stacks check accumulated storage at `LimitScope::Temporary` and restore
  context marks on both success and failure.
- **Work, cancellation, and deadlines.** Every Sturm construction, variation,
  Horner step, bisection step, and comparison step charges `context` and polls
  cancellation and deadlines deterministically
  ([convention 8](../../conventions/public-api.md#8-determinism)).

## Current deviations

None: the code and the tests follow every rule above.

## Evidence

The crate-internal unit tests in `src/real_roots/tests.rs` exercise:

- `internal_self_check_failure_maps_to_fault_internal`: invariant violations map
  to `FaultKind::Internal` without panicking.
- `legitimate_method_giveup_maps_to_settled_not_applicable`: legitimate method
  give-up maps through `settle` to `Settled::State(MathState::NotApplicable)`.
- `roots_passes_through_completeness_and_yun_squarefree`: calls through
  `isolate_real_roots` and `count_real_roots` increment the `yun_squarefree`
  test counter and return `Completeness::Complete`.
- `isolating_rectangles_and_their_cost_do_not_depend_on_the_integer_limit`: under
  every `max_integer_bits` the separation band and the rectangles are the same, or
  the isolation fails with `ResourceLimit`.
- `the_separation_of_equal_real_parts_does_not_depend_on_the_integer_limit`: on both
  sides of 8 times the bits of the base of $\delta_{\mathrm{Re}}$ the threshold,
  the regions, the storage and the work are the same.
- `infinity_signs_and_homogeneous_horner_match_exact_values` and
  `integer_power_prechecks_max_integer_bits_before_growth`: sign evaluation at
  $\pm\infty$, zero, fractional points, and bit-limit pre-checks.
- `sturm_preserves_negative_leading_sign_and_counts_closed_endpoints`,
  `isolate_handles_midpoint_deflation_and_separates_touching_hulls`,
  `compare_handles_shared_roots_across_different_squarefree_polynomials`,
  `refine_promotes_dyadic_midpoint_and_leaves_already_satisfied_unchanged`, and
  `sturm_rejects_coefficient_growth_before_panicking`: core algorithm invariants
  and resource pre-checks.
- `complex_algebraic_representation_is_not_a_pair_of_reals` and
  `representation_isolation_equality_and_order_never_call_projection`: single
  minimal-polynomial representation (never a pair of `RealAlgebraic` values) and
  zero $d^2$-projection call count on representation, isolation, equality, and
  ordering paths.

The integration and property tests in `tests/real_roots.rs` exercise:

- `isolated_roots_are_disjoint_unique_and_bracket_exact_roots`: 1,000
  fixed-seed random polynomials over $\mathbb{Q}[x]$ verified for strictly
  increasing order, pairwise disjoint hulls, zero evaluation of rational roots,
  open-interval defining-polynomial invariants, and agreement with an
  independent dense rational Sturm oracle.
- `root_multiplicities_match_yun_squarefree_decomposition`: multiplicity
  agreement with `kalyx::algebra::yun_squarefree` and exact `[r, r]`
  normalization for degree-1 factors and exact dyadic midpoint hits.
- `count_real_roots_matches_independent_sign_variation_count`: `distinct` and
  `with_multiplicity` counts across unbounded, half-unbounded, closed, and point
  intervals against an independent sign-variation oracle.
- `refine_shrinks_intervals_within_requested_width_bound`: `RealRoots::refine`,
  `RealRoot::refine`, `RealRoot::from_rational`, and `RealRoot::compare` across
  multiple widths, rational point preservation, and cross-multiplicity
  comparison.
- `endpoint_comparisons_use_corrected_rational_compare`: large-bit rational
  endpoint and root comparisons near `max_integer_bits` without spurious
  subtraction overflow.
- `zero_polynomial_reports_outside_domain_for_roots_and_counts`: zero
  polynomial rejection with `FaultKind::OutsideDomain` for
  `isolate_real_roots` and `count_real_roots` (including `[1, 1]`).
- `invalid_interval_reports_for_reversed_bounds_and_nonpositive_width`:
  reversed count bounds and non-positive refinement widths returning
  `FaultKind::InvalidInterval`.
- `real_roots_fixture_192_rows_match_expected`: full 192-row replay of
  `tests/fixtures/real-roots.tsv` verifying root counts, multiplicities, exact
  radical/rational containment, refinement, and closed-interval counts.
- `root_count_work_fixture_2_rows_match_expected`: 2-row replay of
  `tests/fixtures/root-count-work.tsv` (`legendre-128` on `[-1, 1]` and
  `chebyshev-u-128` on `[0, 0]`) under explicit work and bit limits, together
  with tight `max_integer_bits` pre-check rejection before growth.
- `representative_real_roots_inputs_succeed_at_exact_limits_and_fail_one_below`:
  exact-limit success and one-below `ResourceLimit` verification across
  representative `roots`, `count-roots` (including `legendre-128` and
  `chebyshev-u-128`), and `refine` requests, together with tight
  `max_integer_bits = 64` Sturm coefficient-growth pre-checks through
  `execute`.
- `cancellation_at_every_charge_point_of_real_roots_commands`: immediate and
  step-by-step cancellation injection across execution and serialization
  (exhaustive at every charge point for representative `roots`, `count-roots`,
  and `refine` inputs, and deterministic head/strided/tail execution plus
  exhaustive serialization points for `legendre-128` and `chebyshev-u-128`).

The command-entry, display, round-trip, slice, random-request, and invariant
tests in `tests/command.rs`, `tests/slices.rs`, `tests/random_requests.rs`,
`tests/root_names.rs`, and `src/command/tests.rs` exercise:

- `command_entry_positive_examples_for_roots_count_roots_and_refine` and
  `command_entry_negative_examples_for_roots_count_roots_and_refine` in
  `tests/command.rs`: `roots`, `count-roots` (with bounded, point, omitted
  `lower`/`upper`, and unbounded roles), and `refine` through `execute` and
  `serialize` for positive results and error attribution (`Syntax`,
  `Unsupported`, `UnknownSymbol`, `NotPolynomial`, `NonIntegerExponent`,
  `OutsideDomain`, and `InvalidInterval`);
- `roots_and_root_count_display_deterministically_and_charge_output_bytes` and
  `roots_and_root_count_display_grammar_parses_back`: deterministic display,
  cumulative `charge_output` accounting, exact `max_output_bytes` limits,
  cancellation with no partial output, and display-grammar round-trip parsing;
- `real_roots_slice_replays_12_cli_cases_without_pending` in `tests/slices.rs`:
  full `real_roots` slice replay over `vectors/cli_cases.tsv` (11 compared
  cases with zero differences plus 1 CLI usage error);
- `seeded_random_real_roots_requests_never_panic` in `tests/random_requests.rs`:
  1,000 fixed-seed random requests across `roots`, `count-roots`, and `refine`
  verifying zero panics, listed outcomes, deterministic execution and
  serialization, nested-frame bounds, and bounded fallback lines;
- `value_kinds_public_enums_root_names_and_completeness_checks_pass`,
  `dispatch_table_value_kinds_and_fallback_bound_stay_consistent`, and
  `the_dispatch_table_holds_all_ninety_eight_operations` in
  `src/command/tests.rs`, along with
  `the_crate_root_has_exactly_the_listed_public_names` and
  `every_public_enum_is_listed_and_non_exhaustive_but_the_exceptions` in
  `tests/root_names.rs`;
- `all_11_complex_commands_have_positive_and_negative_cases`,
  `complex_value_kinds_display_determinism_output_bounds_and_roundtrip`,
  `complex_at_uses_entry_frame_only_and_rejects_excluded_domain_points`,
  `complex_rb_exact_limits_and_one_below_resource_limit`,
  `complex_rb_cancel_at_every_charge_point_and_rollback`, and
  `complex_rb_deep_nesting_passes_on_2_mib_stack` in `tests/command.rs`;
- `complex_algebraic_numbers_slice_replays_19_cli_cases_without_pending` in
  `tests/slices.rs` (19 CLI cases: 16 compared with 15 exact matches and 1
  accounted `complex-root` 0.2 error-kind difference, and 3 run through the
  command-line program: 2 usage errors and 1 case with a `--work` budget);
- `seeded_1000_random_complex_requests_never_panic` in
  `tests/random_requests.rs`;
- `command_entry_positive_examples_for_all_six_real_algebraic_commands`,
  `command_entry_negative_examples_for_all_six_real_algebraic_commands`,
  `real_algebraic_and_algebraic_constant_display_determinism_and_output_bounds`,
  `real_algebraic_and_algebraic_constant_roundtrip_via_input_grammar`,
  `deepest_causal_chain_has_exactly_d_nested_frames_via_alg_at`,
  `nested_algebraic_evaluation_writes_location_via_alg_at`,
  `representative_real_algebraic_inputs_exact_limits_and_one_below`, and
  `cancellation_at_every_charge_point_of_real_algebraic_inputs` in
  `tests/command.rs`;
- `real_algebraic_numbers_slice_replays_12_cli_cases_without_pending` in
  `tests/slices.rs` (12 compared CLI cases: 10 exact matches and 2 accounted
  `alg-root` 0.2 error-kind differences);
- `random_requests_include_alg_at_with_bounded_nested_frames` and
  `seeded_1000_random_real_algebraic_requests_never_panic` in
  `tests/random_requests.rs`.

The real algebraic number integration and fixture tests in
`tests/real_algebraic.rs` exercise:

- `real_algebraic_fixture_128_rows_match_expected`: full 128-row replay of
  `tests/fixtures/real_algebraic.tsv` (`32` rows each of `+`, `-`, `*`, and `/`)
  verifying resultant arithmetic, canonical equality, comparison, minimal
  polynomials, and root indices;
- `real_algebraic_arithmetic_comparison_and_minpoly_match_oracles`: higher-degree
  arithmetic (`sqrt(2) + sqrt(3)` and Vieta's formulas for `x^3 - 3*x + 1`),
  zero-charge `DivisionByZero` checks, $0^0 = 1$, negative powers, real-branch
  odd/even `nth_root`, `from_root` domain/exponent checks, close distinct-minpoly
  comparisons, and `evaluate_algebraic_term`;
- `real_algebraic_zero_test_returns_proved_or_refuted_evidence`: type-level
  `Evidence::Proved` / `Evidence::Refuted` zero-testing with zero work charged
  and never returning `NumericEvidence` or `Unknown`;
- `same_real_algebraic_number_has_one_canonical_identity`: canonical identity
  `(minpoly, index)` and display invariance across reducible vs. irreducible
  polynomials, arithmetic cancellation, radical denesting, rational folding, and
  polynomial ring variable names;
- `rational_function_algebraic_evaluation_preserves_excluded_points`: exact
  evaluation of polynomials and rational functions at algebraic points while
  rejecting poles and removable holes (`0/(x^2 - 2)`, `(x^2 - 2)/(x^2 - 2)`)
  with `FaultKind::OutsideDomain`;
- `real_algebraic_display_is_deterministic_and_charges_exact_output_bytes`:
  deterministic display, exact `Context::output_used` byte accounting, and
  one-below `OutputBytes` limit rejection;
- `real_algebraic_exact_limits_and_one_below_preserve_state`,
  `real_algebraic_cancellation_at_every_charge_point_preserves_state`,
  `real_algebraic_deep_expression_passes_on_2mib_stack`,
  `zero_test_uses_evidence_and_constants_use_term_core_constant_node`, and
  `deep_nested_root_and_algebraic_expr_passes_on_2mib_stack`: exact-limit and
  one-below `Work` / `Nodes` / `StorageBytes` rejection, exhaustive `1..=K`
  cancellation rollback preserving caller values and `Context::retained()`,
  deep algebraic expression and nested `root(...)` evaluation on an explicit
  `2 MiB` thread stack, and `Evidence` / `TermKind::Constant` integration
  checks.

The complex algebraic number integration and fixture tests in
`tests/complex_algebraic.rs` exercise:

- `cubic_x3_minus_2_complex_roots_finish_under_default_limits`: all three
  complex roots of $x^3 - 2$ isolated within default limits with pairwise
  disjoint rectangles and zero floating-point operations;
- `isolated_complex_rectangles_are_pairwise_disjoint_and_contain_unique_roots`:
  pairwise disjointness, root-free boundaries, unique root per rectangle, and
  multiplicity sums across irreducible and reducible polynomials;
- `conjugate_pairs_equal_real_parts_and_boundary_roots_isolate_and_order_exactly`:
  conjugate pairs (`x^2 + 1`, `x^3 - 2`), equal real parts (`x^4 + 5*x^2 + 4`,
  `x^4 + 4*x^2 + 2`), and split-line/boundary-root shifting (`x^4 - 1`,
  `x^2 - 2*x + 2`);
- `grade3_equal_real_part_hits_resource_limit_cleanly_and_finishes_with_wider_bits`:
  equal irrational real parts ($\sqrt{2} + i$ vs. $\sqrt{2} + i\sqrt{2}$)
  reporting `ResourceLimit` under default `max_integer_bits` and succeeding
  under widened limits;
- `complex_roots_fixture_32_rows_match_exact_radicals`: full 32-row byte-for-byte
  replay of `tests/fixtures/complex_roots.tsv`;
- `complex_algebraic_arithmetic_conjugate_and_minpoly_match_oracles`,
  `complex_algebraic_equality_and_zero_test_return_proved_or_refuted_evidence`,
  `principal_root_divides_principal_argument_by_degree`, and
  `complex_projections_match_exact_real_and_imaginary_oracles`: exact resultant
  arithmetic, zero-charge `DivisionByZero`, `Evidence` zero test and equality,
  principal roots ($\sqrt[3]{-8} = 1 + i\sqrt{3}$, $\sqrt{3 + 4i} = 2 + i$),
  dedicated projections (`real_part`, `imag_part`, `norm2`), and excluded-point
  rational-function evaluation;
- `complex_algebraic_exact_limits_and_one_below_preserve_state`,
  `complex_algebraic_cancellation_at_every_charge_point_preserves_state`, and
  `complex_algebraic_deep_expression_passes_on_2mib_stack`: exact-limit and
  one-below `ResourceLimit` checks, exhaustive `1..=K` cancellation rollback
  preserving non-zero retained storage sentinels, and deep complex expression
  evaluation on an explicit `2 MiB` thread stack;
- Negative canonical-embedding tests
  `parsed_sqrt_2_and_principal_root_object_share_canonical_term` (verifying that
  parsed `sqrt(2)`, `Term::from_real_algebraic` of `nth_root(2, 2)`, and
  `Term::from_complex_algebraic` of `principal_root(2, 2)` share one canonical
  `Term` and identical display bytes) and
  `sin_of_embedded_minus_i_matches_parsed_sin_minus_i` (verifying that
  `Term::call("sin", &[Term::from_complex_algebraic(-i)])` equals parsed
  `sin(-i)` and displays `-sin(i)`).

The number-field embedding and paired-element tests in `tests/number_fields.rs`
and `src/coefficient/tests.rs` exercise:

- `different_embeddings_of_same_number_field_fail_with_variable_mismatch` in
  `src/coefficient/tests.rs`: different embeddings (and embedded vs. unembedded)
  of the same minimal polynomial failing `same_parent` (`Ok(false)`, 1 work unit,
  zero `Arc::ptr_eq`) and `require_same_parent` (`FaultKind::VariableMismatch`,
  before `DivisionByZero`), cloned vs. separate equal-embedding work/probe
  determinism, out-of-range embedding `OutsideDomain` before charges, and exact
  `NumberField::storage` admission;
- `number_field_embedding_selection_and_compatibility_across_degrees` and
  `field_element_cross_embedding_operations_fail_with_variable_mismatch`:
  degrees 1 through 6 real and non-real embeddings (including $\sqrt[3]{2}$
  resolving to all-root index `2` in $x^3 - 2$), reducible/constant/non-root/
  out-of-range/unembedded `OutsideDomain` rejections, and cross-embedding
  `FieldElement` `VariableMismatch`;
- `field_element_construction_arithmetic_inversion_and_evaluation_match_reference`
  and `seeded_1000_field_element_evaluation_commutes_with_complex_arithmetic`:
  reference arithmetic/inversion/evaluation in $\mathbb{Q}(i)$, $\mathbb{Q}(-i)$,
  $\mathbb{Q}(\sqrt{2})$, $\mathbb{Q}(-\sqrt{2})$, $\mathbb{Q}(\sqrt[3]{2})$,
  and $\mathbb{Q}(\omega\sqrt[3]{2})$, `UnknownSymbol`/`OutsideDomain`/
  `DivisionByZero` rejections in `FieldElement::from_term`, and 1,000 fixed-seed
  homomorphism commutation checks against `ComplexAlgebraic`;
- `number_field_and_field_element_display_determinism_and_output_bounds` and
  `field_element_storage_and_rollback_on_failure`: deterministic display bytes,
  exact `charge_output` accounting, one-below `OutputBytes`/`Nodes`/
  `StorageBytes` limits, and cancellation rollback preserving `Context::retained()`;
- `tests/command.rs::number_field_and_field_element_commands_witness_number_field_and_certificate`,
  `tests/command.rs::number_field_commands_positive_and_negative_cases`,
  `tests/command.rs::number_field_value_kinds_display_determinism_output_bounds_and_roundtrip`,
  `tests/command.rs::field_value_complex_embedding_nested_frame_location`,
  `tests/command.rs::number_field_commands_work_storage_cancellation_and_rollback_boundaries`,
  `tests/command.rs::number_field_deep_input_passes_on_2_mib_stack`,
  `tests/slices.rs::number_fields_slice_replays_all_six_cli_cases_with_zero_differences`,
  `tests/random_requests.rs::random_requests_cover_field_value_nested_frames_and_1000_seeded_number_field_requests`,
  and `checks/allocation/src/main.rs::checks_allocation_number_field_requests_zero_leaked_bytes`:
  command witnesses, positive/negative command surface, `number-field` and
  `field-element` value kinds, `0>complex-embedding#1` nested frame, `number_fields`
  6-row slice replay with 0 differences, exact limits and `1..=K` cancellation,
  2 MiB stack depth, 1,000 fixed-seed number-field requests, and 0 leaked bytes.
