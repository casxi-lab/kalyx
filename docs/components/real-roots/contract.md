# Real root isolation and real algebraic numbers

This contract states exact real root isolation, closed-interval root counting,
interval refinement, mathematical root comparison, and real algebraic number
arithmetic and evaluation over $\mathbb{Q}$ in kalyx. It applies to the module
`src/real_roots.rs` and its submodules in `src/real_roots/`.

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
term-core level-1 algebraic constant embedding, `root(p, k)` input syntax, and
command-entry integration (`Answer::RealAlgebraic` and the six operations
`alg`, `alg-root`, `radical`, `alg-compare`, `minpoly`, and `alg-at`, with
nested `algebraic-evaluation` cause frames on `alg-at` evaluation failures).

## Scope

- **Included.**
  - Library types `RootCount`, `RealRoot`, `RealRoots`, and `RealAlgebraic` in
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
    `evaluate_rational_function`, and `evaluate_algebraic_term`.
  - Primitive integer Sturm remainder sequences, homogeneous integer Horner
    sign evaluation, iterative Cauchy-bound bisection with exact dyadic midpoint
    deflation, strict pairwise hull separation, resultant arithmetic via
    `kalyx::algebra::subresultant_resultant`, square-free reduction via
    `kalyx::algebra::yun_squarefree`, and minimal-polynomial canonicalization
    via `kalyx::algebra::factor_univariate`.
  - Command-entry `Answer::Roots`, `Answer::RootCount`, and
    `Answer::RealAlgebraic` variants, single-line `answer` display grammars
    (`roots`, `root-count`, `real-algebraic`), and command dispatch for
    `roots`, `count-roots`, `refine`, `alg`, `alg-root`, `radical`,
    `alg-compare`, `minpoly`, and `alg-at` in
    [the command entry](../command/contract.md).
- **Excluded, with their owners.**
  - Complex algebraic numbers and principal-branch complex roots: the complex
    algebraic numbers component of release 0.2.
  - Algebraic number field extensions in the command layer: the number fields
    component of release 0.2.
  - Real sets and interval arithmetic (`RealSet`, `Icc`, `Ioo`, `ineq`): the
    real sets and inequalities component of release 0.2.

## Interface

The module `kalyx::real_roots` exports:

- `RootCount`, deriving `Clone`, `Copy`, `Debug`, `PartialEq`, and `Eq`, with:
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
- `RealRoots`, deriving `Clone` and `Debug` (without `PartialEq` or `Eq`),
  with:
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
`FaultKind::OutsideDomain`.

When command-entry evaluation attaches a nested `algebraic-evaluation` step
frame for rational-function algebraic evaluation, its step operand indices are:

| Index | Operand |
| --- | --- |
| `0` | Rational function expression |
| `1` | Real algebraic evaluation point |

## Display

The three answer value kinds (`roots`, `root-count`, and `real-algebraic`) are
serialized as 8-field `answer` lines by `kalyx::command::serialize`, with
condition `-` and assumptions `-`, as
[the output lines](../../semantics.md#output-lines) state:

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
[the request and its order](../command/contract.md#the-request-and-its-order):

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

- **Step order and errors.** After checking settings, operation name, operand
  table entries, and required roles (`width` for `refine`, `index` for
  `alg-root`, `degree` for `radical`, `right` for `alg-compare`, `point` for
  `alg-at`), operations that read `variable` (`roots`, `count-roots`, `refine`,
  `alg-root`, `minpoly`, and `alg-at`) validate and charge `variable` via
  `PolynomialRing::new(Rationals, &request.variable, context)` (reporting
  `Syntax`, `Unsupported`, or variable-charge resource/interrupt failures
  without a span or cause frame); `alg`, `radical`, and `alg-compare` ignore
  `variable`. Next, `execute` checks `max_input_bytes` across all operands when
  the table is nonempty, parses `input` (operand `0`, attaching
  `CauseFrame::new(operation, 0)`) and any present role operands in signature
  order (attaching `CauseFrame::new(operation, k)` on parse failure), and runs
  the operation:
  - `roots`, `count-roots`, and `refine` expand `input` in the ring (attaching
    `CauseFrame::new(operation, 0)` on `UnknownSymbol`, `NotPolynomial`, or
    resource/interrupt failures), extract rational values from role operands
    (`lower`/`upper`/`width`, failing with `FaultKind::UnknownSymbol` and
    `CauseFrame::new(operation, k)` when a role term holds a symbol), and run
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
  roots. `RealAlgebraic::storage()` is `(1, 4) + q.storage()` for a rational
  $q$, and `(1, bit_length(index) + 4) + polynomial_storage_no_var(minpoly) + lower.storage() + upper.storage()`
  for an irrational value. Temporary Sturm remainder sequences, isolation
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
- `infinity_signs_and_homogeneous_horner_match_exact_values` and
  `integer_power_prechecks_max_integer_bits_before_growth`: sign evaluation at
  $\pm\infty$, zero, fractional points, and bit-limit pre-checks.
- `sturm_preserves_negative_leading_sign_and_counts_closed_endpoints`,
  `isolate_handles_midpoint_deflation_and_separates_touching_hulls`,
  `compare_handles_shared_roots_across_different_squarefree_polynomials`,
  `refine_promotes_dyadic_midpoint_and_leaves_already_satisfied_unchanged`, and
  `sturm_rejects_coefficient_growth_before_panicking`: core algorithm invariants
  and resource pre-checks.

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
  `value_kinds_30_operations_37_fallback_bounds_and_api_lists_pass`, and
  `the_dispatch_table_holds_all_thirty_seven_operations` in
  `src/command/tests.rs`, along with
  `the_crate_root_has_exactly_the_listed_public_names` and
  `every_public_enum_is_listed_and_non_exhaustive_but_the_exceptions` in
  `tests/root_names.rs`;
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
