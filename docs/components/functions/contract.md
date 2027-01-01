# Function values

This contract states the function-value representation, registry-driven domain
accumulation, `piecewise` and formal-call domain scoping, negative-exponent
witness removal under conditions, scoped local normalization via
`FunctionValue::refine`, symbolic differentiation via
`FunctionValue::differentiate`, and Taylor and Laurent series expansion via
`FunctionValue::series` and `SeriesExpansion` in kalyx. It applies to
`src/functions.rs` and its submodules under `src/functions/`.

The [architecture](../../architecture.md#function-values) defines the
mathematical meaning of a function value $(t, C, S)$, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Limits and charges belong to the
[context](../context/contract.md), errors to
[errors and result states](../errors/contract.md), exact numbers to
[exact numbers](../numbers/contract.md), canonical terms and rank-7 conditions
to [the term core](../terms/contract.md), the input grammar to
[the parser](../syntax/contract.md), function domain slots to the
[function registry](../registry/contract.md), and explicit scopes to the
[assumption system](../assumptions/contract.md).

**Status.** Implemented in `src/functions.rs` and `src/functions/`, at tier A1
(tested with a written contract).

## Scope

- **Included.**
  - `FunctionValue` in `kalyx::functions` with constructors
    `FunctionValue::new`, `FunctionValue::parse`, and
    `FunctionValue::from_term`, scoped refinement `FunctionValue::refine`,
    symbolic differentiation `FunctionValue::differentiate`, Taylor and Laurent
    series expansion `FunctionValue::series`, simultaneous substitution
    `FunctionValue::substitute`, zero-charge accessors `term`, `condition`, and
    `assumptions`, charged bounded `display`, charged structural `equals`, and
    `StorageCost`.
  - `SeriesExpansion` in `kalyx::functions` with zero-charge accessors
    `variable`, `center`, `order`, `coefficients`, `condition`, `assumptions`,
    `source`, and `is_evaluated`, charged bounded `display`, charged structural
    `equals`, and `StorageCost`.
  - `remove_negative_exponents` and `substitute_term` in `kalyx::functions`.
  - Registry-driven call-domain accumulation across all eleven registered
    functions, bottom-up domain preservation across annihilated subexpressions,
    lazy/strict/`undefined`/equal-branch handling for `piecewise`, strong
    Kleene definedness for `and`/`or`, formal `derivative`/`substitute`
    condition scoping, iterative registry-driven scoped refinement
    (`FEX-R09`, `FEX-R10`), iterative registry-driven symbolic differentiation
    (`FEX-R11`), iterative registry-driven Taylor and Laurent series expansion
    (`FEX-R12`), and iterative simultaneous substitution with six-class
    assumption fact-to-condition conversion (`FEX-R13`).
  - Command entries `fexpr`, `simplify`, `f-refine`, `ask`, `f-ask`, `f-diff`,
    `f-series`, `f-subs`, `subs`, and `at` in the command dispatch table
    (`src/command/dispatch.rs`, sharing `src/command/bindings.rs` with `msubs`),
    `Answer::FunctionValue`, `Answer::Query` with `QueryAnswer`, and
    `Answer::Series` with `SeriesExpansion` (`src/command.rs`), and single-line
    `answer` serialization (`src/command/line.rs`, `Assumptions::format_scope`
    in `src/assumptions.rs`).
- **Excluded, with their owners.**
  - Session-scoped `assume`, `assumptions`, and stored-name scope forms:
    the session environment component of release 0.3.
  - Series beyond Taylor and Laurent (branch-point Puiseux/logarithmic
    expansions and expansions at $\pm \infty$): planned for release 0.5.

## Interface

The module `kalyx::functions` exports:

- `FunctionValue`, deriving `Clone` and `Debug` with private fields
  ([convention 11](../../conventions/public-api.md#11-no-unchecked-constructors)),
  not `Send` (holding reference-counted `Term` handles), and implementing
  neither `PartialEq`, `Eq`, `PartialOrd`, `Ord`, nor `Hash`
  ([convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)):
  - `FunctionValue::new(term: Term, condition: Term, assumptions: Assumptions, context: &mut Context) -> Result<Self>`
  - `FunctionValue::parse(source: &str, assumptions: Assumptions, context: &mut Context) -> Result<Self>`
    ([convention 5](../../conventions/public-api.md#5-uniform-parse-signature))
  - `FunctionValue::from_term(term: &Term, assumptions: Assumptions, context: &mut Context) -> Result<Self>`
  - `term(&self) -> &Term` (zero charge)
  - `condition(&self) -> &Term` (zero charge)
  - `assumptions(&self) -> &Assumptions` (zero charge)
  - `display(&self, context: &mut Context) -> Result<String>`
    ([convention 10](../../conventions/public-api.md#10-bounded-output))
  - `refine(&self, extra: &Assumptions, context: &mut Context) -> Result<Self>`
  - `differentiate(&self, variable: &str, order: u64, context: &mut Context) -> Result<Self>`
  - `series(&self, variable: &str, center: &Term, order: u64, context: &mut Context) -> Result<SeriesExpansion>`
  - `substitute(&self, bindings: &[(String, Self)], context: &mut Context) -> Result<Self>`
  - `equals(&self, other: &Self, context: &mut Context) -> Result<bool>`
  - `impl StorageCost for FunctionValue`
- `SeriesExpansion`, deriving `Clone` and `Debug` with private fields
  ([convention 11](../../conventions/public-api.md#11-no-unchecked-constructors)),
  not `Send`, and implementing neither `PartialEq`, `Eq`, `PartialOrd`, `Ord`,
  nor `Hash`
  ([convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)):
  - `variable(&self) -> &str` (zero charge)
  - `center(&self) -> &Term` (zero charge)
  - `order(&self) -> u64` (zero charge)
  - `coefficients(&self) -> Option<&[(i64, Term)]>` (zero charge)
  - `condition(&self) -> &Term` (zero charge)
  - `assumptions(&self) -> &Assumptions` (zero charge)
  - `source(&self) -> &FunctionValue` (zero charge)
  - `is_evaluated(&self) -> bool` (zero charge)
  - `display(&self, context: &mut Context) -> Result<String>`
    ([convention 10](../../conventions/public-api.md#10-bounded-output))
  - `equals(&self, other: &Self, context: &mut Context) -> Result<bool>`
  - `impl StorageCost for SeriesExpansion`
- `remove_negative_exponents(term: &Term, context: &mut Context) -> Result<(Term, Term)>`
- `substitute_term(term: &Term, bindings: &[(String, Term)], context: &mut Context) -> Result<Term>`

Every fallible entry takes `context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last)). No
item of `kalyx::functions` is re-exported at the crate root, and the module
declares no public enums
([convention 3](../../conventions/public-api.md#3-extensible-enums-and-records)).
All operations are deterministic
([convention 8](../../conventions/public-api.md#8-determinism)) and hold no
global or thread-local state
([convention 9](../../conventions/public-api.md#9-no-global-state)).

## Requirements

### FEX-R01

**Representation, validation, premise scope, and storage cost.**
`FunctionValue::new(term, condition, assumptions, context)` validates that
`term` is a value term (`!term.is_condition()`) and `condition` is a condition
term (`condition.is_condition()`), rejecting mismatches with
`FaultKind::Syntax`. It charges one work unit, rejects a literal `false`
condition with `FaultKind::OutsideDomain`, and checks the three-part combined
storage against `LimitScope::Value`:

```math
\mathrm{storage}(t, C, S) = \mathrm{storage}(t) +_{\mathrm{sat}} \mathrm{storage}(C) +_{\mathrm{sat}} \mathrm{storage}(S)
```

`StorageCost::storage` on `FunctionValue` returns this same saturating sum.
The assumption scope $S$ is strictly the premise of the function value: none of
`new`, `parse`, `from_term`, or `remove_negative_exponents` reads `assumptions`.

`parse` and `from_term` compute the domain of the term. `new` takes the condition
as it is given and does not check whether it covers this domain; that is up to the
caller. An operation adds what a dropped part needs only where a rule below says
so: the derivative in `y` of `log(x)` with the condition `true` is 0 with the
condition `true`, also at `x = 0`.

### FEX-R02

**Registry-driven call domains and exact literal bounds.**
Domain accumulation dispatches exclusively through `registry::record(id)`
(locating `Operand` and `Degree` arguments by scanning
`record.roles[..record.arity]`) and `registry::items(id).domain` with an
exhaustive `match`. An empty registry domain slot fails with
`FaultKind::Internal`.

| Function | Registry `FunctionDomain` | Exact in-domain (`true`) | Exact out-of-domain (`false` -> `OutsideDomain`) | Symbolic condition |
| --- | --- | --- | --- | --- |
| `sin`, `cos`, `exp`, `sqrt`, `abs` | `Total` | all arguments | none | `true` |
| `log` | `Nonzero` | $q \ne 0$, $\pi$, $i$, algebraic constant $c$, $q\pi$, $qi$, $qc$ ($q \ne 0$) | $0$, zero witness $0 \cdot \dots$ | `u != 0` |
| `tan` | `CosineNonzero` | $\cos u$ exact nonzero (e.g. $0$, $\pi$) | $\cos u$ exact zero (e.g. odd multiples of $\pi/2$) | `cos(u) != 0` |
| `atan` | `Real` | $q$, $\pi$, real algebraic constant $c$, $q\pi$, $qc$ ($q \ne 0$) | $i$, complex algebraic constant $z$, $qi$, $qz$ ($q \ne 0$) | `is_real(u)` |
| `asin`, `acos` | `RealUnitInterval` | rational $-1 \le q \le 1$; $q\pi$ with $\lvert q \rvert \le 1/4$ | rational $\lvert q \rvert \gt 1$; $i$, complex algebraic constant $z$, $qi$, $qz$ ($q \ne 0$); $q\pi$ with $\lvert q \rvert \ge 1/3$ | `and(u <= 1, u >= -1)` for $q\pi$ with $1/4 \lt \lvert q \rvert \lt 1/3$; `and(u <= 1, u >= -1, is_real(u))` otherwise |
| `rootn` | `PositiveDegree` | positive integer degree $n$ (e.g. `1`, `2`, `3`, `1 + 2`) | non-positive or non-integer rational, $\pi$, $i$, algebraic constant, zero witness | `and(n >= 1, is_integer(n))` |

The `asin`/`acos` bounds on rational multiples $q\pi$ follow from the exact
inequality $3 \lt \pi \lt 4$: $\lvert q \rvert \ge 1/3$ implies
$\lvert q\pi \rvert \gt 1$, and $\lvert q \rvert \le 1/4$ implies
$\lvert q\pi \rvert \lt 1$.

In `FunctionValue::parse`, each call's domain condition is conjoined with its
argument conditions before the call term is passed to an enclosing sum,
product, or power, so annihilated subexpressions such as `0 * log(x)` and
`log(x) - log(x)` preserve `x != 0`. `FunctionValue::from_term` accumulates
call domains from an already-built `Term`; calls already collapsed away by bare
`Term` constructors are not recoverable from a bare `Term`.

### FEX-R03

**Branches of `piecewise` and strong Kleene connectives.**
In `FunctionValue::parse` and `FunctionValue::from_term`, `piecewise(c, a, b)`
evaluates `c` first:

- When `c` reduces to `true`, only `a` is evaluated (the unselected branch `b`
  is neither built nor charged), and the condition is $C_c \land C_a$. When `c`
  reduces to `false`, symmetrically only `b` is evaluated with condition
  $C_c \land C_b$.
- When `c` is undecided in `FunctionValue::parse`, bare or parenthesized
  `undefined` branches are handled directly:
  - `piecewise(c, undefined, undefined)` fails with `FaultKind::OutsideDomain`
    at the `piecewise` span.
  - `piecewise(c, a, undefined)` builds `a` strictly and yields `a` with
    condition $C_c \land c \land C_a$.
  - `piecewise(c, undefined, b)` builds `b` strictly and yields `b` with
    condition $C_c \land \lnot c \land C_b$.
  - The conjunction keeps a repeated operand once but does not recognize a
    condition and its negation, so contradictory conditions stay:
    `piecewise(x > 0, piecewise(x > 0, undefined, y), undefined)` yields `y`
    with the condition `and(x > 0, not(x > 0))`. A condition that an operation
    reduces to `false` later, for example by its scope or by a binding, fails
    with `FaultKind::OutsideDomain` without a span. This is about the condition
    of the value itself: a part inside `defined` that has no value makes the
    `defined` false instead ([FEX-R13](#fex-r13)).
  - Evaluating `undefined` in any other position fails with
    `FaultKind::OutsideDomain` at the `undefined` span.
- When `c` is undecided and neither branch is `undefined`, both branches are
  built strictly left to right (any error in either branch fails the whole
  build with its span), and the branch condition is
  $C_c \land ((c \land C_a) \lor (\lnot c \land C_b))$.
  Building simplifies no condition, so `0 == 0` and `3 > 0` are undecided:
  `fexpr` of `piecewise(0 == 0, 1, 1/0)` fails with `Fault(DivisionByZero)`.
  [FEX-R13](#fex-r13) states how a substitution decides a condition.
- When the two built branch terms are structurally equal (`a.equals(b)`), the
  `piecewise` collapses to `a` while conjoining the branch condition and `b != 0`
  for every strict negative-exponent base occurring in `c` when `c` is a
  comparison or property predicate optionally wrapped in leading `not`s (so
  `piecewise(1/x > 0, 1, 1)` collapses to `1` while retaining `x != 0`).
- For `and(c_1, ..., c_k)`, exact strong Kleene absorption to `false` yields
  definedness `true`; otherwise, when any child has a non-`true` condition, the
  condition is
  $\bigvee_i (\lnot c_i \land C_i) \lor \bigwedge_i C_i$. For `or`, absorption
  to `true` yields `true`, and otherwise
  $\bigvee_i (c_i \land C_i) \lor \bigwedge_i C_i$.

### FEX-R04

**Formal `derivative`, `substitute`, and `defined` scoping.**
- For `derivative(u, x, n)`: when `n == 0` reduces the derivative to `u`, the
  condition is $C_u \land C_n$. When $n \ge 1$ builds a formal `derivative`
  node, the condition is `defined(derivative(u, x, n))` conjoined with $C_n$
  (without conjoining $C_u$). Where a `derivative` with $n \ge 1$ that is not a
  scoped call cancels in the operand of `defined`, in the target of `substitute`
  or in the first operand of `derivative`, its domain is lost, like that of a
  function call
  ([limits](../terms/contract.md#negative-exponents-and-witnesses)): `fexpr` of
  `piecewise(defined(0*derivative(abs(x), x, 1)), 3, 4)` is
  `piecewise(defined(0), 3, 4)`, which is 3 at $x = 0$, where the input is 4.
- For `substitute(u, x_1 = v_1, ..., x_k = v_k)`: the condition is
  `defined(substitute(u, ...))` conjoined with the RHS binding conditions
  $C_{v_1}, \dots, C_{v_k}$ (without leaking $C_u$ for bound variables). This
  holds where the call cancels as well: `fexpr` of
  `0*substitute(1/t, t = x) + x` is `x` with the condition
  `defined(substitute(t^(-1), t = x))`, which asks nothing of a symbol `t`
  outside the call. In the same way, a fact of the scope about `t` says nothing
  about the `t` in the target, and a substitution decides no condition there by
  it ([FEX-R13](#fex-r13)).
- For `defined(u)`: the condition is `true`. A substitution that leaves a part
  of `u` without a value makes `defined(u)` false where that part is needed, and
  does not fail ([FEX-R13](#fex-r13)).
- If an erased `undefined` branch occurred inside the operand of a formal
  `derivative` ($n \ge 1$), the target of `substitute`, or the operand of
  `defined`, building fails with `FaultKind::OutsideDomain` rather than
  silently discarding the branch guard. A branch erased in an operand of an
  `and` that reduces to `false`, or of an `or` that reduces to `true`, does not
  count.
- Equal-branch `piecewise` collapse is deferred inside opaque formal operands
  (the operand of `derivative`, the target of `substitute`, and the operand of
  `defined`) so $D_c$ is not silently erased when the enclosing node keeps only
  its own `defined(...)` atom; when `derivative` has order `0`, the exposed
  `piecewise` still collapses in the final strict `remove_negative_exponents`
  pass while preserving its condition.

### FEX-R05

**Negative-exponent witness removal (`remove_negative_exponents`).**
`remove_negative_exponents(term, context)` rejects conditions with
`FaultKind::Syntax` and operates strictly through public `Term` accessors and
constructors, and the term core's own test for a scoped call:

- Strict positions are the root and operands of sums, products, powers,
  registered calls, and the condition of a strict `piecewise` when that
  condition is a comparison or property predicate under zero or more leading
  `not`s. Formal `derivative` and `substitute` calls are opaque atoms.
- Each region (the root and each branch of a strict `piecewise`) tracks
  independently its cancelled candidate bases and the calls that its removed
  witnesses kept whole. At region completion, only non-constant bases in
  $\text{candidates} \setminus N_s(t^*)$ emit `b != 0`, and each of these calls
  emits its domain; uncancelled negative powers remain as written without
  redundant conditions, so `1/x` returns `(x^(-1), true)`. Some results do not
  show every power that the value writes, and their conditions have `b != 0` for
  it in addition: that of [`f-ask`](#f-ask), that of a series
  ([FEX-R12](#fex-r12)) and, for the powers of the bound values, that of
  `FunctionValue::substitute` ([FEX-R13](#fex-r13)).
- The three [term-core
  witnesses](../terms/contract.md#negative-exponents-and-witnesses) are stripped
  in strict positions: zero products, zero sum monomials and power-zero one
  witnesses. What a removed witness records depends on what it keeps:
  - A negative power records its strict negative bases:
    `0 * x^(-1) -> (0, x != 0)` and `(x^(-1))^0 -> (1, x != 0)`. The condition
    `b != 0` has no truth value where the base `b` itself is undefined.
  - A scoped call, which the term core keeps whole, is rewritten as at any other
    strict position, and what it has become then records its whole domain, since
    the bases inside it do not tell where it is undefined. Where equal branches
    have collapsed, this is the domain of their common value:
    `0*piecewise(z > 0, 1 + log(y) + 0/x, 1 + log(y))` returns 0 with the
    condition `and(y != 0, or(not(z > 0), and(x != 0, z > 0)))`. Where the call is
    still a call, the domain is:
    - for `piecewise(c, a, e)`, the domain $D_c$ of the condition, with `and`
      and `or` read as strong Kleene connectives, conjoined with
      $(c \land D_a) \lor (\lnot c \land D_e)$, so that a base in a branch
      counts only where the branch is selected:
      `0*piecewise(x == 0, 1, 1/x)` returns
      `(0, or(x == 0, and(x != 0, not(x == 0))))`, whose condition is true at
      `x = 0`;
    - for a `derivative`, `defined` of the call;
    - for a `substitute`, `defined` of the call conjoined with the domains of
      the bound values: `0*substitute(1/t, t = 1/y)` returns
      `(0, and(y != 0, defined(substitute(t^(-1), t = y^(-1)))))`.
- The rewriting can make other parts of the term cancel: a product in which a
  factor becomes 0, such as `sin(0/x)*log(y)`, and two terms of a sum that become
  equal, such as `log(y + 0/x) - log(y)`. In a term that holds no scoped call,
  such a part records its strict negative bases only. The domain of a call in it,
  here `y != 0`, is not recorded, neither that of a function nor what `piecewise`,
  `substitute` and `derivative` need as above; the condition of a `FunctionValue`
  that `parse` or `from_term` builds holds it. In a term that holds a scoped call
  at any depth, each such factor or term records its whole domain as above, with
  the registered domains of [FEX-R02](#fex-r02), since it can lie inside the call:
  `0*piecewise(z > 0, 1/y, sin(0/x)*log(y))` returns 0 with the condition
  `and(or(z > 0, and(x != 0, y != 0, not(z > 0))), or(not(z > 0), and(y != 0, z > 0)))`.
  A factor with a negative power records its strict negative bases only: `b != 0`
  has no truth value where `b` has no value.
  Where `FunctionValue::refine`, `differentiate` and `series` remove the witnesses
  of the value that they are given, they go by whether its term or its condition
  holds a scoped call. So does `refine` where it removes witnesses from the
  operands of comparisons and property predicates by themselves.
- The rewriting reaches both branches of a kept `piecewise` and fails where a
  call in one of them is outside its domain at every point, as the rewriting of
  the same call does when nothing cancels: `0*piecewise(y > 0, 1, log(sin(0/x)))`
  and `piecewise(y > 0, 1, log(sin(0/x)))` both fail with
  `Fault(OutsideDomain)`, although neither asks for the logarithm where `y > 0`.
- Opposite-sign powers of equal bases in products merge by summing exponents
  (including sum content extraction so `(2*x + 2*y) / (x + y)` yields
  `(2, x + y != 0)`, and bounded multi-round re-merging when root lowering such
  as `sqrt(x)^3 * sqrt(x)^(-1) * x^(-1)` exposes new opposite-sign pairs).
- Double-negative powers `(b^(-j))^(-k)` peel to $b^{jk}$ with candidate bases
  recorded when $jk \le \min(\text{max\_exponent}, 2^{63} - 1)$, and remain
  unmerged when $jk$ exceeds that bound.
- At a `piecewise(c, a, e)` in a strict position, each branch is rewritten in
  its own region; equal rewritten branches collapse to `a*` with branch guard
  and strict condition negative-base guards, and distinct branches emit the
  branch guard only when at least one branch emitted a non-`true` condition.
- The output term holds no witness in a strict position, so a second pass over it
  removes none. The second pass can still merge powers of one base with exponents
  of opposite signs that the first pass left side by side, and then records the
  base:
  `((0/z + x/y)^2)^(-1)*(0/z + x/y)` returns
  `(x^(-1)*y^(-1)*(y^(-1))^(-2), z != 0)`, and the pass over this term returns
  `(x^(-1)*y, y != 0)`. The value and the points where it is defined stay the
  same.

`remove_negative_exponents`, `FunctionValue::parse`, and
`FunctionValue::from_term` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
leaving uncancelled negative powers in the term rather than duplicating their
nonzero conditions in $C$, for the $3 \lt \pi \lt 4$ cutoff on rational
multiples of $\pi$ in `asin`/`acos`, and for retaining the syntactic ordering
of canonical terms; these choices are fixed in this contract rather than chosen
by an explicit parameter.

### FEX-R06

**Iterative traversal and charged collection operations.**
Every traversal in `build_from_syntax`, `build_from_term`,
`strict_negative_bases`, `remove_negative_exponents`, `FunctionValue::refine`,
and `FunctionValue::differentiate` runs iteratively over an explicit heap stack
with zero native recursion
([convention 15](../../conventions/public-api.md#15-depth)). Sorting,
deduplication, and set difference over `Term` lists use iterative bottom-up
merge sort and two-pointer scans charging `context` at every step and comparing
terms solely via `Term::compare`. The walk that finds the negative powers that a
term still writes, for the conditions of [`f-ask`](#f-ask), of a series and of
the bound values of a substitution, is iterative and charged in the same way.

### FEX-R07

**Structural equality and bounded display.**
`FunctionValue::equals` charges one work unit up front, compares `term` and
`condition` via `Term::equals` (a structural check, like `Term::equals`, that
does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)),
checks equal assumption scope lengths, and charges `assumptions.len()` work
units (when non-zero) before comparing the canonical `Assumptions` maps.
`FunctionValue::display` delegates to `Term::display` (see [Display](#display)).

### FEX-R08

**Resource bounds, cancellation, error taxonomy, and panic-freedom.**
All operations honor `max_work`, `max_nodes`, `max_storage_bytes`, `max_depth`,
`max_exponent`, `max_integer_bits`, `max_input_bytes`, `max_output_bytes`,
cancellation, and deadlines. Errors from syntax building carry node byte spans
via `Error::with_default_span`. No production path panics; broken internal
invariants return `FaultKind::Internal`
([convention 12](../../conventions/public-api.md#12-no-panic)).

The length of a condition grows with the nesting of the value. The conditions
that [`f-ask`](#f-ask), [FEX-R12](#fex-r12) and [FEX-R13](#fex-r13) add for
negative powers write each base out, so for divisions nested in divisors they
grow with about the square of the number of layers. An `and` or an `or` writes
the domain of each operand twice ([FEX-R03](#fex-r03)). Where they are nested in
one another and the operands have domains, such as those of calls of `log`, the
length therefore grows exponentially. In `piecewise(c, 1, 2)`, a layer
`and(or(c, log(x - k) > y), log(y - k) > x)` around the condition `c` multiplies
the condition of `f-ask` by about 4: it has 18,743 bytes for 4 layers around
`x > 0`, with $k$ from 0 to 3, and 5 layers fail with `ResourceLimit` under the
default limits. With `1/(x - k)` and `1/(y - k)` in place of the logarithms,
each layer adds 94 bytes.

The length also grows exponentially for two kinds of nests without a call of
that kind in an `and` or an `or`, as it did in release 0.2. Where each layer is
a `piecewise` with an `and` or an `or` in its condition and a domain in a
branch, as in `piecewise(and(q > k, y > k), 1/(x - k - 1), 2)` with the inner
layer `q`, the condition of `f-ask` and that of `f-series` about double with
each layer: that of `f-ask` has 24,878 bytes for 7 layers around `x`, with $k$
from 1, and 8 layers fail under the default limits. With an `and` and an `or`
around one another in that condition, as in `or(and(q > k, y > k), x > k)`, it
grows about four times with each layer: 15,365 bytes for 4 layers, and 5 fail.
In `f-series`, calls of `log` or `asin` that are nested without an `and` or an
`or` are enough: the condition for `abs(z)*(q)` in `z`, with the layers
`log(1/(q - k))` around `x`, has 11, 46, 250 and 1,669 bytes for 1 to 4 layers,
and 5 layers fail.

`f-subs` computes the domain of these conditions again, and so do `f-refine`,
`f-diff` and `f-series` where the scope decides a comparison in them whose
operands have a domain, such as `1/x > 0` with `x: positive`. Their work then
grows by a larger factor with each layer. It also grows faster than any fixed
power of the number of layers for calls with a domain that are nested without an
`and` or an `or`, as in `log(1/(q - 1))` with the inner layer `q`. `f-diff` also
computes the domain of comparisons and predicates in an `and` or an `or`, for
the guards that [FEX-R11](#fex-r11) states, so its work, too, grows by a larger
factor with each layer that stands in the condition of the next one, and faster
than the number of the quotients that stand in one another in an operand, as in
`1/(1/(y - 1) - 2) != 1`.
[Deep nesting of scoped calls](../terms/contract.md#charges) names some depths
at which the default limits are reached.

### FEX-R09

**Registry-driven scoped local normalization (`FunctionValue::refine`).**
`FunctionValue::refine(&self, extra, context)` merges `self.assumptions()` with
`extra` (failing with `FaultKind::ContradictoryAssumptions` on conflict) to
form the active scope $S$, iteratively refines `self.term()` bottom-up under
$S$, removes any newly exposed cancelled negative-exponent witnesses via
`remove_negative_exponents` with the conditions of [FEX-R05](#fex-r05)
(repeating refinement only if witness removal changed the term), conjoins
`self.condition()` with every preserved or newly emitted condition, simplifies
the combined condition under $S$, and validates the final
`(term, condition, scope)` through `FunctionValue::new` (rejecting a refuted
`false` condition with `FaultKind::OutsideDomain` and checking combined
`LimitScope::Value` storage).

A value that `FunctionValue::new` made and that holds a scoped call first moves
the witnesses of its term and of the operands in its condition into the
condition. The scope $S$ can select a branch of a call that a witness holds, and
the domain of that branch would be lost with the witness:
`0*piecewise(x == 0, log(y), 1/y)` with the condition `true` refines under
`{x: zero}` to 0 with the condition `y != 0`.

Two kinds of witnesses are not moved first. One keeps a `piecewise` in an
operand of the condition of the value. `refine` first rewrites this operand
without a scope: it decides conditions and applies the rules of the table below
that need no assumption, and moves only the witness that is left. So
`is_real(0*piecewise(2 > 1, log(x), 1/x))` and
`is_real(0*piecewise(z > 1, log(x), 1/exp(2*pi*i)))` leave no condition. The
other lies inside an `and` or `or` in the condition of a `piecewise` of the
term. A domain that is lost by this rewriting, here `x != 0`, is missing from
the result unless the condition of the value states it, which
[FEX-R01](#fex-r01) asks of the caller.

`FunctionValue::refine` is the sole execution site of scoped and
domain-preserving local normalization rules: `Term::call`,
`FunctionValue::parse`, `FunctionValue::from_term`, and `fexpr` never read
assumption scopes and never apply periodic shifts, sign rules, or
domain-changing inverse compositions. Every function property used by
refinement is read strictly through `registry::lookup`, `registry::record`,
`registry::items(id)` (`period`, `sign_rule`, `domain`, `principal_range`,
`zeros_and_poles`, `inference`), and `registry::identity(...)` (with
replacement call names taken from `registry::record(entry.records[...])`), with
no separate per-function table. Formal `derivative`, `substitute`, and
`defined(...)` nodes remain completely opaque.

#### Scoped refinement rules

| Rule | Registry slot / mechanism | Functions | Guard and action | Positive example | Negative example |
| --- | --- | --- | --- | --- | --- |
| `sqrt_sq` | `IDENTITIES[SqrtSq]` (`UnderAssumption`, `Real`) | `sqrt`, `abs` | Match exact $\sqrt{u^2}$ (`arg.as_power() == Some((u, 2))`; `rootn(u^2, 2)` already becomes `sqrt(u^2)` in `Term::call`); when `Assumptions::query(u, Real) == (True, Proved)`, rewrite to $\lvert u \rvert$ via `Term::call`. | `{x: real}`: `sqrt(x^2)` $\to$ `abs(x)` | `{}`: `sqrt(x^2)` stays `sqrt(x^2)`; `{x: real}`: `sqrt(x^4)` stays `sqrt(x^4)` |
| `log_exp` | `IDENTITIES[LogExp]` (`UnderAssumption`, `PrincipalStrip`) | `log`, `exp` | Match $\log(\exp u)$; when $u$ is proved in $-\pi \lt \operatorname{Im} u \le \pi$ (`Assumptions::query(u, Real) == (True, Proved)`, or exact additive $u = r + c i\pi$ with proved `Real` $r$ and rational $-1 \lt c \le 1$; no transcendental approximation), rewrite to $u$. | `{x: real}`: `log(exp(x))` $\to$ `x`; `{}`: `log(exp(pi*i))` $\to$ `i*pi` | `{}`: `log(exp(x))` stays `log(exp(x))`; `{}`: `log(exp(4*i))` stays `log(exp(4*i))` |
| `abs_nonneg` | `FunctionItems::sign_rule` (`Modulus`) | `abs` | Match $\lvert u \rvert$; when `Assumptions::query(u, Nonnegative) == (True, Proved)`, rewrite to $u$. | `{x: nonnegative}`: `abs(x)` $\to$ `x`; `{x: real}`: `abs(exp(x))` $\to$ `exp(x)` | `{x: real}`: `abs(x)` stays `abs(x)`; `{}`: `abs(x)` stays `abs(x)` |
| `abs_nonpos` | `FunctionItems::sign_rule` (`Modulus`) | `abs` | Match $\lvert u \rvert$; when `Assumptions::query(u, Nonpositive) == (True, Proved)`, rewrite to $-u$. | `{x: nonpositive}`: `abs(x)` $\to$ `-x`; `{x: negative}`: `abs(x)` $\to$ `-x` | `{x: real}`: `abs(x)` stays `abs(x)`; `{x: nonzero}`: `abs(x)` stays `abs(x)` |
| `period_twopi` | `FunctionItems::period` (`TwoPi`) | `sin`, `cos` | Decompose additive rational multiple $u = \text{rest} + q\pi$; when $q \notin (-1, 1]$, subtract $2 k \pi$ ($k = \lfloor (2a + D - 1)/(2D) \rfloor \ne 0$, $q = a/b$, $D = 2b$) to unique canonical residue $r \in (-1, 1]$ and rebuild via `Term::call`. | `{}`: `sin(x + 2*pi)` $\to$ `sin(x)`; `cos(-x - 3*pi)` $\to$ `cos(pi + x)` | `{}`: `sin(x + pi)` stays `sin(pi + x)`; `Term::call` keeps `sin(2*pi + x)` |
| `period_pi` | `FunctionItems::period` (`Pi`) | `tan` | Decompose additive rational multiple $u = \text{rest} + q\pi$; when $q \notin (-1/2, 1/2]$, subtract $k\pi$ ($k \ne 0$, $D = b$) to unique canonical residue $r \in (-1/2, 1/2]$ and rebuild via `Term::call` while preserving domain $\cos u \ne 0$. | `{}`: `tan(x + pi)` $\to$ `tan(x)`; `tan(-x + 3*pi/2)` $\to$ `tan(1/2*pi - x)` | `{}`: `tan(x + pi/2)` stays `tan(1/2*pi + x)`; `Term::call` keeps `tan(pi + x)` |
| `period_twopii` | `FunctionItems::period` (`TwoPiI`) | `exp` | Decompose additive rational multiple $u = \text{rest} + q i\pi$; when $q \notin (-1, 1]$, subtract $2 k i\pi$ ($k \ne 0$, $D = 2b$) to unique canonical residue $r \in (-1, 1]$ and rebuild via `Term::call`. | `{}`: `exp(x + 2*pi*i)` $\to$ `exp(x)`; `exp(2*pi*i)` $\to$ `1` | `{}`: `exp(x + pi*i)` stays `exp(x + i*pi)`; `Term::call` keeps `exp(2*i*pi)` |
| `exp_log` | `IDENTITIES[ExpLog]` (`KeepsLeftDomain`, `Nonzero`) | `exp`, `log` | Match $\exp(\log u)$; rewrite directly to $u$ while conjoining left-side domain $u \ne 0$ into $C$, then simplify $C$ under $S$. | `{}`: `exp(log(x))` $\to$ `(x, x != 0)`; `{x: positive}`: $\to$ `(x, true)` | `{x: zero}`: `exp(log(x))` fails with `Fault(OutsideDomain)`; `Term::call` keeps `exp(log(x))` |
| `sin_asin` | `IDENTITIES[SinAsin]` (`KeepsLeftDomain`, `RealUnitInterval`) | `sin`, `asin` | Match $\sin(\arcsin u)$; rewrite directly to $u$ while conjoining left-side domain `and(u <= 1, u >= -1, is_real(u))` into $C$, then simplify $C$ under $S$. | `{}`: `sin(asin(x))` $\to$ `(x, and(x <= 1, x >= -1, is_real(x)))`; `{x: real}`: $\to$ `(x, and(x <= 1, x >= -1))` | `{x: real}`: `asin(sin(x))` stays `asin(sin(x))`; `Term::call` keeps `sin(asin(x))` |
| `cos_acos` | `IDENTITIES[CosAcos]` (`KeepsLeftDomain`, `RealUnitInterval`) | `cos`, `acos` | Match $\cos(\arccos u)$; rewrite directly to $u$ while conjoining left-side domain `and(u <= 1, u >= -1, is_real(u))` into $C$, then simplify $C$ under $S$. | `{}`: `cos(acos(x))` $\to$ `(x, and(x <= 1, x >= -1, is_real(x)))`; `{x: real}`: $\to$ `(x, and(x <= 1, x >= -1))` | `{x: real}`: `acos(cos(x))` stays `acos(cos(x))`; `Term::call` keeps `cos(acos(x))` |
| `tan_atan` | `IDENTITIES[TanAtan]` (`KeepsLeftDomain`, `Real`) | `tan`, `atan` | Match $\tan(\arctan u)$; rewrite directly to $u$ while conjoining left-side domain `is_real(u)` into $C$, then simplify $C$ under $S$ (discharging $\cos(\arctan u) \ne 0$ via `zeros_and_poles` and `principal_range` while retaining `is_real(u)`). | `{}`: `tan(atan(x))` $\to$ `(x, is_real(x))`; `{x: real}`: $\to$ `(x, true)` | `{x: real}`: `atan(tan(x))` stays `atan(tan(x))`; `Term::call` keeps `tan(atan(x))` |
| `condition_simplify` | `FunctionItems::inference`, `zeros_and_poles`, `principal_range`, `Assumptions::query` | all 11 functions | Refine value subterms inside atomic comparisons and predicates and remove any newly exposed cancelled negative-exponent witnesses with the conditions of [FEX-R05](#fex-r05) (keeping `defined(...)` opaque); discharge or refute atomic `is_<prop>(u)` via `Assumptions::query`, exact rational comparisons, and sign/integer-implied comparisons `u rel c` and `c rel u` (never folding order relations `<, <=, >, >=` unless `u` is proved `Real`, and preserving full erased-operand domains — negative-exponent bases, registered call domains, strong-Kleene connective and `piecewise` branch domains, and formal `defined(...)` with `substitute` binding value domains — whenever an atom folds to a truth literal); fold strong Kleene `and`/`or`/`not` with lattice absorption `and(p, or(p, q)) -> p`; fold bivalent `or(..., c, ..., not(c), ...)` to `true` when `c` is an atomic order comparison with domain-total, proved-`Real` operands or an atomic `==`/`!=`/`is_<prop>` with domain-total operands; reject final `false` with `Fault(OutsideDomain)`. | `{x: positive}`: `log(x)` $\to$ `(log(x), true)`; `{}`: `log(exp(x))` discharges `exp(x) != 0`; `{x: positive}`: `asin(x)` simplifies condition to `x <= 1` | `{x: zero}`: `log(x)` fails with `Fault(OutsideDomain)`; `{}`: `log(x)` keeps `x != 0`; `{}`: `i > 0` stays unreduced |
| `piecewise_refine` | `FunctionItems::inference` and `Assumptions::query` | `piecewise` and all 11 functions | Simplify guard `cond` via `condition_simplify` in guard mode (where literal `false` selects `else_branch` rather than failing): proved `true` selects refined `then_branch` (preserving guard domain); proved `false` selects refined `else_branch` (preserving guard domain); undecided `cond` refines both branches and collapses equal branches while conjoining guard domain and `or(cond, not(cond))`. | `{x: positive}`: `piecewise(x > 0, sqrt(x^2), abs(x))` $\to$ `(x, true)`; `{x: real}`: $\to$ `(abs(x), true)` | `{x: real}`: `piecewise(x > 0, x, -x)` stays `piecewise(x > 0, x, -x)`; `fexpr` never consults $S$ |

#### Existing unconditional rules (reference only, untouched)

The seven unconditional normalization rules executed by `Term::call` and
`Term::power` (`src/term/call.rs`, `src/term/root.rs`) remain unchanged and are
re-applied automatically whenever `FunctionValue::refine` rebuilds a call or
power:

| Rule | Registry slot | Functions | Summary | Positive example | Negative example |
| --- | --- | --- | --- | --- | --- |
| `point_values` | `at_zero`, `at_one`, `at_minus_one`, `at_unit` | all 11 functions | Exact point evaluations | `sin(0) = 0`, `log(1) = 0`, `abs(i) = 1` | `sin(1)` stays `sin(1)` |
| `value_families` | `family`, `quarter_turns` | `sin`, `cos`, `tan`, `sqrt`, `rootn`, `abs` | Quarter turns, rational principal roots, exact constant modulus | `sin(pi/2) = 1`, `sqrt(-4) = 2*i`, `abs(-3*i) = 3` | `sin(pi/3)` stays `sin(pi/3)` |
| `parity_reflection` | `parity` | `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `abs` | Odd/even parity and `acos` reflection | `sin(-x) = -sin(x)`, `cos(-x) = cos(x)`, `acos(-x) = pi - acos(x)` | `exp(-x)` stays `exp(-x)` |
| `rootn_one` | `IDENTITIES[RootnOne]` | `rootn` | `rootn(u, 1) = u` | `rootn(x, 1) = x` | `rootn(x, n)` stays `rootn(x, n)` |
| `sqrt_eq_rootn` | `IDENTITIES[SqrtEqRootn]` | `sqrt`, `rootn` | `rootn(u, 2) = sqrt(u)` | `rootn(x, 2) = sqrt(x)` | `rootn(x, 3)` stays `rootn(x, 3)` |
| `abs_abs` | `IDENTITIES[AbsAbs]` | `abs` | `abs(abs(u)) = abs(u)` | `abs(abs(x)) = abs(x)` | `abs(x)` stays `abs(x)` |
| `root_pow` | `IDENTITIES[RootPow]` | `sqrt`, `rootn` | Power reduction `rootn(u, n)^k` for literal $n \ge 2$, $k \ge n$ | `sqrt(x)^2 = x`, `rootn(x, 3)^4 = x*rootn(x, 3)` | `sqrt(x)^(-2)` keeps negative exponent |

`FunctionValue::refine` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
its canonical half-open period residue intervals ($(-1, 1]\pi$ for `sin` and
`cos`, $(-1/2, 1/2]\pi$ for `tan`, and $(-1, 1]i\pi$ for `exp`) or its
upper-closed principal strip $-\pi \lt \operatorname{Im} u \le \pi$ for
$\log(\exp u)$: both choices are fixed in this contract rather than chosen by
an explicit parameter or named in the result.

### FEX-R10

**Termination, determinism, iterative execution, and checklist for
`FunctionValue::refine`.**

- **Lexicographic structural termination measure.** Every local rewrite step on
  a value term strictly decreases the lexicographic 4-tuple

  ```math
  \mu(t) = \bigl(\#\text{call}(t),\; \#\text{sqrt}(t),\; \#\text{piecewise}(t),\; \#\text{non\_canonical\_period}(t)\bigr) \in \mathbb{N}^4,
  ```

  where $\#\text{call}(t)$ counts registered call nodes, $\#\text{sqrt}(t)$
  counts `sqrt` calls, $\#\text{piecewise}(t)$ counts `piecewise` nodes, and
  $\#\text{non\_canonical\_period}(t)$ counts periodic calls whose additive
  $\pi$ or $i\pi$ coefficient lies outside its canonical half-open interval:
  - `abs_nonneg`, `abs_nonpos`, `log_exp`, `exp_log`, `sin_asin`, `cos_acos`,
    and `tan_atan` strictly decrease $\#\text{call}(t)$;
  - `sqrt_sq` preserves $\#\text{call}(t)$ and strictly decreases
    $\#\text{sqrt}(t)$ (replacing `sqrt` with `abs`);
  - `piecewise_refine` branch selection and equal-branch collapse do not
    increase $\#\text{call}$ or $\#\text{sqrt}$ and strictly decrease
    $\#\text{piecewise}(t)$;
  - `period_twopi`, `period_pi`, and `period_twopii` do not increase any of the
    first three components and strictly decrease
    $\#\text{non\_canonical\_period}(t)$.
  - When a rewrite exposes a cancelled negative-exponent witness,
    `remove_negative_exponents` strictly decreases the count of negative-power
    occurrences before re-refining, since every witness holds a negative power,
    in a base or inside a call that it keeps whole, and no local refinement rule
    ever introduces a negative-exponent power.
- **Parity $\times$ period non-cycling proof.** For any odd or even periodic
  function $f \in \{\text{sin}, \text{cos}, \text{tan}\}$ with period
  $P \in \{2, 1\}$ (in units of $\pi$), `Term::call` orders monomials in a sum
  by kind rank and constant bytes, so $i \lt \pi \lt x$ (constant $i$ is the
  only possible monomial core strictly preceding $\pi$). After a periodic shift
  moves the coefficient $q$ of $\pi$ into $r \in (-P/2, P/2]$:
  1. If $i$ occurs with nonzero coefficient $a$, then $a \gt 0$ already held
     before the shift (by `Term::call` parity normalization) and shifting $\pi$
     leaves $a \gt 0$ unchanged, so parity does not fire and $r \in (-P/2, P/2]$
     is already canonical.
  2. If $i$ does not occur, then either $r = 0$ (the $\pi$ term disappears and
     stays $0 \in (-P/2, P/2]$ under any parity flip of the rest), or
     $r \in (0, P/2]$ (content $r \gt 0$, so parity does not fire and $r$ is
     canonical), or $r \in (-P/2, 0)$ (content $r \lt 0$, so parity negates the
     operand once and maps $r$ strictly into $-r \in (0, P/2) \subset (-P/2, P/2]$
     with positive content).
  Thus parity and periodic reduction never cycle; every periodic node settles
  in at most one shift and one parity normalization. For `exp`,
  `FunctionParity::NoParity` holds, so parity never fires.
- **No inverse rewrite loops.** Every rule decreases $\mu(t)$ strictly; no
  inverse rewrite cycle is permitted. Any discovered cycle is treated as a
  contract defect and must be resolved in the rule system rather than hidden
  behind an arbitrary iteration cap.
- **Determinism, idempotence, and iterative explicit stack.**
  `FunctionValue::refine` is deterministic across runs and idempotent
  (`fv.refine(extra, ctx)` refined again under an empty scope yields a
  structurally equal `FunctionValue`). Traversal over both value trees and
  condition trees runs over a single explicit heap stack with zero native
  recursion (matching `FEX-R06` and
  [convention 15](../../conventions/public-api.md#15-depth)), charging every
  visited node and rewrite step so error or cancellation leaves `self` and
  `Context::retained()` unchanged.

#### Termination checklist

| # | Scope | Input | Expected term or error | Expected condition | Rules exercised |
| --- | --- | --- | --- | --- | --- |
| 1 | `x: real` | `sqrt(x^2)` | `abs(x)` | `true` | `sqrt_sq` |
| 2 | `{}` | `sqrt(x^2)` | `sqrt(x^2)` | `true` | `sqrt_sq` (neg) |
| 3 | `x: real` | `sqrt(x^4)` | `sqrt(x^4)` | `true` | `sqrt_sq` (neg) |
| 4 | `x: positive` | `rootn(x^2, 2)` | `x` | `true` | `sqrt_eq_rootn`, `sqrt_sq`, `abs_nonneg` |
| 5 | `x: negative` | `sqrt(x^2)` | `-x` | `true` | `sqrt_sq`, `abs_nonpos` |
| 6 | `x: nonnegative` | `abs(x)` | `x` | `true` | `abs_nonneg` |
| 7 | `x: nonpositive` | `abs(x)` | `-x` | `true` | `abs_nonpos` |
| 8 | `x: real` | `abs(exp(x))` | `exp(x)` | `true` | `abs_nonneg`, `Exponential` inference |
| 9 | `x: real` | `log(exp(x))` | `x` | `true` | `log_exp`, `condition_simplify` |
| 10 | `x: real` | `log(exp(x + i*pi))` | `x + i*pi` | `true` | `log_exp`, `condition_simplify` |
| 11 | `{}` | `log(exp(pi*i))` | `i*pi` | `true` | `log_exp`, `condition_simplify` |
| 12 | `{}` | `log(exp(-pi*i))` | `i*pi` | `true` | `period_twopii`, `log_exp`, `condition_simplify` |
| 13 | `{}` | `log(exp(2*pi*i))` | `0` | `true` | `period_twopii`, `point_values`, `condition_simplify` |
| 14 | `{}` | `log(exp(4*i))` | `log(exp(4*i))` | `true` | `log_exp` (neg), `condition_simplify` |
| 15 | `{}` | `log(exp(x))` | `log(exp(x))` | `true` | `log_exp` (neg), `condition_simplify` |
| 16 | `x: real, y: real` | `log(exp(x + i*y))` | `log(exp(x + i*y))` | `true` | `log_exp` (neg), `condition_simplify` |
| 17 | `{}` | `sin(-x + 2*pi)` | `-sin(x)` | `true` | `period_twopi`, `parity_reflection` |
| 18 | `{}` | `sin(-x + 3*pi/2)` | `-sin(1/2*pi + x)` | `true` | `period_twopi`, `parity_reflection` |
| 19 | `{}` | `sin(-x + pi)` | `sin(pi - x)` | `true` | `period_twopi` (boundary) |
| 20 | `{}` | `sin(-x - pi)` | `-sin(pi + x)` | `true` | `parity_reflection`, `period_twopi` (boundary) |
| 21 | `{}` | `cos(-x - 3*pi)` | `cos(pi + x)` | `true` | `parity_reflection`, `period_twopi` |
| 22 | `{}` | `sin(-4*pi/3)` | `sin(2/3*pi)` | `true` | `parity_reflection`, `period_twopi` |
| 23 | `{}` | `tan(-x + pi/2)` | `tan(1/2*pi - x)` | `cos(1/2*pi - x) != 0` | `period_pi` (boundary) |
| 24 | `{}` | `tan(-x + 3*pi/2)` | `tan(1/2*pi - x)` | `cos(1/2*pi + x) != 0` | `period_pi`, `period_twopi`, `parity_reflection` |
| 25 | `{}` | `exp(-x + 2*pi*i)` | `exp(-x)` | `true` | `period_twopii` |
| 26 | `{}` | `exp(x - 3*pi*i)` | `exp(x + i*pi)` | `true` | `period_twopii` |
| 27 | `{}` | `exp(log(x))` | `x` | `x != 0` | `exp_log` |
| 28 | `x: positive` | `exp(log(x))` | `x` | `true` | `exp_log`, `condition_simplify` |
| 29 | `{}` | `sin(asin(x))` | `x` | `and(x <= 1, x >= -1, is_real(x))` | `sin_asin` |
| 30 | `x: real` | `cos(acos(x))` | `x` | `and(x <= 1, x >= -1)` | `cos_acos`, `condition_simplify` |
| 31 | `x: real` | `tan(atan(x))` | `x` | `true` | `tan_atan`, `condition_simplify` |
| 32 | `x: real` | `asin(sin(x))` | `asin(sin(x))` | `and(sin(x) <= 1, sin(x) >= -1)` | `sin_asin` (neg), `condition_simplify` |
| 33 | `x: real` | `acos(cos(x))` | `acos(cos(x))` | `and(cos(x) <= 1, cos(x) >= -1)` | `cos_acos` (neg), `condition_simplify` |
| 34 | `x: real` | `atan(tan(x))` | `atan(tan(x))` | `cos(x) != 0` | `tan_atan` (neg), `condition_simplify` |
| 35 | `x: real, y: real` | `exp(x)*exp(y)` | `exp(x)*exp(y)` | `true` | out-of-scope algebraic product |
| 36 | `x: positive` | `sin(2*pi + exp(log(sqrt(x^2))))` | `sin(x)` | `true` | `sqrt_sq`, `abs_nonneg`, `exp_log`, `condition_simplify`, `period_twopi` |
| 37 | `x: positive` | `piecewise(x > 0, sqrt(x^2), abs(x))` | `x` | `true` | `piecewise_refine`, `sqrt_sq`, `abs_nonneg`, `condition_simplify` |
| 38 | `x: real` | `piecewise(x > 0, sqrt(x^2), abs(x))` | `abs(x)` | `true` | `piecewise_refine`, `sqrt_sq`, `condition_simplify` |
| 39 | `x: positive, y: positive` | `derivative(sin(x + 2*pi), x, 1) + substitute(sqrt(x^2), x = y)` | `derivative(sin(2*pi + x), x, 1) + substitute(sqrt(x^2), x = y)` | `and(defined(derivative(sin(2*pi + x), x, 1)), defined(substitute(sqrt(x^2), x = y)))` | opaque formal nodes |
| 40 | `x: zero` | `log(x)` | `Fault(OutsideDomain)` | — | `condition_simplify` (refuted) |

### FEX-R11

**Registry-driven symbolic differentiation (`FunctionValue::differentiate`).**
`FunctionValue::differentiate(&self, variable: &str, order: u64, context: &mut Context) -> Result<Self>`
differentiates `self` with respect to `variable` `order` times under
`self.assumptions()`:

- **Validation and `order == 0`.** Validates `variable` as a non-reserved
  symbol identifier (`Fault(Syntax)` for invalid identifiers;
  `Fault(Unsupported)` for `pi`, `i`, and `undefined`), checks `order` against
  `LimitField::Exponent` (`ResourceLimit(Exponent)` when
  `order > max_exponent`), and charges one work unit. When `order == 0`, returns
  a validated copy of `self`.
- **Witnesses of the input.** A value that `FunctionValue::new` makes of a term
  can still hold witnesses. Where the term or the condition holds a scoped call,
  they move into the condition as [FEX-R05](#fex-r05) states, before the first
  step. In every other value they are factors and terms like all others, and the
  first step records what they need.
- **Strict `FEX-R09` separation.** Differentiation simplifies conditions using
  condition-only simplification (`simplify_condition_only`) without descending
  into value operands and never invokes `FunctionValue::refine`'s
  value-rewriting rules (so expressions such as `sqrt(x^2)` and
  `sin(x + 2*pi)` are not rewritten during differentiation).
- **Registry-driven dispatch.** Every registered function's derivative formula
  and differentiability region are read exclusively through
  `registry::record(id)` and `registry::items(id).{derivative, region}`, with
  no separate per-function derivative table. An `Empty` derivative or region
  slot fails with `FaultKind::Internal`.

| Function | `FunctionDerivative` | Formula ($\times u'$) | `FunctionRegion` | Release-0.2 region rule |
| --- | --- | --- | --- | --- |
| `sin` | `Cosine` | $\cos(u)$ | `Domain` | Entire domain on every path. |
| `cos` | `NegativeSine` | $-\sin(u)$ | `Domain` | Entire domain on every path. |
| `tan` | `InverseCosineSquared` | $\cos(u)^{-2}$ | `Domain` | Entire domain ($\cos(u) \ne 0$) on every path. |
| `asin` | `Arcsine` | $\sqrt{1 - u^2}^{-1}$ | `RealOpenUnitInterval` | Real path ($x, u$ proved `Real`) on $-1 \lt u \lt 1$; `piecewise` guard when undecided; formal otherwise. |
| `acos` | `Arccosine` | $-\sqrt{1 - u^2}^{-1}$ | `RealOpenUnitInterval` | Real path ($x, u$ proved `Real`) on $-1 \lt u \lt 1$; `piecewise` guard when undecided; formal otherwise. |
| `atan` | `Arctangent` | $(1 + u^2)^{-1}$ | `RealLine` | Real path ($x, u$ proved `Real`); formal otherwise. |
| `exp` | `Itself` | $\exp(u)$ | `Domain` | Entire domain on every path. |
| `log` | `Reciprocal` | $u^{-1}$ | `OffCutOrRealDomain` | Real path or $u$ proved `Positive` (off principal cut $(-\infty, 0]$); formal otherwise. |
| `sqrt` | `RootPower` | $\tfrac{1}{2}\sqrt{u}^{-1}$ | `OffCutOrRealNonzero` | Real path with $u \ne 0$ (`piecewise(u != 0, ...)` when undecided, formal at $u = 0$), or non-real path with $u$ proved `Positive`; formal otherwise. |
| `rootn` | `RootPower` | $\tfrac{1}{n}\mathrm{rootn}(u, n)^{-(n-1)}$ (literal $n \ge 2$; $u'$ for $n = 1$) | `OffCutOrRealNonzero` | Same as `sqrt` for literal integer $n \ge 2$ independent of `variable`; formal for non-literal or variable-dependent $n$. |
| `abs` | `Sign` | $+u'$ for $u \gt 0$, $-u'$ for $u \lt 0$, formal at $u = 0$ | `RealNonzero` | Real path ($x, u$ proved `Real`) with `piecewise` half-line case split when sign is undecided; formal otherwise. |

- **Iterative explicit heap stacks and condition retention.** All traversals
  (free-variable dependence respecting `substitute` bindings and `derivative`
  variable slots, local continuity, domain interior, `piecewise` stability, and
  term differentiation) run iteratively over explicit heap stacks with zero
  native recursion ([convention 15](../../conventions/public-api.md#15-depth)),
  charging every visited node and loop step. Sums and products retain every
  child derivative condition even when a coefficient, factor, or derivative is
  zero (zero-product existence condition retention).
- **The condition asks for the derivative of every part.** The rules for sums,
  products and powers use the derivative of each summand, factor and base, so the
  condition can be false where the whole has a derivative and a part has none:
  `f-diff` in `x` of `x*abs(x)` has the condition
  `defined(derivative(abs(x), x, 1))`, which is false at `x = 0`, where the
  derivative is 0. Only a formal `derivative` of the whole, as below, asks for no
  more than its own existence.
- **The condition is about the point, not about the points near it.** Where the
  result is a formal `derivative`, the condition says that the input has a value
  at the point and that the derivative of the written term exists there. It does
  not say that the input is defined near the point: `f-diff` in `x` of
  `piecewise(x == 0, 5*x, undefined)` is `derivative(5*x, x, 1)` with the
  condition `and(x == 0, defined(derivative(5*x, x, 1)))`, which is true at
  $x = 0$, although the input has a value at no other point. The same holds
  where a condition of the input has no truth value beside the point: `f-diff`
  in `y` of `piecewise(and(y < 2, 1/x != 1), y, y)` is 1 at $x = 0$, $y = 2$,
  although the input has no value there for $y \lt 2$.
- **Assumption interior, domain interior, and `piecewise` stability.** Each
  differentiation step simplifies the active condition via
  `simplify_condition_only` (rejecting `false` with `Fault(OutsideDomain)`),
  computes the assumption interior (`false` for proved `Integer` including
  `Zero`, `var > 0` for `Nonnegative`, `var < 0` for `Nonpositive`, `true`
  otherwise) and the iterative domain interior of the condition (pushing `not`
  through comparisons and De Morgan connectives and checking local continuity),
  and guards the step by their simplified conjunction `interior_guard`. When
  `interior_guard` is `false`, the step emits a formal derivative; when
  undecided, the step wraps the result in `piecewise(interior_guard, dt, formal)`
  (reusing `dt` directly when `dt` already has the identical outer guard and
  formal fallback). For `piecewise(g, a, b)` with a variable-dependent
  undecided guard `g`, a legal release-0.2 local-constancy condition
  `stability(g)` guards the differentiated branches and falls back to formal
  `derivative(...)` where `g` may switch. No `interior_guard` is written where
  `dt` is the formal derivative of the whole term, which is then on both sides.
- **The guards of a step have a truth value.** One operand can decide an `and`
  or an `or` while another one has no truth value: `or(y < 1, 1/x != 1)` is true
  at $x = 0$, $y = -1$. A guard without a truth value there would leave the
  result without a value at a point where the input has a derivative. Therefore
  a comparison or a predicate that can have no truth value is joined, by `and`,
  with the condition that it has one:
  - in the domain interior, in a part of an `or` that can have no truth value
    where another part is true and has another interior than `true`. The guard
    then has a truth value wherever the condition that it guards is true; where
    that condition is false or has no truth value, the answer has no value. A
    part stays as it is where one of the two holds the negation of the other or
    of a part of it, as in `or(c, not(c))`. It also stays as it is where the
    operands of its comparisons and predicates have a value, a real one for an
    order, everywhere or wherever the other part is true: `1/x < 2` gives
    `1/x <= 1` a real operand. In the same way, a comparison in an `or` inside
    the part is not joined where a comparison that has to be true gives it its
    operands. A part that then holds a condition and its negation is left out;
  - in `stability(g)`, for each comparison with the variable in an `and` or an
    `or` of `g`, but where its own part of the guard is `false`, and for each
    such predicate, but where that part is `true` or `false`. This guard has a
    truth value wherever `g` has one.
    A `g` that is one comparison or predicate, or the `not` of one, needs
    nothing: where it has no truth value, the `piecewise` has no value.

  A comparison or a predicate has a truth value where its operands have a value
  and, for an order, are real: the condition is the domain of each operand and
  `is_real(u)` where the `scope` does not prove `u` real. For an operand that
  holds a `piecewise`, a `substitute` or a `derivative`, `defined(u)` takes the
  place of its domain, which can be exponentially longer than nested ones are.
  The guards make a condition longer, above all where a `piecewise` stands in
  the condition of another one:
  [changed results of released operations](../command/contract.md#changed-results-of-released-operations)
  gives examples of requests that reach a default limit for this reason.
- **A step does not repeat what holds around a guard.** A guard is only asked
  for where the condition of the answer so far is true, those of the branches
  and `stability(g)` also where `interior_guard` is true, and those in a branch
  where `g` selects that branch. In the domain interior, a part of an `and` is
  only asked for where the whole `and` is true. The guards in a branch are also
  only asked for where `stability(g)` is true, but the step does not use this:
  `stability(g)` can hold at a point and not beside it, as `y <= 1` does, which
  it asks for where `g` holds `asin(y)`. At $y = 1$ such a condition does not
  select a branch of an inner `piecewise(y <= 1, y, 5*y)`, which jumps there.
  The step takes a condition as known to be true, or false, where that follows
  through `and`, `or` and `not` from the conditions that have to be true around
  the guard. It compares terms and does no algebra: `x > 1` does not make
  `x > 0` known. It does not reason by cases either: `or(a, b)` and `not(a)` do
  not make `b` known, and `or(a, b)` does not make `or(a, b, c)` known. An
  operand has a known value where a comparison or a predicate that holds it is
  known, and a real one where that is an order. Then:
  - an operand with a known value is not joined with the condition that it has
    one: in `and(1/x < 3, or(y <= 1, 1/x < 2))`, the first comparison says that
    `1/x` is real;
  - `interior_guard` is written without each operand of its `and` that the
    condition of the answer so far makes true, and without each `or` there with
    an operand that this condition and the other operands of the `and` make
    true;
  - of a `piecewise` whose guard is known, only the branch that it selects is
    differentiated. The condition of a branch can ask for more than the
    derivative of the `piecewise` needs, since a part of the branch can have no
    derivative. Unless that condition is known to be true, the formal
    `derivative` of the `piecewise` stays where a guard with the variable may
    switch: `f-diff` in `y` of
    `piecewise(or(-x < 2, 1/(y^2) != 0), y^2*abs(y), -1)` with `scope=x: real`
    is 0 at $x = 0$, $y = 0$;
  - a term that is such a `piecewise` as a whole keeps its formal `derivative`,
    with the condition that this has a value, where `stability(g)` is `false`
    and `interior_guard` is not `true`. Outside `interior_guard` the value is
    this `derivative` in any case, and each further step would hold both it and
    the branch. So `f-diff` in `y` of `piecewise(and(x > 0, y > 0), x*y, 0)` is
    `derivative(piecewise(and(x > 0, y > 0), x*y, 0), y, 1)`, while twice this
    input is 0 for a real $x \le 0$, and `scope=y: real` gives the derivatives
    of both branches;
  - the condition of the branches of a `piecewise` whose guard holds the variable
    is left out where it is known to be true. `stability(g)`, and the condition of
    a `piecewise` whose guard does not hold the variable, are written also where
    they are known.

  Therefore the answer can have the value of a branch where the text without
  this would be the formal `derivative` of the whole. With a higher `order` such
  an answer can be the longer one: each step holds the guards and the formal
  derivative of the step before.
- **Formal order accumulation and post-step witness removal.** Any formal
  fallback increments the order $k \to k + 1$ (checked against
  `LimitField::Exponent`) when differentiating an existing
  `derivative(u, v, k)` with $v = \text{variable}$, emitting `defined(...)` as
  its condition. After each step, `remove_negative_exponents` strips newly
  exposed cancelled negative-exponent witnesses and conjoins the conditions that
  [FEX-R05](#fex-r05) states for them before simplifying the combined condition
  via `simplify_condition_only` (rejecting `false` with `Fault(OutsideDomain)`),
  and the final result is validated through `FunctionValue::new`.

`FunctionValue::differentiate` and `execute("f-diff")` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
their principal branch cut $(-\infty, 0]$ (used for `log`, `sqrt`, and `rootn`)
or their canonical branch-guard forms (`piecewise` guards for `asin`, `acos`,
`sqrt`, `rootn`, `abs`, and domain/assumption interiors): these choices are
fixed in this contract rather than chosen by an explicit parameter or named in
the result.

### FEX-R12

**Iterative, registry-driven Taylor and Laurent series expansion.**
`FunctionValue::series(&self, variable: &str, center: &Term, order: u64, context: &mut Context) -> Result<SeriesExpansion>`
computes the truncated Taylor or Laurent series of `self` in `variable` about
the closed value term `center` up to remainder order $O((\text{variable} - \text{center})^{\text{order}})$
under `self.assumptions()`, returning an explicit unevaluated `SeriesExpansion`
whenever analyticity or a nonzero leading coefficient cannot be proved:

- **Entry validation and `FEX-R09` separation.** Validates `variable` as a
  non-reserved symbol identifier (`Fault(Syntax)` for malformed names,
  `Fault(Unsupported)` for `pi`, `i`, or `undefined`); rejects a condition
  `center` with `Fault(Syntax)` and any free symbol in `center` (respecting
  `substitute` bindings and `derivative`'s variable slot via iterative
  traversal) with `Fault(UnknownSymbol)`; checks `order` against
  $\min(\text{max\_exponent}, \lfloor (2^{63} - 1) / 8 \rfloor)$
  (`ResourceLimit(Exponent)` on excess); and simplifies `self.condition`
  strictly through `simplify_condition_only` (never invoking
  `FunctionValue::refine`), rejecting literal `false` with
  `Fault(OutsideDomain)`. The poles that the answer does not show, below, are
  added after this step.
- **Representation, invariants, and storage cost.** `SeriesExpansion` holds
  private `source`, `variable`, `center`, `order`, `coefficients`, `condition`,
  and `assumptions`. When evaluated (`is_evaluated() == true`),
  `coefficients()` lists `(k, c_k)` in strictly ascending exponent order with
  every `c_k` nonzero and every `k < order` (and is empty for `0` or for a
  regular point with `order == 0`). Its `StorageCost` is the saturating sum of
  `source.storage()`, `variable.len()` bytes, `center.storage()`,
  `condition.storage()`, `assumptions.storage()`, and
  `c_k.storage() + (1 node, 16 bytes)` per stored coefficient entry, validated
  against `LimitScope::Value` before returning.
- **What the condition says.** The condition is about `variable` where the
  series is evaluated, not about `center`: where it holds `variable`, it says at
  which values of it, near `center`, the input is defined. `f-series` in `x` of
  `0*piecewise(y == x, x, 1/y)` with `center=0` has no coefficients and the
  condition `or(y == x, and(y != 0, not(y == x)))`. For $y = 0$ this is false at
  every $x \ne 0$, although it is true with $x$ replaced by the center 0.
- **Poles that the answer does not show.** The condition also says that the base
  of a negative power is not 0 where the input writes such a power and the
  answer does not show it. A base that is a rational number or a constant such
  as `pi` is never 0 and adds nothing.
  - *With coefficients*, the condition holds `b != 0` for each base `b` without
    `variable` of which no coefficient writes a negative power. This covers a
    term that `order` cuts off: the series of `x^2/y` at `center=0` with
    `order=1` has no coefficients and the condition `y != 0`. It also covers a
    factor beside one that has no coefficient, because it is 0 or because its
    coefficients cancel: with `order=6`, the series of
    `(x*(x + 1) - x^2 - x)/y + x` and of `(sin(x)^2 + cos(x)^2 - 1)/y + x` at
    `center=0` are `x` with the condition `y != 0`. A base that holds the
    variable adds nothing, since the expansion has shown that it is not 0 near
    `center`.
  - A coefficient shows a base only by a negative power of this same base. So
    the condition can say more than is needed: for `x/(y^2 + y) - x^3/y` with
    `order=2` it is `y != 0`, although the coefficient `(y + y^2)^(-1)` has no
    value at $y = 0$ either, and for `x^2/log(2)` with `order=1` it is
    `log(2) != 0`.
  - *Without coefficients*, the condition holds the poles of every negative
    power that the input still writes, by the rule of [`f-ask`](#f-ask), by
    branch in a `piecewise` and also for a base that holds the variable: it is
    `y != 0` for `abs(x)/y`, `x + y != 0` for `1/(x + y)` and `x != 0` for
    `abs(x)/x`.
  - These conditions are not simplified under `self.assumptions()`, so the
    expansion does not fail with `Fault(OutsideDomain)` for them: the series in
    `y` of `abs(y)/x` at `center=0` with `scope=x: zero` is unevaluated and has
    the condition `x != 0`.

  The domains of function calls and the witnesses of cancelled poles are in the
  condition also in a term that is cut off: for `x^2*log(y)` it is `y != 0`. The
  session operation
  [`series-coeff`](../session/contract.md#roles-of-the-implemented-operations)
  shows one coefficient only and adds the bases of the negative powers that the
  others write and this one does not.
- **Zero native recursion and exact order propagation.** Expression traversal
  runs over an explicit heap stack with zero native recursion. Truncated
  Laurent jets track proved remainder order exactly: sum takes
  $\min(M_a, M_b)$, product takes $\min(M_a + v_b, M_b + v_a, \text{cap})$,
  inversion takes $\min(M - 2 v, \text{cap})$ (requiring the leading
  coefficient to be proved nonzero under `self.assumptions()`, returning
  unevaluated on a hidden zero or exact zero, and requesting precision lifting
  on $0 + O(t^M)$), formal derivative shifts $k \mapsto k - 1$ and $M \mapsto M - 1$,
  formal integration shifts $k \mapsto k + 1$ and $M \mapsto \min(M + 1, \text{target})$,
  and composition never fabricates coefficients beyond the operand's proved
  remainder order. An outer precision-lifting loop doubles the working cap
  whenever cancellation or a pole reduces proved order below `order`, failing
  with `ResourceLimit(Exponent)` if the cap reaches
  $\min(\text{max\_exponent}, \lfloor (2^{63} - 1) / 8 \rfloor)$.
- **Registry-driven function expansion and pole rules.** Every registered call
  dispatches strictly through `registry::items(id)` (`expansion`, `support`,
  `cut`, `analyticity`, and `pole_expansion` when `tan` hits a zero of `cos`),
  with no separate per-function tables:
  - Negative operand valuation (essential singularity) or any formal call
    (`piecewise`, `derivative`, `substitute`) yields an unevaluated expansion.
  - Real-path-only functions (`FunctionSupport::Real` for `asin`, `acos`,
    `atan`, and `FunctionAnalyticity::NotAnalytic` for `abs`) require
    `variable`, `center`, the operand term, and every operand series
    coefficient to be proved `Real` under `self.assumptions()`, else
    unevaluated.
  - Branch-cut functions (`log`, `sqrt`, and `rootn` for literal integer degree
    $n \ge 2$) require $u_0$ to be proved off $(-\infty, 0]$ (either proved
    `Positive` or refuted `Real`), keeping branch points and branch-cut points
    unevaluated.
  - `ExponentialRecurrence` (`exp`), `SineRecurrence` (`sin`), and
    `CosineRecurrence` (`cos`) run exact Cauchy-product recurrences anchored at
    $u_0$.
  - `TangentQuotient` (`tan`) checks $\cos(u_0)$: an exact zero dispatches
    `FunctionPoleExpansion::TangentQuotient` to form the Laurent quotient
    $\sin(u) / \cos(u)$; a proved nonzero $\cos(u_0)$ forms the regular
    quotient; an undecided $\cos(u_0)$ stays unevaluated.
  - `LogarithmIntegral` (`log`) integrates $u' / u$ anchored at $\log(u_0)$.
  - `RootComposition` (`sqrt`, `rootn`) returns $u$ directly for literal degree
    $1$, stays unevaluated for non-literal degrees, and for literal degree
    $n \ge 2$ anchors at $f_0 = \sqrt[n]{u_0}$ and multiplies by
    $\exp(\log(u / u_0) / n)$ so the constant term stays exact without invoking
    `refine`.
  - `ArcsineIntegral` (`asin`) and `ArccosineIntegral` (`acos`) require $u_0$
    proved strictly in $(-1, 1)$ via `simplify_condition_only` and integrate
    $\pm u' / \sqrt{1 - u^2}$ anchored at $\arcsin(u_0)$ or $\arccos(u_0)$.
  - `ArctangentIntegral` (`atan`) integrates $u' / (1 + u^2)$ anchored at
    $\arctan(u_0)$.
  - `ModulusSign` (`abs`) returns $u$ when $u_0$ is proved `Positive`, $-u$
    when $u_0$ is proved `Negative`, and unevaluated otherwise (including at
    the cusp $u_0 = 0$).
- **Display grammar.** `SeriesExpansion::display(&self, context)` emits a
  deterministic single-line visible ASCII string with exact per-byte
  `Context::charge_output` accounting and zero partial output on limit failure:
  - Evaluated:
    `series(<var>, center: <C>, order: <N>; coefficients: [<k1>: <t1>, <k2>: <t2>]; O((<var>-(<C>))^<N>))`
    (with `[]` when no nonzero coefficient has $k < N$).
  - Unevaluated:
    `series(<var>, center: <C>, order: <N>; unevaluated)`.

`FunctionValue::series` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
its principal branch cut $(-\infty, 0]$ (for `log`, `sqrt`, and `rootn`) or for
its truncated remainder convention $O((\text{variable} - \text{center})^{\text{order}})$:
these choices are fixed in this contract rather than chosen by an explicit
parameter.

### FEX-R13

**Simultaneous substitution and fact-to-condition conversion.**
`substitute_term(term, bindings, context)` and
`FunctionValue::substitute(&self, bindings, context)` replace all bound symbols
simultaneously in a single pass without re-substituting replacement outputs,
running iteratively over explicit heap stacks with zero native recursion and
preserving `context.retained()` on every error or cancellation:

- **Binding validation and syntax class.** Every binding name is validated by
  `crate::term::check_name` and checked for duplicates; empty, malformed,
  reserved (`pi`, `i`, `undefined`), or repeated binding names fail with
  `Fault(InvalidBinding)`. Passing a condition as `term` or as a binding value
  to `substitute_term` fails with `Fault(Syntax)`.
- **Six-class assumption fact conversion and scope merge.** In
  `FunctionValue::substitute`, every replaced symbol is dropped from
  `self.assumptions()` (`Assumptions::without`) and all replacement values'
  assumption scopes are merged in deterministic sorted key order
  (`Fault(ContradictoryAssumptions)` on conflict). Every replaced symbol that
  carried a non-trivial six-class mask in `self.assumptions()` is decomposed
  via `Assumptions::mask_basis` (covering all 26 constructible masks in
  canonical positive-before-negative `Property::ALL` order) into canonical
  `is_<prop>(v)` and `not(is_<prop>(v))` condition predicates on its
  replacement term $v$, and every replacement value's domain condition is
  retained, together with its poles as the next rule states.
- **The points where a bound value has no value.** Where a bound value has no
  value, the result of `FunctionValue::substitute` has none. Its condition holds
  the domain condition of every bound value and says that the base of every
  negative power that the value writes is not 0, by the rule of
  [`f-ask`](#f-ask). This does not depend on where the symbol stands, nor on
  whether it is still in the result: `f-subs` of `0*x` with `x = 1/t` is `0`
  with the condition `t != 0`, as it is with `x = log(t)`, and `f-subs` of `y`
  with `x = 1/t` is `y` with the condition `t != 0`. A `defined` around the
  symbol does not change this: the condition of `piecewise(defined(x), 3, 4)`
  with `x = 1/t` holds `t != 0`. To ask whether `1/t` is defined, write it in
  the input: `piecewise(defined(1/t), 3, 4)` is 4 at $t = 0$. These conditions
  are simplified under the target scope with all the others: for `0*x` with
  `x = 1/t`, `scope=t: positive` gives the condition `true`, and `scope=t: zero`
  makes the request fail with `Fault(OutsideDomain)`. A name that a session binds
  in an operand is no `binding` of the request: [the session
  contract](../session/contract.md#bound-names-in-operands) states what its value
  adds to the condition.
- **Formal nodes, capture avoidance, and lazy `piecewise`.** Formal `substitute`
  nodes shadow their bound variables inside their target while substituting
  outer bindings into their right-hand sides; any unshadowed outer binding whose
  replacement would capture an inner bound variable is deferred by wrapping in
  an outer formal `substitute` node. Formal `derivative` nodes push safe
  parameter bindings inside the integrand and defer bindings targeting or
  capturing the differentiation variable by wrapping in a formal `substitute`
  node (preserving `defined(...)` in `FunctionValue::substitute`).
  `FunctionValue::substitute` simplifies the substituted condition of a
  `piecewise` first and substitutes only the selected branch when the condition
  reduces to `true` or `false`: `f-subs` of `piecewise(x == 0, 1, 1/x)` with
  `x = 0` is 1. When it stays undecided, both branches are substituted, and an
  error in either fails the request, although the other branch may have a value:
  `f-subs` of `piecewise(t > y, x/(x - 1), t)` with `x = 1` fails with
  `Fault(OutsideDomain)`. The rules below make an exception for a branch without
  a value inside `defined`, in the first operand of a `substitute` or a
  `derivative`, and where the condition still holds another `piecewise` in such
  a place. The condition of the value is substituted in the same way: a part of
  it that is found to have no value fails the request, also where another part
  decides the condition, but not inside `defined`, in a branch that is left out,
  or in one that the rules below allow to be without a value. `f-subs` of `y`
  with `q = piecewise(y > 0, 1/(1 + 1/x), 2)` returns `y` with the condition
  `and(or(y > 0, not(y > 0)), or(not(y > 0), and(x != 0, 1 + x^(-1) != 0, y > 0)))`,
  and the substitution of `x = 0` in this value fails with
  `Fault(OutsideDomain)`, although the condition holds at $y = -1$. It fails for
  `log(1 + 1/x)` in place of `1/(1 + 1/x)` as well.
- **`substitute_term` simplifies no condition.** It has no condition to report
  and decides a `piecewise` only by a truth literal, so `0 == 0` stays
  undecided: `subs` of `piecewise(x == 0, 1, 2)` with `x = 0` is
  `piecewise(0 == 0, 1, 2)`, and of `piecewise(x == 0, 1, 1/x)` it fails with
  `Fault(DivisionByZero)`.
- **What is found to have no value.** In the rules below, a part has no value
  where the substitution finds it. It finds a negative power whose base is
  written as 0 or as a kept zero such as `0/y`, and a call that the column
  "Exact out-of-domain" of [FEX-R02](#fex-r02) lists, such as `log(0)`,
  `asin(2)`, `atan(i)` and `asin(pi)`. It does not find other parts without a
  value and writes them: a power such as `1/(log(4) - 2*log(2))`, whose base is
  0, and a call that this column does not list, such as `asin(sqrt(5))`,
  `asin(1 + pi)`, `asin(8*pi/25)` and `atan(1 + i)`. Where such a call cancels,
  its domain is lost (**Limits**). Outside `defined` and the formal calls,
  `f-subs` still fails where the domain of such a call makes the whole condition
  `false`, as for `atan(x)` with `x = 1 + i`. Nothing is found in a call whose
  bindings are deferred to a `substitute` around it, since they are not written
  into it; all bindings of a call are deferred where one has to be. The
  condition `defined` of the call then says where it has no value. (The domain
  of a value that the call itself binds, such as `log(t)`, still stands in the
  condition of the value and can fail the request.) `f-subs` of
  `derivative(piecewise(1/t > 0, x, 2), x, 1)` fails with `t = 0`, and with
  `t = 0` and `x = 3` it is
  `substitute(derivative(piecewise(t^(-1) > 0, x, 2), x, 1), t = 0, x = 3)`.
- **Conditions without a truth value.** A condition has no truth value where an
  operand that it needs has no value, such as `1/t == 0` at $t = 0$, or where
  the order of two values that are not both real is asked for, such as `i > 0`.
  - Where the condition of the value says at which points the conditions in its
    term have a truth value, `simplify_condition_only` simplifies them as
    everywhere else: `f-subs` of `piecewise(1/t == 0, 1, 2)` with `z = 1` is `2`
    with the condition `t != 0`.
  - Inside `defined`, and in the first operand of a `substitute` or a
    `derivative`, no condition of the result says so. There a condition is
    replaced only by one that is true, false and without a truth value at the
    same points: `f-subs` of
    `piecewise(defined(piecewise(1/(x - 1) != 0, 1, 2)), 3, 4)` with `y = 0`
    keeps `(-1 + x)^(-1) != 0` and does not write `-1 + x != 0`, which is false
    at $x = 1$. A fact that gives the operands a value everywhere, such as
    `scope=t: positive` for `1/t > 0`, still decides the condition. A comparison
    or a property predicate that has a `piecewise`, a `substitute` or a
    `derivative` in an operand after the substitution is not replaced there by
    itself, whatever the facts say, since the domain of nested ones can be
    exponentially longer than they are; another part of an `and` or an `or`
    around it can still decide the whole. With `scope=x: positive, y: real` and
    `z = 1`, `f-subs` of `piecewise(defined(piecewise(q == 0, 1, 2)), 3, 4)`
    writes `defined(1)` where `q` is `0/x`, and keeps the condition where it is
    `0*piecewise(y > 0, 1/x, 2/x)`. A call that cancels in an operand is an
    exception to this rule, since it leaves no domain (**Limits**).
  - The second rule holds in the whole term of a value that `FunctionValue::new`
    made, whose condition need not cover the term, also after a substitution
    without a binding and after `FunctionValue::refine`. A decoded value counts
    as such a value.
- **Facts about bound symbols.** In the first operand of a `substitute`, the
  names that it binds are other symbols than those outside, and in the first
  operand of a `derivative`, the symbol that it differentiates by also takes the
  values near its own. So the facts of the scope about these symbols decide no
  condition there. All other facts are used there, and those about these symbols
  are used in the bound values and in the order of the derivative. In nested
  calls, the symbols of each call around the condition count. `f-subs` of
  `substitute(piecewise(x > 0, 1, 2), x = y)` with `scope=x: positive` and
  `y = -1` is `substitute(piecewise(x > 0, 1, 2), x = -1)`, which is 2.

- **Branches without a value in a formal call.** In the first operand of a
  `substitute`, or of a `derivative` of order 1 or more, both branches of a
  `piecewise` whose condition stays undecided are substituted, and
  `FunctionValue::substitute` does not fail where one of them has no value then.
  This branch is written as the next rule states: `f-subs` of
  `derivative(piecewise(y > 0, x, 1/t), x, 1)` with `t = 0` is
  `derivative(piecewise(y > 0, x, acos(exp(1))^(-1)), x, 1)`, which is 1 where
  $y \gt 0$ and has no value elsewhere. The condition of the result is `defined`
  of the call, so it says at which points.
  - Where both branches are found to have no value, the substitution fails with
    `Fault(OutsideDomain)`, as with `log(t)` in place of `x` in this example.
  - A decided condition selects its branch, and the substitution fails where
    this has no value: `derivative(piecewise(1 > 0, 1/t, x), x, 1)` fails with
    `t = 0`. It also fails where an operand of the condition has no value, as in
    `derivative(piecewise(1/t > 0, x, 2), x, 1)`.
  - Inside a `defined`, also one in the condition, none of these cases fails the
    substitution, as the rule for `defined` below states.
  - Where such a `piecewise` stands in a branch that can be left out itself,
    none of these cases fails the substitution, and this branch has no value:
    with `t = 0`,
    `derivative(piecewise(w > 0, x, piecewise(1 > 0, 1/t, 2)), x, 1)` is
    `derivative(piecewise(w > 0, x, acos(exp(1))^(-1)), x, 1)`. But inside an
    `and` or an `or` the operand of a condition is written as a term without a
    value, and another part can decide the condition, as inside `defined`. With
    `t = 0`,
    `derivative(piecewise(w > 0, x, piecewise(or(1 > 0, 1/t > 0), x, 2)), x, 1)`
    is `derivative(piecewise(w > 0, x, x), x, 1)`. With `and` in place of this
    `or`, the branch has no value, which is not found: it is
    `piecewise(acos(exp(1))^(-1) > 0, x, 2)`.
  - A base that is 0, or an argument outside a domain, is not found where a
    `piecewise` whose condition stays hides it: with `t = 0`,
    `derivative(x/piecewise(1/u == 0, 1, t), x, 1)` is
    `derivative(x*piecewise(u^(-1) == 0, 1, 0)^(-1), x, 1)`, which has a value
    nowhere, while `x/piecewise(1/u == 0, 1, t)`, whose condition is decided,
    fails with `Fault(OutsideDomain)`.
  - At every other place outside `defined`, but for the next item, such a branch
    fails the substitution, unless it is left out or its `piecewise` has
    cancelled before the substitution, as in `0*piecewise(y > 0, x, 1/t)`. The
    substitution of `t = 0` in `piecewise(y > 0, x, 1/t)` fails with
    `Fault(OutsideDomain)`. This is so also for a value that
    `FunctionValue::new` made, where more conditions stay undecided.
  - The exception is a `piecewise` whose condition, after the substitution and
    the simplification, still holds another `piecewise` inside a `defined`, a
    `substitute` or a `derivative`, for a `substitute` also in a value that it
    binds. The inner condition can be one that is kept there although it is
    decided where it has a truth value, and the outer one can stay undecided for
    this reason alone. So one of the outer branches may have no value, as above,
    and the condition of the result does not hold where this branch is selected.
    This is so also for every `piecewise` inside these branches, whatever its
    condition is: `f-subs` of
    `piecewise(defined(piecewise(1/u == 0, 1, 1/t)), 1/t, 0)` with `t = 0` is
    `piecewise(defined(piecewise(u^(-1) == 0, 1, acos(exp(1))^(-1))), acos(exp(1))^(-1), 0)`
    with the condition
    `not(defined(piecewise(u^(-1) == 0, 1, acos(exp(1))^(-1))))`, which is 0 at
    every `u`. With `piecewise(y > 0, 1/t, 5)` for the second `1/t` and `7` for
    the `0`, the result is
    `piecewise(defined(piecewise(u^(-1) == 0, 1, acos(exp(1))^(-1))), piecewise(y > 0, acos(exp(1))^(-1), 5), 7)`,
    which is 7 at every `u`, although `piecewise(y > 0, 1/t, 5)` alone fails.
    The values that a `substitute` binds count as well, although a condition in
    them is not kept where the `substitute` itself stands outside `defined` and
    outside such a first operand:
    `piecewise(substitute(w + 1, w = piecewise(y > 0, 1, 2)) == 2, 1/t, 6)` has
    an answer, which is 6 where $y \le 0$ and has no value for $y \gt 0$. A
    bound value of the request can bring the inner `piecewise` in: with `t = 0`
    and `x = piecewise(1/u == 0, 1, 2)`, `piecewise(defined(x), y, 1/t)` is
    `piecewise(defined(piecewise(u^(-1) == 0, 1, 2)), y, acos(exp(1))^(-1))`,
    while `piecewise(x > 0, y, 1/t)` fails with `Fault(OutsideDomain)`, since
    its condition holds no `defined`, `substitute` or `derivative`. The
    condition of the value is substituted here as well and can still fail the
    request, as in release 0.2: with `log(x/t)` for the second `1/t`, or with
    `piecewise(1/t > 0, x, 2)`, the substitution fails with
    `Fault(OutsideDomain)`, since this condition holds `x*t^(-1) != 0` or
    `t^(-1) > 0`. So it does with `log(piecewise(y > 0, 1/t, 5))`, where the
    operand has no value in one branch and its own condition does not allow
    this. `substitute_term` makes no exception for the first operand of a
    `substitute` or a `derivative`, nor this one.
- **Parts of a `defined` that have no value.** Inside `defined`, a negative
  power of 0 and a call outside its domain fail neither `substitute_term` nor
  `FunctionValue::substitute`. They make the innermost `defined` around them
  false: with `x = 0`, `subs` and `f-subs` of `piecewise(defined(1/x), 3, 4)`
  give the value 4. This holds as well for the calls of the column "Exact
  out-of-domain" of [FEX-R02](#fex-r02) that the term core builds: `asin` and
  `acos` of `q*pi` with $\lvert q \rvert \ge 1/3$, `asin`, `acos` and `atan` of
  a non-real algebraic number that is written as one constant `croot(p, k)`, or
  of a rational multiple of one, and `rootn` with a degree that is a kept zero,
  such as `0/y`. So `subs` of `piecewise(defined(asin(x)), 3, 4)` with `x = pi`
  is 4, while `subs` of `asin(x)` is `asin(pi)`. Where a `piecewise` or a
  connective that is not decided can leave the part out, the `defined` stays and
  is false only where the part is needed. The part is then written as a term
  that has no value anywhere, such as `acos(exp(1))^(-1)`; how it is written is
  not a convention. With `x = 0`, `subs` of
  `piecewise(defined(piecewise(y != 2, 1/x, 5)), 3, 4)` is
  `piecewise(defined(piecewise(y != 2, acos(exp(1))^(-1), 5)), 3, 4)`, which is
  3 at $y = 2$ and 4 at every other $y$. The same holds for a `defined` in the
  condition of a value. Every other error fails the request inside `defined` as
  well: `NonIntegerExponent` and `Unsupported`, which are not about a point, and
  `ResourceLimit`, for example of `piecewise(defined(x^4000), 3, 4)` with
  `x = 2^4000`.
- **Witness removal, `FEX-R09` separation, and poles.** After substituting both
  the term and condition of a `FunctionValue`, `remove_negative_exponents`
  removes any newly exposed cancelled negative-exponent witnesses with the
  conditions of [FEX-R05](#fex-r05), and `simplify_condition_only` simplifies
  the conjoined condition under the target scope without invoking
  `FunctionValue::refine` (`FEX-R09`). So `f-subs` of
  `0*piecewise(x == 0, 1, 1/x)` with `x = 0` is `0` with the condition `true`.
  Outside `defined` and the branches that the rules above allow to be without a
  value, a pole $0^{-k}$ ($k \gt 0$) or an out-of-domain registered call inside
  `FunctionValue::substitute` fails with `Fault(OutsideDomain)`, and so does a
  simplified condition of `false`, whereas bare `substitute_term` preserves
  strict `Fault(DivisionByZero)` for $0^{-k}$ outside `defined`.
- **Limits.** A substitution can give a value at a point where the input has
  none or another one, or none where the input has one:
  - *A cancelled function call or derivative.* Inside `defined`, and in the
    first operand of a `substitute` or a `derivative`, a function call leaves no
    domain of its own where it cancels, and neither does a `derivative` of order
    1 or more or a `substitute` that is not a scoped call, as
    [the term core](../terms/contract.md#negative-exponents-and-witnesses)
    states: `f-subs` of `piecewise(defined(0*log(x)), 3, 4)` with `x = 0` is
    `piecewise(defined(0), 3, 4)`, which is 3, and so is
    `piecewise(defined(0*derivative(abs(x), x, 1)), 3, 4)`. Both inputs are 4 at
    $x = 0$. The same holds for a call that has no value and is not found:
    `subs` of `piecewise(defined((a - b)*asin(x)), 3, 4)` with `a = 1`, `b = 1`
    and `x = 1 + pi` is `piecewise(defined(0), 3, 4)`, which is 3, where the
    input is 4. In the same way a call that cancels when the input is read can,
    for example, select another branch, and a part without a value there makes a
    `defined` false that is true in the input: `f-subs` of
    `piecewise(defined(piecewise(defined(0*log(u)), 1/t, 5)), 3, 4)` with
    `t = 0` is 4 for every `u`, where the input is 3 at $u = 0$. Or it makes a
    comparison without a truth value count that another part of an `and` or an
    `or` decides in the input: that of
    `piecewise(defined(piecewise(and(1/u == 0, defined(0*log(u))), 1, 2)), 3, 4)`
    with `z = 1` is 4 at $u = 0$, where the input is 3. The result can also have
    no value for this reason, or a condition that does not hold: `subs` of
    `1/piecewise(defined(piecewise(defined(0*log(t)), log(t), 5)), 2, 0)` with
    `t = 0` has none, where the input is 1/2.
  - *A bound value without a value, in `substitute_term`.* Its result has no
    condition and does not say where a bound value has no value: `subs` of `0*x`
    is `0` both with `x = 1/t` and with `x = log(t)`, also at $t = 0$. `f-subs`
    returns these points in its condition.
  - *A cancelled `piecewise` whose condition has no truth value.* When its
    negative powers are gone, a cancelled `piecewise` leaves no domain either:
    `f-subs` of `piecewise(defined(0*piecewise(x > 0, 1/y, 2)), 3, 4)` with
    `x = i` and `y = 1` is `piecewise(defined(0), 3, 4)`, which is 3, although
    `i > 0` has no truth value and the input is 4.

`substitute_term` and `FunctionValue::substitute` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
simultaneous single-pass replacement, canonical `Property::ALL` six-class
fact-to-condition encoding, `FEX-R09` separation from automatic refinement, or
domain-first `OutsideDomain` pole reporting (distinguished from strict
`DivisionByZero`): all four choices are fixed by this contract rather than
chosen by an explicit parameter or echoed in the result.

## Command interface

Ten operations of the [command entry](../command/contract.md#the-dispatch-table)
belong to this component. `fexpr`, `simplify`, `f-refine`, `ask`, `f-ask`,
`f-subs`, and `subs` do not read `Request::variable`, whereas `f-diff` reads
`Request::variable` as its differentiation variable, `f-series` reads
`Request::variable` as its expansion variable, and `at` reads
`Request::variable` as its rational-function variable; for all ten, a missing
or whitespace-only `input` fails with `Fault(Syntax)` at the end of `input`
with no fallback.

The role `scope` of `fexpr`, `f-refine`, `ask`, `f-ask`, `f-diff`, `f-series`
and `f-subs` is optional and read with `scope_input`; in a session it may also
be the [name of a bound scope](../session/contract.md#bound-names-in-operands),
which takes the place of `parse_scope` in the steps below. In a session that has
assumptions, the scope that these operations compute under, `scope` in the steps
below, is the merge of the assumptions of the session with what the request
writes, as [session-scoped
assumptions](../session/contract.md#session-scoped-assumptions) states. The
merge is the start of step 8, after every operand is read. The errors in the
text of a `scope` have a byte span into it; those that the session brings,
`UnknownSymbol` for a name without a binding, `Unsupported` for a value of
another kind and `ContradictoryAssumptions` for facts that contradict the
session, have the same entry frame and no span. A stored function value that
the `input` or a `binding` of these operations, except `ask`, names adds the
assumptions that it was computed under after this merge. When the two
contradict each other, the error is `ContradictoryAssumptions` at the operand
that holds the name, without a span.

### `fexpr`

- **Signature.** `input` (required, read with `input`); optional non-repeatable
  table role `scope` (read with `scope_input`, defaulting to the empty
  `Assumptions` scope, and in a session to its assumptions). Does not read
  `variable`.
- **Steps.** After command-entry steps 1–4:
  1. When the operand table is non-empty, step 6 checks the total bytes of
     `input` and `scope` against `max_input_bytes` (no span, no frame).
  2. Step 7 reads `input` (operand 0) into a syntax tree with `read_tree`
     (validating grammar, depth, nodes, unknown heads, arity, and duplicate
     bindings before reading `scope`), and then reads optional `scope` (operand
     `entry.index`) with `parse_scope`.
  3. Step 8 builds `FunctionValue` from the parsed syntax tree and `scope`
     (accumulating call and branch domains, handling `piecewise` and formal
     calls, and finishing with `remove_negative_exponents`) without consulting
     `scope`.
- **Result.** `Settled::Value(Answer::FunctionValue(FunctionValue))`, written
  as an eight-field `answer` line with `KIND = function-value`.
- **Errors.** `Syntax`, `UnknownSymbol`, `DivisionByZero`,
  `NonIntegerExponent`, `Unsupported`, `OutsideDomain`,
  `ContradictoryAssumptions`, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`,
  and `Internal`. Errors in `input` carry the entry frame
  `("fexpr", 0)`; errors in `scope` carry `("fexpr", entry.index)`, and those of
  its text a byte span into the operand.

### `simplify`

- **Signature.** `input` (required, read with `input`); no table roles
  (`Signature::INPUT_ONLY`). Does not read `variable`.
- **Steps.** After command-entry steps 1–4, reads `input` (operand 0) with
  `parse`, performing term-core canonicalization only: negative-exponent
  witnesses are kept intact (`remove_negative_exponents` is not called) and no
  assumption scope is read.
- **Result.** `Settled::Value(Answer::Term(Term))`, written as a five-field
  `value` line. In a session, an input that is the
  [name of a stored value](../session/contract.md#bound-names-in-operands)
  returns that value unchanged, as `session-get` does, unless it is a term, a
  rational function, a factorization or a square-free decomposition, which are
  read as expressions.
- **Errors.** `Syntax`, `DivisionByZero`, `NonIntegerExponent`, `Unsupported`,
  `OutsideDomain`, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and
  `Internal`.

### `f-refine`

- **Signature.** `input` (required, read with `input`); optional non-repeatable
  table role `scope` (read with `scope_input`, defaulting to the empty
  `Assumptions` scope, and in a session to its assumptions). Does not read
  `variable`.
- **Steps.** After command-entry steps 1–4:
  1. When the operand table is non-empty, step 6 checks the total bytes of
     `input` and `scope` against `max_input_bytes` (no span, no frame).
  2. Step 7 reads `input` (operand 0) into a syntax tree with `read_tree`, then
     reads optional `scope` (operand `entry.index`) with `parse_scope`.
  3. Step 8 builds `FunctionValue` from the parsed syntax tree and `scope`, then
     applies scoped local normalization via
     `FunctionValue::refine(&Assumptions::new(), context)`.
- **Result.** `Settled::Value(Answer::FunctionValue(FunctionValue))`, written
  as an eight-field `answer` line with `KIND = function-value`.
- **Errors.** `Syntax`, `UnknownSymbol`, `DivisionByZero`,
  `NonIntegerExponent`, `Unsupported`, `OutsideDomain`,
  `ContradictoryAssumptions`, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`,
  and `Internal`. Errors in `input` carry `("f-refine", 0)`;
  errors in `scope` carry `("f-refine", entry.index)`, and those of its text a
  byte span into the operand.

### `ask`

- **Signature.** `input` (required, read with `input`); required non-repeatable
  table role `property` (ASCII-whitespace-trimmed lowercase keyword parsed via
  `Property::from_str`); optional non-repeatable table role `scope` (read with
  `scope_input`, defaulting to the empty `Assumptions` scope, and in a session
  to its assumptions). Does not read `variable`.
- **Steps.** After command-entry steps 1–4:
  1. Step 6 checks the total bytes of `input`, `property`, and optional `scope`
     against `max_input_bytes` (no span, no frame).
  2. Step 7 parses `input` (operand 0) into a canonical `Term` via `parse`,
     charges `entry.text.len() + 1` work units and parses `property` (operand
     `entry.index`) via `Property::from_str` (invalid keywords fail with
     `Fault(Syntax)` carrying the trimmed byte span and frame
     `("ask", entry.index)`), and parses optional `scope` (operand
     `entry.index`) via `parse_scope`.
  3. Step 8 calls `scope.query(&term, property, context)` and constructs
     `QueryAnswer` with `(truth, evidence, None, scope)`.
- **Result.** `Settled::Value(Answer::Query(QueryAnswer))`, written as an
  eight-field `answer` line with `KIND = query` and `CONDITION = -`. The answer
  is about the points where the input has a value and does not say which these
  are: `ask` of `1/x` with `property=real` and `scope=x: real` is `true`,
  although `1/x` has no value at $x = 0$. [`f-ask`](#f-ask) returns the
  condition.
- **Errors.** `Syntax`, `UnknownSymbol`, `DivisionByZero`,
  `NonIntegerExponent`, `Unsupported`, `OutsideDomain`,
  `ContradictoryAssumptions`, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`,
  and `Internal`.

### `f-ask`

- **Signature.** `input` (required, read with `input`); required non-repeatable
  table role `property` (ASCII-whitespace-trimmed lowercase keyword parsed via
  `Property::from_str`); optional non-repeatable table role `scope` (read with
  `scope_input`, defaulting to the empty `Assumptions` scope, and in a session
  to its assumptions). Does not read `variable`.
- **Steps.** After command-entry steps 1–4:
  1. Step 6 checks the total bytes of `input`, `property`, and optional `scope`
     against `max_input_bytes` (no span, no frame).
  2. Step 7 reads `input` (operand 0) into a syntax tree with `read_tree`,
     charges `entry.text.len() + 1` work units and parses `property` (operand
     `entry.index`) via `Property::from_str`, and parses optional
     `scope` (operand `entry.index`) via `parse_scope`.
  3. Step 8 builds `FunctionValue` from the parsed syntax tree and `scope`
     (accumulating domain conditions and removing negative-exponent witnesses,
     without automatic scoped rewriting), queries
     `fv.assumptions().query(fv.term(), property, context)`, and constructs
     `QueryAnswer` with
     `(truth, evidence, Some(condition), fv.assumptions().clone())`, where
     `condition` is `fv.condition()` joined with the conditions below for the
     negative powers of `fv.term()`.
- **Result.** `Settled::Value(Answer::Query(QueryAnswer))`, written as an
  eight-field `answer` line with `KIND = query` and the condition of step 3.
  The condition holds the domains of the parts that cancelled and of the calls
  ([FEX-R05](#fex-r05)). The answer does not show the value, so the condition
  also holds `b != 0` for the base `b` of every negative power that the value
  still writes: `f-ask` of `1/x` with `property=real` and `scope=x: real` is
  `true` with the condition `x != 0`.
  - A base inside another base counts as well: the condition of `1/(1 + 1/x)` is
    `and(x != 0, 1 + x^(-1) != 0)`.
  - In a branch of a `piecewise`, the condition is joined by branch: that of
    `piecewise(y > 0, 1/x, 1)` is
    `and(or(y > 0, not(y > 0)), or(not(y > 0), and(x != 0, y > 0)))`.
  - In the condition of a `piecewise`, a comparison or a property predicate
    counts, also below `not`: `piecewise(1/x > 0, 1, 2)` has
    `and(x != 0, or(x^(-1) > 0, not(x^(-1) > 0)))`. Below an `and` or an `or`
    nothing is added. The condition of the value already holds `or(c, not(c))`
    for the condition `c` of the `piecewise`, by branch where a branch has a
    domain, and this is not true where `c` has no truth value. `x != 0` would be
    wrong for `piecewise(or(y > 0, 1/x > 0), 1, 2)`, which is 1 at $x = 0$ for
    $y \gt 0$. Only a condition that a caller gave to `FunctionValue::new` need
    not hold `or(c, not(c))`; it stays without what such a `c` needs.
  - Inside `substitute`, `derivative` and `defined` nothing is added. The
    condition already holds `defined` of the first two, and a `defined` always
    has a truth value.
  - A base that is a rational number or a constant that is not 0, such as `pi`,
    `i` or an algebraic constant, adds nothing. Any other base without a symbol
    does: the condition of `1/sqrt(2)` is `sqrt(2) != 0`.
  - What is added is not simplified under `scope`: with `scope=x: positive` the
    condition of `1/x` is `x != 0` as well.
  - The value here is the one that is left after parts of the input cancelled.
    Where a cancelled call or `piecewise` leaves no domain inside `defined`, as
    the limits of [FEX-R13](#fex-r13) state, the value can take another branch
    than the input, and the poles of that branch are in the condition. It is
    then false at a point where the input has a value: that of
    `piecewise(defined(0*log(x)), 1/x, 5)` holds `x != 0` where `defined(0)` is
    true, that is everywhere, although the input is 5 at $x = 0$.

  [FEX-R08](#fex-r08) states how the length of the condition grows with nesting,
  and for which nests it grows exponentially.
- **Errors.** `Syntax`, `UnknownSymbol`, `DivisionByZero`,
  `NonIntegerExponent`, `Unsupported`, `OutsideDomain`,
  `ContradictoryAssumptions`, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`,
  and `Internal`.

### `f-diff`

- **Signature.** `input` (required, read with `input`); optional non-repeatable
  table role `scope` (read with `scope_input`, defaulting to the empty
  `Assumptions` scope, and in a session to its assumptions); optional
  non-repeatable table role `order` (read with `input`, defaulting to `1`);
  typed field `variable`.
- **Steps.** After command-entry steps 1–4:
  1. Step 5 validates `Request::variable` as a non-reserved symbol identifier
     (`Fault(Syntax)` for invalid names, `Fault(Unsupported)` for `pi`, `i`, or
     `undefined`, without a span or cause frame) and charges
     `variable.len() + 1` work units (unframed on resource or interrupt
     failure).
  2. When the operand table is non-empty, step 6 checks the total bytes of
     `input` and all table operands against `max_input_bytes` (no span, no
     frame).
  3. Step 7 reads operands in signature order: `input` (operand 0) into a
     syntax tree with `read_tree`, optional `scope` (operand
     `entry.index`) with `parse_scope`, and optional `order` (operand
     `entry.index`) with `parse` (zero charge when omitted). When `order` is
     present, the canonical `Term` must be a nonnegative exact integer: any
     non-number, negative number, or non-integer rational fails with
     `Fault(OutsideDomain)` without a span and with frame
     `("f-diff", entry.index)`; an integer exceeding `max_exponent` fails with
     `ResourceLimit(Exponent)` (`Required(k)` when `k <= u64::MAX`, or
     `Bound(u64::MAX)` when exceeding `u64::MAX`) with frame
     `("f-diff", entry.index)`.
  4. Step 8 builds `FunctionValue` from the parsed syntax tree and `scope`
     (operand 0), then runs `FunctionValue::differentiate(&request.variable, order, context)`
     (operand 0) without invoking `FunctionValue::refine` auto-refinement.
- **Result.** `Settled::Value(Answer::FunctionValue(FunctionValue))`, written
  as an eight-field `answer` line with `KIND = function-value`.
  [FEX-R11](#fex-r11) states what the condition says.
- **Errors.** `Syntax`, `UnknownSymbol`, `DivisionByZero`, `NonIntegerExponent`,
  `Unsupported`, `OutsideDomain`, `ContradictoryAssumptions`, `ResourceLimit`,
  `Cancelled`, `DeadlineExceeded`, and `Internal`. Errors in `input`, building,
  or differentiation carry `("f-diff", 0)`; errors in `scope` or `order` carry
  `("f-diff", entry.index)`.
- **Conventions.** As stated in `FEX-R11`, `execute("f-diff")` does not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
  for its default derivative order (`1` when omitted), principal branch cut
  $(-\infty, 0]$, or canonical branch-guard forms: all three are fixed by this
  contract and are not named in the result.

### `f-series`

- **Signature.** `input` (required, read with `input`); optional non-repeatable
  table role `scope` (read with `scope_input`, defaulting to the empty
  `Assumptions` scope, and in a session to its assumptions); required
  non-repeatable table role `center` (read with `input`); required
  non-repeatable table role `order` (read with `input`); typed field `variable`.
- **Steps.** After command-entry steps 1–4:
  1. Step 5 validates `Request::variable` as a non-reserved symbol identifier
     (`Fault(Syntax)` for invalid names, `Fault(Unsupported)` for `pi`, `i`, or
     `undefined`, without a span or cause frame) and charges
     `variable.len() + 1` work units (unframed on resource or interrupt
     failure).
  2. Step 6 checks the total bytes of `input` and all table operands against
     `max_input_bytes` (no span, no frame).
  3. Step 7 reads operands in signature order: `input` (operand 0) into a
     syntax tree with `read_tree`, optional `scope` (operand
     `entry.index`) with `parse_scope`, required `center` (operand
     `entry.index`) with `parse` (condition text fails with `Fault(Syntax)` at
     `entry.index`; any free symbol fails with `Fault(UnknownSymbol)` without a
     span and with frame `("f-series", entry.index)`), and required `order`
     (operand `entry.index`) with `parse`. The canonical `order` `Term` must be
     a nonnegative exact integer: any non-number, negative number, or
     non-integer rational fails with `Fault(OutsideDomain)` without a span and
     with frame `("f-series", entry.index)`; an integer exceeding
     $\min(\text{max\_exponent}, \lfloor (2^{63} - 1) / 8 \rfloor)$ fails with
     `ResourceLimit(Exponent)` (`Required(k)` when `k <= u64::MAX`, or
     `Bound(u64::MAX)` when exceeding `u64::MAX`) with frame
     `("f-series", entry.index)`.
  4. Step 8 builds `FunctionValue` from the parsed syntax tree and `scope`
     (operand 0), then runs
     `FunctionValue::series(&request.variable, &center, order, context)`
     (operand 0) without invoking `FunctionValue::refine` auto-refinement.
- **Result.** `Settled::Value(Answer::Series(SeriesExpansion))`, written as an
  eight-field `answer` line with `KIND = series`. [FEX-R12](#fex-r12) states
  what the condition says, with coefficients and for an unevaluated expansion,
  whose line does not show the value.
- **Errors.** `Syntax`, `UnknownSymbol`, `DivisionByZero`,
  `NonIntegerExponent`, `Unsupported`, `OutsideDomain`,
  `ContradictoryAssumptions`, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`,
  and `Internal`. Errors in `input`, building, or expansion carry
  `("f-series", 0)`; errors in `scope`, `center`, or `order` carry
  `("f-series", entry.index)`.
- **Conventions.** As stated in `FEX-R12`, `execute("f-series")` does not
  follow [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
  for its principal branch cut $(-\infty, 0]$ or its truncated remainder
  convention $O((\text{variable} - \text{center})^{\text{order}})$: both are
  fixed by this contract and are not chosen by an explicit parameter.

### `f-subs`

- **Signature.** `input` (required, read with `input`); optional non-repeatable
  table role `scope` (read with `scope_input`, defaulting to the empty
  `Assumptions` scope, and in a session to its assumptions); repeatable table
  role `binding` (`0+` entries of the form `name = expr`, parsed by the shared
  command binding parser in `src/command/bindings.rs`). Does not read
  `variable`.
- **Steps.** After command-entry steps 1–4:
  1. When the operand table is non-empty, step 6 checks the total bytes of
     `input` and all table operands against `max_input_bytes` (no span, no
     frame).
  2. Step 7 reads `input` (operand 0) into a syntax tree with `read_tree`,
     reads optional `scope` (operand `entry.index`) with `parse_scope`,
     and parses each `binding` entry left-to-right via the shared binding
     parser (`src/command/bindings.rs`): missing `=`, comparison operators
     (`!=`, `<=`, `>=`, `==`), empty or invalid identifier name, reserved name
     (`pi`, `i`, `undefined`), empty right-hand side, or duplicate binding name
     fail with `Fault(InvalidBinding)` carrying the operand's cause frame
     `("f-subs", entry.index)` and exact byte span; non-empty right-hand
     expressions are parsed with `FunctionValue::parse` under an empty
     assumption scope, preserving the value's own `ErrorKind` with its span
     shifted to the operand text and wrapped in `("f-subs", entry.index)`.
  3. Step 8 builds `FunctionValue` from `input` and `scope` (operand 0); when
     zero bindings are supplied, returns that `FunctionValue` directly;
     otherwise calls `FunctionValue::substitute(&bindings, context)` (operand 0)
     without invoking `FunctionValue::refine`.
- **Result.** `Settled::Value(Answer::FunctionValue(FunctionValue))`, written
  as an eight-field `answer` line with `KIND = function-value` (no new value
  kind). The condition is not true where a bound value has no value, whether or
  not the result still holds it ([FEX-R13](#fex-r13)).
- **Errors.** `Syntax`, `UnknownSymbol`, `InvalidBinding`,
  `ContradictoryAssumptions`, `OutsideDomain`, `DivisionByZero`,
  `NonIntegerExponent`, `Unsupported`, `ResourceLimit`, `Cancelled`,
  `DeadlineExceeded`, and `Internal`.

### `subs`

- **Signature.** `input` (required, read with `input`); required repeatable
  table role `binding` (`>= 1` entries of the form `name = expr`, parsed by the
  shared command binding parser in `src/command/bindings.rs`; zero `binding`
  entries fail at step 4 with `Fault(Syntax)` naming `binding`). Does not read
  `variable`.
- **Steps.** After command-entry steps 1–4:
  1. Step 6 checks the total bytes of `input` and all `binding` entries against
     `max_input_bytes` (no span, no frame).
  2. Step 7 parses `input` (operand 0) into a canonical `Term` via `parse`, and
     parses each `binding` entry left-to-right via the shared binding parser:
     structural, identifier, reserved-name, empty-RHS, and duplicate-name errors
     report `Fault(InvalidBinding)` with frame `("subs", entry.index)` and
     exact byte span; non-empty right-hand expressions are parsed with `parse`,
     preserving the value's own `ErrorKind` (such as `Fault(DivisionByZero)`
     for `x = 1/0` or `Fault(Syntax)` for `x = 1+`) with its span shifted to
     the operand text and wrapped in `("subs", entry.index)`.
  3. Step 8 calls `substitute_term(&term, &bindings, context)` (operand 0).
- **Result.** `Settled::Value(Answer::Term(Term))`, written as a five-field
  `value` line (no new value kind). The line has no condition, so it does not
  report the points where a bound value has no value: `0*x` with `x = 1/t` is
  `0`. `f-subs` reports them. Unlike `f-subs`, the operation simplifies no
  condition of a `piecewise` ([FEX-R13](#fex-r13)).
- **Errors.** `Syntax`, `InvalidBinding`, `DivisionByZero`,
  `NonIntegerExponent`, `OutsideDomain`, `Unsupported`, `ResourceLimit`,
  `Cancelled`, `DeadlineExceeded`, and `Internal`.

### `at`

- **Signature.** `input` (required, read with `input`); required non-repeatable
  table role `point` (read with `input`); typed field `variable`.
- **Steps.** After command-entry steps 1–4:
  1. Step 5 validates `Request::variable` and builds $\mathbb{Q}[\text{variable}]$
     via `PolynomialRing::new(Rationals, &request.variable, context)` (invalid
     names fail with `Fault(Syntax)`, reserved names with `Fault(Unsupported)`,
     without span or cause frame).
  2. Step 6 checks the total bytes of `input` and `point` against
     `max_input_bytes` (no span, no frame).
  3. Step 7 parses `input` (operand 0) and `point` (operand `entry.index`) with
     `parse` (so strict evaluation errors in `point`, such as `1/0`, fail with
     `Fault(DivisionByZero)` carrying `("at", entry.index)` and the exact byte
     span).
  4. Step 8 constructs `RationalFunction::from_term(&ring, &input, context)`
     (operand 0, preserving all original monic positive-degree denominator
     conditions including cancelled holes and zero-witness poles), checks that
     the parsed `point` term is an exact rational number (free symbols fail
     with `Fault(UnknownSymbol)` and closed non-rational terms such as `pi` or
     `sqrt(2)` fail with `Fault(NotPolynomial)`, carrying `("at", entry.index)`),
     evaluates `rational.evaluate(&point, context)` (operand 0, checking every
     preserved domain condition first so removed holes and poles such as
     `(x^2 - 1)/(x - 1)` at `1`, `0*(1/x)` at `0`, and `(1/x)^0` at `0` fail
     with `Fault(OutsideDomain)`), and converts the rational result via
     `Term::number`.
- **Result.** `Settled::Value(Answer::Term(Term))`, written as a five-field
  `value` line (no new value kind).
- **Errors.** `Syntax`, `UnknownSymbol`, `NotPolynomial`, `DivisionByZero`,
  `OutsideDomain`, `NonIntegerExponent`, `Unsupported`, `ResourceLimit`,
  `Cancelled`, `DeadlineExceeded`, and `Internal`.

## Display

`FunctionValue::display(&self, context: &mut Context) -> Result<String>`
formats `self.term()` through `Term::display(context)`
([terms display](../terms/contract.md#display)), charging every output byte
against `max_output_bytes` and `max_work` before emitting any text so a limit
failure or cancellation returns no partial output
([convention 10](../../conventions/public-api.md#10-bounded-output)). The
output text is deterministic across runs and independent of sharing or
assumptions.

Through [`kalyx::command::serialize`](../command/contract.md#output-lines), an
`Answer::FunctionValue` writes an eight-field `answer` line:

```text
answer	INPUT_VERSION	CONTEXT_VERSION	SETTINGS_VERSION	function-value	TEXT	CONDITION	ASSUMPTIONS
```

- `KIND` is `function-value`.
- `TEXT` is `term().display(context)`.
- `CONDITION` is `condition().display(context)` (`true` when the condition is
  the truth literal `true`).
- `ASSUMPTIONS` is `-` when `assumptions().is_empty()`; otherwise
  `Assumptions::format_scope(context)` writes symbols in deterministic UTF-8
  byte order, and for each symbol the one or two literals of its six-class mask
  as facts `<name>: <prop>` and `<name>: !<prop>`, positive before negated and
  then in the order of `Property::ALL`, separated by `", "` (`scope_input`
  syntax). Each of the 26 constructible masks has
  [such a text](../assumptions/contract.md#text-of-a-scope).
- Every byte of every field, tab separator, and trailing line feed is charged
  through `Context::charge_output` before writing, so
  `context.output_used() == line.len() as u64` and any limit failure or
  cancellation yields no partial output.

`QueryAnswer::format_display(&self, context: &mut Context) -> Result<String>`
formats the query pair as the single printable ASCII line
`<truth>; evidence: <evidence>`, using the fixed lowercase ASCII keywords of
`Truth` (`true`, `false`, `unknown`) and `Evidence` (`proved`, `refuted`,
`numeric-evidence`, `unknown`) defined in
[shared result types display](../shared-results/contract.md#display). It
charges the exact output byte length via `Context::charge_output` before
allocating or returning any string, so a limit failure or cancellation returns
no partial output.

Through [`kalyx::command::serialize`](../command/contract.md#output-lines), an
`Answer::Query` writes an eight-field `answer` line:

```text
answer	INPUT_VERSION	CONTEXT_VERSION	SETTINGS_VERSION	query	TEXT	CONDITION	ASSUMPTIONS
```

- `KIND` is `query`.
- `TEXT` is `answer.format_display(context)` (`<truth>; evidence: <evidence>`).
- `CONDITION` is `-` for `ask` (`condition().is_none()`) and
  `cond.display(context)` for `f-ask` (`true` when trivial).
- `ASSUMPTIONS` is `-` when `scope().is_empty()`, and otherwise
  `scope().format_scope(context)` in canonical `scope_input` syntax.
- Every byte of the line is charged exactly once through
  `Context::charge_output`, so `context.output_used() == line.len() as u64` and
  any limit failure or cancellation yields no partial output.

`SeriesExpansion::display(&self, context: &mut Context) -> Result<String>`
formats an evaluated expansion as
`series(<var>, center: <C>, order: <N>; coefficients: [<k1>: <t1>, ...]; O((<var>-(<C>))^<N>))`
(with `[]` when no nonzero coefficient has $k < N$) and an unevaluated
expansion as `series(<var>, center: <C>, order: <N>; unevaluated)`. Every
emitted byte is charged through `Context::charge_output` before appending, so a
limit failure or cancellation returns no partial output and the output text is
deterministic across runs and independent of construction order.

Through [`kalyx::command::serialize`](../command/contract.md#output-lines), an
`Answer::Series` writes an eight-field `answer` line:

```text
answer	INPUT_VERSION	CONTEXT_VERSION	SETTINGS_VERSION	series	TEXT	CONDITION	ASSUMPTIONS
```

- `KIND` is `series`.
- `TEXT` is `answer.display(context)`.
- `CONDITION` is `answer.condition().display(context)` (`true` when trivial).
- `ASSUMPTIONS` is `-` when `answer.assumptions().is_empty()`, and otherwise
  `answer.assumptions().format_scope(context)` in canonical `scope_input`
  syntax.
- Every byte of every field, tab separator, and trailing line feed is charged
  exactly once through `Context::charge_output`, so
  `context.output_used() == line.len() as u64` and any limit failure or
  cancellation yields no partial output.

## Evidence

| Requirement / section | Unit tests (`src/functions/tests.rs`, `src/command/tests.rs`) | Integration tests (`tests/functions.rs`, `tests/command.rs`, `tests/terms.rs`, `tests/slices.rs`, `tests/random_requests.rs`, `tests/root_names.rs`, `tests/scoped_calls.rs`, `tests/domain_conditions.rs`) |
| --- | --- | --- |
| `FEX-R01` | `asin_pi_rejected_in_both_parse_and_from_term` | `function_value_constructor_from_term_equals_display_and_storage`, `a_value_made_with_the_witness_of_a_whole_call_keeps_its_domain`, `function_value_accumulates_call_and_formal_domain_conditions`, `eleven_functions_construct_via_library_and_fexpr` |
| `FEX-R02` | `call_domain_covers_all_eleven_registry_functions`, `asin_pi_rejected_in_both_parse_and_from_term`, `fexpr_calls_pass_through_term_call_constructor_and_registry` | `function_value_accumulates_call_and_formal_domain_conditions`, `function_value_library_domains_arity_and_syntax_ordering`, `function_value_representative_compound_expressions`, `eleven_functions_construct_via_library_and_fexpr`, `six_restricted_domain_functions_and_rootn_degree_negatives`, `five_total_domain_functions_have_negative_examples`, `fexpr_calls_pass_through_term_call_constructor_and_registry`, `parsed_sin_minus_i_equals_constructed_sin_neg_one_times_i` |
| `FEX-R03` | `strict_neg_base_conds_respects_connective_boundaries` | `strict_evaluation_and_lazy_piecewise_branches`, `function_value_representative_compound_expressions`, `deep_1000_level_condition_has_at_most_d_nested_frames` |
| `FEX-R04` | — | `function_value_accumulates_call_and_formal_domain_conditions`, `function_value_representative_compound_expressions`, `eval_handles_constants_calls_and_closed_formal_nodes`, `the_requests_of_the_fixture_have_their_answers`, `the_answers_of_the_fixture_have_the_derived_values` |
| `FEX-R05` | `witness_helpers_handle_strict_positions_content_and_roots`, `a_removed_witness_of_a_call_leaves_the_domain_of_the_call`, `a_removed_witness_leaves_the_domain_of_the_common_value_of_two_branches`, `a_part_dropped_inside_a_kept_call_leaves_its_whole_domain`, `a_second_pass_can_merge_the_powers_that_the_first_one_left`, `an_operation_keeps_the_domain_that_the_condition_of_its_value_leaves_out` | `explicit_negative_exponent_removal_preserves_term_constructor_canonical_form`, `simplify_normalizes_only_and_matches_release_0_1_canonical_form`, `a_pole_beside_a_piecewise_with_the_same_pole_stays_in_the_condition`, `a_cancelled_substitute_leaves_its_bound_name_inside`, `a_cancelled_piecewise_is_defined_where_the_selected_branch_is`, `operations_on_function_values_keep_the_poles_beside_a_piecewise`, `a_request_without_a_scoped_call_needs_the_work_of_release_0_2` |
| `FEX-R06` | `witness_helpers_handle_strict_positions_content_and_roots` | `deep_function_values_and_witness_removal_on_a_2_mib_stack`, `refinement_deep_nesting_on_a_2_mib_stack`, `deep_refinement_and_query_pass_on_a_2_mib_stack`, `deep_function_differentiation_passes_on_a_2_mib_stack`, `deep_f_diff_and_rat_diff_commands_pass_on_a_2_mib_stack`, `deep_f_series_commands_pass_on_a_2_mib_stack`, `deep_1000_level_condition_has_at_most_d_nested_frames`, `deep_2mib_stack_and_seeded_10000_random_requests_never_panic` |
| `FEX-R07` / Display | `query_answer_line_serializes_with_exact_limits_and_cancellation`, `series_answer_line_serializes_with_exact_limits_and_cancellation`, `value_kinds_public_enums_and_dispatch_index_checks_pass` | `function_value_constructor_from_term_equals_display_and_storage`, `new_function_expression_value_kinds_display_and_roundtrip`, `query_truth_and_evidence_value_kinds_display_and_parse_back`, `series_value_kind_display_and_roundtrip_parse_test`, `command_entry_positive_and_negative_examples_for_f_series`, `the_crate_root_has_exactly_the_listed_public_names`, `every_public_enum_is_listed_and_non_exhaustive_but_the_exceptions` (plus `compile_fail` doctests in `src/functions.rs`, `src/functions/series.rs`, and `src/command.rs`) |
| `FEX-R08` | — | `function_value_limits_cancellation_and_rollback`, `refinement_limits_cancellation_and_rollback`, `representative_fexpr_and_simplify_inputs_limits_and_cancellation`, `representative_f_refine_ask_and_f_ask_inputs_obey_limits_and_cancellation`, `representative_f_diff_and_rat_diff_inputs_obey_exact_limits_and_cancellation`, `representative_f_series_inputs_obey_exact_limits_and_cancellation`, `deep_refinement_and_query_pass_on_a_2_mib_stack`, `deep_f_diff_and_rat_diff_commands_pass_on_a_2_mib_stack`, `deep_f_series_commands_pass_on_a_2_mib_stack`, `seeded_random_function_values_and_witness_removal_never_panic`, `deep_2mib_stack_and_seeded_10000_random_requests_never_panic`, `seeded_1000_random_f_refine_ask_and_f_ask_requests_never_panic`, `function_diff_and_rat_diff_1000_seeded_random_requests_never_panic`, `f_series_1000_seeded_random_requests_never_panic`, `the_work_of_f_ask_on_nested_poles_grows_at_most_like_a_fourth_power`, `the_work_of_f_series_on_nested_poles_grows_at_most_like_a_fourth_power`, `the_work_of_f_diff_on_nested_conditions_stays_near_what_it_was`, `the_work_of_f_diff_on_many_operands_stays_near_what_it_was`, `the_work_of_f_diff_does_not_grow_with_each_two_operands`, `the_work_of_f_subs_on_nested_calls_grows_at_most_like_a_fourth_power`, `the_work_of_subs_on_nested_calls_grows_at_most_like_a_fourth_power` |
| `FEX-R09` | `refine_smoke_covers_termination_checklist_and_counters`, `refinement_reads_only_registry_slots_for_all_eleven_functions`, `ask_f_ask_and_f_refine_call_assumptions_query_truth_and_evidence`, `an_operation_keeps_the_domain_that_the_condition_of_its_value_leaves_out` | `scoped_refinement_rules_positive_and_negative_examples`, `term_call_and_fexpr_never_apply_scoped_or_domain_changing_rules`, `principal_strip_log_exp_handles_branch_cut_and_rejects_unproved`, `keeps_left_domain_preserves_and_discharges_conditions_under_scope`, `refinement_preserves_domains_when_bypassing_parse_and_merging_scopes` (plus doctest in `src/functions.rs`) |
| `FEX-R10` | `refine_smoke_covers_termination_checklist_and_counters` | `frozen_40_termination_inputs_terminate_with_expected_results`, `refinement_is_deterministic_and_idempotent_across_double_runs`, `refinement_deep_nesting_on_a_2_mib_stack`, `refinement_limits_cancellation_and_rollback` |
| `FEX-R11` | `differentiation_reads_only_registry_derivative_and_region_slots`, `f_diff_command_entry_exercises_registry_derivative_slots`, `simplify_condition_only_skips_refine_value_rewrites_and_counters`, `formal_derivative_increments_order_and_enforces_max_exponent`, `assumption_interior_domain_interior_and_piecewise_stability_rules`, `guards_of_a_step_have_a_truth_value_where_the_condition_has_one`, `a_step_uses_what_holds_around_a_piecewise`, `a_step_keeps_the_formal_derivative_of_a_whole_term`, `a_step_leaves_out_an_or_that_another_one_makes_true`, `the_end_of_a_domain_selects_no_branch`, `an_operation_keeps_the_domain_that_the_condition_of_its_value_leaves_out` | `a_condition_of_f_diff_only_asks_for_derivatives_where_there_is_one`, `a_guard_of_f_diff_has_a_truth_value_where_an_operand_has_none`, `the_requests_of_the_fixture_have_their_answers`, `the_work_of_f_diff_on_nested_conditions_stays_near_what_it_was`, `the_work_of_f_diff_on_many_operands_stays_near_what_it_was`, `the_work_of_f_diff_does_not_grow_with_each_two_operands`, `a_value_made_with_the_witness_of_a_whole_call_keeps_its_domain`, `a_request_without_a_scoped_call_needs_the_work_of_release_0_2`, `all_eleven_registered_functions_first_order_derivatives`, `higher_order_partial_and_chain_rule_derivatives`, `branch_cut_and_branch_point_preserve_formal_derivative_and_defined`, `zero_product_retains_existence_conditions`, `differentiation_rejects_bad_order_scope_variable_and_keeps_fex_r09`, `functions_tsv_96_rows_and_bare_fractional_power_negative`, `deep_function_differentiation_passes_on_a_2_mib_stack`, `function_differentiation_obeys_exact_limits_and_cancellation`, `command_entry_positive_and_negative_examples_for_f_diff_and_rat_diff`, `representative_f_diff_and_rat_diff_inputs_obey_exact_limits_and_cancellation`, `deep_f_diff_and_rat_diff_commands_pass_on_a_2_mib_stack`, `function_derivatives_slice_replays_3144_rows_without_pending`, `f_diff_answers_high_orders_of_a_guard_with_an_and`, `function_diff_and_rat_diff_1000_seeded_random_requests_never_panic`, `porting_and_fixtures_readme_match_copied_fixture_sha256` (plus doctest in `src/functions.rs`) |
| `FEX-R12` | `jet_order_propagation_for_inverse_multiply_and_composition`, `series_reads_all_eleven_expansion_slots_and_tangent_pole_slot`, `series_handles_nonzero_centers_cuts_hidden_zeros_and_display`, `f_series_command_entry_exercises_registry_expansion_and_pole_slots`, `series_answer_line_serializes_with_exact_limits_and_cancellation` | `series_expansion_reports_center_order_truncation_coefficients_and_condition`, `seeded_series_product_and_exp_log_roundtrip_properties`, `bernoulli_generating_function_coefficients_match_independent_oracle`, `hidden_zero_leading_coefficient_division_and_composition_order_negatives`, `series_rejects_bad_variable_free_symbol_center_bad_order_and_keeps_no_auto_refine`, `all_eleven_registered_functions_taylor_series_at_regular_points`, `laurent_series_at_poles_of_tan_and_reciprocals`, `log_and_sqrt_at_zero_and_branch_cuts_stay_unevaluated_not_laurent`, `series_value_kind_display_and_roundtrip_parse_test`, `command_entry_positive_and_negative_examples_for_f_series`, `representative_f_series_inputs_obey_exact_limits_and_cancellation`, `deep_f_series_commands_pass_on_a_2_mib_stack`, `series_slice_replays_164_rows_without_pending`, `f_series_1000_seeded_random_requests_never_panic`, `the_requests_of_the_fixture_have_their_answers`, `operations_on_function_values_keep_the_poles_beside_a_piecewise`, `the_work_of_f_series_on_nested_poles_grows_at_most_like_a_fourth_power`, `the_work_of_a_coefficient_is_at_most_that_of_its_series` (plus doctests in `src/functions.rs` and `src/functions/series.rs`) |
| `FEX-R13` | `without_drops_selected_symbols_and_respects_limits`, `mask_basis_covers_every_constructible_six_class_mask_exactly` (`src/assumptions/tests.rs`), `function_substitute_converts_all_26_constructible_masks_and_skips_refine`, `substitution_preserves_nonzero_sentinel_retained_storage_on_error_and_cancel` | `simultaneous_substitution_swaps_replaces_once_and_respects_formal_nodes`, `replaced_symbol_facts_convert_to_conditions_and_reject_invalid_bindings_and_conflicts`, `symbolic_tsv_320_rows_match_simultaneous_substitution`, `substitution_obeys_exact_limits_cancellation_and_2_mib_stack`, `a_scope_read_with_negations_holds_for_a_function_value`, `rational_functions_tsv_576_rows_match_at_evaluation_columns`, `deep_rational_function_evaluate_passes_on_a_2_mib_stack` (`tests/partial_fractions.rs`), `command_entry_positive_and_negative_examples_for_f_subs_subs_and_at`, `representative_substitution_and_at_inputs_obey_exact_limits_and_cancellation`, `deep_substitution_and_at_commands_pass_on_a_2_mib_stack`, `substitution_slice_replays_182_rows_without_pending`, `seeded_1000_random_subs_f_subs_and_at_requests_never_panic`, `the_requests_of_the_fixture_have_their_answers`, `the_answers_of_the_fixture_have_the_derived_values`, `a_substitution_keeps_a_condition_that_the_given_condition_does_not_cover`, `the_work_of_f_subs_on_nested_calls_grows_at_most_like_a_fourth_power`, `the_work_of_subs_on_nested_calls_grows_at_most_like_a_fourth_power` (plus doctests in `src/functions.rs` and `src/functions/substitute.rs`) |
| Command interface & slice replay | `call_registry_counters_track_fexpr_calls_constants_and_registry_records`, `fexpr_calls_pass_through_term_call_constructor_and_registry`, `ask_f_ask_and_f_refine_call_assumptions_query_truth_and_evidence`, `f_diff_command_entry_exercises_registry_derivative_slots`, `f_series_command_entry_exercises_registry_expansion_and_pole_slots`, `series_answer_line_serializes_with_exact_limits_and_cancellation`, `value_kinds_public_enums_and_dispatch_index_checks_pass` | `eleven_functions_construct_via_library_and_fexpr`, `six_restricted_domain_functions_and_rootn_degree_negatives`, `five_total_domain_functions_have_negative_examples`, `simplify_normalizes_only_and_matches_release_0_1_canonical_form`, `eval_handles_constants_calls_and_closed_formal_nodes`, `new_commands_missing_or_bad_operands_do_not_fall_back`, `negated_scopes_reach_every_operation_with_a_scope`, `command_entry_positive_examples_for_f_refine_ask_and_f_ask`, `command_entry_negative_examples_for_f_refine_ask_and_f_ask`, `ask_and_f_ask_never_upgrade_numeric_evidence_or_unknown`, `ask_f_ask_and_f_refine_call_assumptions_query_truth_and_evidence`, `command_entry_positive_and_negative_examples_for_f_diff_and_rat_diff`, `representative_f_diff_and_rat_diff_inputs_obey_exact_limits_and_cancellation`, `deep_f_diff_and_rat_diff_commands_pass_on_a_2_mib_stack`, `series_value_kind_display_and_roundtrip_parse_test`, `command_entry_positive_and_negative_examples_for_f_series`, `representative_f_series_inputs_obey_exact_limits_and_cancellation`, `deep_f_series_commands_pass_on_a_2_mib_stack`, `command_entry_positive_and_negative_examples_for_f_subs_subs_and_at`, `representative_substitution_and_at_inputs_obey_exact_limits_and_cancellation`, `deep_substitution_and_at_commands_pass_on_a_2_mib_stack`, `function_expressions_slice_replays_3814_rows_without_pending`, `questions_and_refinement_slice_replays_3303_rows_without_pending`, `substitution_slice_replays_182_rows_without_pending`, `function_derivatives_slice_replays_3144_rows_without_pending`, `series_slice_replays_164_rows_without_pending`, `function_diff_and_rat_diff_1000_seeded_random_requests_never_panic`, `f_series_1000_seeded_random_requests_never_panic`, `seeded_1000_random_subs_f_subs_and_at_requests_never_panic`, `the_requests_of_the_fixture_have_their_answers`, `the_work_of_f_ask_on_nested_poles_grows_at_most_like_a_fourth_power` |

## Current deviations

None: the code and the tests follow every rule above.
