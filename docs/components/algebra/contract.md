# Rational univariate algebra

This contract states the exact algebra operations for univariate polynomials
over $\mathbb{Q}$ in kalyx: division with remainder, multimodular greatest
common divisor, extended Euclidean algorithm, subresultant resultant,
discriminant, sparse Horner composition, Yun square-free decomposition, their
display grammars and value kinds, and the seven command-entry operations
`divrem`, `gcd`, `gcdex`, `resultant`, `discriminant`, `compose` and
`squarefree`. It applies to the module `src/algebra.rs` with its submodules in
`src/algebra/`, to the answer types and formatting in `src/command.rs` and
`src/command/line.rs`, and to the operation handlers in
`src/command/dispatch.rs`.

The [architecture](../../architecture.md#later-foundations) places this
component among the later foundations of release 0.2, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. The limits and charges belong to the
[context](../context/contract.md), errors to the
[errors and result states](../errors/contract.md), exact integers, rationals,
prime fields and partial maps to the
[exact numbers](../numbers/contract.md), canonical terms to the
[term core](../terms/contract.md), univariate rings and shared polynomial
algorithms to [polynomials](../polynomials/contract.md), output line formats and
the table of value kinds to [the semantics](../../semantics.md), and request
ordering and dispatch to the [command entry](../command/contract.md).

**Status.** Implemented in `src/algebra.rs`, `src/algebra/`, `src/command.rs`,
`src/command/line.rs` and `src/command/dispatch.rs` at tier A1 (tested with a
written contract). The algorithms and command handlers are written anew for
kalyx after the design rules of the architecture.

## Scope

- **Included.**
  - Library algorithms in `kalyx::algebra`: `multimodular_gcd` with
    `MULTIMODULAR_GCD_MAX_PRIMES`, `subresultant_resultant`, `discriminant`,
    `compose`, and `yun_squarefree` returning `SquarefreeDecomposition` and
    `SquarefreeFactor`.
  - Command-entry answer types in `kalyx::command`: `DivremAnswer` and
    `GcdexAnswer`, the `Answer::Divrem`, `Answer::Gcdex` and
    `Answer::Squarefree` variants, and their `answer` line serialization in
    `kalyx::command::serialize`.
  - Command-entry dispatch in `execute` for `divrem`, `gcd`, `gcdex`,
    `resultant`, `discriminant`, `compose` and `squarefree`.
  - The display grammars of `divrem`, `gcdex` and `squarefree` and their exact
    output byte accounting.
- **Excluded, with their owners.**
  - Generic univariate ring arithmetic, division with remainder, and extended
    GCD over a coefficient field: [polynomials](../polynomials/contract.md).
  - Complete univariate polynomial factorization over $\mathbb{Q}$ (Berlekamp
    and Hensel lifting) and partial fraction decomposition (`factor`, `apart`):
    the univariate factorization component of release 0.2.
  - Multivariate polynomials, rational function fields $K(t)$, and subquadratic
    polynomial arithmetic with rational reconstruction: their respective
    components of releases 0.2 and 0.4.
  - Request ordering, operand table parsing, fallback error bounds, and line
    framing: the [command entry](../command/contract.md).

## Interface

The module `kalyx::algebra` exports:

- `MULTIMODULAR_GCD_MAX_PRIMES: u64 = 512`, the deterministic upper bound on
  candidate primes tested by `multimodular_gcd`.
- `multimodular_gcd(ring, left, right, context) -> Result<Polynomial<Rationals>>`.
- `subresultant_resultant(ring, left, right, context) -> Result<Rational>`.
- `discriminant(ring, polynomial, context) -> Result<Rational>`.
- `compose(outer_ring, outer, inner_ring, inner, context) -> Result<Polynomial<Rationals>>`.
- `yun_squarefree(ring, polynomial, context) -> Result<SquarefreeDecomposition>`.
- `SquarefreeFactor`, with `factor() -> &Polynomial<Rationals>` and
  `multiplicity() -> u64`, deriving `Clone` and `Debug`.
- `SquarefreeDecomposition`, with `variable() -> &str`,
  `leading() -> &Rational`, `factors() -> &[SquarefreeFactor]`, and
  `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.

The module `kalyx::command` adds:

- `DivremAnswer`, with `quotient() -> &Term`, `remainder() -> &Term`, and
  `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `GcdexAnswer`, with `left() -> &Term`, `right() -> &Term`, `gcd() -> &Term`,
  and `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `Answer::Divrem(DivremAnswer)`, `Answer::Gcdex(GcdexAnswer)`, and
  `Answer::Squarefree(SquarefreeDecomposition)` on the `#[non_exhaustive]` enum
  `Answer`.

Every function and formatting method takes `context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last)).
`DivremAnswer`, `GcdexAnswer`, `SquarefreeDecomposition`, and `SquarefreeFactor`
keep their fields private and omit `PartialEq` and `Eq` so arbitrarily large
terms and polynomials are never compared without charging a `Context`
([convention 14](../../conventions/public-api.md#14-canonical-representation-and-equality)).
None of the new types is re-exported at the crate root.

## Rules

### ALG-R01

**Division with remainder (`divrem`).** The `divrem` command computes the
Euclidean division $(q, r)$ in $\mathbb{Q}[x]$ such that $a = q b + r$ and
$\deg r \lt \deg b$ by delegating to
`PolynomialRing::<Rationals>::divide_with_remainder`. A zero divisor fails with
`Fault(DivisionByZero)` before any division step or work charge in
`divide_with_remainder`. Both `quotient` and `remainder` are converted to
canonical `Term`s via `PolynomialRing::to_term` and returned as
`Answer::Divrem`.

### ALG-R02

**Multimodular GCD (`multimodular_gcd` and `gcd`).** Both `multimodular_gcd`
and the `gcd` command return the monic greatest common divisor in
$\mathbb{Q}[x]$: $\gcd(0, 0) = 0$, $\gcd(p, 0) = \mathrm{monic}(p)$, and the
GCD with any nonzero constant is $1$; otherwise the leading coefficient is $1$.
`multimodular_gcd` and `execute("gcd")` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
for this normalization: it is stated only in documentation and is not named in
the result.

- **Foundation pipeline.** Non-trivial inputs clear denominators using
  `Integers::exact_divide` to obtain primitive integer polynomials
  $(f_{\mathbb{Z}}, g_{\mathbb{Z}})$ with positive leading coefficients and
  compute $L = \gcd(\mathrm{lc}(f_{\mathbb{Z}}), \mathrm{lc}(g_{\mathbb{Z}}))$.
  Candidate primes are tested in the deterministic ascending sequence starting
  at $2$. Any prime dividing $L$, any prime where `RationalReduction` returns
  `MapResult::NotInDomain` on either input, and any prime causing a degree drop
  in $\mathbb{F}_p[x]$ is skipped. Each surviving modular pair is reduced via
  `PolynomialRing::<PrimeField>::gcd`, scaled by $L \bmod p$, combined across
  primes with `number::crt`, lifted to the symmetric range $(-M/2, M/2]$, made
  primitive via `Integers::exact_divide`, and verified by exact integer
  polynomial trial division against both $f_{\mathbb{Z}}$ and $g_{\mathbb{Z}}$.
- **Prime cap.** At most `MULTIMODULAR_GCD_MAX_PRIMES = 512` primes are tested
  per call. If more than 512 primes are needed, `multimodular_gcd` fails with
  `ErrorKind::ResourceLimit` naming `LimitId::Field(LimitField::Work)` with
  `allowed = 512` and `LimitAmount::Required(primes_tried)`, without falling
  back to randomized primes or rational reconstruction.

### ALG-R03

**Extended GCD (`gcdex`).** The `gcdex` command delegates to
`PolynomialRing::<Rationals>::extended_gcd` and returns $(s, t, g)$ as
`Answer::Gcdex` such that $s a + t b = g$, $g$ is the monic GCD (or $0$ when
both inputs are $0$), and $(s, t)$ are the unique lowest-degree cofactors
specified by [POL-R12](../polynomials/contract.md#pol-r12). `execute("gcdex")`
does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
for this cofactor choice: it is stated only in documentation and is not named
in the result.

### ALG-R04

**Subresultant resultant (`subresultant_resultant` and `resultant`).** Both
`subresultant_resultant` and the `resultant` command compute the exact
resultant in $\mathbb{Q}$ using the Collins / Brown–Traub subresultant PRS over
$\mathbb{Z}[x]$ after extracting primitive integer polynomials and restoring the
rational content scaling $c_f^{\deg g} c_g^{\deg f}$. The sign and edge cases
follow the Sylvester determinant convention with rows of the first operand
followed by rows of the second: $\mathrm{Res}(0, g) = \mathrm{Res}(f, 0) = 0$,
$\mathrm{Res}(c, d) = 1$ for nonzero constants $c, d$,
$\mathrm{Res}(c, g) = c^{\deg g}$, $\mathrm{Res}(f, d) = d^{\deg f}$, and
$\mathrm{Res}(f, g) = (-1)^{\deg f \cdot \deg g} \mathrm{Res}(g, f)$. Both
`subresultant_resultant` and `execute("resultant")` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
for this sign and operand-order convention. Intermediate integer growth checks
`max_integer_bits` before allocation or exponentiation.

### ALG-R05

**Discriminant (`discriminant`).** Both `discriminant` and the `discriminant`
command return the polynomial discriminant in $\mathbb{Q}$: $\Delta(0) = 0$,
$\Delta(c) = 0$ for nonzero constants, $\Delta(a x + b) = 1$ for $a \ne 0$, and
$$\Delta(f) = (-1)^{n(n-1)/2} \frac{\mathrm{Res}(f, f')}{\mathrm{lc}(f)}$$
for $n = \deg f \ge 2$, delegating to `PolynomialRing::derivative` and
`subresultant_resultant`. Both `discriminant` and `execute("discriminant")` do
not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
for these degree conventions.

### ALG-R06

**Polynomial composition (`compose`).** Both `compose` and the `compose`
command compute $f(g(x))$ by sparse Horner evaluation in `inner_ring`,
descending through the nonzero terms of `outer` and combining gaps with
`PolynomialRing::power`, `multiply`, `constant`, and `add`. In the library API
`outer` and `inner` may belong to rings with different variables, with the
result in `inner_ring`; in the command entry both operands are expanded in the
request's `variable` ring.

### ALG-R07

**Yun square-free decomposition (`yun_squarefree` and `squarefree`).** Both
`yun_squarefree` and the `squarefree` command decompose $f \in \mathbb{Q}[x]$ as
$$f(x) = c \prod_{i} f_i(x)^{m_i},$$
where $c$ is the leading rational coefficient (`0` when $f = 0$, the constant
value when $\deg f = 0$), and the $f_i$ are pairwise-coprime monic
square-free polynomials of degree at least $1$ ordered by strictly increasing
multiplicity $m_i \ge 1$. For positive-degree polynomials, `yun_squarefree`
normalizes $u = \mathrm{monic}(f)$, computes $u'$ and
$g = \mathrm{multimodular\_gcd}(u, u')$, and iterates Yun's exact-division
loop using `PolynomialRing::divide_with_remainder` and `multimodular_gcd`.
Aggregate storage cost across the leading coefficient and all factors is
checked at `LimitScope::Value` against `max_nodes` and `max_storage_bytes`.
Both `yun_squarefree` and `execute("squarefree")` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
for this normalization and factor ordering.

## Display

Three new answer value kinds (`divrem`, `gcdex`, and `squarefree`) are
serialized as 8-field `answer` lines by `kalyx::command::serialize`, with
condition `-` and assumptions `-`, as [the output lines](../../semantics.md#output-lines)
state:

- **`divrem`** (`DivremAnswer::format_display`): single-line printable ASCII
  ```text
  divrem-text = "quotient: " , term-text , "; remainder: " , term-text ;
  ```
  where each `term-text` is produced by `Term::display`.
- **`gcdex`** (`GcdexAnswer::format_display`): single-line printable ASCII
  ```text
  gcdex-text = "left: " , term-text , "; right: " , term-text , "; gcd: " , term-text ;
  ```
  where each `term-text` is produced by `Term::display`.
- **`squarefree`** (`SquarefreeDecomposition::format_display`): single-line
  printable ASCII
  ```text
  squarefree-text = number-text
                  | term-text
                  | [ number-text , "*" ] , factor-power , { "*" , factor-power } ;
  factor-power    = "(" , term-text , ")" , [ "^" , multiplicity ] ;
  ```
  where `number-text` is used when `factors` is empty (producing `"0"`, `"5"`,
  `"-2/3"`), bare `term-text` is used when `leading == 1` and there is a single
  factor of multiplicity `1`, and otherwise an explicit `leading != 1` prefix is
  followed by parenthesized canonical monic factor displays raised to `^m_i`
  when `m_i > 1` (for example, `"108*(1/2 + x)^2*(-2/3 + x)^3"`). The factored
  primitive form stays strictly in the display layer and never alters canonical
  `Term` sums.

Every fixed delimiter, label, parenthesis, `*`, and exponent suffix is charged
to `context` via `Context::charge_output` before being appended, and each term
or number segment charges its own bytes through `Term::display`, so
`Context::output_used()` equals the exact byte count written. Exceeding
`max_output_bytes` or `max_work`, or hitting cancellation or a deadline, fails
and returns no partial output
([convention 10](../../conventions/public-api.md#10-bounded-output)).

## Command entry operations

Each operation is registered in the single dispatch table of
[the dispatch table](../command/contract.md#the-dispatch-table) and follows
[the request and its order](../command/contract.md#the-request-and-its-order):

| Operation | Signature | Result |
| --- | --- | --- |
| `divrem` | `input`; required role `divisor` (start symbol `input`); `variable` | `Answer::Divrem` (`answer` line, kind `divrem`) |
| `gcd` | `input`; required role `right` (start symbol `input`); `variable` | `Answer::Term` (`value` line) |
| `gcdex` | `input`; required role `right` (start symbol `input`); `variable` | `Answer::Gcdex` (`answer` line, kind `gcdex`) |
| `resultant` | `input`; required role `right` (start symbol `input`); `variable` | `Answer::Term` (`value` line) |
| `discriminant` | `input`; no table roles; `variable` | `Answer::Term` (`value` line) |
| `compose` | `input`; required role `inner` (start symbol `input`); `variable` | `Answer::Term` (`value` line) |
| `squarefree` | `input`; no table roles; `variable` | `Answer::Squarefree` (`answer` line, kind `squarefree`) |

- **Step order and errors.** After checking settings, operation name, operand
  table entries, and required roles, `execute` validates `variable` via
  `PolynomialRing::new(Rationals, &request.variable, context)` (reporting
  `Syntax`, `Unsupported`, or variable-charge resource/interrupt failures such
  as `ResourceLimit(Work)`, `Cancelled`, or `DeadlineExceeded`, each without a
  span or cause frame), checks `max_input_bytes` across all operands when the
  table is nonempty, parses `input` (operand `0`, attaching
  `CauseFrame::new(operation, 0)` on syntax or `NonIntegerExponent` failures)
  and any role operand (at its table index $k \ge 1$, attaching
  `CauseFrame::new(operation, k)` on failure), expands them in the ring
  (attaching `CauseFrame::new(operation, 0)` for `input` and
  `CauseFrame::new(operation, k)` for the role operand on `UnknownSymbol`,
  `NotPolynomial`, or resource/interrupt failures), runs the underlying
  algorithm (attaching `CauseFrame::new(operation, 0)` on failure, including
  `divrem`'s `Fault(DivisionByZero)`), and converts polynomial or rational
  outputs back to canonical `Term`s (attaching `CauseFrame::new(operation, 0)`
  on failure).
- **Zero divisor in `divrem`.** `divrem` rejects a zero `divisor` with
  `Fault(DivisionByZero)` without a span and with `CauseFrame::new("divrem", 0)`.

## Testing obligations

1. **Algorithms and properties.** Seeded property tests comparing
   `multimodular_gcd` against `PolynomialRing::<Rationals>::gcd`, checking the
   Bézout identity and lowest-degree cofactors of `extended_gcd`, comparing
   `subresultant_resultant` against Sylvester determinants, testing
   `discriminant` and `compose` against closed forms and evaluation
   homomorphisms, verifying pairwise coprimality and recomposition of
   `yun_squarefree`, and keeping factored primitive display isolated to the
   display layer.
2. **Deterministic prime bound and unlucky primes.** Positive cases with unlucky
   leading or reduction primes within `MULTIMODULAR_GCD_MAX_PRIMES = 512`, and
   a negative unit test failing with `ResourceLimit(Work)` when the prime cap
   is exceeded without falling back to random primes or rational reconstruction.
3. **Foundations call verification.** Tests through the public `gcd` entry
   verifying that `multimodular_gcd` calls `Integers::exact_divide`,
   `number::crt`, `RationalReduction`, and `PolynomialRing::<PrimeField>::gcd`.
4. **Command entry, display, round-trip, and slice replay.** At least one
   positive and one negative `execute` test for each of the seven operations,
   determinism and `max_output_bytes` boundary tests for `divrem`, `gcdex`,
   and `squarefree`, display-grammar parsing round-trip tests for all three new
   value kinds, and replay of the `univariate_polynomials` slice in
   `tests/slices.rs`.
5. **Resource limits, cancellation, and random requests.** Exact limit boundary
   (`ResourceLimit` one unit/node/byte/bit below) and cancellation at every
   charge point across representative inputs, including intermediate integer
   growth bounds against `max_integer_bits` and monic GCD result storage
   checks, plus seeded random requests through `execute` with zero panics.

## Extractability

This component is at tier A1 with no upgrade to A2 or A3 planned; it is not
extracted for Lean proofs and is outside the provable-subset module list. Its
unit tests that verify foundation call counts isolate test-only hooks inside
`#[cfg(test)]` modules.

## Current deviations

None: the code and the tests follow every rule above.
