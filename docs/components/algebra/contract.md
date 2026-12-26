# Rational polynomial algebra

This contract states the exact algebra operations for univariate and
multivariate polynomials and univariate rational functions over $\mathbb{Q}$ in
kalyx: univariate division with remainder, multimodular greatest common divisor,
extended Euclidean algorithm, subresultant resultant, discriminant, sparse
Horner composition, Yun square-free decomposition, complete univariate
factorization over $\mathbb{Q}$ with checked irreducibility certificates,
univariate rational function values and partial fraction decomposition, ordered
multivariate polynomial division with remainder, multimodular multivariate
greatest common divisor, complete multivariate factorization over $\mathbb{Q}$,
their display grammars and value kinds, the ten univariate command-entry
operations `divrem`, `gcd`, `gcdex`, `resultant`, `discriminant`, `compose`,
`squarefree`, `factor`, `apart` and `rat-diff`, and the eight multivariate
command-entry operations `poly-ring`, `mpoly`, `mdiv`, `mgcd`, `mfactor`,
`mp-at`, `msubs`, and `mdiff`. It applies to the module `src/algebra.rs` with its submodules in
`src/algebra/`, to the answer types and formatting in `src/command.rs` and
`src/command/line.rs`, and to the operation handlers in
`src/command/dispatch.rs` and `src/command/multivariate.rs`.

The [architecture](../../architecture.md#later-foundations) places this
component among the later foundations of release 0.2, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. The limits and charges belong to the
[context](../context/contract.md), errors to the
[errors and result states](../errors/contract.md), exact integers, rationals,
prime fields and partial maps to the
[exact numbers](../numbers/contract.md), canonical terms to the
[term core](../terms/contract.md), univariate rings and shared polynomial
algorithms to [polynomials](../polynomials/contract.md), multivariate rings and
monomial orders to [multivariate polynomials](../multivariate/contract.md),
output line formats and the table of value kinds to
[the semantics](../../semantics.md), and request ordering and dispatch to the
[command entry](../command/contract.md).

**Status.** Implemented in `src/algebra.rs`, `src/algebra/`, `src/command.rs`,
`src/command/line.rs`, `src/command/dispatch.rs`, and
`src/command/multivariate.rs` at tier A1 (tested with a
written contract). The algorithms and command handlers are written anew for
kalyx after the design rules of the architecture.

## Scope

- **Included.**
  - Library algorithms in `kalyx::algebra`: `multimodular_gcd` with
    `MULTIMODULAR_GCD_MAX_PRIMES`, `subresultant_resultant`, `discriminant`,
    `compose`, `yun_squarefree` returning `SquarefreeDecomposition` and
    `SquarefreeFactor`, `factor_univariate` with `FACTOR_MAX_PRIMES`,
    `FACTOR_MAX_PRIME_MODULUS`, `INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE`,
    `Factorization`, and `IrreducibleFactor`, univariate rational functions
    and partial fractions (`RationalFunction`, `PartialFractionTerm`,
    `PartialFractions`, and `partial_fractions`), ordered multivariate
    polynomial division (`multivariate_divide` and `MultivariateDivision`),
    multimodular multivariate GCD (`multivariate_gcd` with
    `MULTIVARIATE_GCD_MAX_PRIMES` and `MULTIVARIATE_GCD_MAX_PRIME_MODULUS`),
    and complete multivariate factorization (`factor_multivariate`,
    `MultivariateFactorization`, and `MultivariateFactor`).
  - Command-entry answer types in `kalyx::command`: `DivremAnswer`,
    `GcdexAnswer`, and `MultivariatePolynomialAnswer`, the `Answer::Divrem`,
    `Answer::Gcdex`, `Answer::Squarefree`, `Answer::Factorization`,
    `Answer::PartialFractions`, `Answer::RationalFunction`,
    `Answer::MultivariateRing`, `Answer::MultivariatePolynomial`,
    `Answer::MultivariateDivision`, and `Answer::MultivariateFactorization`
    variants, and their `answer` line serialization in
    `kalyx::command::serialize`.
  - Command-entry dispatch in `execute` for `divrem`, `gcd`, `gcdex`,
    `resultant`, `discriminant`, `compose`, `squarefree`, `factor`, `apart`,
    `rat-diff`, `poly-ring`, `mpoly`, `mdiv`, `mgcd`, `mfactor`, `mp-at`,
    `msubs`, and `mdiff`.
  - The display grammars of `divrem`, `gcdex`, `squarefree`, `factorization`,
    `rational-function`, `partial-fractions`, `multivariate-ring`,
    `multivariate-polynomial`, `multivariate-division`, and
    `multivariate-factorization`, plus `format_conditions` for
    `RationalFunction` and `PartialFractions`, with their exact output byte
    accounting.
- **Excluded, with their owners.**
  - Generic univariate ring arithmetic, division with remainder, and extended
    GCD over a coefficient field: [polynomials](../polynomials/contract.md).
  - Generic multivariate rings, monomial orders, ring arithmetic, partial
    derivatives, evaluation, substitution, and term conversion:
    [multivariate polynomials](../multivariate/contract.md).
  - Rational function fields $K(t)$, Gröbner bases, elimination, and
    subquadratic polynomial arithmetic with rational reconstruction: their
    respective components of release 0.4.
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
- `FACTOR_MAX_PRIMES: u64 = 512`, the deterministic upper bound on candidate
  primes tested when selecting a good modular reduction or performing degree-5
  Rabin irreducibility verification.
- `FACTOR_MAX_PRIME_MODULUS: u32 = 65_537`, the maximum prime modulus permitted
  for Berlekamp factorization over $\mathbb{F}_p[x]$.
- `INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE: u64 = 5`, the maximum factor degree
  checked by the independent irreducibility verifier.
- `factor_univariate(ring, polynomial, context) -> Result<Settled<Factorization>>`.
- `IrreducibleFactor`, with `factor() -> &Polynomial<Rationals>`,
  `multiplicity() -> u64`, and
  `certificate() -> &IrreducibleCertificate`, deriving `Clone` and `Debug`.
- `Factorization`, with `variable() -> &str`, `leading() -> &Rational`,
  `factors() -> &[IrreducibleFactor]`,
  `recompose(&self, ring, context) -> Result<Polynomial<Rationals>>`, and
  `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `RationalFunction`, with `from_polynomials(ring, numerator, denominator,
  conditions, context) -> Result<RationalFunction>`, `from_term(ring, term,
  context) -> Result<RationalFunction>`, `variable() -> &str`,
  `numerator() -> &Polynomial<Rationals>`,
  `denominator() -> &Polynomial<Rationals>`,
  `conditions() -> &[Polynomial<Rationals>]`,
  `format_display(&self, context) -> Result<String>`,
  `format_conditions(&self, context) -> Result<String>`,
  `derivative(&self, context) -> Result<RationalFunction>`, and
  `evaluate(&self, point, context) -> Result<Rational>`, deriving `Clone` and
  `Debug`.
- `PartialFractionTerm`, with `numerator() -> &Polynomial<Rationals>`,
  `denominator_base() -> &Polynomial<Rationals>`, and `power() -> u64`,
  deriving `Clone` and `Debug`.
- `PartialFractions`, with `variable() -> &str`,
  `polynomial() -> &Polynomial<Rationals>`,
  `terms() -> &[PartialFractionTerm]`,
  `conditions() -> &[Polynomial<Rationals>]`,
  `recompose(&self, context) -> Result<RationalFunction>`,
  `format_display(&self, context) -> Result<String>`, and
  `format_conditions(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `partial_fractions(rational, context) -> Result<Settled<PartialFractions>>`.
- `MultivariateDivision`, with `ring() -> &MultivariateRing<Rationals>`,
  `quotients() -> &[MultivariatePolynomial<Rationals>]`,
  `remainder() -> &MultivariatePolynomial<Rationals>`, and
  `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `multivariate_divide(ring, dividend, divisors, context) -> Result<MultivariateDivision>`.
- `MULTIVARIATE_GCD_MAX_PRIMES: u64 = 512`, the deterministic upper bound on
  candidate primes tested by `multivariate_gcd`.
- `MULTIVARIATE_GCD_MAX_PRIME_MODULUS: u32 = 65_537`, the maximum prime modulus
  permitted by `multivariate_gcd`.
- `multivariate_gcd(ring, left, right, context) -> Result<MultivariatePolynomial<Rationals>>`.
- `MultivariateFactor`, with `factor() -> &MultivariatePolynomial<Rationals>`
  and `multiplicity() -> u64`, deriving `Clone` and `Debug`.
- `MultivariateFactorization`, with `ring() -> &MultivariateRing<Rationals>`,
  `leading() -> &Rational`, `factors() -> &[MultivariateFactor]`,
  `recompose(&self, context) -> Result<MultivariatePolynomial<Rationals>>`, and
  `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `factor_multivariate(ring, polynomial, context) -> Result<MultivariateFactorization>`.

The module `kalyx::command` adds:

- `DivremAnswer`, with `quotient() -> &Term`, `remainder() -> &Term`, and
  `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `GcdexAnswer`, with `left() -> &Term`, `right() -> &Term`, `gcd() -> &Term`,
  and `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `MultivariatePolynomialAnswer`, with `ring() -> &MultivariateRing<Rationals>`,
  `polynomial() -> &MultivariatePolynomial<Rationals>`, and
  `format_display(&self, context) -> Result<String>`, deriving `Clone` and
  `Debug`.
- `Answer::Divrem(DivremAnswer)`, `Answer::Gcdex(GcdexAnswer)`,
  `Answer::Squarefree(SquarefreeDecomposition)`,
  `Answer::Factorization(Factorization)`,
  `Answer::PartialFractions(PartialFractions)`,
  `Answer::RationalFunction(RationalFunction)`,
  `Answer::MultivariateRing(MultivariateRing<Rationals>)`,
  `Answer::MultivariatePolynomial(MultivariatePolynomialAnswer)`,
  `Answer::MultivariateDivision(MultivariateDivision)`, and
  `Answer::MultivariateFactorization(MultivariateFactorization)` on the
  `#[non_exhaustive]` enum `Answer`.

Every function and formatting method takes `context: &mut Context` last
([convention 1](../../conventions/public-api.md#1-request-context-last)).
`DivremAnswer`, `GcdexAnswer`, `MultivariatePolynomialAnswer`,
`SquarefreeDecomposition`, `SquarefreeFactor`,
`Factorization`, `IrreducibleFactor`, `RationalFunction`, `PartialFractions`,
`PartialFractionTerm`, `MultivariateDivision`, `MultivariateFactor`, and
`MultivariateFactorization` keep their fields private and
omit `PartialEq`, `Eq`, `Ord`, and `Hash` so arbitrarily large terms and
polynomials are never compared without charging a `Context`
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

### ALG-R08

**Complete univariate factorization over $\mathbb{Q}$ (`factor_univariate` and
`factor`).** Both `factor_univariate` and the `factor` command decompose
$f \in \mathbb{Q}[x]$ into
$$f(x) = c \prod_{i} p_i(x)^{m_i},$$
where $c$ is the extracted leading rational coefficient (`0` for the zero
polynomial, the constant value for nonzero constants, with an empty factor
list), and the $p_i$ are distinct monic irreducible polynomials of degree at
least $1$ with positive multiplicities $m_i \ge 1$, ordered by ascending degree
and then canonical polynomial order (lexicographic order on coefficients in
ascending degree $k = 0, 1, \dots, d$ under exact rational comparison, treating
absent terms as $0$). Both `factor_univariate` and `execute("factor")` do not
follow [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
for this normalization and factor ordering: both are stated only in
documentation and are not named in the result.

- **Square-free reduction and deterministic good-prime selection.**
  Positive-degree inputs first pass through `yun_squarefree`. Linear
  square-free components are emitted directly. Each square-free component of
  degree $d \ge 2$ is converted to a primitive integer polynomial with positive
  leading coefficient via `Integers::exact_divide`, and candidate primes are
  tested in deterministic ascending order starting at $p = 2$, bounded by
  `FACTOR_MAX_PRIMES = 512` and $p \le$ `FACTOR_MAX_PRIME_MODULUS = 65_537`.
  Primes dividing the leading coefficient or making $f \bmod p$ non-square-free
  are skipped. At most `3` good primes are compared, keeping the reduction with
  strictly fewest modular factors (ties keep the earlier prime) and stopping
  immediately when a single modular factor proves irreducibility. If the prime
  or modulus cap is reached after at least one good prime was found, the best
  good prime found is used; if no good prime was found within the cap,
  `factor_univariate` fails with `ResourceLimit` naming
  `LimitId::Field(LimitField::Work)` without falling back to randomized primes.
- **Berlekamp factorization and $d^2$ matrix reservation.** Over
  $\mathbb{F}_p[x]$ (`PrimeField`), Berlekamp computes $x^{jp} \bmod f$ via
  `PolynomialRing::<PrimeField>::power_mod`, assembles $A = Q^T - I$, reduces
  $A$ through the crate-internal Gauss–Jordan `elimination` skeleton
  (`elimination::reduce` and `elimination::complete`), and splits factors using
  $\gcd(u, h - c)$ for $c \in [0, p)$ with every step charged, keeping the
  $O(p)$ splitting step bounded by `FACTOR_MAX_PRIME_MODULUS = 65_537`. Before
  allocating the $d \times d$ matrix, Berlekamp computes $d^2$ in checked
  arithmetic and reserves storage for all $d^2$ cells via `Context::reserve`
  under a `Context::mark` / `Context::restore` guard so every reservation is
  released unconditionally on return or error. Exceeding storage limits returns
  `ResourceLimit` without panicking or leaking reservations (tested by
  `berlekamp_matrix_reservation_returns_resource_limit_without_panic`). The
  product of the modular factors is verified equal to the monic modular input.
- **Hensel lifting over $\mathbb{Z}/p^k$.** For components with at least two
  modular factors, `factor_univariate` computes the strictly sound
  Landau–Mignotte bound $B = 2^d \sum_i \lvert a_i \rvert$ (including
  $\lvert \mathrm{lc}(f) \rvert$, pre-checking `max_integer_bits`), computes
  Bézout cofactors in $\mathbb{F}_p[x]$ via `PolynomialRing::extended_gcd`,
  and lifts linearly over `ResidueRing` ($\mathbb{Z}/p^k$) until
  $p^k \gt 2 B$. The final lifted congruence
  $\mathrm{lc}(f) \prod_i U_i \equiv f \pmod{p^k}$ is verified independently
  over `ResidueRing`.
- **Subset recombination and worst-case cutoff.** Lifted factors are recombined
  by deterministic lexicographic search over subset sizes
  $1 \dots \lfloor r/2 \rfloor$ with an exact constant-term divisibility
  filter, symmetric lifting into $(-p^k/2, p^k/2]$, primitive normalization via
  `Integers::exact_divide`, and exact integer polynomial trial division. Every
  candidate subset charges work to `context`, so worst-case recombination
  inputs (such as high-degree Swinnerton-Dyer polynomials) are bounded by
  `max_work` and fail with `ResourceLimit(Work)` rather than panicking.
- **Recomposition and storage.** `Factorization::recompose(ring, context)`
  verifies that `ring.variable()` matches `Factorization::variable()` (failing
  with `Fault(VariableMismatch)` otherwise) and multiplies `leading` by each
  factor raised to its multiplicity. Aggregate storage across `leading` and all
  factors is checked at `LimitScope::Value`.

### ALG-R09

**Self-checks, independent irreducibility verification, certificates, and
failure classification.**

- **Recomposition self-check.** Before returning, `factor_univariate` recomposes
  its candidate factorization and verifies exact equality with the input
  polynomial.
- **Independent irreducibility verification for $\deg \le d_0 = 5$.** Every
  candidate factor with degree at most
  `INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE = 5` is checked independently of
  Berlekamp and Hensel lifting:
  - degree $1$: proved irreducible;
  - degrees $2$ and $3$: proved to have zero rational roots via
    `real_roots::isolate_real_roots`, refining every open isolating interval to
    width at most $1 / (2 a_d)$ (where $a_d > 0$ is the primitive leading
    integer coefficient) and evaluating the unique candidate integer numerator;
  - degree $4$: zero rational roots plus exact depressed quartic
    $y^4 + p y^2 + q y + r$ quadratic-factorization test (checking
    $p^2 - 4 r$ and $\pm 2 \sqrt{r} - p$ for rational squares when $q = 0$, and
    testing that the resolvent cubic
    $z^3 + 2 p z^2 + (p^2 - 4 r) z - q^2$ has no positive rational square root
    when $q \ne 0$);
  - degree $5$: zero rational roots plus Rabin irreducibility verification over
    ascending good primes ($\gcd(x^{p^k} - x, g) = 1$ for $k \in \{1, 2\}$ and
    $x^{p^5} \equiv x \pmod{g}$), bounded by `FACTOR_MAX_PRIMES` and
    `FACTOR_MAX_PRIME_MODULUS`.
- **Checked irreducibility certificates.** Each `IrreducibleFactor` holds a
  public `kalyx::coefficient::IrreducibleCertificate` readable through
  `IrreducibleFactor::certificate()` and `IrreducibleCertificate::polynomial()`,
  whose private field and crate-internal `new_checked` constructor ensure it is
  minted exclusively after the monic, degree $\ge 1$, recomposition, and
  $\deg \le 5$ independent irreducibility checks pass. External crates can pass
  certificates to `NumberField::new`, but cannot construct or forge them.
- **Failure classification (`FactorizationFailure`).** A mathematical self-check
  failure (Berlekamp product mismatch, Hensel congruence mismatch, recomposition
  mismatch, or independent irreducibility rejection) maps to
  `Err(FaultKind::Internal)`. Legitimate abandonment of a bounded verification
  method (such as degree-5 Rabin search exhausting the prime bound) maps to
  `Ok(Settled::State(MathState::NotApplicable))`.

### ALG-R10

**Univariate rational functions and partial fraction decomposition
(`RationalFunction`, `PartialFractions`, `partial_fractions`, and `apart`).**
Univariate rational functions over $\mathbb{Q}$ are represented directly by
`RationalFunction` without introducing a rational function field $K(t)$ type:
each value stores its variable name, reduced numerator, reduced monic nonzero
denominator (with $(0, 1)$ when the numerator is zero), and a canonically
ordered, deduplicated list of monic positive-degree denominator conditions.

- **Condition preservation and normalization.**
  `RationalFunction::from_polynomials` validates `numerator`, `denominator`, and
  every condition polynomial, rejects a zero `denominator` or zero condition
  with `Fault(DivisionByZero)`, normalizes every positive-degree `denominator`
  and condition via `PolynomialRing::monic` (omitting degree-0 constants),
  sorts and deduplicates them under canonical polynomial order before reducing
  `(numerator, denominator)` by `multimodular_gcd`, scales both so the reduced
  denominator is monic, and checks aggregate storage at `LimitScope::Value`.
- **Iterative term evaluation (`RationalFunction::from_term`).** `from_term`
  checks `term.depth()` against `max_depth` before any charge and evaluates
  `term` over an explicit heap stack with no native recursion, charging one unit
  per entered node and the shorter byte length before comparing symbol names
  (reporting `Fault(UnknownSymbol)` for other symbols and `Fault(NotPolynomial)`
  for calls, constants, or conditions). All subterms are evaluated strictly so
  removable holes and denominator witnesses are retained: `Power(base, 0)`
  retains `base.conditions()` and returns `1/1`; `Power(base, exp < 0)` uses
  `exp.unsigned_abs()` (safe for `i64::MIN`), rejects a zero `base` numerator
  with `Fault(DivisionByZero)`, records `base.numerator()` when its degree is at
  least $1$, and normalizes the reciprocal denominator to monic; products
  evaluate every factor even when the leading coefficient is `0` (such as
  $0 \cdot b^{-1}$) with `multimodular_gcd` cross-reduction and merged
  conditions; and sums evaluate every monomial core even when its coefficient is
  `0` (such as $b^{-1} - b^{-1}$), combining via $g = \gcd(d_1, d_2)$ and
  reducing the result via `multimodular_gcd` while merging all conditions. A
  call in a [witness](../terms/contract.md#negative-exponents-and-witnesses) is
  a call like any other: `x + 0*piecewise(x > 1, 1, 1/x)` fails with
  `Fault(NotPolynomial)`.
- **Partial fraction decomposition (`partial_fractions`).** `partial_fractions`
  reconstructs the polynomial ring in `rational.variable()`, validates the
  numerator, denominator, and preserved conditions, and splits
  `numerator / denominator` via `PolynomialRing::divide_with_remainder` into a
  polynomial quotient $q$ and proper remainder $r$. When $r = 0$ or
  $\deg(\mathrm{den}) = 0$, the term list is empty. Otherwise the denominator is
  factored via `factor_univariate`; if factorization settles in
  `Settled::State(s)` (such as `MathState::NotApplicable`), `partial_fractions`
  propagates `Ok(Settled::State(s))` untouched. For each monic irreducible
  factor $(b_i, m_i)$ in canonical ascending degree then polynomial order,
  `partial_fractions` computes the cofactor $c_i = \mathrm{den} / b_i^{m_i}$
  (failing with `Fault(Internal)` on nonzero remainder), computes the inverse of
  $c_i$ modulo $b_i^{m_i}$ via `PolynomialRing::extended_gcd` (failing with
  `Fault(Internal)` if not coprime), forms $d_i = (r \cdot c_i^{-1}) \bmod
  b_i^{m_i}$, extracts $b_i$-adic remainders from power $m_i$ down to $1$
  (omitting zero remainders and verifying the final quotient is zero, else
  `Fault(Internal)`), and emits the terms for $b_i$ in ascending power order
  $1 \dots m_i$. `RationalFunction::from_polynomials`,
  `RationalFunction::from_term`, `partial_fractions`, and `execute("apart")` do
  not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
  for their monic denominator normalization, canonical condition ordering, and
  canonical term ordering: all three are stated only in documentation and are
  not named in the result.
- **Recomposition, self-check, and storage.** `PartialFractions::recompose`
  reconstructs $q + \sum_i n_i / b_i^{e_i}$ with `multimodular_gcd` reduction
  and monic denominator while retaining the exact stored `conditions` without
  inventing composite-product conditions. Before returning, `partial_fractions`
  calls `PartialFractions::recompose` and verifies exact equality of variable,
  numerator, denominator, and preserved conditions with the input
  `RationalFunction` (failing with `Fault(Internal)` on mismatch), and checks
  aggregate storage across `polynomial`, all `terms`, and all `conditions` at
  `LimitScope::Value` using checked `u64` arithmetic.
- **Exact derivative (`RationalFunction::derivative`).** Computes
  $(p' q - p q') / q^2$ in `PolynomialRing::<Rationals>` via
  `PolynomialRing::derivative`, `multiply`, and `subtract` after validating
  `numerator`, `denominator` (rejecting zero with `Fault(DivisionByZero)`), and
  every preserved condition. Reduces the result via `multimodular_gcd` to a
  monic denominator (or $(0, 1)$ when the derivative numerator is zero),
  inherits `self.conditions()` identically (preserving removable holes without
  adding composite $q^2$ conditions), checks aggregate storage at
  `LimitScope::Value`, and guards execution with `Context::mark` /
  `Context::restore` so zero temporary storage leaks on success or error.
  `RationalFunction::derivative` and `execute("rat-diff")` do not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
  for their monic denominator reduction and inherited canonical condition list:
  both are stated only in documentation and are not named in the result.
- **Exact rational evaluation (`RationalFunction::evaluate`).** Charges one work
  unit, checks the numerator and denominator bit lengths of `point` against
  `max_integer_bits`, validates `numerator`, `denominator`, and every preserved
  condition, evaluates each condition at `point` via `PolynomialRing::evaluate`
  (failing with `Fault(OutsideDomain)` at any condition root, including both
  poles and removable holes), and otherwise evaluates `numerator` and
  `denominator` at `point` and returns their exact quotient via
  `Rational::divide`. Execution is guarded by `Context::mark` /
  `Context::restore` so zero temporary storage leaks on success or error.

### ALG-R11

**Ordered multivariate polynomial division (`multivariate_divide` and
`MultivariateDivision`).** Given a ring `ring: &MultivariateRing<Rationals>`, a
`dividend`, and an ordered slice `divisors`, `multivariate_divide` computes
`MultivariateDivision` holding `quotients = [q_1, ..., q_s]` and `remainder = r`
such that
$$f = \sum_{i=1}^{s} q_i d_i + r$$
and no nonzero term of $r$ is divisible by $\mathrm{lt}(d_i)$ for any
$1 \le i \le s$ under `ring.order()`.

- **Validation and error order.** Exponent vector lengths of `dividend` and
  every divisor are validated against `ring.variables().len()` (failing with
  `Fault(OutsideDomain)` on mismatch) together with storage checks at
  `LimitScope::Value`. Any zero divisor in `divisors` (checked in caller order)
  fails with `Fault(DivisionByZero)`. An empty `divisors` slice charges one
  work unit and returns empty `quotients` with `remainder = dividend`.
- **Iterative ordered loop and divisor-order dependence.** Division runs
  iteratively with no recursion: at each step, the first divisor in caller order
  whose leading monomial divides the working dividend's leading monomial cancels
  that leading term and updates its quotient; if no divisor divides the leading
  monomial, that term moves into `remainder`. The result depends on both
  `ring.order()` and the caller's ordering of `divisors`. `multivariate_divide`
  does not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
  for its first-matching-divisor selection rule: it is fixed by this contract
  and is not named in `MultivariateDivision`.
- **Storage and rollback.** Aggregate storage across all quotients and the
  remainder is checked at `LimitScope::Value` using checked `u64` arithmetic,
  and a `Context::mark` / `Context::restore` guard leaves `Context::retained()`
  unchanged on any limit, cancellation, or deadline failure.

### ALG-R12

**Multimodular multivariate GCD (`multivariate_gcd`).** Given
`ring: &MultivariateRing<Rationals>` and two polynomials `left` and `right`,
`multivariate_gcd` computes their greatest common divisor in
$\mathbb{Q}[x_1, \dots, x_n]$ normalized to monic form under `ring.order()`:
$\gcd(0, 0) = 0$, $\gcd(f, 0) = \mathrm{monic}(f)$,
$\gcd(0, g) = \mathrm{monic}(g)$, and the GCD with any nonzero constant is $1$;
otherwise the leading coefficient under `ring.order()` is $1$.
`multivariate_gcd` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
this normalization: it is fixed by this contract and is not named in the result.

- **Non-factorization invariant.** `multivariate_gcd` never invokes univariate
  or multivariate complete factorization (`factor_univariate` or any complete
  factorizer).
- **Foundation pipeline.** After validating exponent lengths
  (`Fault(OutsideDomain)` on mismatch) and storage, `multivariate_gcd` extracts
  common monomial content, folds passive variables present in only one operand,
  and delegates one-active-variable reductions to `multimodular_gcd`. For
  $m \ge 2$ active variables, inputs are converted to primitive integer
  polynomials via `Integers::exact_divide`, non-main variable content in
  $x_1, \dots, x_{m-1}$ is extracted recursively, and the primitive-in-$x_0$
  GCD is computed over deterministic ascending primes via `PrimeField`
  (bounded by `MULTIVARIATE_GCD_MAX_PRIMES = 512` and
  `MULTIVARIATE_GCD_MAX_PRIME_MODULUS = 65_537`, skipping primes dividing
  either lex leading coefficient or lacking enough good evaluation points).
  Over each prime field $\mathbb{F}_p$, recursive evaluation of the last
  variable and incremental Newton interpolation with early termination
  reconstructs the modular GCD using `PolynomialRing::<PrimeField>::gcd` at the
  univariate base case. Modular images are scaled by $L \bmod p$, where
  $L = \gcd_{\mathbb{Z}}(\mathrm{lc}_{\mathrm{lex}}(\bar{A}),
  \mathrm{lc}_{\mathrm{lex}}(\bar{B}))$, combined via `number::crt`,
  symmetrically lifted into $(-M/2, M/2]$, made primitive, verified by exact
  multivariate integer trial division against both operands, multiplied by the
  extracted content and monomial factor, and normalized to monic form under
  `ring.order()`. Recursive levels are tracked with `Context::enter_frame` /
  `leave_frame`, and a `Context::mark` / `restore` guard restores
  `Context::retained()` on any error.
- **Prime and modulus caps.** Exceeding `MULTIVARIATE_GCD_MAX_PRIMES = 512`
  candidate primes or `MULTIVARIATE_GCD_MAX_PRIME_MODULUS = 65_537` fails with
  `ErrorKind::ResourceLimit` naming `LimitId::Field(LimitField::Work)`, without
  falling back to randomized primes or complete factorization.

### ALG-R13

**Complete multivariate factorization over $\mathbb{Q}$ (`factor_multivariate`,
`MultivariateFactorization`, and `MultivariateFactor`).** Given
`ring: &MultivariateRing<Rationals>` and `polynomial`, `factor_multivariate`
decomposes $f \in \mathbb{Q}[x_1, \dots, x_n]$ into
$$f = c \prod_{i} f_i^{m_i},$$
where $c$ is the leading rational coefficient under `ring.order()` (`0` for the
zero polynomial, the constant value for nonzero constants including 0-variable
rings $\mathbb{Q}[]$, with an empty factor list), and the $f_i$ are distinct
monic irreducible polynomials of total degree at least $1$ with positive
multiplicities $m_i \ge 1$, ordered by ascending total degree and then
lexicographically on terms in strictly descending `ring.order()` (comparing
monomials via `ring.order().compare_exponents` then coefficients via
`Rational::compare`, with shorter term lists preceding longer ones).
`factor_multivariate` does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions) for
this monic normalization and canonical factor ordering: both are fixed by this
contract and are not named in `MultivariateFactorization`.

- **Validation, monomial content, and square-free preprocessing.** Exponent
  vector lengths are validated against `ring.variables().len()` (failing with
  `Fault(OutsideDomain)` on mismatch) together with `max_exponent`,
  `max_integer_bits`, and storage checks. After extracting common monomial
  factors $x_i^{e_i}$, positive-degree cofactors with at least two active
  variables undergo recursive variable-by-variable content splitting and Musser
  square-free decomposition via `MultivariateRing::derivative`,
  `multivariate_gcd`, and exact division, tracking recursive depth with
  `Context::enter_frame` / `leave_frame`. Single-active-variable components and
  stripped single-variable contents delegate directly to `factor_univariate`
  (failing with `Fault(Internal)` if univariate factorization does not settle
  to `Settled::Value`).
- **Half-degree Kronecker substitution with full-base fallback.** Remaining
  genuinely multivariate square-free components with total degree $D \ge 2$
  order their active variables by descending partial degree (ties by ascending
  variable index) and apply half-degree Kronecker substitution with bases
  $B_i = \min(d_i, \lfloor D/2 \rfloor) + 1$ and weights $W_0 = 1$,
  $W_{i+1} = W_i B_i$, pre-checking the maximum mapped $t$-exponent against
  `LimitField::Exponent` (and univariate degree width) before building $F(t)$.
  If the half-degree image $F(t)$ vanishes identically, `factor_multivariate`
  falls back to full injective bases $B_i = d_i + 1$ (again pre-checking
  `LimitField::Exponent`). A nonzero constant half-degree image immediately
  certifies irreducibility; otherwise $F(t)$ is factored via
  `factor_univariate`, expanded with multiplicities in canonical order, and
  recombined iteratively over deduplicated multiset combinations with degree
  pruning, mixed-radix inverse decoding, degree-bound rejection, and exact
  multivariate trial division.
- **Mandatory recomposition self-check, storage, and rollback.** Before
  returning, `factor_multivariate` checks aggregate storage across `ring`,
  `leading`, and all `factors` at `LimitScope::Value` using checked `u64`
  arithmetic, recomposes the candidate via
  `MultivariateFactorization::recompose`, and verifies exact structural equality
  with the input polynomial, failing with `Fault(Internal)` on any mismatch.
  Both `factor_multivariate` and `MultivariateFactorization::recompose` guard
  execution with `Context::mark` / `Context::restore` so `Context::retained()`
  is restored unchanged on any error or interruption.

### Storage cost of a stored result

A result kept as a [value](../value/contract.md) costs the sum of its fields,
without an outer node. $\ell$ is the length in bytes of the variable name,
$\lvert x \rvert$ a bit length, and `ring.storage` the
[cost of a polynomial](../../architecture.md#storage-bytes) in its ring; $n$ and
$\sum \ell_i$ are the number and the summed name lengths of the variables of a
multivariate ring.

| Value kind | Cost |
| --- | --- |
| `divrem` (`0x01`) | `quotient` + `remainder`, both terms |
| `gcdex` (`0x02`) | `left` + `right` + `gcd`, all terms |
| `squarefree` (`0x03`), `factorization` (`0x07`) | `leading` + for each factor `ring.storage(factor)` $+ (1, \lvert m \rvert + 4)$ with $m$ its multiplicity; $+ (0, \ell)$ when there is no factor |
| `partial-fractions` (`0x08`) | `ring.storage(polynomial)` + for each term its numerator and base $+ (1, \lvert e \rvert + 4)$ with $e$ its power + the conditions; $+ (0, \ell)$ when the polynomial part is zero and there is neither a term nor a condition |
| `rational-function` (`0x09`) | `ring.storage(numerator)` + `ring.storage(denominator)` + the conditions |
| `multivariate-division` (`0x0D`) | $(n, \sum \ell_i)$ + the quotients + the remainder |
| `multivariate-factorization` (`0x0E`) | $(n, \sum \ell_i)$ + `leading` + for each factor `ring.storage(factor)` $+ (1, \lvert m \rvert + 4)$ |

The added $(0, \ell)$ and $(n, \sum \ell_i)$ charge the variable names once when
nothing else does, so that the length of an [encoding](../encoding/contract.md)
stays within a constant times the cost. The type of each result implements
`StorageCost` with its formula. The totals that the constructors of the results
other than `divrem` and `gcdex` check at `LimitScope::Value` leave out the added
$(0, \ell)$ and the names of a multivariate division, so a result at the edge of a
limit may be constructed and still be too large to store as a value.

## Display

Ten answer value kinds (`divrem`, `gcdex`, `squarefree`, `factorization`,
`partial-fractions`, `rational-function`, `multivariate-ring`,
`multivariate-polynomial`, `multivariate-division`, and
`multivariate-factorization`) are serialized as 8-field `answer` lines by
`kalyx::command::serialize`: `divrem`, `gcdex`, `squarefree`, `factorization`,
`multivariate-ring`, `multivariate-polynomial`, `multivariate-division`, and
`multivariate-factorization` carry condition `-` and assumptions `-`, while
`partial-fractions` and `rational-function` carry their formatted denominator
condition in the `CONDITION` column and assumptions `-`, as
[the output lines](../../semantics.md#output-lines) state:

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
- **`factorization`** (`Factorization::format_display`): uses the same
  single-line printable ASCII factored grammar and exact per-byte
  `Context::charge_output` accounting as
  `SquarefreeDecomposition::format_display`, writing factors in their canonical
  degree-then-polynomial order (for example,
  `"108*(-2/3 + x)^3*(1/2 + x)^2"`).
- **`rational-function`** (`RationalFunction::format_display` and
  `RationalFunction::format_conditions`): single-line printable ASCII
  ```text
  rational-text = term-text
                | "(" , term-text , ")/(" , term-text , ")" ;
  ```
  where bare `term-text` is used when `denominator` is the constant polynomial
  `1`, and `(<num>)/(<den>)` otherwise. Preserved conditions remain accessible
  through `RationalFunction::conditions()` and are serialized into the
  `CONDITION` column of an `answer` line via `RationalFunction::format_conditions`.
- **`partial-fractions`** (`PartialFractions::format_display` and
  `PartialFractions::format_conditions`): single-line printable ASCII
  ```text
  partial-fractions-text = "polynomial: " , term-text , "; terms: " ,
                           ( "none" | pf-term , { ", " , pf-term } ) ;
  pf-term                = "(" , term-text , ")/(" , term-text , ")^" , power ;
  ```
  where `"none"` is written when `terms` is empty, and otherwise each term
  writes its parenthesized numerator and monic irreducible base raised to
  `^<power>` in canonical order (for example,
  `"polynomial: 0; terms: (2)/(-1 + x)^1, (5)/(-1 + x)^2"`). Preserved
  conditions are serialized into the `CONDITION` column via
  `PartialFractions::format_conditions`.
- **`CONDITION` column grammar (`format_conditions`)**: both
  `RationalFunction::format_conditions` and `PartialFractions::format_conditions`
  emit single-line printable ASCII valid `condition_input` parseable by
  `kalyx::syntax::parse_condition`:
  ```text
  condition-column = "true"
                   | poly-neq-zero
                   | "and(" , poly-neq-zero , ", " , poly-neq-zero , { ", " , poly-neq-zero } , ")" ;
  poly-neq-zero    = lhs-term-text , " != 0" ;
  ```
  where `"true"` is emitted when `conditions()` is empty, `<p_1> != 0` when
  there is one condition, and `and(<p_1> != 0, ..., <p_k> != 0)` when there are
  two or more conditions (parenthesizing `<p_i>` when its leftmost token is the
  keyword `true` or `false`). Temporary storage is guarded by `Context::mark` /
  `Context::restore` so zero temporary storage leaks on success or failure.
- **`multivariate-ring`**: single-line printable ASCII
  ```text
  multivariate-ring-text = "Q[" , [ identifier , { "," , identifier } ] ,
                           "]; order: " , ( "lex" | "grlex" | "grevlex" ) ;
  ```
  for example `"Q[x,y]; order: lex"` and, for a 0-variable ring,
  `"Q[]; order: lex"`. Every piece charges its exact byte count through
  `Context::charge_output` before being written, with no partial output on
  failure.
- **`multivariate-polynomial`** (`MultivariatePolynomialAnswer::format_display`):
  single-line printable ASCII writing `"0"` for the zero polynomial and
  otherwise terms in strictly descending monomial order under `ring.order()`,
  joining positive-exponent variables with `"*"` and `"^e"` for $e \gt 1$ (for
  example `"x^2 + 2*x*y + y^2"`). Each term charges one work unit, checks
  `max_integer_bits` on its coefficient, and charges every emitted byte via
  `Context::charge_output` before appending.
- **`multivariate-division`** (`MultivariateDivision::format_display`):
  single-line printable ASCII
  ```text
  multivariate-division-text = "quotients: [" , [ mpoly-text , { "; " , mpoly-text } ] ,
                               "]; remainder: " , mpoly-text ;
  ```
  where each `mpoly-text` formats a multivariate polynomial in strictly
  descending monomial order under `ring.order()` (`"0"` for zero, positive
  exponents joined by `"*"` with `"^e"` for $e \gt 1$, for example
  `"quotients: [x + y; 1]; remainder: x + y + 1"` and
  `"quotients: []; remainder: x^2 + 2*x*y + y^2"`). Every fixed delimiter and
  formatted polynomial piece charges its exact byte count through
  `Context::charge_output` before being written, with no double charging and no
  partial output on failure.
- **`multivariate-factorization`** (`MultivariateFactorization::format_display`):
  single-line printable ASCII
  ```text
  multivariate-factorization-text = "ring: " , ring-text , "; coefficient: " ,
                                    number-text , "; factors: " ,
                                    ( "none" | mfactor-power , { ", " , mfactor-power } ) ;
  mfactor-power                   = "(" , mpoly-text , ")^" , multiplicity ;
  ```
  where `ring-text` is `"Q[<v_1>,...,<v_n>]; order: <order>"`, `"none"` is
  written when `factors` is empty (for example
  `"ring: Q[]; order: lex; coefficient: 0; factors: none"`), and otherwise each
  canonical monic factor is parenthesized and raised to `^<m_i>` (for example
  `"ring: Q[x,y]; order: lex; coefficient: 1; factors: (x - y)^1, (x + y)^2"`).
  Every fixed delimiter, coefficient, ring piece, polynomial piece, and
  multiplicity charges its exact byte count through `Context::charge_output`
  before being written, checking `max_integer_bits` on `leading` first, with no
  double charging and no partial output on failure.

Every fixed delimiter, label, parenthesis, `*`, exponent suffix, and condition
separator is charged to `context` via `Context::charge_output` before being
appended, and each term, polynomial, or number segment charges its own bytes
through `Term::display` or direct per-piece `Context::charge_output`, so
`Context::output_used()` equals the exact byte count written. Exceeding
`max_output_bytes` or `max_work`, or hitting cancellation or a deadline, fails
and returns no partial output
([convention 10](../../conventions/public-api.md#10-bounded-output)).

## Command entry operations

Each operation is registered in the single dispatch table of
[the dispatch table](../command/contract.md#the-dispatch-table) and follows
[the request and its order](../command/contract.md#the-request-and-its-order).
In a session an operand may also be the
[name of a stored value](../session/contract.md#bound-names-in-operands) or hold
such names; the rest of this section is about a text without them:

| Operation | Signature | Result |
| --- | --- | --- |
| `divrem` | `input`; required role `divisor` (start symbol `input`); `variable` | `Answer::Divrem` (`answer` line, kind `divrem`) |
| `gcd` | `input`; required role `right` (start symbol `input`); `variable` | `Answer::Term` (`value` line) |
| `gcdex` | `input`; required role `right` (start symbol `input`); `variable` | `Answer::Gcdex` (`answer` line, kind `gcdex`) |
| `resultant` | `input`; required role `right` (start symbol `input`); `variable` | `Answer::Term` (`value` line) |
| `discriminant` | `input`; no table roles; `variable` | `Answer::Term` (`value` line) |
| `compose` | `input`; required role `inner` (start symbol `input`); `variable` | `Answer::Term` (`value` line) |
| `squarefree` | `input`; no table roles; `variable` | `Answer::Squarefree` (`answer` line, kind `squarefree`) |
| `factor` | `input`; no table roles; `variable` | `Answer::Factorization` (`answer` line, kind `factorization`) or `Settled::State(MathState::NotApplicable)` |
| `apart` | `input`; no table roles; `variable` | `Answer::PartialFractions` (`answer` line, kind `partial-fractions`) or `Settled::State(MathState::NotApplicable)` |
| `rat-diff` | `input`; no table roles; `variable` | `Answer::RationalFunction` (`answer` line, kind `rational-function`) |
| `poly-ring` | required roles `variables` and `monomial_order`; `input` and `variable` ignored | `Answer::MultivariateRing` (`answer` line, kind `multivariate-ring`) |
| `mpoly` | `input`; required roles `variables` and `monomial_order` | `Answer::MultivariatePolynomial` (`answer` line, kind `multivariate-polynomial`) |
| `mdiv` | `input`; required roles `variables` and `monomial_order`; repeatable role `divisor` (start symbol `input`) | `Answer::MultivariateDivision` (`answer` line, kind `multivariate-division`) |
| `mgcd` | `input`; required roles `variables`, `monomial_order`, and `right` (start symbol `input`) | `Answer::MultivariatePolynomial` (`answer` line, kind `multivariate-polynomial`) |
| `mfactor` | `input`; required roles `variables` and `monomial_order` | `Answer::MultivariateFactorization` (`answer` line, kind `multivariate-factorization`) |
| `mp-at` | `input`; required roles `variables` and `monomial_order`; repeatable role `value` (start symbol `input`) | `Answer::Term` (`value` line) |
| `msubs` | `input`; required roles `variables` and `monomial_order`; repeatable role `binding` (`name = expr`) | `Answer::MultivariatePolynomial` (`answer` line, kind `multivariate-polynomial`) |
| `mdiff` | `input`; required roles `variables` and `monomial_order`; `variable` | `Answer::MultivariatePolynomial` (`answer` line, kind `multivariate-polynomial`) |

- **Step order and errors.** After checking settings, operation name, operand
  table entries, and required roles:
  - For univariate polynomial and rational-function operations (`divrem`,
    `gcd`, `gcdex`, `resultant`, `discriminant`, `compose`, `squarefree`,
    `factor`, `apart`, and `rat-diff`), `execute` validates `variable` via
    `PolynomialRing::new(Rationals, &request.variable, context)` (reporting
    `Syntax`, `Unsupported`, or variable-charge resource/interrupt failures such
    as `ResourceLimit(Work)`, `Cancelled`, or `DeadlineExceeded`, each without a
    span or cause frame), checks `max_input_bytes` across all operands when the
    table is nonempty, and parses `input` (operand `0`, attaching
    `CauseFrame::new(operation, 0)` on syntax or `NonIntegerExponent` failures)
    and any role operand (at its table index $k \ge 1$, attaching
    `CauseFrame::new(operation, k)` on failure).
    - For `divrem`, `gcd`, `gcdex`, `resultant`, `discriminant`, `compose`,
      `squarefree`, and `factor`, `execute` expands each operand in the ring
      (attaching `CauseFrame::new(operation, 0)` for `input` and
      `CauseFrame::new(operation, k)` for the role operand on `UnknownSymbol`,
      `NotPolynomial`, or resource/interrupt failures), runs the underlying
      algorithm (attaching `CauseFrame::new(operation, 0)` on failure,
      including `divrem`'s `Fault(DivisionByZero)`), and converts polynomial or
      rational outputs back to canonical `Term`s where applicable (attaching
      `CauseFrame::new(operation, 0)` on failure).
    - For `apart`, `execute` parses `input` (operand `0`), builds
      `RationalFunction::from_term(&ring, &term, context)` (attaching
      `CauseFrame::new("apart", 0)` on `DivisionByZero`, `UnknownSymbol`,
      `NotPolynomial`, or resource/interrupt failures), and runs
      `partial_fractions(&rational, context)` (attaching
      `CauseFrame::new("apart", 0)` on failure).
    - For `rat-diff`, `execute` uses `Signature::INPUT_ONLY`, validates
      `variable` via `PolynomialRing::new(Rationals, &request.variable, context)`,
      parses `input` (operand `0`) with `input`, builds
      `RationalFunction::from_term(&ring, &term, context)` (attaching
      `CauseFrame::new("rat-diff", 0)` on failure), calls
      `rational.derivative(context)` (attaching `CauseFrame::new("rat-diff", 0)`
      on failure), and returns `Settled::Value(Answer::RationalFunction(derivative))`.
  - For multivariate operations (`poly-ring`, `mpoly`, `mdiv`, `mgcd`,
    `mfactor`, `mp-at`, `msubs`, and `mdiff`):
    - `mdiff` is the only multivariate operation that reads `Request.variable`.
      It validates `Request.variable` first at step 5 as a valid non-reserved
      symbol name and charges `variable.len() + 1` work units (reporting
      `Fault(Syntax)`, `Fault(Unsupported)`, or resource/interrupt failures
      without a span or cause frame, without constructing a univariate ring).
      The other seven multivariate operations ignore `Request.variable`, and
      `poly-ring` also ignores `Request.input`.
    - Step 6 checks the byte sum of `input` and all operand table entries
      against `max_input_bytes`.
    - Step 7 reads `variables` (role 0, frame `entry.index`) as a
      comma-separated list of distinct non-reserved identifiers (empty or
      whitespace-only text gives $\mathbb{Q}[]$; empty segments such as `,x`,
      `x,`, or `x,,y`, invalid identifiers with the span of the first invalid
      character, and duplicates fail with `Fault(Syntax)`; reserved names
      `pi`/`i`/`undefined` fail with `Fault(Unsupported)` and the whole-name
      span into the operand), reads `monomial_order` (role 1, frame
      `entry.index`) as exact `lex`, `grlex`, or `grevlex` (failing with
      `Fault(Syntax)` and trimmed span otherwise), and builds
      `MultivariateRing::new(Rationals, ...)` (errors framed at `variables`).
    - All multivariate operations other than `poly-ring` parse `input` (operand
      `0`) via `kalyx::syntax::parse` and expand it via
      `MultivariateRing::expand` (operand `0`).
    - `mdiv` parses and expands each repeatable `divisor` entry at its own
      operand index (`0` divisors allowed) and delegates to
      `multivariate_divide` (operand `0`; any zero divisor fails with
      `Fault(DivisionByZero)`).
    - `mgcd` parses and expands required `right` at its operand index and
      delegates to `multivariate_gcd` (operand `0`).
    - `mfactor` delegates to `factor_multivariate` (operand `0`).
    - `mp-at` parses each repeatable `value` entry at its operand index and
      requires a closed rational number (`Fault(UnknownSymbol)` at the entry's
      index otherwise), then calls `MultivariateRing::evaluate` (operand `0`,
      reporting `Fault(OutsideDomain)` when the number of `value` operands
      differs from `ring.variables().len()`, including `0` values for
      $\mathbb{Q}[]$) and wraps the result via `Term::number`.
    - `msubs` parses each repeatable `binding` entry at its operand index in
      table order as `name = expr`: missing `=`, comparison operators
      (`!=`, `<=`, `>=`, `==`), empty/malformed/reserved left-hand name, empty
      right-hand side, or a duplicate bound variable fails with
      `Fault(InvalidBinding)` and exact byte span into the binding operand;
      errors from parsing the non-empty right-hand expression preserve their
      own error kind (such as `Syntax`, `Unsupported`, `DivisionByZero`,
      `NonIntegerExponent`, `OutsideDomain`, `ResourceLimit`, `Cancelled`, or
      `DeadlineExceeded`) with the span shifted by the right-hand byte offset
      and framed at the entry's index; a valid bound name absent from
      `ring.variables()` fails with `Fault(UnknownSymbol)` at the entry's
      index; each right-hand term is expanded in `ring` at the entry's index;
      and `MultivariateRing::substitute` performs simultaneous substitution
      (operand `0`).
    - `mdiff` checks that `Request.variable` belongs to `ring.variables()`
      immediately after building `ring` and before parsing or expanding `input`
      (charging per variable compared and reporting `Fault(UnknownSymbol)` or
      resource/interrupt failures without a span or cause frame), then parses
      and expands `input` (operand `0`) and calls
      `MultivariateRing::derivative(&poly, &request.variable, context)`
      (operand `0`).
- **State propagation (`factor` and `apart`).** Both `factor` and `apart`
  propagate `Settled::State(MathState::NotApplicable)` untouched when complete
  factorization legitimately abandons a bounded verification method.
- **Zero divisor in `divrem`.** `divrem` rejects a zero `divisor` with
  `Fault(DivisionByZero)` without a span and with `CauseFrame::new("divrem", 0)`.
- **Normalization and ordering conventions.** As stated in `ALG-R02`–`ALG-R10`,
  `execute("factor")`, `execute("apart")`, and `execute("rat-diff")` do not
  follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions)
  for their monic normalization, canonical factor ordering, canonical condition
  ordering, and canonical partial-fraction term ordering: all are fixed by this
  contract and are not named in the result.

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
6. **Complete univariate factorization and certificates.** Exact recomposition
   and canonical factor ordering (`ALG-R08`,
   `factorization_recompose_matches_input_and_orders_factors`), deterministic
   good-prime caps and modulus bounds
   (`deterministic_good_prime_selection_obeys_prime_and_modulus_bounds`,
   `deterministic_good_prime_selection_obeys_caps_and_tie_breaks`, and
   `factor_max_primes_cap_exceeded_returns_resource_limit`), independent
   irreducibility verification up to degree `5` (`ALG-R09`,
   `independent_irreducibility_check_confirms_factors_up_to_degree_five`),
   checked-only crate-internal `IrreducibleCertificate::new_checked`
   construction with public read-only `IrreducibleFactor::certificate()` and
   `compile_fail` doctests on `IrreducibleCertificate`
   (`irreducible_certificate_is_only_constructible_via_checked_path`
   and `irreducible_certificate_rejects_invalid_structural_invariants`),
   Berlekamp $d^2$ matrix reservation failure without panic or leaked
   reservations
   (`berlekamp_matrix_reservation_returns_resource_limit_without_panic`),
   `FactorizationFailure` separation between `FaultKind::Internal` and
   `MathState::NotApplicable`
   (`factorization_failure_distinguishes_internal_self_check_from_not_applicable`),
   Swinnerton-Dyer inputs under default limits
   (`swinnerton_dyer_inputs_succeed_or_hit_work_limit_without_panic`), and
   verification of all 320 rows of `tests/fixtures/factorization.tsv`
   (`factorization_fixture_matches_all_320_cases`).
7. **Univariate rational functions and partial fractions (`ALG-R10`).**
   Reduction, monic normalization, and canonical condition retention in
   `RationalFunction::from_polynomials` and iterative `from_term` (including
   removable holes, $0 \cdot b^{-1}$, $(b^{-1})^0$, $b^{-1} - b^{-1}$,
   `i64::MIN` negative exponents, deep nesting on a 2 MiB stack, and domain
   faults), exact decomposition, canonical ordering, `recompose` self-check,
   `Settled::State(MathState::NotApplicable)` propagation, exact per-byte
   `format_display` output bounds for both `RationalFunction` and
   `PartialFractions` (`tests/partial_fractions.rs`:
   `partial_fractions_recompose_and_preserve_removable_holes` and
   `rational_function_and_partial_fractions_reject_zero_denominator`), and
   verification of all 64 rows of `tests/fixtures/partial_fractions.tsv`
   (`partial_fractions_fixture_matches_all_64_cases`).
8. **Ordered multivariate division and multimodular multivariate GCD (`ALG-R11`
   and `ALG-R12`).** Recomposition and remainder-indivisibility invariants of
   `multivariate_divide` (including divisor-order dependence, zero divisors,
   empty divisor slices, and `MultivariateDivision::format_display` exact
   output-byte bounds), non-factorization verification and foundation call
   checks (`MultivariateRing`, `MonomialOrder`, `PrimeField`, `number::crt`) of
   `multivariate_gcd`, exact divisibility and reference-agreement property
   tests over seeded multivariate pairs (covering `gcd(0, 0) = 0`, constants,
   passive variables, unlucky primes, and prime/modulus caps), and resource
   limit / cancellation / rollback checks.
9. **Complete multivariate factorization (`ALG-R13`).** Complete factorization,
   canonical monic factor ordering, mandatory `recompose` self-check (including
   a unit test verifying `Fault(Internal)` on deliberate mismatch), foundation
   hook verification (`MultivariateRing`, `MonomialOrder`, `PrimeField`,
   `number::crt`, and `factor_univariate`), Kronecker half-degree collapse and
   zero-image full-base fallback cases, `MultivariateFactorization::format_display`
   exact output-byte bounds, verification of all 24 cases in
   `tests/fixtures/multivariate_factors.tsv`, a non-factorization budget
   negative test confirming `multivariate_gcd` stays independent of
   factorization, and a linear-factor product workload comparison between
   `multivariate_gcd` and `factor_multivariate`.

## Extractability

This component is at tier A1 with no upgrade to A2 or A3 planned; it is not
extracted for Lean proofs and is outside the provable-subset module list. Its
unit tests that verify foundation call counts isolate test-only hooks inside
`#[cfg(test)]` modules.

## Evidence

For `ALG-R10` (univariate rational functions and partial fractions), the
integration and property tests in `tests/partial_fractions.rs` exercise:

- `partial_fractions_recompose_and_preserve_removable_holes`: boundary cases,
  `from_polynomials` condition normalization, `from_term` witness preservation,
  deep nested rational evaluation on a 2 MiB thread stack, and 64 fixed-seed
  synthetic rational functions verifying proper-fraction invariants, strict
  canonical `(base, power)` ordering, exact `recompose` equality,
  removable-hole retention, deterministic display across runs and construction
  orders, and exact `max_output_bytes` boundary enforcement for both
  `RationalFunction::format_display` and `PartialFractions::format_display`.
- `rational_function_and_partial_fractions_reject_zero_denominator`:
  `FaultKind::DivisionByZero` for zero denominators, zero extra conditions, and
  algebraically zero denominators, `FaultKind::UnknownSymbol` for foreign
  symbols, `FaultKind::NotPolynomial` for calls, constants, and conditions, and
  `ResourceLimit` (`Depth`, `Exponent`, `Work`) with zero retained storage.
- `partial_fractions_fixture_matches_all_64_cases`: strict TSV parser
  validation and exact verification of all 64 rows of
  `tests/fixtures/partial_fractions.tsv`, including polynomial part, proper
  partial fraction terms, exact recomposition, and removable-hole condition
  retention at $x = 11$.
- `rational_function_derivative_and_evaluate_preserve_domain_and_holes`:
  positive and negative `RationalFunction::derivative` and
  `RationalFunction::evaluate` coverage across zero, constants, polynomials,
  GCD-cancelled quotients, removable-hole and pole preservation
  (`FaultKind::OutsideDomain`), `max_integer_bits` pre-check on `point`, exact
  `max_work` boundaries, and cancellation at every charge point `1..=K` with
  `Storage::ZERO` retained.
- `calculus_rational_tsv_320_rows_match_derivative_and_evaluate`: exact SHA-256
  and strict leading-comment validation of `tests/fixtures/calculus_rational.tsv`
  followed by exact derivative and point-evaluation verification across all 320
  rows (176 `FaultKind::OutsideDomain` faults and 144 exact rational values).
- `deep_rational_differentiation_passes_on_a_2_mib_stack`: deep continued
  fraction construction (`depth > 400`), `RationalFunction::derivative`, and
  `RationalFunction::evaluate` on a 2 MiB thread stack with `Storage::ZERO`
  retained.

Crate-internal unit tests in `src/algebra/rational.rs` additionally cover
`i64::MIN` negative-exponent handling, `Settled::State(MathState::NotApplicable)`
propagation from bounded denominator factorization,
`RationalFunction::derivative`
(`rational_function_derivative_handles_zero_const_poly_quotient_holes_and_rollback`),
and `RationalFunction::evaluate`
(`rational_function_evaluate_checks_holes_poles_bits_and_rollback`), alongside
their doctests.

For command-entry dispatch, foundation call verification, slice replay, display
value kinds, resource boundaries, cancellation, and random testing of `factor`
and `apart`:

- `src/command/tests.rs::factor_calls_prime_field_elimination_skeleton_and_residue_ring`:
  verifies through the public `factor` command entry that complete univariate
  factorization exercises `PrimeField`, the Gauss–Jordan `elimination` skeleton,
  and `ResidueRing` ($\mathbb{Z}/n$).
- `tests/command.rs::command_entry_positive_examples_for_factor_and_apart`:
  positive `execute` and `serialize` coverage for `factor` (default and named
  variables, constants, repeated non-monic, irreducible inputs) and `apart`
  (trivial, single, and multi-clause removable-hole `CONDITION` columns).
- `tests/command.rs::command_entry_negative_examples_for_factor_and_apart`:
  negative `execute` coverage for invalid/reserved variables, empty inputs,
  foreign symbols, fraction inputs to `factor`, zero and algebraically-zero
  denominators in `apart`, non-polynomial calls/constants/conditions, and
  unexpected operand roles (`error-at` frame attribution).
- `tests/command.rs::factorization_and_rational_value_kinds_display_and_parse_back`:
  determinism across runs and construction orders, exact per-byte
  `Context::output_used()` accounting, tight `max_output_bytes` rejection with
  no partial output, display-grammar readback for `factorization`,
  `partial-fractions`, and `rational-function`, and `kalyx::syntax::parse_condition`
  readback for `format_conditions`.
- `tests/slices.rs::univariate_factorization_slice_replays_without_pending`:
  replays all seven command-line cases of the `univariate_factorization` slice
  with six compared rows, one usage row skipped, and zero differences.
- `tests/factorization.rs::representative_factor_and_apart_inputs_obey_exact_limits_and_cancellation`
  (with command-entry companion
  `tests/partial_fractions.rs::apart_command_preserves_limits_and_holes_without_leak`):
  exact resource-limit boundaries (`Work`, `Nodes`, `StorageBytes`,
  `OutputBytes`), one-below `ResourceLimit` verification, Berlekamp $d^2$
  temporary matrix reservation boundaries, and cancellation at every charge
  point with `Storage::ZERO` retained and unchanged inputs.
- `tests/factorization.rs::seeded_random_factor_and_apart_requests_never_panic`:
  1,000 fixed-seed random `factor` and `apart` requests through `execute` and
  `serialize` on a 2 MiB test thread stack with zero panics, bounded fallback
  error lines, bounded nested frames, and zero retained storage.

For command-entry dispatch, foundation call verification, display value kinds,
slice replay, resource boundaries, cancellation, and random testing of the
eight multivariate commands (`poly-ring`, `mpoly`, `mdiv`, `mgcd`, `mfactor`,
`mp-at`, `msubs`, and `mdiff`):

- `src/command/tests.rs::mgcd_and_mfactor_command_entries_exercise_multivariate_foundations`:
  verifies through the public `mgcd` and `mfactor` command entries that both
  exercise `MultivariateRing`, `MonomialOrder`, `PrimeField`, and `number::crt`,
  that `mfactor` delegates to `factor_univariate`, and that `mgcd` never
  invokes univariate or multivariate factorization.
- `src/command/tests.rs::value_kinds_public_enums_dispatch_index_and_fallback_bounds_pass`:
  verifies the [dispatch table](../command/contract.md#the-dispatch-table) with
  its operation index, the `Answer` variants in the value-kinds table,
  `api/root-names.txt`, `api/public-enums.txt` and the bounds of
  [the fallback line](../command/contract.md#the-fallback-line), whose numbers
  the contract of the command entry states.
- `tests/command.rs::multivariate_value_kinds_display_and_parse_back`:
  determinism across runs, exact per-byte `Context::output_used()` accounting,
  tight `max_output_bytes` rejection with no partial output, and display-grammar
  readback for `multivariate-ring`, `multivariate-polynomial`,
  `multivariate-division`, and `multivariate-factorization`.
- Integration, slice replay, resource-limit/cancellation boundary, and seeded
  random tests covering all eight multivariate commands (positive/negative
  cases, `mp-at` `OutsideDomain` on value-count mismatch, `msubs`
  `InvalidBinding` and RHS span shifting, `mdiff` variable validation, exact
  `Work`/`Nodes`/`StorageBytes`/`OutputBytes` boundaries, and cancellation at
  every charge point with `Storage::ZERO` retained).

For command-entry dispatch, slice replay, resource boundaries, cancellation,
2 MiB stack depth, and random testing of `rat-diff`:

- `tests/command.rs::command_entry_positive_and_negative_examples_for_f_diff_and_rat_diff`:
  positive `execute` and `serialize` coverage for `rat-diff` (polynomials with
  named variables, removable-hole retention, self-quotients, proper rational
  functions, version echoing, `rational-function` eight-field lines) and
  negative coverage (zero divisors, non-polynomials, foreign symbols, extra
  operand roles, malformed and reserved variables), plus confirmation that
  release 0.1 `diff` semantics remain unchanged.
- `tests/command.rs::representative_f_diff_and_rat_diff_inputs_obey_exact_limits_and_cancellation`:
  exact `Work`, `Nodes`, `StorageBytes`, and `OutputBytes` boundaries (pass at
  exact limit, `ResourceLimit` at one below with caller-held storage preserved
  and zero partial output) and cancellation at every charge point `1..=K`
  across both `execute` and `serialize`.
- `tests/command.rs::deep_f_diff_and_rat_diff_commands_pass_on_a_2_mib_stack`:
  deep nested rational continued fraction (`depth > 400`) through
  `execute("rat-diff")` and `serialize` on a 2 MiB test thread stack (both
  default `max_depth` failure and raised-limit success) with zero retained
  storage and zero open frames.
- `tests/slices.rs::function_derivatives_slice_replays_3144_rows_without_pending`:
  replays all `rat-diff` command-line cases alongside the `f-diff` library and
  root-call vectors in the `function_derivatives` slice.
- `tests/random_requests.rs::function_diff_and_rat_diff_1000_seeded_random_requests_never_panic`:
  1,000 fixed-seed random `f-diff` and `rat-diff` requests on a 2 MiB test
  thread stack with zero panics, bounded fallback lines ($\le 975$ bytes),
  bounded nested frames, and zero retained storage.

## Current deviations

None: the code and the tests follow every rule above.
