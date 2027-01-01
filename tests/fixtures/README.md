# Test fixtures

The fixtures hold exact answers that were computed independently of kalyx and
taken over from the earlier implementation without running any of its code (see
[Sources](#sources)). There are three exceptions. `startup_options.tsv` was
written for kalyx and holds options of its programs, no answers of requests.
kalyx itself wrote `stored_names_regression.tsv` at a fixed commit, so its rows
show that an answer changed, not that it is right. The rows of
`domain_conditions.tsv`, `f_diff_conditions.tsv` and `names_in_calls.tsv` were
written for kalyx after the rules of its contracts: the answers are those of
kalyx, and the values that are given for them were derived without it:

- `integer_paths.tsv` holds 518 exact answers for the integer and mixed
  paths of rational arithmetic at word boundaries of 31 to 1024 bits. The
  test `integer_and_mixed_paths_match_independent_exact_answers` in
  `tests/numbers.rs` evaluates every row through the number API and compares
  both parts of the result.
- `polynomial_algorithms.tsv` holds 320 divisions with remainder and monic
  GCDs of polynomials over $\mathbb{Q}$, and `coefficients.tsv` 141
  expansions and derivatives of terms. The test
  `the_polynomial_fixtures_agree_at_the_library_level` in
  `tests/polynomials.rs` computes every row through the polynomial API and
  compares the results with the answers.
- `advanced_algebra.tsv` holds 99 polynomial pairs over $\mathbb{Q}$ with
  their Sylvester resultants and the discriminants of the first polynomial.
  The test
  `advanced_algebra_fixture_matches_resultant_discriminant_and_gcdex` in
  `tests/rational_algebra.rs` computes every row through the algebra and
  polynomial APIs and checks the resultant, discriminant, GCD, and Bézout
  identity.
- `multivariate.tsv` holds 96 trivariate polynomials in $x, y, z$ over
  $\mathbb{Q}$ with their expanded exponent-coefficient dictionaries,
  partial derivatives in $x$, integrals in $y$, evaluations at
  $(1/2, -2/3, 3/5)$, and swap substitutions $\{x \mapsto y, y \mapsto x\}$.
  The test `multivariate_fixture_ninety_six_rows_match_library` in
  `tests/multivariate.rs` checks expansion, `derivative`, `evaluate`, and
  `substitute` under `Lex`, `GradedLex`, and `GradedReverseLex`, excluding
  the `integral_y` column (`integral` belongs to release 0.5).
- `real-roots.tsv` holds 192 factored polynomials in $x$ over $\mathbb{Q}$ with
  their exact real roots (rational points and quadratic radicals with
  multiplicities) and closed-interval root counts. The test
  `real_roots_fixture_192_rows_match_expected` in `tests/real_roots.rs`
  verifies isolation, refinement, exact containment, and interval counts for
  every row.
- `root-count-work.tsv` holds 2 degree-128 orthogonal polynomials
  (`legendre-128` on $[-1, 1]$ and `chebyshev-u-128` on $[0, 0]$) with their
  closed-interval root counts. The test
  `root_count_work_fixture_2_rows_match_expected` in `tests/real_roots.rs`
  verifies exact root counts and tight integer-bit limit pre-checks.
- `factorization.tsv` holds 320 expanded univariate polynomials in $x$ over
  $\mathbb{Q}$ with their rational leading coefficients, complete monic
  irreducible factorizations with multiplicities, square-free components, and
  irreducibility proof labels. The test
  `factorization_fixture_matches_all_320_cases` in `tests/factorization.rs`
  computes every row through `kalyx::algebra::factor_univariate` and compares
  the leading coefficient, irreducible factors, multiplicities, and
  recomposition.
- `partial_fractions.tsv` holds 64 univariate rational expressions in $x$ over
  $\mathbb{Q}$ (each carrying a removable hole at $x - 11$) with their exact
  polynomial parts and proper partial fraction terms over monic irreducible
  denominators. The test `partial_fractions_fixture_matches_all_64_cases` in
  `tests/partial_fractions.rs` verifies every row through
  `kalyx::algebra::RationalFunction::from_term`,
  `kalyx::algebra::partial_fractions`, and `PartialFractions::recompose`.
- `multivariate_factors.tsv` holds 24 expanded bivariate polynomials in $x, y$
  over $\mathbb{Q}$ with their rational leading coefficients and complete monic
  irreducible factorizations with multiplicities. The test
  `multivariate_factors_fixture_matches_all_24_cases` in
  `tests/multivariate_algebra.rs` computes every row through
  `kalyx::algebra::factor_multivariate` across `Lex`, `GradedLex`, and
  `GradedReverseLex` under default limits and verifies the leading coefficient,
  irreducible factors, multiplicities, canonical ordering, and recomposition.
- `functions.tsv` holds 96 elementary function expressions in $x$ with
  differentiation orders $1$ to $4$ and exact rational derivative values at
  $x = 0$. The test `functions_tsv_96_rows_and_bare_fractional_power_negative`
  in `tests/functions.rs` differentiates every row via
  `FunctionValue::differentiate` under `{x: real}`, translates the 12
  `(<inner>)^(1/3)` rows to `rootn(<inner>, 3)` while separately verifying that
  bare fractional-power syntax fails with `FaultKind::NonIntegerExponent`, and
  checks exact evaluation at $x = 0$ against both the fixture and an independent
  truncated Taylor-series oracle.
- `calculus_rational.tsv` holds 320 univariate rational function derivative and
  point-evaluation cases (each carrying a removable hole at $x - 3/2$), with 176
  `outside` domain faults and 144 exact rational values. The test
  `calculus_rational_tsv_320_rows_match_derivative_and_evaluate` in
  `tests/partial_fractions.rs` verifies every row through
  `RationalFunction::from_term`, `RationalFunction::derivative`, and
  `RationalFunction::evaluate`.
- `real_algebraic.tsv` holds 128 exact real algebraic arithmetic cases in
  quadratic fields $\mathbb{Q}(\sqrt{r})$ (`32` rows each for `+`, `-`, `*`,
  and `/`). The test `real_algebraic_fixture_128_rows_match_expected` in
  `tests/real_algebraic.rs` verifies every row through `RealAlgebraic`
  resultant arithmetic, canonical equality, comparison, minimal polynomial, and
  root index.
- `symbolic.tsv` holds 320 exact trivariate simultaneous substitution cases in
  $x, y, z$ over $\mathbb{Q}$. The test
  `symbolic_tsv_320_rows_match_simultaneous_substitution` in
  `tests/functions.rs` evaluates every row through
  `kalyx::functions::substitute_term` and compares the substituted term against
  `exact result`.
- `rational_functions.tsv` holds 576 univariate rational function evaluation
  cases in $x$ over $\mathbb{Q}$ across 96 expressions (336 exact rational
  values and 240 `OutsideDomain` faults at poles and removable holes). The test
  `rational_functions_tsv_576_rows_match_at_evaluation_columns` in
  `tests/partial_fractions.rs` verifies the evaluation columns (`source`,
  `point`, `exact result or OutsideDomain`) through `RationalFunction::from_term`
  and `RationalFunction::evaluate`, leaving the `numerator` and
  `monic denominator` cancellation columns to release 0.4.
- `complex_roots.tsv` holds 32 univariate polynomials in $x$ over $\mathbb{Q}$
  with their exact complex roots (`re,im_sq,im_sign,mult`, representing
  $\mathrm{re} + \mathrm{im\_sign}\cdot\sqrt{\mathrm{im\_sq}}\cdot i$ of
  multiplicity $\mathrm{mult}$). The test
  `complex_roots_fixture_32_rows_match_exact_radicals` in
  `tests/complex_algebraic.rs` verifies every row through
  `kalyx::real_roots::isolate_complex_roots`, checking exact real and imaginary
  parts, canonical `(Re, Im)` ordering, pairwise disjoint rectangles, and
  multiplicities.
- `real_relations.tsv` holds 288 univariate rational inequality cases in $x$
  over $\mathbb{Q}$ across 48 rational expressions and all 6 comparison
  operators (`<`, `<=`, `>`, `>=`, `==`, `!=`), including repeated roots,
  poles, and removable denominator holes. The test
  `real_relations_fixture_288_rows_match_expected` in `tests/real_sets.rs`
  verifies every row's exact solution set, domain set, and
  `Completeness::Complete` through `kalyx::real_sets::solve_condition`.
- `environment.tsv` holds 320 steps of one session: assignments, failed
  assignments, evaluations, reads, removals and clearings of rational values,
  each with its result and the version after it. The test
  `sequential_operations_match_an_independent_fraction_state_model` in
  `tests/session.rs` runs them in their order in one `Session`.
- `stored_names_regression.tsv` holds 237 requests with their output lines and
  their work, from before a name could stand for a stored value that is no
  expression. At each of 75 places where a request has an operand as a whole,
  there is a text that the place reads, a name and a text that it does not read;
  the rest are truth values and generators of number fields. The test
  `requests_of_earlier_forms_are_unchanged` in `tests/session.rs` runs every row
  through `kalyx::execute` and in a session that holds nothing.
- `domain_conditions.tsv` holds 281 requests with their answers, about the
  points where a part of an expression has no value: what a substitution does
  with such a part inside `defined` and in the first operand of a `substitute`
  or a `derivative`, and which poles the conditions of `f-subs`, `f-ask`,
  `f-series` and `series-coeff` name. For 133 of the answers it also has their
  values at 238 points. The test
  `the_requests_of_the_fixture_have_their_answers` in
  `tests/domain_conditions.rs` runs every row, in a session where the row stores
  a value first, and compares the answer byte for byte.
  `the_answers_of_the_fixture_have_the_derived_values` evaluates the answers at
  the points with `approx`, which decides 127 of them, and compares the values.
- `f_diff_conditions.tsv` holds 37 requests of `f-diff` with their answers and
  the derivative at 53 points. In 32 of them an operand of an `and` or an `or`
  has no truth value at the point and another one decides the condition, so that
  the input has a derivative there. Three more jump at the end of the domain of
  an `asin` or an `acos`, and have no derivative there. The answers of the other
  two do not depend on any of this.
  `the_requests_of_the_fixture_have_their_answers` compares these answers too,
  and `a_condition_of_f_diff_only_asks_for_derivatives_where_there_is_one`
  checks with `approx`, at the 35 points of the rows without a `derivative` in
  the input and without the end of a domain, that the condition holds exactly
  where the input has a derivative, once every `derivative` that the condition
  asks for counts as one that exists.
- `names_in_calls.tsv` holds 410 requests with a name of a session in the first
  operand of a `derivative` or a `substitute`, or beside one: every kind of value
  that can stand there and every kind that cannot, values that leave a part
  without a value, names in an order and an exponent, calls that would bind a
  symbol of a value, and the poles and the conditions of values. For 255 of them
  it also has the text with the values written out. In `tests/names_in_calls.rs`
  the test `the_requests_of_the_fixture_have_their_answers` runs every row in a
  session, `the_answers_are_those_of_the_texts_with_the_values_written_out` runs
  the texts without one and compares the answers, and
  `the_answers_of_the_fixture_have_the_derived_values` evaluates 107 of the
  answers at 155 points with `approx`, which decides 88 of them.
- `startup_options.tsv` holds 44 lists of options with which `kalyx repl` starts
  the interactive session, or does not. Both programs read them, each with code
  of its own, so a test `the_startup_options_read_as_the_fixture_says` in
  `src/main.rs` and one in `repl/src/options.rs` run every row.

## Format

Most files are plain TSV: UTF-8 text with tab-separated columns, a header row on
line 1, no comment lines, and no empty lines, so that any TSV reader, including
the file view on GitHub, takes the first line as the header. The exceptions are
`calculus_rational.tsv`, `real_algebraic.tsv`, `complex_roots.tsv`,
`real_relations.tsv`, and `environment.tsv`, which
are copied byte for byte from the source and retain their single neutral
leading `# ...` comment line verbatim before their tab-separated data rows,
with no other comment or empty lines.

### `integer_paths.tsv`

```text
id	source	numerator	denominator
```

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the row. |
| `source` | An expression over decimal literals, which may have leading zeros and a fraction part, with `+`, `-`, `*`, `/`, `^` with an integer exponent, unary `-` and parentheses, and no spaces. |
| `numerator` | The numerator of the exact value of `source` in lowest terms, in decimal, with a leading `-` when negative. |
| `denominator` | The positive denominator of that value, in decimal. |

`tests/numbers.rs` rejects a file whose first line is not the header row,
any comment or empty line after it, a row without exactly four columns and a
repeated `id`.

### `polynomial_algorithms.tsv`

```text
a	b	quotient	remainder	monic gcd
```

Each column holds a polynomial in $x$ over $\mathbb{Q}$, written as `0` for
the zero polynomial and otherwise as the sum, joined by `+`, of its terms
`(c)*x^k` in increasing degree $k$, each with a nonzero rational $c$ written
as an integer or as `n/d` in lowest terms, with a leading `-` when negative,
such as `(2/5)*x^0+(-3/4)*x^5`; the parser of kalyx reads this form.

| Column | Meaning |
| --- | --- |
| `a` | The dividend $a$. |
| `b` | The divisor $b$, never zero. |
| `quotient` | The quotient $q$ of the division of $a$ by $b$, with $a = q b + r$. |
| `remainder` | The remainder $r$, with $\deg r \lt \deg b$. |
| `monic gcd` | The monic GCD of $a$ and $b$. |

The rows have no name and need not be unique: one row appears twice. The
degrees reach 12; 73 quotients and 35 remainders are zero, and 129 GCDs are
not constant.

`tests/polynomials.rs` rejects a file whose first line is not the header
row, any comment or empty line after it and a row without exactly five
columns, and checks that the file has 320 rows.

### `coefficients.tsv`

```text
id	operation	source	degree:numerator/denominator
```

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the row. |
| `operation` | `expand` for the expansion of `source` into a polynomial in $x$, or `diff` for the derivative of that polynomial by $x$; 106 rows expand and 35 differentiate. |
| `source` | A term in $x$ with rational coefficients, in the syntax of the parser, such as `(-92/135*x - 89/2160)*(-19/60*x - 7/90)`. |
| `degree:numerator/denominator` | The polynomial of the result, as its terms in increasing degree joined by `;`, each written as `k:n/d`, its degree $k$ and its nonzero coefficient $n/d$ in lowest terms with $d \gt 0$, such as `0:623/194400;1:25681/388800;2:437/2025`; or `zero` for the zero polynomial, the result of 37 rows. |

`tests/polynomials.rs` rejects a file whose first line is not the header
row, any comment or empty line after it, a row without exactly four columns
and a repeated `id`, and checks that the file has 141 rows.

### `advanced_algebra.tsv`

```text
f	g	Sylvester resultant	discriminant
```

The polynomial columns `f` and `g` use the same term syntax in $x$ over
$\mathbb{Q}$ as `polynomial_algorithms.tsv`, and the scalar columns hold
exact rational values written as integers or reduced fractions `n/d`.

| Column | Meaning |
| --- | --- |
| `f` | The first polynomial $f$. |
| `g` | The second polynomial $g$. |
| `Sylvester resultant` | The Sylvester resultant $\mathrm{res}(f, g) \in \mathbb{Q}$. |
| `discriminant` | The discriminant $\mathrm{disc}(f) \in \mathbb{Q}$ of the first polynomial $f$. |

`tests/rational_algebra.rs` rejects a file whose first line is not the header
row, any comment or empty line after it and a row without exactly four
columns, and checks that the file has 99 rows.

### `multivariate.tsv`

```text
source	expanded	derivative_x	integral_y	evaluated	substituted
```

| Column | Meaning |
| --- | --- |
| `source` | A polynomial expression in $x, y, z$ over $\mathbb{Q}$ in the syntax of the parser. |
| `expanded` | Semicolon-separated `e_x,e_y,e_z:c` terms in lexicographic order, or `-` for the zero polynomial. |
| `derivative_x` | The partial derivative $\partial p / \partial x$ in the same format. |
| `integral_y` | The formal integral $\int p\,\mathrm{d}y$ in the same format (excluded by `tests/multivariate.rs` until integration lands in release 0.5). |
| `evaluated` | The exact rational value of $p(1/2, -2/3, 3/5)$. |
| `substituted` | The simultaneous substitution $p(y, x, z)$ in the same format. |

`tests/multivariate.rs` rejects a file whose first line is not the header
row, any comment or empty line after it and a row without exactly six
columns, and checks that the file has 96 rows.

### `real-roots.tsv`

```text
id	expression	roots (multiplicity@center@radicand@sign)	lower	upper	distinct	total
```

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the row (`roots_000` through `roots_191`). |
| `expression` | A factored polynomial expression in $x$ over $\mathbb{Q}$ in the syntax of the parser. |
| `roots (multiplicity@center@radicand@sign)` | `#`-separated root records `m@c@r@s` denoting the root $c + s\sqrt{r}$ of multiplicity $m$ ($s = 0, r = 0$ for rational $c$; $s \in \{-1, 1\}, r > 0$ for irrational roots), or `-` when there are no real roots. |
| `lower` | The closed lower bound of the count interval, in rational syntax. |
| `upper` | The closed upper bound of the count interval, in rational syntax. |
| `distinct` | The number of distinct real roots in `[lower, upper]`. |
| `total` | The multiplicity-weighted number of real roots in `[lower, upper]`. |

`tests/real_roots.rs` rejects a file whose first line is not the header
row, any comment or empty line after it, a row without exactly seven
columns, or a repeated `id`, and checks that the file has 192 rows.

### `root-count-work.tsv`

```text
id	polynomial	lower	upper	distinct	multiplicity
```

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the row (`legendre-128` or `chebyshev-u-128`). |
| `polynomial` | The exact expanded orthogonal polynomial in $x$ over $\mathbb{Q}$ ($P_{128}$ has 128 simple roots in $(-1, 1)$; $U_{128}(0) = 1$, so $[0, 0]$ has none). |
| `lower` | The closed lower bound of the count interval. |
| `upper` | The closed upper bound of the count interval. |
| `distinct` | The number of distinct real roots in `[lower, upper]`. |
| `multiplicity` | The multiplicity-weighted number of real roots in `[lower, upper]`. |

`tests/real_roots.rs` rejects a file whose first line is not the header
row, any comment or empty line after it, a row without exactly six columns,
or a repeated `id`, and checks that the file has 2 rows.

### `factorization.tsv`

```text
id	expanded_input	coefficient	irreducible_factors	squarefree_components	proofs
```

| Column | Meaning |
| --- | --- |
| `id` | A unique name of the row (`factor-000` through `factor-319`). |
| `expanded_input` | An expanded univariate polynomial in $x$ over $\mathbb{Q}$ in the term syntax of the parser. |
| `coefficient` | The rational leading coefficient of `expanded_input` (`0` for the zero polynomial). |
| `irreducible_factors` | `#`-separated records `m@poly` giving each monic irreducible factor `poly` and its positive multiplicity `m`, or `-` for zero and constant inputs. |
| `squarefree_components` | `#`-separated records `m@poly` giving the monic square-free components grouped by multiplicity, or `-` for zero and constant inputs. |
| `proofs` | Comma-separated irreducibility proof labels for the irreducible factors (`constant`, `linear`, `Eisenstein(p)`, `cyclotomic-PhiN`, and so on). |

`tests/factorization.rs` rejects a file whose first line is not the header
row, any comment or empty line after it, a row without exactly six columns,
or a repeated `id`, and checks that the file has 320 rows.

### `partial_fractions.tsv`

```text
source	polynomial	terms
```

| Column | Meaning |
| --- | --- |
| `source` | A univariate rational expression in $x$ over $\mathbb{Q}$ in the syntax of the parser, with a removable hole at $x - 11$. |
| `polynomial` | The polynomial quotient part $q(x)$ in the syntax of the parser. |
| `terms` | Semicolon-separated proper partial fraction records `base|power|numerator` in canonical order of monic irreducible base and ascending power. |

`tests/partial_fractions.rs` rejects a file whose first line is not the header
row, any comment or empty line after it, or a row without exactly three
columns, and checks that the file has 64 rows.

### `multivariate_factors.tsv`

```text
polynomial	coefficient	factors
```

| Column | Meaning |
| --- | --- |
| `polynomial` | An expanded bivariate polynomial in $x, y$ over $\mathbb{Q}$ in the syntax of the parser. |
| `coefficient` | The rational leading coefficient of `polynomial` written as an integer or reduced fraction `n/d`. |
| `factors` | Semicolon-separated `factor|multiplicity` records giving each distinct monic irreducible factor `factor` in $x, y$ over $\mathbb{Q}$ and its positive multiplicity `multiplicity`. |

`tests/multivariate_algebra.rs` rejects a file whose first line is not the
header row, any comment or empty line after it, or a row without exactly three
columns, and checks that the file has 24 rows.

### `functions.tsv`

```text
source	order	derivative_at_zero
```

| Column | Meaning |
| --- | --- |
| `source` | An elementary function expression in $x$ built from `exp`, `sin`, `cos`, `log`, `sqrt`, `(1 + a*x^2)^(1/3)`, products, and compositions. |
| `order` | The differentiation order ($1$ through $4$). |
| `derivative_at_zero` | The exact rational value of $f^{(\mathrm{order})}(0)$ written as an integer or reduced fraction `n/d`. |

In the 12 rows whose `source` uses cube-root fractional-power notation
`(<inner>)^(1/3)`, `tests/functions.rs` translates `(<inner>)^(1/3)` in the test
harness to `rootn(<inner>, 3)` so the fixture remains a byte-for-byte copy of
the source, while separately testing that bare fractional-power syntax fails
with `FaultKind::NonIntegerExponent`. `tests/functions.rs` checks the exact
SHA-256 of the file, requires line 1 to be the header row, rejects any empty or
comment line after it or any row without three columns, and verifies all 96 rows
against both `derivative_at_zero` and an independent truncated Taylor-series
oracle.

### `calculus_rational.tsv`

Line 1 retains the source's single neutral leading comment line verbatim:

```text
# Exact calculus oracle; seed=212145152; cases=320
```

Each of the 320 following lines has four tab-separated columns:

| Column | Meaning |
| --- | --- |
| 1 (`source`) | A univariate rational expression in $x$ over $\mathbb{Q}$ in the syntax of the parser, carrying a removable hole at $x - 3/2$. |
| 2 (`expected_derivative`) | The exact symbolic derivative $f'(x)$ as a rational expression in $x$. |
| 3 (`point`) | The exact rational evaluation point $p \in \mathbb{Q}$. |
| 4 (`expected_value`) | Either `outside` when $p$ lies at a pole or removable hole of $f$ (176 rows), or the exact rational value $f'(p)$ written as an integer or reduced fraction `n/d` (144 rows). |

`tests/partial_fractions.rs` checks the exact SHA-256 of the file, requires
line 1 to match the leading comment line verbatim, rejects any other comment or
empty line or any row without four columns, and verifies all 320 rows (176
`outside` faults and 144 exact rational values).

### `real_algebraic.tsv`

Line 1 retains the source's single neutral leading comment line verbatim:

```text
# seed=212145920; radicand	a	b	op	c	d	constant	radical_coefficient
```

Each of the 128 following lines has eight tab-separated columns:

| Column | Meaning |
| --- | --- |
| `radicand` | Square-free positive integer radicand $r \in \{2, 3, 5, 7\}$. |
| `a`, `b` | Exact rational coefficients of the left operand $a + b\sqrt{r}$. |
| `op` | Arithmetic operator (`+`, `-`, `*`, or `/`; `32` rows each). |
| `c`, `d` | Exact rational coefficients of the right operand $c + d\sqrt{r}$. |
| `constant`, `radical_coefficient` | Exact rational coefficients of the result $\mathrm{constant} + \mathrm{radical\_coefficient}\cdot\sqrt{r}$. |

`tests/real_algebraic.rs` verifies line 1 verbatim, the exact byte length
(`3,380` bytes), all `128` eight-column data rows (`32` per operator), and
checks every row's resultant arithmetic value, comparison, canonical minimal
polynomial, and root index.

### `symbolic.tsv`

```text
source	x	y	z	exact result
```

| Column | Meaning |
| --- | --- |
| `source` | A rational-arithmetic expression in $x, y, z$ in the syntax of the parser. |
| `x`, `y`, `z` | Exact rational replacement values for `x`, `y`, and `z`. |
| `exact result` | The exact rational value after simultaneous substitution of `(x, y, z)` into `source`. |

`tests/functions.rs` rejects a file whose first line is not the header row, any
comment or empty line after it, or any row without five columns, verifies the
exact SHA-256 of the 320 data rows, and checks all 320 rows via
`kalyx::functions::substitute_term`.

### `rational_functions.tsv`

```text
source	numerator	monic denominator	point	exact result or OutsideDomain
```

| Column | Meaning |
| --- | --- |
| `source` | A univariate rational expression in $x$ over $\mathbb{Q}$ in the syntax of the parser. |
| `numerator` | Reduced numerator polynomial (cancellation column; deferred to release 0.4). |
| `monic denominator` | Reduced monic denominator polynomial (cancellation column; deferred to release 0.4). |
| `point` | Exact rational evaluation point $p \in \mathbb{Q}$. |
| `exact result or OutsideDomain` | Exact rational value at $p$ (336 rows) or `OutsideDomain` when $p$ hits a pole or removable hole (240 rows). |

`tests/partial_fractions.rs` rejects a file whose first line is not the header
row, any comment or empty line after it, or any row without five columns,
verifies the exact SHA-256 of the 576 data rows, and checks all 576 evaluation
rows via `RationalFunction::from_term` and `RationalFunction::evaluate`.

### `complex_roots.tsv`

Line 1 retains the source's single neutral leading comment line verbatim:

```text
# seed=212146176; independent exact product construction
```

Each of the 32 following lines has two tab-separated columns:

| Column | Meaning |
| --- | --- |
| 1 (`polynomial`) | An expanded univariate polynomial in $x$ over $\mathbb{Q}$ in the syntax of the parser (degrees $4$ through $8$). |
| 2 (`roots`) | Semicolon-separated root records `re,im_sq,im_sign,mult`, representing the root $\mathrm{re} + \mathrm{im\_sign}\cdot\sqrt{\mathrm{im\_sq}}\cdot i$ of positive multiplicity `mult` (`im_sq = 0, im_sign = 0` for real roots; `im_sq > 0, im_sign in {-1, 1}` for non-real roots). |

`tests/complex_algebraic.rs` verifies line 1 verbatim, the exact byte length
(`4,318` bytes), all `32` two-column data rows, and checks every row's isolated
complex roots, canonical `(Re, Im)` ordering, pairwise disjoint rectangles,
exact real and imaginary parts, and multiplicities.

### `real_relations.tsv`

Line 1 retains the source's single neutral leading comment line verbatim:

```text
# seed=212145664; id	source	operator	solutions	domain
```

Each of the 288 following lines has five tab-separated columns:

| Column | Meaning |
| --- | --- |
| `id` | Expression identifier (`0` through `47`, six rows per expression). |
| `source` | Univariate rational expression in $x$ over $\mathbb{Q}$ in the syntax of the parser (including repeated factors, poles, and removable holes). |
| `operator` | Comparison operator (`<`, `<=`, `>`, `>=`, `==`, or `!=`; `48` rows each). |
| `solutions` | Expected real solution set of `source operator 0`, in interval notation (`(-inf, inf)`, `empty set`, `[a, b]`, `(a, b)`, `... union ...`). |
| `domain` | Expected real domain set excluding all poles and removable holes of `source`, in the same interval notation. |

`tests/real_sets.rs` checks the exact SHA-256 of the file, verifies line 1
verbatim, rejects any other comment or empty line or any row without five
columns, and checks all `288` rows via `kalyx::real_sets::solve_condition`.

### `environment.tsv`

Line 1 retains the source's single neutral leading comment line verbatim:

```text
# action	name	source	result	version; independent Fraction state model; seed 0xCA53105
```

Each of the 320 following lines is one step in five tab-separated columns:

| Column | Meaning |
| --- | --- |
| `action` | `define` binds a name (179 rows), `define_error` is an assignment that fails (37), `eval` evaluates an expression (45), `query` reads a name (27), `remove` removes a name (24) and `clear` removes every name (8). |
| `name` | The name of the step; one of no meaning for `eval` and `clear`. |
| `source` | The expression of `define`, `define_error` and `eval` over rational numbers and the names bound so far. |
| `result` | The value, the kind of the error, `true` or `false` of a removal, or the number of names that a clearing removed. |
| `version` | The version of the session after the step in the earlier implementation, where a removal or a clearing of nothing did not count. |

kalyx commits every removal and clearing, also one of nothing, so the test adds
to the version of a row the number of such rows up to it, 6 in the whole file:
the last row has the version 205 here and 211 in kalyx.

### `stored_names_regression.tsv`

```text
row	place	operand	case	operation	variable	input	operands	work	line
```

| Column | Content |
| --- | --- |
| `row` | The number of the row, from 1 to 237. |
| `place` | The number of the place, from 1 to 75: an operation and one of its operands. |
| `operand` | The operand of the place: `input` or the name of a role. |
| `case` | What stands there: `valid` is a text that the place reads (75 rows), `name` the name `stored` (75) and `broken` a text that the place does not read and that is no name (75); `true` and `false` are the truth values where a condition stands (5 each), and `generator` is the generator `a` of the field as its element (2). In a `binding`, the operand is what follows the `=`. |
| `operation`, `variable`, `input` | These fields of the request. |
| `operands` | The operand table of the request as [line mode](../../docs/components/cli/contract.md) writes it, `role=text` with `;` between two entries; empty without operands. |
| `work` | The work units that `kalyx::execute` charges for the request under the default limits. |
| `line` | The whole [output line](../../docs/semantics.md#output-lines) without its line feed, with the two characters `\t` for each tab. No line of the file has another backslash. |

A session that holds nothing gives the same lines and charges one unit more, for
the check of its version. The constant `LOOKED_UP` in `tests/session.rs` names
the places where it looks a name up instead of reading it as a text.

### `domain_conditions.tsv`

```text
case	stored	operation	variable	input	operands	answer	values
```

| Column | Content |
| --- | --- |
| `case` | A unique name of the row: what it is about and a number. `defined` (75 rows) and `no value` (22) are parts without a value inside `defined` and outside it, `bound symbol` (16) facts of the scope about a symbol that a call binds, `condition` (7) conditions without a truth value at some points, `bound value` (19) values with a pole that `f-subs` and `subs` bind, `question` (31) conditions of `f-ask`, `series` (24) and `unevaluated` (11) those of `f-series` with and without coefficients, `coefficient` (11) those of `series-coeff` and, in the last row, that of a stored value that cancels, and `out of reach` (65) a `piecewise` with a branch that has no value after the substitution, in the first operand of a `substitute` or a `derivative`, beside a condition that still holds another `piecewise` inside such a call or `defined`, and at other places, where the request fails. In 17 rows a session has the name of the value that leaves the part without one, and the request fails as the text with this value does; the last 14 rows have the same parts and values, in a `binding` of the request or in a stored result of `f-subs` or `subs`, which have an answer. |
| `stored` | What a session stores before the request: a name and the request that gives its value, as `name\|operation\|variable\|input` and a further `\|role=text` for each operand. `-` in the 237 rows that need no session. |
| `operation`, `variable`, `input` | These fields of the request; `-` for a `variable` that is empty. |
| `operands` | The operand table of the request, `role=text` with ` ; ` between two entries; `-` without operands. |
| `answer` | What the [output line](../../docs/semantics.md#output-lines) says of the result, with ` \| ` between the parts: for an `answer` line the kind, the text, the condition and the assumptions; for a `value` line `term` and the text; for an error `error` and its kind. |
| `values` | Points and the value of the answer there, with `; ` between two of them. A point gives the symbols their values, as in `x = 2,y = 1: 4`, and is empty where the answer has the same value everywhere. `none` says that the answer has no value there: the condition is not true, or the text has no value. `-` in the 148 rows without points. |

The test rejects another header row and a row without exactly eight columns.

### `f_diff_conditions.tsv`

The columns are those of [`domain_conditions.tsv`](#domain_conditionstsv).

| Column | Content |
| --- | --- |
| `case` | What the row is about and a number: `found` (5 rows) are requests as a random comparison found them and `found, shorter` (4) the same in short; `false operand`, `not` and `closed intervals` (2 each) are other conditions; `real variable` (3), `second derivative` (3) and `third derivative` (1) have another `scope` or `order`; in `nonreal parameter` (3) and `nonreal operand` (1) an order has an operand that is not real; `predicate` (2) and `call` (1) are other operands without a value; `nested branch`, `nested condition` and `factor` (1 each) are places of the `piecewise`; `end of a domain` (3) jump where the domain of an `asin` or an `acos` ends; the answers of `unchanged` (2) are those of release 0.2. |
| `stored` | `-`: no row needs a session. |
| `values` | The derivative at each point, of the order that the row asks for, or `none` where the input has none. |

### `names_in_calls.tsv`

```text
case	stored	operation	variable	input	operands	written	answer	values
```

The columns are those of `domain_conditions.tsv`, with these differences:

| Column | Content |
| --- | --- |
| `case` | A unique name of the row: what it is about and a number. `kind` (77 rows) are the kinds of values that an operand takes, `refused` (151) those that it does not take, `no value` (40) values that leave a part without one, `order` (62) and `exponent` (8) names in an order of a `derivative` and in an exponent or the index of a root, `symbol` (20) variables that are a symbol or the name of a value, `pole` (28) poles of a value where it cancels or stands in a branch, `branch` (7) values in a branch that is not selected, and `condition` (17) conditions of stored function values, and one condition that takes much work. |
| `stored` | What a session stores before the request, as in `domain_conditions.tsv`, with ` ; ` between two names. No row has `-`. |
| `written` | The input with the values of the names written out, which means the same without a session, with the further operands that it needs after ` ; `. A name that is a ball stands there as the symbol `ball_n` with a `binding`, since no text writes a ball. The condition of a stored function value is written as a summand `0/b` for its part `b != 0` and `0/piecewise(c, 1, 0)` for another part `c`, or as the cancelled part that it comes from. `-` in 155 rows: a value of the 151 rows of `refused` has no text in an expression, and neither has the list of roots in `no value 37`, `branch 5` and `branch 7`, where the text fails before it comes to the name or does not select its branch; in `condition 16` the request runs out of `max_work`. |
| `answer` | As in `domain_conditions.tsv`; an error also has its span, `11..14` or `-`. |
| `values` | As in `domain_conditions.tsv`. `-` in the 303 rows without points. |

The answer of `written` has the same fields, but for the span of an error, except
in `kind 70` and `symbol 9`. There the condition of the stored function value is
beside the term of the answer, and in the text it is in the term. The test
compares the two at the points of these rows instead.

The test rejects another header row and a row without exactly nine columns.

### `startup_options.tsv`

```text
arguments	limits	nanoseconds
```

| Column | Content |
| --- | --- |
| `arguments` | The arguments before `repl`, each after a `\|`, so that a row can hold an empty one; empty without arguments. |
| `limits` | The limits of every request of the session, all nine as `field=value` with `;` between two, which is also the form in which `kalyx` hands them on; `usage` when the arguments are a usage error (23 rows). |
| `nanoseconds` | The time that a request may take; `-` without a deadline and for a usage error. |

## Sources

The 518 rows of `integer_paths.tsv` come from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/integer_paths.tsv`,
a fixture of the earlier implementation, unchanged and in their order there;
only its comment lines were replaced by the header row. The expected values
were computed by an independent generator with exact integer and rational
arithmetic; the generator is not public.

The 320 rows of `polynomial_algorithms.tsv` come from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/polynomial_algorithms.tsv`,
the 141 rows of `coefficients.tsv` from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/coefficients.tsv`,
the 99 rows of `advanced_algebra.tsv` from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/advanced_algebra.tsv`,
the 96 rows of `multivariate.tsv` from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/multivariate.tsv`,
the 192 rows of `real-roots.tsv` from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/real-roots.tsv`,
the 2 rows of `root-count-work.tsv` from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/root-count-work.tsv`,
the 320 rows of `factorization.tsv` from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/factorization.tsv`,
the 64 rows of `partial_fractions.tsv` from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/partial_fractions.tsv`,
and the 24 rows of `multivariate_factors.tsv` from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/multivariate_factors.tsv`,
fixtures of the earlier implementation, unchanged and in their order there;
only their comment lines were replaced by the header row. The expected
values were computed by an independent generator with exact rational
arithmetic on dense lists of coefficients, from the seed `0xCA53104` for
`polynomial_algorithms.tsv` and seed `212146432` for `multivariate.tsv` and
`multivariate_factors.tsv`;
the generator is not public. The SHA-256 of the
rows below the header row is
`6dbe7e7bba9d5f50795e30d0a797c0f95912da9feed374452f2515eae9d2cafe` for
`polynomial_algorithms.tsv`,
`c8c81ed1e8f902e799ff2ef0a5d98ac95e7255597fbf390038e53cf2e184a479` for
`coefficients.tsv`,
`650d7c9034aa42e89a78617ad7728ee2ef4aed23461406a7968676571368a663` for
`advanced_algebra.tsv`,
`88706f68c95c5c86406dc7a57d97221e7d9e00b684496e3ca10acb1e7bd7000b` for
`multivariate.tsv`,
`64f92144c0ffe2e5b41021e90dc0df27808582473d33fdb7d98f17c457f16be9` for
`real-roots.tsv`,
`3b7ad1e21076e6f3758fd01ccd569baf9dbd6a6fda19c16ce9f2154c6ebf365e` for
`root-count-work.tsv`,
`cb3958f743ff60953743404d90399e6bc3447bcdb2b1df581e427219a101e031` for
`factorization.tsv`,
`3a0080c198bff8d2220f8ebba7907fe2dc26fcd665c0b660791cbeae54c9ca87` for
`partial_fractions.tsv`, and
`f52ef0f6b631f64273a5040d5b90d837e8089fafaf8ddbe396786c59a015361e` for
`multivariate_factors.tsv`, the same as that of the rows below the comment lines
of the source files. The SHA-256 of the source file
`fixtures/advanced_algebra.tsv` in `cas-project` is
`2a1c568c22f662d16ed73b0182c7c279dd52a014209818c8281e2914bd83a9bb`,
that of `fixtures/multivariate.tsv` is
`3e7b5e2b13f36ffd85a1423c31859f1ca621147f70f18c1d44e48f470ae99db5`,
that of `fixtures/real-roots.tsv` is
`a3fdbf8a0e094ea6d91891f14c98eb0baefa1180ee85386273fe7dec1eeda93c`,
that of `fixtures/root-count-work.tsv` is
`0ebe788e073bf5392de15969fbbff876910ad9fd6dab755ff1101df5a8079d1b`,
that of `fixtures/factorization.tsv` is
`d863f82cc1fe42d39217ce913819b535a91d6782b9402a14a0c87b175a63c311`,
that of `fixtures/partial_fractions.tsv` is
`b891a7fd1d8c964de8fa7c4c09c1ac6c1a03e11a03af8d473e9aaff5593ba5df`, and
that of `fixtures/multivariate_factors.tsv` is
`ea27fdcbf294ee324a802936d8845d9975567a0539922fbedd707c4f3d2dd995`.

Six further fixtures are copied byte for byte without modification (zero frozen
Rust source files were ported for symbolic/rational differentiation, real
algebraic numbers, complex algebraic numbers, real sets and inequalities, or
sessions):

- `functions.tsv` (96 data rows below its `source\torder\tderivative_at_zero`
  header row) is a byte-for-byte copy of
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/functions.tsv`
  with exact file SHA-256
  `9ad46d7f527259e6d23b71135f358e8d07c7167263d8ba6b3cefcad3c81ec50e`.
- `calculus_rational.tsv` (320 data rows below its single neutral leading
  comment line `# Exact calculus oracle; seed=212145152; cases=320`, kept
  verbatim) is a byte-for-byte copy of
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/calculus_rational.tsv`
  with exact file SHA-256
  `7355e65c305289f9d7710c0d01f62b6c36aab8e9fbcabd06fed15b9d5efed6ed`.
- `real_algebraic.tsv` (128 data rows below its single neutral leading comment
  line `# seed=212145920; radicand	a	b	op	c	d	constant	radical_coefficient`,
  kept verbatim) is a byte-for-byte copy of
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/real_algebraic.tsv`
  with exact file SHA-256
  `e42d395eb058123cb934a3e2989475ab4aff3e41dea91e3da889cc2d1a4e9ab3` (128 data
  rows SHA-256 `7080321936d1c8fc95c216a507eb55f2bc94b30e0566383525fe29cf28cfd1fa`).
- `complex_roots.tsv` (32 data rows below its single neutral leading comment
  line `# seed=212146176; independent exact product construction`, kept
  verbatim) is a byte-for-byte copy of
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/complex_roots.tsv`
  with exact file SHA-256
  `b96130bfeb209977dd29583bb06084edfa4456c9d13418790a2dc13439d305bf` (32 data
  rows SHA-256 `ab232aa338a2026ef7d29671f6b4f783962f85175072e83fff64944789974203`).
- `real_relations.tsv` (288 data rows below its single neutral leading comment
  line `# seed=212145664; id	source	operator	solutions	domain`, kept
  verbatim) is a byte-for-byte copy of
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/real_relations.tsv`
  with exact file SHA-256
  `7fee3267ee0923742644e53a4efa6cf2de8ef180872ef3b296c1aa732f1102ac` (288 data
  rows SHA-256 `f3e146bede8caba7936bf36140505b3bb63bd7961891b6f60ec08ca36ab8b7c2`).
- `environment.tsv` (320 data rows below its single neutral leading comment
  line, kept verbatim) is a byte-for-byte copy of
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/environment.tsv`
  with exact file SHA-256
  `6916bb2a37ccaf05f7eea9fe3727273bf0b09de2dcd1b613645b394a4d407acd` (320 data
  rows SHA-256 `febeb1040efa0c71eae1b4578941c41b21d45473c986373c6e1f9a4c41da2f87`).
  Its answers come from an independent model of the session over exact
  fractions; the generator is not public.

Two further fixtures are ported with neutral plain TSV headers replacing their
generator comment lines while keeping every data row byte for byte identical:

- `symbolic.tsv` (320 data rows below `source\tx\ty\tz\texact result`) comes
  from `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/symbolic.tsv`
  (source file SHA-256
  `c0e16efce5c8a8447c3d0c22d7cf1e95fc633c197c0ff1aa0232c134e4d3d0e5`; 320 data
  rows SHA-256
  `93c55bb1c8b0007bfe26d2e771cc32d584d8e8853600556f18b936b579d8f405`).
- `rational_functions.tsv` (576 data rows below
  `source\tnumerator\tmonic denominator\tpoint\texact result or OutsideDomain`)
  comes from
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/rational_functions.tsv`
  (source file SHA-256
  `9e343fc1ed59348bd7d0ec764c9803fd8c259d042bedae992d6beadbacf60cbb`; 576 data
  rows SHA-256
  `6fd16068a1cef49619334362c1aaf6a4035d4e02aae9a255abf6126de963440f`).

Six binary64 scalar fixtures (1,053 total data rows, replayed bit-exact on host
by `tests/binary64.rs` and the unit tests under `src/binary64/`, with fixed
column schemas documented in
[the binary64 contract](../../docs/components/binary64/contract.md#scalar-fixture-tsv-column-format))
keep every data row byte for byte identical to their source under `#`-prefixed
provenance comment headers:

- `binary64-circular-tiny.tsv` (40 data rows, 7 columns; MPFR 4.2.2 256-bit
  directed dyadic bounds) from
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/binary64-circular-tiny.tsv`
  (source SHA-256
  `1c89e849c24ea53e4756dd9ec98f65aec78c2b46dcd7a5b892af86577ef78ff2`; 40 data
  rows SHA-256
  `33ff0d0b86d2f78e2f1b72a6b39b79692ab67139485cd2ddad4ad39a1aaeab55`).
- `binary64-circular.tsv` (231 data rows, 10 columns; fixed operation sequence
  plus MPFR 4.2.2 directed binary64 bounds) from
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/binary64-circular.tsv`
  (source SHA-256
  `c02fd0f306a672f242e38ee564452b5b9941a54f900aa18e90423d749392fec9`; 231 data
  rows SHA-256
  `75db15aa6046d421bd97385b8cae3baff394ec8a723700c96b0e1ad5011058f2`).
- `binary64-elementary.tsv` (28 data rows, 5 columns; MPFR 4.2.2 256-bit
  directed enclosures plus binary64 step-by-step trace) from
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/binary64-elementary.tsv`
  (source SHA-256
  `8261dc90265ab0263434afe571d933a6aff590fe217ae7fd093aee944fb1d8fb`; 28 data
  rows SHA-256
  `3a3520f7a93359f1e30996006815bf0e0e020439d45a776c8b7c44a74c33a85a`).
- `binary64-exp-log.tsv` (370 data rows, 3 columns; independent exact-rational
  nearest-even evaluation) from
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/binary64-exp-log.tsv`
  (source SHA-256
  `4709a670755bba2ce01cadf948d2b69683ec5ebb61da098bbf51058b87f2a098`; 370 data
  rows SHA-256
  `732c09839d8b42da8ec05844c6163293516fe876537fb89a962d1c2ed2c4dbb7`).
- `binary64-inverse-trig.tsv` (184 data rows, 3 columns; independent
  exact-rational nearest-even evaluation) from
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/binary64-inverse-trig.tsv`
  (source SHA-256
  `efb7c508375e88cb2711ae8f9f731ae00aac61751f6f763e5b0ecab9bd1eb291`; 184 data
  rows SHA-256
  `9f5e37cc713485d8baf9088d15817cae6b0cdaae688cb64333dd0a3a6393e9b8`).
- `binary64-principal-root.tsv` (200 data rows, 5 columns; fixed operation
  sequence plus MPFR 4.2.2 256-bit directed root bounds) from
  `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:fixtures/binary64-principal-root.tsv`
  (source SHA-256
  `92d457ea572af1d219d588d1e4e035d2bca5cec9bc2036229cb3d26880558b41`; 200 data
  rows SHA-256
  `53ed2d8e93fbb82a55a0d1ae4887f58ce90df6ed15ce7c3ec3ebb4bc433b1ee7`).

Three offline numerical elementary-kernel reference fixtures (360 total data
rows, verified in pure `Rational` arithmetic with zero floating point at
`bits = 128` and `bits = 160` by `tests/numerical.rs`, with schemas documented
in [the numerical contract](../../docs/components/numerical/contract.md#offline-reference-fixtures-and-license-disposition)):

- `mpmath-elementary.tsv` (220 data rows, 10 columns, 4 `#`-prefixed metadata
  header lines; `mpmath==1.3.0` BSD-3-Clause offline generation at `mp.dps=80`
  with 50-significant-digit outward decimal brackets covering all 11 real
  functions, `pi`, all 10 complex kernels, and 7 boundary rows).
- `mpmath-registry-random.tsv` (110 data rows, 10 columns, 4 `#`-prefixed
  metadata header lines; `mpmath==1.3.0` BSD-3-Clause deterministic
  SplitMix64-seeded offline generation at `mp.dps=80` with 50-significant-digit
  outward decimal brackets, 10 points for each of the 11 registered functions).
- `dlmf-elementary.tsv` (30 data rows, 8 columns, 4 `#`-prefixed metadata
  header lines; NIST DLMF public-domain constants and special values under
  17 U.S.C. Section 105 with per-row `dlmf_citation` and 45-significant-digit
  outward decimal brackets).

The 237 rows of `stored_names_regression.tsv` come from no other
implementation: kalyx wrote them at the commit
`61166b746ec2bd4e2db6220ae6c9215b840f1f57`, where a name in an operand could
only stand for a stored expression. The SHA-256 of the file is
`fadf57b7d3ae1f7a88b714bfdf7ae795a26d74b4f6edf86a3a13ea1045fd4b5c`.
The test `write_the_regression_fixture` in `tests/session.rs`, which is ignored
unless it is asked for, writes the rows again to the file that the environment
variable `REGRESSION_FIXTURE` names, or to the temporary directory of the build
without one:

```sh
REGRESSION_FIXTURE=target/stored_names_regression.tsv \
  cargo test --test session write_the_regression_fixture -- --ignored --exact
```

The file has the messages of the errors for this comparison only. The test that
always runs leaves them out, so a new wording of a message needs no new fixture.

The 281 rows of `domain_conditions.tsv` come from no other implementation
either. The requests are examples that were written after the rules of the
[contract of function values](../../docs/components/functions/contract.md) and
of the [session contract](../../docs/components/session/contract.md). The column
`values` was derived by hand from these rules, and not from an answer of kalyx.
kalyx wrote the column `answer`. When it was written, a separate program that
shares no code with kalyx evaluated the condition and the text of each answer at
each point of `values`, with exact numbers or, where a logarithm or an
exponential is a value, with 50 digits, and found the derived value. For the 111
points that `approx` does not decide this is the only check of the value: it
evaluates no `substitute` and no `derivative`, and it cannot tell that
`log(4) - 2*log(2)` is 0. The answers of the rows without points are compared as
text only. The SHA-256 of the file is `08f5f2dd513fce10cc15ff91e34902bf8f5bb7e338073e1970251481f31b89f4`.

The 410 rows of `names_in_calls.tsv` come from no other implementation either.
The requests are examples that were written after the rules of the
[session contract](../../docs/components/session/contract.md#bound-names-in-operands).
A script that shares no code with kalyx wrote the column `written` after these
rules, and 48 of the texts were written by hand. kalyx wrote the column
`answer`. The column `values` was derived from the texts and not from an answer
of kalyx, and the separate program that is named above found the derived value at
each of the 155 points. For the 67 points that `approx` does not decide this is
the only check of the value. The SHA-256 of the file is
`7d9e8ceb7a3e22ac9309b3582c83cd2c2735792a280305b66175d13dc30dc2f0`.

The 37 rows of `f_diff_conditions.tsv` come from no other implementation either.
The derivatives in the column `values` were computed by two programs that share
no code with kalyx or with each other, from the text of the input and with exact
numbers: at the point and on both sides of it. kalyx wrote the column `answer`,
and the same two programs found that each condition holds exactly where the
input has the derivative, and that the text then has its value. The values of
the rows `end of a domain` were derived by hand, and a third program, which
computes with 420 digits, found the same of their answers. The text of 35
answers holds a formal `derivative`, which `approx` does not evaluate, so no
test of this repository checks the value. The SHA-256 of the file is
`948e377eceb6ab03b06b7b36c993e1410bc93356b498f0ed2f79f64eb5d7d0bd`.
