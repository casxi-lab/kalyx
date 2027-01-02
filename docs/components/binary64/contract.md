# Binary64 scalars

This contract states the data representation, arithmetic rules, error-free
transformations, directed-rounding helpers, positive finite normalization,
controlled floating-point guardrails, and extractability boundary for the
binary64 scalar path (`src/binary64.rs` and `src/binary64/`). The
[architecture](../../architecture.md#components) places binary64 scalars among
the release 0.3 foundations, the
[shared result types contract](../shared-results/contract.md) defines the
single crate-root `Guarantee` enumeration, the
[numerical kernel contract](../numerical/contract.md) states the exact-rational
enclosure path, and [AGENTS](../../../AGENTS.md) and
[CONTRIBUTING](../../../CONTRIBUTING.md#guard) state the repository-wide rules
and checks.

**Status.** Public library module (`pub mod binary64;`, release 0.3 scalar
interface) shipping IEEE 754 bit-pattern data and integer bit operations
(`src/binary64.rs`), the sole `f64` primitive module
(`src/binary64/primitive.rs`), error-free transformations
(`src/binary64/error_free.rs`), directed-rounding helpers
(`src/binary64/directed.rs`), positive finite normalization
(`src/binary64/normalize.rs`), outward-rounded intervals
(`src/binary64/interval.rs`), standard double-double arithmetic
(`src/binary64/double_double.rs`), reproducible scalar elementary functions
(`src/binary64/elementary.rs` and `src/binary64/elementary/`), explicit
exact-rational conversions (`src/binary64/conversion.rs`), the six scalar
fixture files (`1,053` data rows in `tests/fixtures/`), the exact-rational
oracle in `src/test_support/binary64.rs`, unit/property tests across
`src/binary64/`, and public integration tests in `tests/binary64.rs`. The
component as a whole is at tier A1 (tested with a written contract). Only these
53 functions are at tier A3 (implementation proved), under five formal targets
of `verification/targets.json`: `two_sum`, `two_product`, `Binary64::from_bits`,
`Binary64::to_bits`, `classify`, `abs`, `less_or_equal`, `equal` and `identical`
under `binary64-eft`; `normalize_positive` under
`binary64-positive-normalization`; the 16 functions under `binary64-directed`
and the 16 under `binary64-interval` that
[two tables](#refinement-targets-for-directed-rounding-and-intervals) list; and
the 11 functions under `binary64-double-double` that
[another table](#refinement-target-for-double-double-arithmetic) lists.
Where one of them reaches a function that the extraction leaves without a body,
what is proved of it rests on the behaviour of that function, which is
[assumed, not proved](#formal-primitive-assumptions-and-ieee-754-fault-coverage):
for `two_sum` and `two_product`, that of the primitives that they call (`add`
and `sub`, `mul` and `fma`); for the directed `add`, `sub`, `mul`, `div` and
`sqrt`, that of the six private functions through which they reach the
primitives and `two_sum`; for `product`, `new`, `add`, `subtract`, `multiply`,
`reciprocal`, `divide` and `sqrt` of the intervals, that of the directed helpers
and of `text`; and for `normalize`, `nonfinite_input`, `from_binary64`,
`from_parts`, `add`, `subtract` and `multiply` of the double-double numbers,
that of the six private functions through which they reach the primitives,
`two_sum`, `two_product` and `String::from`. `binary64-interval` assumes of the
helpers what `binary64-directed` proves, under its own premises, of its own
translation, and `binary64-double-double` assumes of the private functions that
call `two_sum` and `two_product` what `binary64-eft` proves of these two, under
its own premises, of its own translation. No Lean theorem joins the translations
of two targets; that their texts agree is checked by review.
All reproducibility and fixture replay assertions established by this contract
claim **host bit-exactness only**; target device verdicts are deferred to
downstream system verification.

## Terms

- The **format** is IEEE 754 binary64: precision $p = 53$, normal exponents
  from $e_{\min} = -1022$ to $e_{\max} = 1023$. The quantum exponents are
  $q_{\min} = e_{\min} - p + 1 = -1074$, the exponent of the smallest positive
  subnormal value $2^{-1074}$, and $q_{\max} = e_{\max} - p + 1 = 971$.
- A **representable value** is a real $m \cdot 2^q$ with an integer $m$,
  $\lvert m \rvert \le 2^{53} - 1$, and $q_{\min} \le q \le q_{\max}$. The
  largest finite value is
  $\mathit{maxFinite} = (2^{53} - 1) \cdot 2^{971}$, and the **overflow
  threshold** is $\mathit{maxFinite} + 2^{e_{\max} - p} = (2^{53} - 1/2) \cdot 2^{971}$.
- A **datum** is one of: a signed zero ($+0$ or $-0$), a finite nonzero
  representable value, a signed infinity ($+\infty$ or $-\infty$), or NaN. A
  datum is **finite** when it is a zero or a finite nonzero value.
- $\mathop{\mathrm{RN}}$, $\mathop{\mathrm{RD}}$, and $\mathop{\mathrm{RU}}$
  denote rounding to nearest with ties to even, rounding toward $-\infty$, and
  rounding toward $+\infty$: $\mathop{\mathrm{RN}}(x)$ returns the nearest
  representable value (ties to even significand) or an infinity of the sign of
  $x$ at or above the overflow threshold; $\mathop{\mathrm{RD}}(x)$ returns the
  largest representable value at most $x$ (or $-\infty$ below
  $-\mathit{maxFinite}$); $\mathop{\mathrm{RU}}(x)$ returns the smallest
  representable value at least $x$ (or $+\infty$ above $\mathit{maxFinite}$). A
  nonzero real that rounds to zero produces the zero of its own sign.
- The **unit in the last place** of a real $x \ne 0$ is
  $\mathop{\mathrm{ulp}}(x) = 2^{\max(\lfloor \log_2 \lvert x \rvert \rfloor, e_{\min}) - p + 1}$,
  and $\mathop{\mathrm{ulp}}(0) = 2^{q_{\min}}$.
- $\mathop{\mathrm{pred}}(d)$ and $\mathop{\mathrm{succ}}(d)$ are the
  predecessor and successor of a non-NaN datum $d$: the greatest datum below
  $d$ and the least datum above $d$. Both zeros have neighbours $\pm 2^{-1074}$;
  $\mathop{\mathrm{succ}}(\mathit{maxFinite}) = +\infty$,
  $\mathop{\mathrm{pred}}(-\mathit{maxFinite}) = -\infty$, and each infinity
  is its own neighbour in its direction.
- The **primitive module** is `src/binary64/primitive.rs`, the sole non-test
  module in the library permitted to perform `f64` arithmetic.

## Format, representation, and identity

These rules cover **FP-R01** (format, bit patterns, classification, comparisons,
and value identity).

- **Binary64 only.** The path computes with IEEE 754 binary64 only. Binary32,
  extended precision, and decimal floating-point formats are not used.
- **Bit-pattern representation.** A datum is held in a public `Copy`
  struct `Binary64` with one private `u64` field (`bits`): sign in bit 63,
  11-bit exponent field in bits 52..62, and 52-bit fraction field in bits
  0..51. `Binary64` derives neither `PartialEq` nor `PartialOrd`, because raw
  bit equality is neither numerical equality (`-0 == +0`) nor value identity
  (all NaNs identical). `Debug` formats the pattern as 16 lowercase hexadecimal
  digits; the path performs no decimal float text parsing or formatting.
- **Signed zeros and gradual underflow.** $+0$ (`0x0000_0000_0000_0000`) and
  $-0$ (`0x8000_0000_0000_0000`) are distinct data with numerical value $0$.
  Subnormal values are ordinary data; underflow is gradual and no subnormal
  input or result is flushed to zero.
- **NaN class only.** The path distinguishes only whether a datum is NaN.
  `sign_bit`, `negate` and `abs` act on the sign bit of a NaN as on that of any
  other pattern, and the directed `div` and `sqrt` read it on the way to a pair
  of NaNs; no function interprets the payload bits. Apart from the answer of
  `sign_bit` and from the bits of a NaN that is returned or shown, no result of a
  public function depends on the sign or the payload of a NaN, and a NaN returned
  by a scalar operation may carry any NaN bit pattern.
- **Integer bit operations.** `classify` (`Binary64Class`), `sign_bit`,
  `is_nan`, `is_infinite`, `is_finite`, `is_zero`, `negate`, `abs`, `next_up`,
  `next_down`, `less`, `less_or_equal`, `equal`, and `identical` are pure
  integer operations on `u64` bit patterns in `src/binary64.rs`:
  - `negate` flips bit 63 and `abs` clears bit 63 for every datum, NaN
    included.
  - `less`, `less_or_equal`, and `equal` implement IEEE 754 numerical ordering
    (`-0 == +0`, every comparison with NaN is `false`) via sign and 63-bit
    magnitude comparisons, never `f64` comparison operators or `f64::min`/`max`.
  - `identical` checks bit-pattern equality with every NaN identical to every
    other NaN and $+0$ distinct from $-0$.
- **Type separation and single `Guarantee` definition.** Exact algebraic and
  controlled-precision paths remain the default and never depend on `binary64`.
  No implicit conversion (`From`, `Into`, `TryFrom`, `Deref`, or `as`) connects
  `Binary64` to `Rational`, `RealBall`, or `ComplexBall`, and `RealBall` has no
  `from_f64` constructor using `BigRational::from_float`. The public `Guarantee`
  enumeration is defined once at the crate root in `src/shared.rs`
  ([shared result types](../shared-results/contract.md)) and is not duplicated
  in `src/binary64/`.

## Primitive arithmetic and special values

These rules cover **FP-R02** (rounding to nearest with ties to even),
**FP-R04** (single rounding and primitive operations), and **FP-R05** (IEEE 754
special values and public-boundary separation).

- **Sole `f64` module.** `src/binary64/primitive.rs` exposes exactly the
  bit-pattern conversions `from_f64` / `to_f64` and the six correctly rounded
  hardware operations `add`, `sub`, `mul`, `div`, `sqrt`, and `fma`, taking and
  returning `Binary64` values with no request context.
- **Single rounding and fixed environment.** Each primitive returns
  $\mathop{\mathrm{RN}}$ of its exact mathematical result in the default
  floating-point environment (round-to-nearest with ties to even, gradual
  underflow, traps disabled). No code reads or writes the hardware rounding
  mode or exception flags. Subtraction of $b$ agrees with addition of $-b$ on
  all non-NaN results.
- **No contraction and fixed evaluation order.** A separate product and sum
  perform two roundings; `primitive::fma` is invoked only where an algorithm
  calls it explicitly. Evaluation order follows source order without
  reassociation or fast-math relaxation.
- **Special values.** Inside the scalar path, NaN propagates through every
  operation; invalid operations ($\infty - \infty$, $0 \cdot \infty$, $0 / 0$,
  $\infty / \infty$, $\sqrt{x}$ for $x < 0$ or $-\infty$, and invalid FMA
  combinations) return NaN; finite nonzero $x / 0$ returns $\pm\infty$ and
  finite $x / \pm\infty$ returns $\pm 0$ by the product sign rule;
  $(-0) + (-0) = -0$ while every other exact zero sum or difference is $+0$;
  $\sqrt{\pm 0} = \pm 0$; overflow produces $\pm\infty$ and underflow to zero
  preserves the exact sign. At public scalar boundaries (`evaluate_finite`,
  `evaluate_root_finite`, `DoubleDouble::from_binary64`,
  `DoubleDouble::from_parts`, and `conversion::to_rational`), non-finite inputs
  are rejected with `FaultKind::OutsideDomain` and non-finite results from
  finite inputs are reported as a result state (`ScalarStatus::NonFinite` or
  `Option::None`) without storing or returning non-finite data.
  `Binary64Interval::new` is not such a boundary: it rejects NaN, but an
  infinity that points outward is an unbounded side
  ([intervals](#outward-rounded-intervals)).
- **Uniform 64-bit compilation and hardware verification.** All modules of
  `src/binary64/` compile uniformly across 64-bit targets without
  `target_arch` or `target_feature` `cfg` gates. Hardware lowering of
  `f64::mul_add` to `fmadd` / `vfmadd*sd` and `f64::sqrt` to `fsqrt` / `sqrtsd`
  (with zero `libm` or library `fma` references) is enforced mechanically on
  supported 64-bit targets (AArch64 and x86-64 with the FMA target feature) by
  the `kalyx-symbols` step below.

## Error-free transformations

These rules cover **FP-R07** (`src/binary64/error_free.rs`). Both
transformations are total, take two `Binary64` operands by value with no
request context, and propagate NaN and infinities as data.

- **`two_sum(a, b) -> (s, e)`.** Computes exactly six roundings to nearest in
  this fixed order (never the variant that forms $a'$ from $s - b$ first):

  ```math
  \begin{aligned}
  s &= \mathop{\mathrm{RN}}(a + b), & b' &= \mathop{\mathrm{RN}}(s - a), & a' &= \mathop{\mathrm{RN}}(s - b'),\\
  e &= \mathop{\mathrm{RN}}\bigl(\mathop{\mathrm{RN}}(a - a') + \mathop{\mathrm{RN}}(b - b')\bigr).
  \end{aligned}
  ```

  When $s$ and $e$ are finite, $s + e = a + b$ exactly; when $a + b$ is
  representable, $e = +0$ (including two negative zeros). When $s$ overflows or
  an operand is non-finite, $e$ is NaN; near the overflow threshold, $e$ may
  also be NaN for a finite $s$ when $s - a$ overflows (for example,
  $a = -3 \cdot 2^{970}$ and $b = \mathit{maxFinite}$).
- **`two_product(a, b) -> (s, e)`.** Computes $s = \mathop{\mathrm{RN}}(a b)$
  and $e = \mathop{\mathrm{fma}}(a, b, -s)$. When $s$ and $e$ are finite and
  $\lvert a b \rvert \ge 2^{e_{\min} + p} = 2^{-969}$, $s + e = a b$ exactly,
  and when $a b$ is representable, $e$ is a zero. Below $2^{-969}$, $e$ is
  $\mathop{\mathrm{RN}}(a b - s)$ with the exact sign of the residual (possibly
  $-0$ or $+0$). When finite operands overflow to $\pm\infty$, $e$ is the
  infinity of the opposite sign; otherwise a non-finite $s$ gives NaN for $e$.

## Directed rounding and neighbours

These rules cover **FP-R03** (`next_up` and `next_down` in `src/binary64.rs`,
and `directed::{add, sub, mul, div, sqrt}` in `src/binary64/directed.rs`).

- **Neighbours.** `next_up` and `next_down` step the `u64` bit pattern by one
  for nonzero finite values (`next_up` away from zero for a clear sign bit and
  toward zero for a set one, `next_down` the other way round), map both zeros to
  $\pm 2^{-1074}$, map $\pm\mathit{maxFinite}$ to $\pm\infty$, keep $\pm\infty$
  fixed in their own direction and map them to $\pm\mathit{maxFinite}$ in the
  other, and return NaN unchanged. A step toward zero that reaches zero gives
  the zero of the sign of the start.
- **Outward rounding without changing rounding mode.** Each helper returns a
  pair $(\ell, h)$ enclosing the exact result using only round-to-nearest
  primitives:
  - `add` and `sub` (`add(a, negate(b))`) use `two_sum`: finite errors move the
    lower endpoint down when `sign_bit(error)` and move the upper endpoint up
    when `!sign_bit(error) && !is_zero(error)`; the non-finite-error corner
    widens one step outward to `(next_down(s), next_up(s))`.
  - `mul`, `div` (after exact sign negation when the divisor is negative), and
    `sqrt` (for nonnegative operands with zero normalized to $+0$) form two
    oppositely oriented FMA residuals and test `sign_bit` on each residual
    rather than comparing with zero, so negative residuals that underflow to
    $-0$ still move the endpoint outward.
  - When finite operands overflow to $+\infty$ or $-\infty$, `overflow` returns
    $(\mathit{maxFinite}, +\infty)$ or $(-\infty, -\mathit{maxFinite})$.
  - When an operand is infinite (excluding invalid combinations, which interval
    callers filter out), the exact result is its own directed rounding and
    `(value, value)` is returned without forming an error term.
- **What the pair is.** Outside the non-finite-error corner of `two_sum` the
  pair is exactly $(\mathop{\mathrm{RD}}, \mathop{\mathrm{RU}})$ of the exact
  result, zeros with their signs included, except that an exact zero sum gives
  the zero of rounding to nearest at both ends. In the corner only
  $\ell \le a + b \le h$ is guaranteed; the corner does not occur when
  $\lvert a \rvert + \lvert b \rvert \le 2^{1022}$. A zero divisor and the square
  root of $-0$ are outside the domain of the helpers.

## Positive finite normalization

These rules cover the positive finite normalization core of **FP-R11**
(`src/binary64/normalize.rs`, `binary64::normalize::normalize_positive`).

- **Domain and postcondition.** For every positive finite datum with bit
  pattern $0 < w < \mathtt{0x7ff0\_0000\_0000\_0000}$ (including all positive
  subnormals), `normalize_positive(value)` returns `(m, e)` such that:
  - `m` has a clear sign bit and exponent field `1023` ($1 \le m < 2$);
  - `-1074 <= e <= 1023`;
  - the exact decoded rational values satisfy $x = m \cdot 2^e$.
- **Bounded loop and module boundary.** Normal inputs return directly without
  looping. Subnormal inputs shift the 52-bit fraction left by one bit and
  decrement `e` starting from `-1022` in a single `while` loop that executes at
  most 52 iterations: each iteration lowers `e` by one, so a subnormal input
  takes exactly `-1022 - e` iterations for the returned `e`, which is at least
  `-1074`. The proved statement `NormalizePositiveRefines` says that the
  function returns for every positive finite datum, with the result of the
  specification and the postcondition above; the number of iterations of the
  code is read off the returned exponent and is not a theorem of its own. The
  proved statement `PositiveNormalization` bounds the shifts of the loop of the
  specification, at least 1 and at most 52 for a subnormal pattern, and no
  registered statement connects them with the iterations of the code.
  Separating `normalize_positive` into `src/binary64/normalize.rs` isolates a
  pure integer proof target with zero floating-point primitives or elementary
  lookup tables.

## Outward-rounded intervals

These rules cover **FP-R08** (`src/binary64/interval.rs`, `Binary64Interval`,
`IntervalOutcome`):

- **Representation invariant.** `Binary64Interval` holds private `(lower, upper)`
  endpoints with neither endpoint NaN, `lower <= upper`, no $+\infty$ lower
  endpoint and no $-\infty$ upper endpoint, and any zero endpoint normalized to
  `+0`. Infinities represent unbounded sides of a real enclosure rather than
  enclosed values. `Binary64Interval::new` checks NaN first (`OutsideDomain`),
  reversed endpoints second (`InvalidInterval`), and inward infinities third
  (`OutsideDomain`).
- **Arithmetic and partial operations.** `negate`, `add`, `subtract`, and
  `multiply` (using sign-partitioned products that map endpoint zero times an
  unbounded side to zero without invoking primitive `0 * inf`) return total
  outward-rounded enclosures built on `directed::{add, sub, mul}`. `is_zero`
  reuses `crate::coefficient::ZeroTest<()>` (`Zero`, `Nonzero`,
  `Undecided(())`). `reciprocal`, `divide` (formed directly via `directed::div`
  rather than via a rounded reciprocal), and `sqrt` separate strict domain
  faults (`DivisionByZero` for point zero, `OutsideDomain` for strictly
  negative intervals) from domain-straddling states (`IntervalOutcome::Undecided`).
  The outcomes are the same for bounded and unbounded operands: a divisor such as
  $[0, +\infty]$ is `Undecided`, and the square root of $[4, +\infty]$ is
  $[2, +\infty]$.
- **Enclosure and endpoints.** For every operation and all enclosed reals the
  exact result lies in the returned interval. The endpoints are
  $\mathop{\mathrm{RD}}$ of the infimum and $\mathop{\mathrm{RU}}$ of the supremum
  of the exact results, an endpoint beyond $\mathit{maxFinite}$ being an
  unbounded side; an endpoint of a sum or a difference that meets the
  non-finite-error corner of `two_sum` may lie one neighbour further out.

## Double-double arithmetic

These rules specify **FP-R09** (`src/binary64/double_double.rs`,
`DoubleDouble`):

- **Algorithms and relative-error bounds.**
  - Addition and subtraction use Joldes-Muller-Popescu (2017) Algorithm 6 with
    relative error bound $\varepsilon_{\mathrm{add}} = 3u^2 + 13u^3$
    ($u = 2^{-53}$).
  - Multiplication uses Joldes-Muller-Popescu (2017) Algorithm 12 /
    Muller-Rideau (2022) Algorithm 8 (FMA-based) with relative error bound
    $\varepsilon_{\mathrm{mul}} = 4u^2$.
- **Normalization obligation (`dd-normalized`).** Every returned `DoubleDouble`
  satisfies standard double-word normalization (`DD.Normalized`:
  $h = \mathop{\mathrm{RN}}(h + \ell)$ with low-part zero canonicalized to
  $+0$), and `negate` preserves normalization. Both the release 0.3 formal
  specification and the `binary64-double-double` A3 refinement target include
  the `dd-normalized` obligation, and the target retains the mutants
  `dd-add-skips-final-normalize` and `dd-multiply-skips-final-normalize`, which
  leave out the last normalization of a sum and of a product.
  Verified by `double_double_outputs_and_negate_satisfy_dd_normalized` in
  `tests/binary64.rs` and `src/binary64/double_double_tests.rs`.
- **Construction and outcomes.** `from_binary64` stores a finite datum, the sign
  of its zero included, with the low part $+0$. `from_parts` returns the
  normalized pair of exactly the sum of two finite parts, or `None` when a
  result of `two_sum` is not finite, which does not happen when the magnitudes of
  the parts total at most $2^{1022}$. `add`, `subtract` and `multiply` return
  `None` exactly when an intermediate result is not finite.
- **Completeness and underflow-domain thresholds.**
  - Completeness threshold: $2^{e_{\max} - 1} = 2^{1022}$. Addition and
    subtraction are guaranteed to return `Some` whenever
    $\lvert a \rvert + \lvert b \rvert \le 2^{1022}$, and multiplication is
    guaranteed to return `Some` whenever $\lvert a b \rvert \le 2^{1022}$.
  - Multiplication relative-error domain: $a b = 0$ or
    $\lvert a b \rvert \ge 2^{e_{\min} + 2p} = 2^{-916}$, explicitly permitting
    gradual underflow of cross terms.
  - Any future algorithm change whose intermediate bounds cannot maintain these
    thresholds requires an explicit scope-change decision to tighten them.
- **Boundary tests.** Verified by
  `double_double_completeness_and_underflow_thresholds_hold_at_2_to_1022_and_2_to_neg_916`
  in `tests/binary64.rs` alongside `src/binary64/double_double_tests.rs`.

## Public scalar boundary and rational conversions

- **Public scalar boundary (`FP-R05`).**
  - Every public scalar entry point checks operand finiteness strictly left to
    right: any NaN or $\pm\infty$ input fails with `FaultKind::OutsideDomain`.
    The constructor of an interval follows its own rule
    ([intervals](#outward-rounded-intervals)).
  - When finite inputs produce a non-finite result, the entry point returns a
    non-exhaustive result state (`Binary64ScalarOutcome::State(ScalarStatus::NonFinite)`)
    or `Option::None` and never leaks a non-finite bit pattern into a stored
    value.
  - The release 0.3 A2 formal specification retains the public-boundary
    names (`Format.publicInput`, `PublicOutcome`, `Format.publicApply`), with
    the statement `PublicScalarBoundary`. Release 0.3 scalar public entries are
    verified at tier A1 by
    `public_scalar_boundary_rejects_non_finite_inputs_and_reports_non_finite_results`
    and `non_finite_values_are_excluded_from_stored_scalar_values` in
    `tests/binary64.rs`. For two of them, `DoubleDouble::from_binary64` and
    `DoubleDouble::from_parts`, the fault `OutsideDomain` for an operand that is
    not finite and the `None` of `from_parts` are also proved at tier A3, under
    the hypotheses that `FromBinary64Refines` and `FromPartsRefines` take
    ([their target](#refinement-target-for-double-double-arithmetic)). Tier A3
    refinement of the rest of the public boundary is assigned to release 0.6
    (alongside binary64 matrix entries).
- **Exact rational conversions (`FP-R10`, `src/binary64/conversion.rs`).**
  - Conversions between `Rational` and `Binary64` use pure integer and
    exact-rational arithmetic with zero platform float parsing or formatting:
    - `to_rational`: exact rational value of a finite `Binary64`, checking
      `max_integer_bits` and charging `Context` before allocation.
    - `from_rational`: outward directed rounding `(RD, RU)` from `Rational` to
      `(Binary64, Binary64)` with zero endpoints normalized to `+0`.
    - `from_rational_nearest`: exact round-to-nearest ties-to-even (`RN`) from
      `Rational` to `Binary64`, covering normal, subnormal, zero-underflow
      (preserving sign of nonzero underflow), and overflow-threshold midpoint
      ties.
  - Verified by `rational_to_binary64_nearest_rejects_ties_to_odd` (covering
    `ties-to-even` positive cases and explicit `ties-to-odd` negative cases),
    `conversion_fixed_seed_1024_round_trip_and_rounding_properties` (1,024
    fixed-seed cases: 512 finite round-trip + 512 rational `(RD, RU)` / `RN`),
    `non_finite_values_are_excluded_from_stored_scalar_values`, and
    `signed_zeros_keep_distinct_bit_patterns_and_equal_numerical_value` in
    `tests/binary64.rs`, together with `src/binary64/conversion_resource_tests.rs`.
  - `src/binary64/conversion.rs` remains at tier A1 in release 0.3 (outside
    the `paths` block below); tier A3 refinement is deferred until a Lean
    library model for `num-rational` is available.
- **Re-evaluating rejection of the three primitive faults when writing rational-to-binary64 conversion.**
  Writing exact rational-to-binary64 rounding (`from_rational` and
  `from_rational_nearest`) confirms the release 0.3 decision on the three
  primitive faults (ties-to-odd rounding, $\infty \cdot 0 = \infty$, and
  $(+0) + (-0) = -0$): `src/binary64/primitive.rs` remains cut during
  extraction and no target registers a mutant there, so all three primitive
  faults remain guarded by the exact-rational oracle tests and explicit negative
  tests in `src/binary64/tests.rs`, while `src/binary64/conversion.rs`
  additionally rejects `ties-to-odd` at tier A1 via
  `rational_to_binary64_nearest_rejects_ties_to_odd` in `tests/binary64.rs`.

## Public library API surface

The release 0.3 binary64 scalar interface (API version `0.3`) exposes a
library-only Rust API of **68 public items** under `kalyx::binary64` (7
modules, 8 types including 4 `#[non_exhaustive]` enums, 30 free functions, and
23 inherent methods; `binary64` registered in `api/root-names.txt` and all 4
public enums registered in `api/public-enums.txt`):

- **Modules (7):** `binary64`, `binary64::error_free`, `binary64::directed`,
  `binary64::interval`, `binary64::double_double`, `binary64::conversion`, and
  `binary64::elementary` (`primitive` and `normalize` stay crate-internal).
- **Available on all 64-bit hosts** (pure integer bit operations, zero
  floating-point arithmetic):
  - `Binary64` (methods: `from_bits`, `to_bits`).
  - `Binary64Class` (`#[non_exhaustive]`: `Zero`, `Subnormal`, `Normal`,
    `Infinite`, `Nan`).
  - `binary64::*` free functions (16): `from_f64`, `to_f64` (re-exported from
    `primitive`), `classify`, `sign_bit`, `is_nan`, `is_infinite`, `is_finite`,
    `is_zero`, `negate`, `abs`, `next_up`, `next_down`, `less`,
    `less_or_equal`, `equal`, `identical`.
- **Available on supported 64-bit floating-point configurations**
  (hardware-verified on AArch64 and x86-64 with FMA under the ISA-independent
  compile configuration; pure-integer `Binary64` and `Binary64Class` remain
  available on all 64-bit hosts):
  - `error_free::*` (2): `two_sum`, `two_product`.
  - `directed::*` (5): `add`, `sub`, `mul`, `div`, `sqrt`.
  - `interval::{Binary64Interval, IntervalOutcome}` (re-exported at
    `binary64::{Binary64Interval, IntervalOutcome}`; `IntervalOutcome` is
    `#[non_exhaustive]`; `Binary64Interval` has 11 public methods: `new`,
    `lower`, `upper`, `is_zero -> crate::coefficient::ZeroTest<()>`, `negate`,
    `add`, `subtract`, `multiply`, `reciprocal`, `divide`, `sqrt`).
  - `double_double::DoubleDouble` (re-exported at `binary64::DoubleDouble`;
    8 public methods: `from_binary64`, `from_parts`, `high`, `low`, `negate`,
    `add`, `subtract`, `multiply`).
  - `conversion::*` (3): `to_rational`, `from_rational`,
    `from_rational_nearest`.
  - `elementary::*` (3 types, 2 methods, 4 free functions):
    `ElementaryEstimate` (private fields with accessors `value`,
    `relative_error_units`), `Binary64ScalarOutcome` (`#[non_exhaustive]`),
    `ScalarStatus` (`#[non_exhaustive]`), and free functions `evaluate`,
    `evaluate_root`, `evaluate_finite`, `evaluate_root_finite`, covering the
    11 reproducible elementary functions (`sin`, `cos`, `tan`, `abs`, `sqrt`,
    `atan`, `exp`, `log`, `asin`, `acos`, `rootn`).
- **Crate-internal `RealBall` bridge methods (excluded from the 68-item public
  API).** Because `crate::numerical::RealBall` is currently crate-internal
  (`pub(crate)`), the three bridge methods `Binary64Interval::from_real_ball`,
  `Binary64Interval::to_real_ball`, and `DoubleDouble::to_real_ball` remain
  `pub(crate)` in `src/binary64/conversion.rs` until the public numerical
  evaluation entry exposes `RealBall` in release 0.3.
- **Excluded from command entry and co-sign surface.** `kalyx::binary64` adds
  zero entries to `OPERATIONS` (unchanged at 65), makes zero changes to
  `Request`, `Outcome`, `serialize`, or the five output line kinds, and does
  not enter the co-signed surface of the
  [command entry contract](../command/contract.md).

## Scalar fixture TSV column format

The six release 0.3 scalar fixture files (`1,053` total data rows under
`tests/fixtures/`, ported from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78`) have their exact
tab-separated column schemas fixed here rather than in the command-entry
co-sign list. `#`-prefixed comment headers record provenance (source path,
MPFR 4.2.2 or exact-rational generation method, and column names). Hexadecimal
bit fields hold 16 lowercase hex digits representing IEEE 754 binary64
patterns; dyadic fields use `v@e` for the signed hexadecimal integer
$v \cdot 2^e$.

| Fixture path | Data rows | Columns | Tab-separated column names | Reference provenance |
| --- | --- | --- | --- | --- |
| `tests/fixtures/binary64-circular-tiny.tsv` | 40 | 7 | `input_hex`, `sin_lo_dyadic`, `sin_hi_dyadic`, `cos_lo_dyadic`, `cos_hi_dyadic`, `tan_lo_dyadic`, `tan_hi_dyadic` | MPFR 4.2.2 256-bit directed dyadic enclosures |
| `tests/fixtures/binary64-circular.tsv` | 231 | 10 | `input_hex`, `seq_sin_hex`, `seq_cos_hex`, `seq_tan_hex`, `mpfr_sin_lo_hex`, `mpfr_sin_hi_hex`, `mpfr_cos_lo_hex`, `mpfr_cos_hi_hex`, `mpfr_tan_lo_hex`, `mpfr_tan_hi_hex` | Fixed operation sequence + MPFR 4.2.2 directed binary64 bounds |
| `tests/fixtures/binary64-elementary.tsv` | 28 | 5 | `input_hex`, `abs_hex`, `sqrt_hex`, `nearest_atan_hex`, `fixed_atan_hex` | MPFR 4.2.2 256-bit directed enclosures + step-by-step binary64 trace |
| `tests/fixtures/binary64-exp-log.tsv` | 370 | 3 | `function` (`exp` or `log`), `input_bits`, `output_bits` | Independent exact-rational nearest-even evaluation |
| `tests/fixtures/binary64-inverse-trig.tsv` | 184 | 3 | `function` (`asin` or `acos`), `input_bits`, `output_bits` | Independent exact-rational nearest-even evaluation |
| `tests/fixtures/binary64-principal-root.tsv` | 200 | 5 | `input_bits`, `degree` (positive decimal integer), `fixed_result_bits`, `ref_lo_bits`, `ref_hi_bits` | Fixed sequence + MPFR 4.2.2 directed 256-bit root bounds |

The remaining eight binary64 matrix and matrix-multiplication reproducibility
fixture files are deferred to release 0.6. Any change to a scalar fixture
column format requires contract review and explicit release-note disclosure.

## Reproducibility and test obligations

- **Test obligation 7 (scalar reproducibility, host bit-exactness only).**
  Every one of the eleven reproducible scalar elementary functions (`sin`,
  `cos`, `tan`, `abs`, `sqrt`, `atan`, `exp`, `log`, `asin`, `acos`, `rootn`)
  has scalar reproducibility coverage in
  `scalar_elementary_functions_are_bit_reproducible_across_runs_and_construction_orders`
  (`tests/binary64.rs`), checking identical 64-bit output patterns across two
  repeated runs and two distinct input construction orders (direct bit-pattern
  construction vs. rational/`f64`/negation round-trip in reverse evaluation
  order). All six scalar fixtures (`1,053` data rows) replay bit-exact on the
  build host via `binary64_scalar_fixtures_replay_1053_rows_bit_exact_on_host`
  (`tests/binary64.rs`) and the unit fixture tests in `src/binary64/`. This
  contract claims **host bit-exactness only**; cross-target device verdicts are
  deferred to downstream system verification.
- **Named boundary and property tests (`tests/binary64.rs`).**
  - `dd-normalized`: `double_double_outputs_and_negate_satisfy_dd_normalized`
  - Double-double completeness (`2^1022`) and underflow (`2^-916`) thresholds:
    `double_double_completeness_and_underflow_thresholds_hold_at_2_to_1022_and_2_to_neg_916`
  - Public scalar finiteness boundary (`FP-R05`):
    `public_scalar_boundary_rejects_non_finite_inputs_and_reports_non_finite_results`
  - Rational nearest-even `ties-to-odd` rejection:
    `rational_to_binary64_nearest_rejects_ties_to_odd`
  - Fixed-seed 1,024-case conversion properties (512 finite round-trip + 512
    rational rounding):
    `conversion_fixed_seed_1024_round_trip_and_rounding_properties`
  - Non-finite storage exclusion and signed-zero identity:
    `non_finite_values_are_excluded_from_stored_scalar_values`,
    `signed_zeros_keep_distinct_bit_patterns_and_equal_numerical_value`
- **Ignored tests in the ported scalar suite (9 of 118 ported scalar tests).**
  The default `cargo test` run executes 109 of the 118 ported scalar tests
  (plus 8 unit tests in `directed.rs` and `normalize.rs`, and 10 public
  integration tests in `tests/binary64.rs`). Nine ported stress tests remain
  `#[ignore]` because each expands an active default-run property test to a
  high-volume generated corpus that is too slow for default CI runs:
  1. `binary64::tests::properties::arithmetic::many_sums_round_to_nearest`:
     131,072 generated sums (`slow: 131072 generated sums`).
  2. `binary64::tests::properties::arithmetic::many_differences_round_to_nearest_and_add_the_negation`:
     131,072 generated differences (`slow: 131072 generated differences`).
  3. `binary64::tests::properties::arithmetic::many_products_round_to_nearest`:
     131,072 generated products (`slow: 131072 generated products`).
  4. `binary64::tests::properties::arithmetic::many_quotients_round_to_nearest`:
     131,072 generated quotients (`slow: 131072 generated quotients`).
  5. `binary64::tests::properties::arithmetic::many_square_roots_round_to_nearest`:
     131,072 generated square roots (`slow: 131072 generated square roots`).
  6. `binary64::tests::properties::arithmetic::many_fused_multiply_adds_round_once_to_nearest`:
     131,072 generated fused multiply-adds (`slow: 131072 generated fused multiply-adds`).
  7. `binary64::tests::properties::arithmetic::many_two_sums_are_exact_and_follow_the_six_roundings`:
     131,072 generated TwoSum pairs per check (`slow: 131072 generated pairs of TwoSum for each check`).
  8. `binary64::tests::properties::arithmetic::many_two_products_recover_their_errors_and_follow_the_fused_residual`:
     131,072 generated TwoProduct pairs per check (`slow: 131072 generated pairs of TwoProduct for each check`).
  9. `binary64::double_double_tests::properties::operations_match_exact_composition_and_original_domain_bounds_slow`:
     8,192 generated double-word pairs (`additional complete-exponent and low-part double-word cases`).

## Guardrails

Every rule below is enforced mechanically by `cargo xtask check`.

### Floating-point lint allowlist

- `Cargo.toml` denies `clippy::float_arithmetic` across every target of the
  package (library, binary, and tests), and `src/lib.rs` repeats
  `#![deny(clippy::float_arithmetic)]` on the library crate root. This lint
  catches floating-point arithmetic operators (`+`, `-`, `*`, `/`, `%`, unary
  `-`, and compound assignments) on `f32`/`f64`.
- The `guard` step of `cargo xtask check` registers a single-entry allowlist,
  `["src/binary64/primitive.rs"]`, for non-test suppressions of
  `clippy::float_arithmetic`.
- Outside `src/binary64/primitive.rs`, any non-test `allow` or `expect`
  attribute (directly, inside a non-test `cfg_attr`, or inside a macro body)
  that suppresses `clippy::float_arithmetic` or `float_arithmetic` fails the
  `guard` step.
- Broad lint groups (`clippy::restriction`, `clippy::style`, `clippy::all`,
  and `warnings`), macro metavariable `$` indirection inside
  `allow(...)`/`expect(...)`, and forbidden lint tokens inside macro token
  streams (outside `deny`/`warn`/`forbid`) are rejected across the entire
  package, including `src/binary64/primitive.rs`.

### Exact-path isolation

- Non-test code in the frozen 0.1-0.2 exact-path baseline (the 17 baseline
  module roots `algebra`, `assumptions`, `coefficient`, `command`, `context`,
  `elimination`, `error`, `functions`, `multivariate`, `number`, `polynomial`,
  `real_roots`, `real_sets`, `registry`, `shared`, `syntax`, `term`, plus
  `src/lib.rs` and `src/main.rs`) must not reference the `binary64` module or
  the `Binary64` type through `use` imports, qualified paths, type references,
  macro tokens, `#[path = "..."]`, `include!`, or module declarations.
- The crate root `src/lib.rs` may declare only a plain non-inline
  `mod binary64;` without `#[path]`; inline `mod binary64 { ... }`,
  `#[path = "..."] mod binary64;`, and `binary64` imports or references in
  `src/lib.rs` are rejected.
- Planned release 0.3 modules outside the frozen 0.1-0.2 exact-path baseline
  (such as `value` and `encoding`) are not blocked from referencing `binary64`.
- Struct fields and field accesses named `binary64` (such as the registry slot
  field holding `FunctionBinary64`) are distinct from module and `Binary64`
  type references.
- Inside `src/binary64.rs` and `src/binary64/`, inherent `impl` blocks may not
  target types from outside `binary64` (whether by `crate::...` path, baseline
  module path, or imported local alias). Because the guard is name-based rather
  than type-resolved, review remains the backstop against indirect trait-method
  re-exports across module boundaries.

### Standard-library and disallowed-method boundaries

- [guard/std-paths.txt](../../../guard/std-paths.txt) admits only two
  `std`-only `f64` primitive methods, `f64::mul_add` and `f64::sqrt`, in
  addition to the allowed `std::...` paths. The guard rejects any other
  `f64::...` entry (including all transcendental and disallowed `f64` methods).
- [clippy.toml](../../../clippy.toml) disallows 115 methods across every target
  (including tests): the 25 transcendental functions of the platform math
  library on `f32`, `f64`, `num_traits::float::Float` and
  `num_traits::real::Real` (100 entries), plus 15 inherent `f64` methods
  forbidden on the reproducible path:
  - `f64::powi`;
  - eight rounding and Euclidean division/remainder methods: `f64::floor`,
    `f64::ceil`, `f64::round`, `f64::round_ties_even`, `f64::trunc`,
    `f64::fract`, `f64::rem_euclid`, `f64::div_euclid`;
  - five min/max/clamp methods whose NaN and signed-zero semantics do not match
    the binary64 contract: `f64::min`, `f64::max`, `f64::minimum`,
    `f64::maximum`, `f64::clamp`;
  - `f64::mul_add`.
- Clippy catches calls resolving to inherent `f64` methods (including through
  type aliases) and to the 100 `f32`/`f64`/`Float`/`Real` transcendental
  entries. The `guard` step additionally catches trait-path forms in non-test
  code (`Float::*`, `FloatCore::*`, `Real::*`, `MulAdd::*`, and any path
  ending in `::mul_add`) as well as `.abs_sub(` /
  `f32|f64|Float|FloatCore|Real::abs_sub` (which lowers to `fdim`).
- Non-test calls to `mul_add` (`.mul_add(` or `f64::mul_add`) and non-test
  `allow`/`expect` attributes for `clippy::disallowed_methods` are permitted
  only on a direct top-level `fn fma` item of `src/binary64/primitive.rs`
  (never inside nested `fn`, `mod`, `impl`, `trait`, or `const` blocks).
  Anywhere inside or nested under that `fn fma`, the `guard` step still
  rejects calls and qualified paths to any of the other 14 disallowed `f64`
  methods as well as all platform math transcendental functions and `abs_sub`.

### Compiled artifact symbol check (no libm, no library `fma`)

Source-level linting cannot alone guarantee that LLVM lowers `f64::mul_add` and
`f64::sqrt` to hardware instructions rather than external library calls on a
given build target. The `kalyx-symbols` step of `cargo xtask check`
(`xtask/src/symbols.rs`) verifies the compiled library artifacts mechanically
on supported 64-bit hosts (64-bit ELF on Linux and 64-bit Mach-O on macOS):

1. **Artifacts built.** The step runs `cargo build --lib --locked` (`dev`
   profile) and `cargo build --lib --release --locked` (`release` profile) with
   JSON artifact output and collects every `.rlib` produced for the `kalyx`
   library target.
2. **Archive and symbol-table inspection.** Each `.rlib` is parsed directly in
   `xtask` without depending on host `nm` flags or LLVM bitcode readers:
   - The `ar` container parser supports both BSD extended filenames (`#1/<len>`,
     used on macOS) and GNU extended filename tables (`//` and `/<offset>`,
     used on Linux), skips symbol-index and Rust metadata members
     (`__.SYMDEF*`, `lib.rmeta`, `lib.rmeta-link`), and inspects every compiled
     object member.
   - Each object member is parsed according to its binary format:
     - 64-bit Mach-O (macOS): reads `LC_SYMTAB` (`nlist_64` entries), skips
       `N_STAB` debug entries, distinguishes undefined external references
       (`N_UNDF`, `n_value == 0`) and external symbols (`N_EXT`), and normalizes
       names by stripping at most one leading `_`.
     - 64-bit ELF (Linux): reads `SHT_SYMTAB` and `SHT_DYNSYM` (`Elf64_Sym`
       entries), distinguishes undefined references (`SHN_UNDEF`) and
       global/weak symbols, and normalizes names by stripping any `@...` symbol
       version suffix.
3. **Forbidden symbols.** The check fails if any compiled object member holds
   an undefined reference or an external C definition matching:
   - any library fused multiply-add symbol (`fma`, `fmaf`, `fmal`, `__fma`,
     `__fmaf`, `__fmal`, or a Rust-mangled `libm`/`compiler_builtins` FMA
     symbol). Rust-mangled symbols defined by `kalyx` itself (such as
     `kalyx::binary64::primitive::fma`, which lowers to hardware `fmadd`) do
     not match these names;
   - compiler-rt floating-point integer-power helpers (`__powidf2`,
     `__powisf2`);
   - any platform math library (`libm`) transcendental, special, rounding,
     remainder, min/max, scaling, or library square-root symbol (`sin`, `cos`,
     `tan`, `sincos`, `__sincos_stret`, `asin`, `acos`, `atan`, `atan2`,
     `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `exp`, `exp2`, `exp10`,
     `__exp10`, `expm1`, `log`, `log2`, `log10`, `log1p`, `pow`, `cbrt`,
     `hypot`, `tgamma`, `lgamma`, `lgamma_r`, `erf`, `erfc`, `fdim`, `fmin`,
     `fmax`, `fminimum`, `fmaximum`, `fmod`, `remainder`, `modf`, `frexp`,
     `ldexp`, `scalbn`, `nextafter`, `floor`, `ceil`, `round`, `roundeven`,
     `lround`, `llround`, `trunc`, `rint`, `lrint`, `llrint`, `nearbyint`,
     `sqrt`, and their `f`/`l` precision variants).
4. **Fail-closed behavior.** The step fails if either profile produces no
   `.rlib`, if an archive contains zero compiled object members, if an ELF64
   object has no section header table (`e_shoff == 0`), or if any non-metadata
   member cannot be parsed as a 64-bit ELF or 64-bit Mach-O object.
5. **Hardware lowering expectation.** On supported 64-bit targets with hardware
   FMA and square root (AArch64 and x86-64 with the FMA target feature),
   `f64::mul_add` lowers to hardware `fmadd` / `vfmadd*sd` and `f64::sqrt`
   lowers to hardware `fsqrt` / `sqrtsd`, emitting zero `fma` or `sqrt`
   symbols. A build targeting an architecture or feature set that falls back to
   library `fma` emits an undefined `fma` symbol and fails the check.
6. **Limits.** Scanning `libkalyx.rlib` inspects every non-generic function
   emitted into the `kalyx` library crate for the build host in both `dev` and
   `release` profiles. Uninstantiated generic functions, `#[inline]` functions
   monomorphized only in a downstream crate, dead private functions eliminated
   before codegen in release builds, and codegen for a different target
   architecture are not observed by `.rlib` scanning alone; source-level rules
   (`clippy.toml` and `guard`) cover uninstantiated items, and downstream
   executable disassembly and host-system acceptance checks serve as the
   backstop on target devices.

## Extractability

The extractable scalar cores follow the
[provable Rust subset](../../conventions/provable-subset.md): pure `u64` and
`i32` integer arithmetic on `Binary64` values, a fieldless `Binary64Class`
enumeration, at most one `while` loop per function (`normalize_positive`), no
`cfg` attributes outside `#[cfg(test)]` on modules, no interior mutability, and
no `static mut`.

`src/binary64/primitive.rs` is in the module list below and is cut during
extraction: Charon and Aeneas do not translate raw `f64` arithmetic. A proof
target whose code calls a primitive directly registers it as an `opaque` cut and
as an `unclosed` function in `verification/targets.json`, and the generated code
declares it over `Binary64` without a body. `binary64-directed`, whose code
reaches the primitives and `two_sum` through six private functions, and
`binary64-double-double`, whose code reaches the primitives, `two_sum` and
`two_product` through five, are cut at those instead, as described below. The
behaviour of a primitive enters the refinement statements as a hypothesis (never
a Lean axiom): it returns for all operands, and its result decodes to the datum
that a provider meeting `Kalyx.Spec.Binary64.Primitives.Refines` gives. For
`add`, `sub`, `mul` and `fma`, which the error-free transformations call,
`Kalyx.Statements.Binary64.EftCode` states these hypotheses. They constrain
decoded values only, never the bit pattern of a NaN result. The behaviour of
these four primitives is therefore a premise of the formal target
`binary64-eft`: it is not proved, and it is not a trusted axiom either.

Two proof targets may not cut the same function, since both would declare it at
the root of Lean, which
[rule R6](../../conventions/provable-subset.md#enumeration-names-across-targets-r6)
excludes. Three source files are therefore written so that a target can be cut
at functions that no other target cuts. The first two belong to the
[targets](#refinement-targets-for-directed-rounding-and-intervals) for directed
rounding and for the intervals, the third to the
[target](#refinement-target-for-double-double-arithmetic) for double-double
arithmetic:

- `src/binary64/directed.rs` reaches the primitives and `two_sum` only through
  six private functions: `nearest_add`, `nearest_mul`, `nearest_div`,
  `nearest_sqrt`, `nearest_fma` and `sum_and_error`. Each is one call of the
  operation that it stands for, with the same operands in the same order.
  `binary64-directed` cuts these six.
- `src/binary64/interval.rs` builds the texts of its faults only in the private
  function `text`, which is one call of `String::from`; the kind of a fault, its
  missing span and its empty list of cause frames stay in the translated code.
  `binary64-interval` cuts `text` and the five directed helpers `add`, `sub`,
  `mul`, `div` and `sqrt`.
- `src/binary64/double_double.rs` reaches the primitives, `two_sum` and
  `two_product` only through five private functions: `nearest_add`,
  `nearest_mul`, `nearest_fma`, `sum_and_error` and `product_and_error`. Each is
  one call of the operation that it stands for, with the same operands in the
  same order. It builds the text of its fault only in the private function
  `text`, which is one call of `String::from`; the kind of the fault, its
  missing span and its empty list of cause frames stay in the translated code.
  `binary64-double-double` is cut at these six.

That each of the thirteen private functions makes only the call stated is
established by review, not by a proof.

### Formal primitive assumptions and IEEE 754 fault coverage

Every formal specification and refinement statement over the binary64 scalar
path enters hardware floating-point behaviour solely through explicit
hypotheses (zero Lean axioms), in three layers:

- **The specification.** A statement that speaks of the primitive operations
  takes a provider of the six operations on 64-bit patterns and assumes nothing
  of it beyond `Kalyx.Spec.Binary64.Primitives.Refines`.
- **Code that calls primitives.** A statement about such code assumes in
  addition, for each operation that the code calls, `DeliversAdd`,
  `DeliversSub`, `DeliversMul` or `DeliversFma` of
  `Kalyx.Statements.Binary64.EftCode`: the operation returns for all operands,
  and its result decodes to the same datum as the result of the provider, which
  meets `Primitives.Refines`, on the same operands. Of the statements about
  `binary64-eft`, only those about `two_sum` (`add` and `sub`) and `two_product`
  (`mul` and `fma`) have these premises: `TwoSumRefines`, `TwoProductRefines`,
  the clauses of `TwoSumExactHolds` and `TwoProductExactHolds` about the code,
  and the 4 vectors of the two functions in `EftVectorWitnesses`. The refinement
  statements about the bit operations, the comparisons, the neighbours and the
  normalization have no premise on a primitive. `PremisesSatisfiable` proves
  that such premises can be met together.
- **Directed rounding, the intervals and double-double arithmetic.** The
  statements about `src/binary64/directed.rs`, `src/binary64/interval.rs` and
  `src/binary64/double_double.rs` assume the behaviour of the eighteen functions
  at which their targets are cut, each statement that of the functions that its
  code reaches for its operands, and none where it reaches none;
  [Hypotheses of the targets for directed rounding, intervals and double-double arithmetic](#hypotheses-of-the-targets-for-directed-rounding-intervals-and-double-double-arithmetic)
  lists each one. Sixteen of them compute with binary64; the other two, the
  function `text` of `interval.rs` and that of `double_double.rs`, copy a
  message and concern no arithmetic.

The generated code of `binary64-eft` declares the four primitives as constants
without a body (in Lean an `axiom` whose type is that of a function), so the
axiom audit lists those that the code calls among the axioms of each theorem
about `two_sum` or `two_product`. These declarations assert no property. Since
they have the form of functions, equal operands give equal bits, which Rust does
not promise for a NaN result; no statement speaks of the bits of a NaN that a
primitive returns. Everything else that is assumed about the behaviour of the
primitives is a hypothesis. The same holds for the eighteen functions at which
`binary64-directed`, `binary64-interval` and `binary64-double-double` are cut.

`Primitives.Refines` states three primitive assumptions:

1. **Round-to-nearest ties-to-even (`RN`), gradual underflow, and special
   values.** Each primitive arithmetic operation (`add`, `sub`, `mul`, `div`,
   `sqrt`, `fma`) delivers the single IEEE 754 `RN` rounding of its exact
   mathematical result with gradual underflow (never flushing subnormals to
   zero) and IEEE 754 special-value propagation (NaN propagation, signed zeros,
   signed infinities, and invalid operations returning NaN).
2. **Single-rounding fused multiply-add (`f64::mul_add`).** `primitive::fma`
   computes `RN(a * b + c)` with a single rounding of the exact product plus
   addend rather than two separate roundings, lowered directly to hardware FMA
   (`fmadd` / `vfmadd*sd`).
3. **Correctly rounded square root (`f64::sqrt`).** `primitive::sqrt` computes
   `RN(sqrt(a))` for finite nonnegative inputs, preserves signed zeros
   (`sqrt(+0) = +0`, `sqrt(-0) = -0`), maps `+inf` to `+inf`, and returns NaN
   for negative inputs and `-inf`, lowered directly to hardware square root
   (`fsqrt` / `sqrtsd`).

Three canonical IEEE 754 primitive faults are excluded in the formal model and
embedded directly in `Primitives.Refines` (`PrimitiveRefinementBoundary`):

- **Ties-to-odd rounding** (instead of ties-to-even): excluded by the
  ties-to-even rounding witnesses (`nearest_one_add_half_ulp`,
  `nearest_two_pow_53_add_one`, and `nearest_tenth`) and by the concrete
  half-ulp midpoint equations under `Primitives.Refines`.
- **`inf * 0 = inf`** (instead of NaN): excluded by `inf_mul_zero`
  (`SpecialValueRules`) and by the corresponding multiplication rule under
  `Primitives.Refines`.
- **`(+0) + (-0) = -0` in round-to-nearest** (instead of `+0`): excluded by
  `zero_add_zero` (`SpecialValueRules`) and by the signed-zero addition rule
  under `Primitives.Refines`.

Because extraction cuts the functions of `src/binary64/primitive.rs`, no proof
can reject an edit of their bodies, and no target registers a mutant there. The
same holds for the thirteen private functions that `binary64-directed`,
`binary64-interval` and `binary64-double-double` cut: review and the tests check
the bodies of the six in `directed.rs` and of the five in `double_double.rs`
that compute, and review alone those of `text` in `interval.rs` and in
`double_double.rs`, since no test reads the message of their faults. The tests
do not see every wrong body: none of them fails when `nearest_mul` of
`double_double.rs`, which multiplies the two low parts, returns $+0$.
Hardware conformance to these three assumptions and rejection of these three
faults are verified by the exact-rational oracle tests, explicit negative tests
in `src/binary64/tests.rs` and `tests/binary64.rs`, and the `kalyx-symbols`
compiled-artifact check.

### Formal specification of neighbours, directed rounding, intervals and double-double numbers

The Lean modules `Neighbours`, `Directed`, `Interval`, `IntervalBits`,
`PublicBoundary` and `DoubleDouble` of `Kalyx.Spec.Binary64` model these parts
of the path, the algorithms on 64-bit patterns over a provider of the six
primitives and their meaning over the reals and the extended reals. The
registered statements of `Kalyx.Statements.Binary64`, which the modules of
`Kalyx.Proofs.Binary64` prove, cover the requirements:

| Statement | Requirement and content |
| --- | --- |
| `NeighbourSteps` | FP-R03: the neighbours as least and greatest data, and as steps on patterns |
| `DirectedRoundingFromNearest` | FP-R03, for every format: the sign of the error of rounding to nearest determines $\mathop{\mathrm{RD}}$ and $\mathop{\mathrm{RU}}$, under underflow and overflow too |
| `DirectedPairs` | FP-R03: what the five directed helpers return for every operand of their domain |
| `BoundedIntervalOperations` | FP-R08 with real endpoints: enclosure, attained extremes, and exactly when each fault, `Undecided` or a value occurs |
| `ExtendedIntervalOperations` | FP-R08 with unbounded sides and overflow: enclosure, endpoints as infimum and supremum, the outcomes, and the selection of endpoint candidates by sign |
| `IntervalRepresentation` | FP-R08: the invariant, the constructor with the order of its checks, and that every operation keeps the invariant |
| `IntervalInclusion` | FP-R08: the exact result lies in the interval that the operations on patterns return |
| `IntervalEndpoints` | FP-R08: the returned endpoints are the directed roundings of the exact ones |
| `PublicScalarBoundary` | FP-R05: faults for non-finite inputs, the state for non-finite results |
| `DoubleDoubleNormalization` | FP-R09: `dd-normalized`, $+0$ for a zero low part, exact construction and negation |
| `DoubleDoubleErrorDomains` | FP-R09: the error constants, the thresholds $2^{1022}$ and $2^{-916}$, and what the obligations `DDAddBound`, `DDSubBound` and `DDMulBound` reject |
| `IntervalWitnesses`, `DoubleDoubleWitnesses` | Concrete values and counterexamples for the statements above |

Every input has its place in them. NaN endpoints, inward infinities and reversed
endpoints are faults of the constructor (`IntervalRepresentation`), so the
operations never meet them; NaN and infinite scalars are data in `NeighbourSteps`
and `DirectedPairs` and faults in `PublicScalarBoundary`; signed zeros,
subnormal numbers and the overflow threshold are covered by the clauses on every
pattern of `NeighbourSteps` and `DirectedPairs`, and unbounded sides by the
statements on intervals.

Statements about sums take the exactness of `two_sum`, the proposition
`Format.TwoSumExact`, as a hypothesis. `TwoSumExactHolds` proves this
proposition for every format; the statements of the specification keep the
hypothesis. `TwoProductExactHolds` proves the counterpart for products,
`Format.TwoProductExact`, for every format: whenever the two results of
TwoProduct on operands with the values $x$ and $y$ are both finite and
$\lvert x y \rvert \ge 2^{e_{\min} + p}$, which is $2^{-969}$ for binary64,
their sum is exactly $x y$. That the double-double algorithms satisfy
`DDAddBound`, `DDSubBound` and `DDMulBound` with the constants and the
thresholds of FP-R09 is not part of the specification; it belongs to the
refinement of the code, where
[three statements](#refinement-target-for-double-double-arithmetic) say it of
`add`, `subtract` and `multiply`; they are proved under `Primitives.Refines` and
hypotheses on the functions at which the target is cut.

The module list of the component checked by the `subset` step of
`cargo xtask check` holds the six extractable modules and the primitive module,
whose functions a proof target cuts:

```paths
src/binary64.rs
src/binary64/primitive.rs
src/binary64/error_free.rs
src/binary64/directed.rs
src/binary64/normalize.rs
src/binary64/interval.rs
src/binary64/double_double.rs
```

### Generated source mutants of the formal targets

Besides the mutants that a target registers, `cargo xtask formal mutants` makes
small edits of its own, such as another operator, another literal or `false` for
a condition, in the functions that the target lists in `proves`
([source mutants](../../formal-verification.md#source-mutants)). An edit counts
as rejected when an error of its build falls inside a theorem that the
obligations of the target list in `verification/targets.json`. The lists of the
five formal targets of this component, in `verification/mutants/`, record three
hosted runs: `52093740730` on commit
`8fc33980e73cf03ef0a396830f1303aab35a40dc` for the first three targets of the
table, the earlier `51445578337` on commit
`740037bdc6e1df81d70ae6f50a7ad234eb01b7fd` for the fourth, and the later
`53283041354` on commit `3aacba82b23f676b1663d04cbf1e6d4f3a2ba497` for the last,
in two jobs, one for the edits of conditions and one for the others:

| Target | Generated | Rejected | Listed as survivors | Not translated |
| --- | --- | --- | --- | --- |
| `binary64-directed` | 91 | 90 | 0 | 1 |
| `binary64-interval` | 64 | 64 | 0 | 0 |
| `binary64-eft` | 52 | 52 | 0 | 0 |
| `binary64-positive-normalization` | 21 | 21 | 0 | 0 |
| `binary64-double-double` | 14 | 14 | 0 | 0 |

No edit survives, and no place was left out: `not_unique` is 0 in the five
lists. The edit that was not translated puts `||` for the last `&&` in `less`.
The Lean code generated from it does not type check, so no proof was tried on
it.

The list of `binary64-positive-normalization` comes from an earlier version of
the tool, which took the text that an edit replaces from within one line, did
not edit the guard of a `match` arm and did not record the functions that it
searched. For this target it makes no difference: the present version makes the
same 21 edits, all in `normalize_positive`.

The lists say nothing about two kinds of functions:

- **Functions in `unclosed`.** The tool does not edit them. The five targets
  have 34 of them, counting a function once. Of these, 16 are in the `proves` of
  another target of this component, whose list has their edits where the tool
  finds something to edit: the 11 of `src/binary64.rs`, and `add`, `sub`, `mul`,
  `div` and `sqrt` of `src/binary64/directed.rs`, which `binary64-interval`
  cuts. The other 18 are in the `proves` of no target: `Error::new`, which
  `binary64-interval` and `binary64-double-double` translate; `add`, `sub`,
  `mul` and `fma` of `src/binary64/primitive.rs`, which `binary64-eft` cuts and
  whose behaviour is an
  [assumption](#formal-primitive-assumptions-and-ieee-754-fault-coverage);
  and the six at which `binary64-directed` is cut, `text` of
  `src/binary64/interval.rs` and the six at which `binary64-double-double` is
  cut, of which the statements take
  [hypotheses](#hypotheses-of-the-targets-for-directed-rounding-intervals-and-double-double-arithmetic).
- **Functions with nothing to edit.** The tool finds nothing in the bodies of
  `next_down`, `Binary64::from_bits`, `Binary64::to_bits`, `two_sum`,
  `two_product`, `sub` of `src/binary64/directed.rs`, the methods `endpoints`,
  `lower`, `upper`, `negate`, `add`, `subtract` and `reciprocal` of
  `Binary64Interval`, `nonfinite_input`, and the methods `high`, `low`, `add`,
  `subtract` and `multiply` of `DoubleDouble`. Registered mutants edit 11 of
  these 19 functions. No mutant of either kind edits `Binary64::to_bits`, `sub`,
  the methods `lower`, `upper` and `negate` of `Binary64Interval`,
  `nonfinite_input`, or the methods `high` and `low` of `DoubleDouble`.

A rejection does not always mean a wrong result: the proofs follow the text of
the extracted code, and some statements cover more than a caller can reach.
Seven of the rejected edits of run `52093740730` and one of run `53283041354`
change little or nothing that a caller can observe. Five of these eight change
no result:

- `&&` for `||` in the test of `equal` for a NaN. Where only one operand is a
  NaN, the patterns differ and the operands are not two zeros, so the answer is
  `false` without the test as well.
- `false` for `is_infinite(value)` in `add` and in `mul` of
  `src/binary64/directed.rs`, which takes away the case of a result that
  overflows. The steps after it give the same two results, the infinity and its
  finite neighbour. The error of such a sum is a NaN, for which `add` returns
  both neighbours, and the infinity is its own neighbour on one side. The
  residuals of such a product are two infinities of opposite signs, which move
  one of the two results.
- `false` for the last `!less(ZERO, d)` in `Binary64Interval::multiply`, which
  takes away the case of a second operand without a positive member when the
  first straddles zero. The case after it takes the smaller of two lower
  products and the larger of two upper ones, and these are the products of the
  lost case.
- `false` for `is_zero(lo)` in `normalize` of `src/binary64/double_double.rs`,
  which takes away the step that stores a zero low part as $+0$. The low part is
  the error of the TwoSum of the operands, which is $+0$ whenever it is a zero,
  so the step changes no bit. This rests on the hypothesis `DeliversTwoSum`, that
  the two results of `sum_and_error` decode to that TwoSum, which the target
  assumes and does not prove.

Two more change a result, but only for operands that no operation on valid
intervals uses:

- `false` for the last `!less(c, ZERO)` in `Binary64Interval::multiply`, which
  takes away the case of a second operand without a negative member when the
  first straddles zero. For two valid intervals, and a caller can make no
  others, the cases after it give the same endpoints: the lower endpoint of the
  first operand gives only products that are not positive, and the upper one
  only products that are not negative. `IntervalMultiplyRefines` covers every
  stored pair of endpoints, and where those of the second operand are reversed
  the result can change.
- `false` for `is_infinite(value)` in `div` of `src/binary64/directed.rs`. For a
  divisor that is not zero the residuals give the same two results, as in `mul`.
  For a zero divisor, which `DivRefines` covers, they are NaNs, and one of the
  two results, the lower one for a quotient of positive infinity and the upper
  one for negative infinity, depends on a sign bit of which nothing is assumed.

The eighth is `false` for `!is_finite(a)` in `sqrt` of
`src/binary64/directed.rs`. It changes only the lower result for positive
infinity, and only when the fused multiply-add gives a NaN whose sign bit is
set, of which nothing is assumed. Positive infinity is in the domain of the
function, and the square root of an interval without an upper bound takes it,
but reads only the upper result. So no operation on intervals shows this edit,
while a direct caller of `sqrt` may see it. No hypothesis of `SqrtRefines`
excludes the case.

### Refinement targets for directed rounding and intervals

The earlier implementation has one target for directed rounding and the
intervals, `binary64-interval`, with 45 source mutants
(`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:verification/targets.json`).
kalyx divides it into two targets, so that each has at most 30 mutants:

- `binary64-directed`: nine of the bit operations and neighbours that directed
  rounding or the intervals use, and the directed helpers, with 16 functions and
  21 mutants;
- `binary64-interval`: the stored intervals, with 16 functions and 24 mutants.

Both targets are formal targets of `verification/targets.json`. Their
statements, the 19 in `verification/Kalyx/Statements/Binary64Directed/` and the
27 in `verification/Kalyx/Statements/Binary64Interval/`, are proved, 18 of the
46 under
[hypotheses](#hypotheses-of-the-targets-for-directed-rounding-intervals-and-double-double-arithmetic) on
the functions at which the targets are cut, which are not proved. Each mutant in
the tables below is one edit of the source; the gate runs it, and the theorem
that it names in `verification/targets.json` must fail on it.

The 9 functions of `src/binary64.rs` in the first table are at tier A3 under
`binary64-directed`, which lists them in `proves`, with their mutants in the
second table. The formal target `binary64-eft` lists them as `unclosed`, and its
statements `BitOperationsRefine`, `ComparisonsRefine` and `NeighboursRefine`
prove of its own translation of the code that they agree with the specification.
Neither proof has a hypothesis. Two other mutants, one of `next_up` and one of
`next_down`, belong to `binary64-eft`. With the 16 functions of each of the two
tables of functions, the 9 that `binary64-eft` lists in `proves`,
`normalize_positive` and the 11 of `binary64-double-double`, 53 functions of the
component are at tier A3.

Functions of `binary64-directed`:

| Function | File |
| --- | --- |
| `sign_bit` | `src/binary64.rs` |
| `is_nan` | `src/binary64.rs` |
| `is_infinite` | `src/binary64.rs` |
| `is_finite` | `src/binary64.rs` |
| `is_zero` | `src/binary64.rs` |
| `negate` | `src/binary64.rs` |
| `less` | `src/binary64.rs` |
| `next_up` | `src/binary64.rs` |
| `next_down` | `src/binary64.rs` |
| `overflow` | `src/binary64/directed.rs` |
| `residuals` | `src/binary64/directed.rs` |
| `add` | `src/binary64/directed.rs` |
| `sub` | `src/binary64/directed.rs` |
| `mul` | `src/binary64/directed.rs` |
| `div` | `src/binary64/directed.rs` |
| `sqrt` | `src/binary64/directed.rs` |

`binary64-directed` lists the six functions at which it is cut, `nearest_add`,
`nearest_mul`, `nearest_div`, `nearest_sqrt`, `nearest_fma` and `sum_and_error`,
as `unclosed`. It translates no function that is not in the table.

Mutants of `binary64-directed`:

| Mutant | File | Function |
| --- | --- | --- |
| `residual-sign-by-comparison` | `src/binary64/directed.rs` | `residuals` |
| `negative-overflow-wrong-neighbour` | `src/binary64/directed.rs` | `overflow` |
| `sqrt-residual-unnegated` | `src/binary64/directed.rs` | `sqrt` |
| `product-residual-split-fma` | `src/binary64/directed.rs` | `mul` |
| `negative-divisor-does-not-negate-numerator` | `src/binary64/directed.rs` | `div` |
| `bits-nan-includes-infinity` | `src/binary64.rs` | `is_nan` |
| `bits-infinity-includes-nan` | `src/binary64.rs` | `is_infinite` |
| `bits-finite-includes-infinity` | `src/binary64.rs` | `is_finite` |
| `bits-zero-distinguishes-negative-zero` | `src/binary64.rs` | `is_zero` |
| `bits-sign-uses-magnitude` | `src/binary64.rs` | `sign_bit` |
| `bits-negation-clears-sign` | `src/binary64.rs` | `negate` |
| `bits-less-reverses-negative-order` | `src/binary64.rs` | `less` |
| `bits-less-orders-signed-zeros` | `src/binary64.rs` | `less` |
| `neighbour-positive-infinity-not-fixed` | `src/binary64.rs` | `next_up` |
| `neighbour-zero-remains-zero` | `src/binary64.rs` | `next_up` |
| `neighbour-negative-steps-away` | `src/binary64.rs` | `next_up` |
| `neighbour-positive-skips-one` | `src/binary64.rs` | `next_up` |
| `neighbour-down-misses-final-negation` | `src/binary64.rs` | `next_down` |
| `directed-add-negative-residual-upper-neighbour` | `src/binary64/directed.rs` | `add` |
| `directed-add-zero-residual-widens-upper` | `src/binary64/directed.rs` | `add` |
| `directed-add-nonfinite-residual-not-enclosed` | `src/binary64/directed.rs` | `add` |

Functions of `binary64-interval`:

| Function | File |
| --- | --- |
| `positive_zero` | `src/binary64/interval.rs` |
| `minimum` | `src/binary64/interval.rs` |
| `maximum` | `src/binary64/interval.rs` |
| `product` | `src/binary64/interval.rs` |
| `Binary64Interval::new` | `src/binary64/interval.rs` |
| `Binary64Interval::endpoints` | `src/binary64/interval.rs` |
| `Binary64Interval::lower` | `src/binary64/interval.rs` |
| `Binary64Interval::upper` | `src/binary64/interval.rs` |
| `Binary64Interval::is_zero` | `src/binary64/interval.rs` |
| `Binary64Interval::negate` | `src/binary64/interval.rs` |
| `Binary64Interval::add` | `src/binary64/interval.rs` |
| `Binary64Interval::subtract` | `src/binary64/interval.rs` |
| `Binary64Interval::multiply` | `src/binary64/interval.rs` |
| `Binary64Interval::reciprocal` | `src/binary64/interval.rs` |
| `Binary64Interval::divide` | `src/binary64/interval.rs` |
| `Binary64Interval::sqrt` | `src/binary64/interval.rs` |

`binary64-interval` lists as `unclosed` the six functions at which it is cut,
`text` and `add`, `sub`, `mul`, `div` and `sqrt` of `src/binary64/directed.rs`,
and eight functions that it translates. Seven are functions of
`src/binary64.rs`: `sign_bit`, `is_nan`, `is_infinite`, `is_zero`, `negate`,
`less` and `equal`. `binary64-eft` covers them with proved statements and lists
`equal` in `proves`; `binary64-directed` lists the other six in `proves`. Here
each has a proved statement, without a hypothesis, about the translation of this
target. The eighth is `Error::new` of `src/error.rs`, which has no statement of
its own: the theorem `error_new_returns`, which the obligation `new` lists, says
that without a span its translation returns an error of the given kind, with
neither a span nor a cause frame.

Mutants of `binary64-interval`, with the methods of `Binary64Interval` named
without the type:

| Mutant | File | Function |
| --- | --- | --- |
| `zero-endpoint-sign-kept` | `src/binary64/interval.rs` | `positive_zero` |
| `endpoints-swapped` | `src/binary64/interval.rs` | `endpoints` |
| `sum-upper-rounded-down` | `src/binary64/interval.rs` | `add` |
| `difference-wrong-lower-pair` | `src/binary64/interval.rs` | `subtract` |
| `product-positive-wrong-lower-pair` | `src/binary64/interval.rs` | `multiply` |
| `product-crossing-lower-max` | `src/binary64/interval.rs` | `multiply` |
| `zero-times-infinity-not-zero` | `src/binary64/interval.rs` | `product` |
| `zero-reciprocal-is-undecided` | `src/binary64/interval.rs` | `reciprocal` |
| `reciprocal-zero-wrong-kind` | `src/binary64/interval.rs` | `reciprocal` |
| `straddling-reciprocal-gives-value` | `src/binary64/interval.rs` | `reciprocal` |
| `straddling-divisor-gives-value` | `src/binary64/interval.rs` | `divide` |
| `crossing-sqrt-gives-value` | `src/binary64/interval.rs` | `sqrt` |
| `negative-sqrt-is-undecided` | `src/binary64/interval.rs` | `sqrt` |
| `quotient-by-rounded-reciprocal` | `src/binary64/interval.rs` | `divide` |
| `outcome-reciprocal-zero-value` | `src/binary64/interval.rs` | `reciprocal` |
| `outcome-reciprocal-crossing-error` | `src/binary64/interval.rs` | `reciprocal` |
| `outcome-division-zero-undecided` | `src/binary64/interval.rs` | `divide` |
| `outcome-division-crossing-error` | `src/binary64/interval.rs` | `divide` |
| `outcome-sqrt-crossing-error` | `src/binary64/interval.rs` | `sqrt` |
| `outcome-sqrt-zero-upper-error` | `src/binary64/interval.rs` | `sqrt` |
| `reversed-pair-accepted` | `src/binary64/interval.rs` | `new` |
| `reciprocal-lower-rounded-up` | `src/binary64/interval.rs` | `reciprocal` |
| `division-upper-rounded-down` | `src/binary64/interval.rs` | `divide` |
| `sqrt-upper-rounded-down` | `src/binary64/interval.rs` | `sqrt` |

Three mutants of the earlier target made the same edit as another one of its
table; `outcome-reciprocal-zero-value`, `outcome-reciprocal-crossing-error` and
`outcome-sqrt-zero-upper-error` stand in their place.

### Refinement target for double-double arithmetic

The formal target `binary64-double-double` of `verification/targets.json` covers
`src/binary64/double_double.rs`. Its 21 statements, in
`verification/Kalyx/Statements/Binary64DoubleDouble/`, are proved, 13 of them
under
[hypotheses](#hypotheses-of-the-targets-for-directed-rounding-intervals-and-double-double-arithmetic)
on how the six functions at which the target is cut behave. These hypotheses are
not proved; ten of the 13 statements also take `Primitives.Refines`. The 11
functions of the first table below are at tier A3 under this target. Each of the
25 mutants in the second table is one edit of the source; the gate runs it, and
the theorem that it names in `verification/targets.json` must fail on it.

The statements are about the translated code:

- **One statement for each function.** Each of the 11 functions of the table and
  of the three functions of `src/binary64.rs` that they use returns for all
  operands, whether patterns or stored pairs of parts, also for a pair that no
  constructor gives. Its result is that of the function or the algorithm on
  patterns of `Kalyx.Spec.Binary64`, to the bit, `None` included; a fault has
  its kind, no span and no cause frame. So `add`, `subtract` and `multiply`
  return `None` exactly when an intermediate result that the algorithm checks is
  not finite.
- **`DoubleDoubleCodeNormalized`**, the obligation `dd-normalized`. Every number
  that the two constructors, `add`, `subtract` and `multiply` give satisfies the
  invariant of a stored number, whatever the operands are, and `negate` keeps
  the invariant.
- **`DoubleDoubleCodeConstruction`.** For finite parts, the number that
  `from_binary64` or `from_parts` gives has exactly their value, and
  `from_parts` returns `None` exactly when a result of `two_sum` is not finite,
  which does not happen when the magnitudes of the parts total at most
  $2^{1022}$.
- **`DoubleDoubleCodeAddBound`, `DoubleDoubleCodeSubBound` and
  `DoubleDoubleCodeMulBound`.** For operands that satisfy the invariant, `add`,
  `subtract` and `multiply` meet `DDAddBound`, `DDSubBound` and `DDMulBound`
  with the error bounds and the thresholds of [Double-double
  arithmetic](#double-double-arithmetic).
- **`DoubleDoubleVectorWitnesses` and `DoubleDoublePremisesSatisfiable`.** The
  first states 68 concrete results, the second that the hypotheses below can be
  met together.

Not stated are the message of a fault, the bits of a NaN that a cut function
returns, an error bound for operands that violate the invariant, and a relative
error for a nonzero product below $2^{-916}$ in magnitude.

Functions of `binary64-double-double`:

| Function | File |
| --- | --- |
| `finite` | `src/binary64/double_double.rs` |
| `normalize` | `src/binary64/double_double.rs` |
| `nonfinite_input` | `src/binary64/double_double.rs` |
| `DoubleDouble::from_binary64` | `src/binary64/double_double.rs` |
| `DoubleDouble::from_parts` | `src/binary64/double_double.rs` |
| `DoubleDouble::high` | `src/binary64/double_double.rs` |
| `DoubleDouble::low` | `src/binary64/double_double.rs` |
| `DoubleDouble::negate` | `src/binary64/double_double.rs` |
| `DoubleDouble::add` | `src/binary64/double_double.rs` |
| `DoubleDouble::subtract` | `src/binary64/double_double.rs` |
| `DoubleDouble::multiply` | `src/binary64/double_double.rs` |

`binary64-double-double` lists as `unclosed` the six functions at which it is
cut, `nearest_add`, `nearest_mul`, `nearest_fma`, `sum_and_error`,
`product_and_error` and `text`, and four functions that it translates. Three are
functions of `src/binary64.rs`: `is_finite`, `is_zero` and `negate`.
`binary64-directed` lists them in `proves`, and here each has a proved
statement, without a hypothesis, about the translation of this target. The
fourth is `Error::new` of `src/error.rs`, which has no statement of its own: the
theorem `error_new_returns`, which the obligation `nonfinite-input` lists, says
that without a span its translation returns an error of the given kind, with
neither a span nor a cause frame.

Mutants of `binary64-double-double`, with the methods of `DoubleDouble` named
without the type:

| Mutant | File | Function |
| --- | --- | --- |
| `dd-lift-accepts-nonfinite` | `src/binary64/double_double.rs` | `from_binary64` |
| `dd-parts-accept-nonfinite` | `src/binary64/double_double.rs` | `from_parts` |
| `dd-lift-duplicates-value` | `src/binary64/double_double.rs` | `from_binary64` |
| `dd-low-zero-not-canonical` | `src/binary64/double_double.rs` | `normalize` |
| `dd-negate-wrong-low-field` | `src/binary64/double_double.rs` | `negate` |
| `dd-normalize-wrong-operand` | `src/binary64/double_double.rs` | `normalize` |
| `dd-add-skips-final-normalize` | `src/binary64/double_double.rs` | `add` |
| `dd-multiply-skips-final-normalize` | `src/binary64/double_double.rs` | `multiply` |
| `dd-multiply-wrong-high-factor` | `src/binary64/double_double.rs` | `multiply` |
| `dd-multiply-drops-right-low` | `src/binary64/double_double.rs` | `multiply` |
| `dd-multiply-drops-left-low` | `src/binary64/double_double.rs` | `multiply` |
| `dd-multiply-splits-first-fma` | `src/binary64/double_double.rs` | `multiply` |
| `dd-multiply-drops-correction` | `src/binary64/double_double.rs` | `multiply` |
| `dd-multiply-always-none` | `src/binary64/double_double.rs` | `multiply` |
| `dd-multiply-corrupts-zero` | `src/binary64/double_double.rs` | `multiply` |
| `dd-add-drops-left-low` | `src/binary64/double_double.rs` | `add` |
| `dd-add-drops-right-low` | `src/binary64/double_double.rs` | `add` |
| `dd-add-drops-high-residual` | `src/binary64/double_double.rs` | `add` |
| `dd-add-drops-low-tail` | `src/binary64/double_double.rs` | `add` |
| `dd-add-always-none` | `src/binary64/double_double.rs` | `add` |
| `dd-add-returns-zero` | `src/binary64/double_double.rs` | `add` |
| `dd-add-wrong-high-right` | `src/binary64/double_double.rs` | `add` |
| `dd-subtract-wrong-sign` | `src/binary64/double_double.rs` | `subtract` |
| `dd-subtract-negates-left` | `src/binary64/double_double.rs` | `subtract` |
| `dd-subtract-always-none` | `src/binary64/double_double.rs` | `subtract` |

The target of this name in the earlier implementation has 25 mutants too
(`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:verification/targets.json`).
One of them, `dd-two-sum-wrong-operand`, edits `two_sum`, which the target here
does not translate; `binary64-eft` registers that edit as
`two-sum-wrong-operand`, and `dd-normalize-wrong-operand` stands in its place
here.

### Hypotheses of the targets for directed rounding, intervals and double-double arithmetic

The generated code declares the eighteen functions below without a body. What
the statements of a target need of them, they take as hypotheses, which
`Kalyx.Statements.Binary64Directed.Code`,
`Kalyx.Statements.Binary64Interval.Code` and
`Kalyx.Statements.Binary64DoubleDouble.Code` define. None is a Lean axiom, and
none is proved in Lean of the functions of Rust. The three modules share names.
In the first and in the third, `DeliversAdd`, `DeliversMul`, `DeliversFma` and
`DeliversTwoSum` say the same, each time of the private functions of its own
file; `DeliversAdd` is about the sum rounded to nearest. In the second,
`DeliversAdd`, `DeliversMul`, `DeliversDiv` and `DeliversSqrt` are other
hypotheses, about the directed operations; `DeliversAdd` is about the directed
sum. `TextReturns` of the second and of the third is about the function `text`
of its own file. In the table, $P$ is the provider of the six operations for
which a statement speaks, and the third column names the statements that take
the hypothesis. Each of these statements is proved under the hypotheses that it
takes.

| Target | Function | Hypothesis and the statements that take it | What it says | What supports it |
| --- | --- | --- | --- | --- |
| `binary64-directed` | `nearest_add` | `DeliversAdd`: `AddRefines`, `SubRefines`, `DirectedCodeRoundings`, `DirectedVectorWitnesses` | It returns for all operands; the result decodes to that of `P.add`, under `Primitives.Refines` the sum rounded to nearest, ties to even; when it is NaN, nothing on its bits | The hardware; the [comparisons with exact rationals](#reproducibility-and-test-obligations) and the [symbol check](#compiled-artifact-symbol-check-no-libm-no-library-fma). Review: it is one call of `primitive::add` |
| `binary64-directed` | `nearest_mul` | `DeliversMul`: `MulRefines`, `DirectedCodeRoundings`, `DirectedVectorWitnesses` | It returns for all operands; the result decodes to that of `P.mul`, under `Primitives.Refines` the product rounded to nearest, ties to even; when it is NaN, nothing on its bits | The hardware; the [comparisons with exact rationals](#reproducibility-and-test-obligations) and the [symbol check](#compiled-artifact-symbol-check-no-libm-no-library-fma). Review: it is one call of `primitive::mul` |
| `binary64-directed` | `nearest_div` | `DeliversDiv`: `DivRefines`, `DirectedCodeRoundings`, `DirectedVectorWitnesses` | It returns for all operands; the result decodes to that of `P.div`, under `Primitives.Refines` the quotient rounded to nearest, ties to even; when it is NaN, nothing on its bits | The hardware; the [comparisons with exact rationals](#reproducibility-and-test-obligations) and the [symbol check](#compiled-artifact-symbol-check-no-libm-no-library-fma). Review: it is one call of `primitive::div` |
| `binary64-directed` | `nearest_sqrt` | `DeliversSqrt`: `SqrtRefines`, `DirectedCodeRoundings`, `DirectedVectorWitnesses` | It returns for all operands; the result decodes to that of `P.sqrt`, under `Primitives.Refines` the square root rounded to nearest, ties to even; when it is NaN, nothing on its bits | The hardware; the [comparisons with exact rationals](#reproducibility-and-test-obligations) and the [symbol check](#compiled-artifact-symbol-check-no-libm-no-library-fma). Review: it is one call of `primitive::sqrt` |
| `binary64-directed` | `nearest_fma` | `DeliversFma`: `MulRefines`, `DivRefines`, `SqrtRefines`, `DirectedCodeRoundings`, `DirectedVectorWitnesses` | It returns for all operands; the result decodes to that of `P.fma`, under `Primitives.Refines` $a b + c$ rounded once to nearest, ties to even; when it is NaN, nothing on its bits | The hardware; the [comparisons with exact rationals](#reproducibility-and-test-obligations) and the [symbol check](#compiled-artifact-symbol-check-no-libm-no-library-fma). Review: it is one call of `primitive::fma` |
| `binary64-directed` | `sum_and_error` | `DeliversTwoSum`: `AddRefines`, `SubRefines`, `DirectedCodeRoundings`, `DirectedVectorWitnesses` | It returns for all operands; the two results decode to the TwoSum of the operands, the rounded sum and its error. That TwoSum is exact is no part of it | `TwoSumRefines` of `binary64-eft`, proved under `Primitives.Refines` and its hypotheses on `add` and `sub` of the primitive module. Review: it is one call of `two_sum` |
| `binary64-interval` | `directed::add` | `DeliversAdd`: `IntervalAddRefines`, `IntervalCodeInclusion`, `IntervalCodeEndpoints`, `IntervalVectorWitnesses` | It returns for all operands; the two results decode to those of `Primitives.directedAdd`, the corner where the error of `two_sum` is not finite included | `AddRefines` of `binary64-directed`, proved under `Primitives.Refines` and the hypotheses of that target. Review: the two texts agree |
| `binary64-interval` | `directed::sub` | `DeliversSub`: `IntervalSubtractRefines`, `IntervalCodeInclusion`, `IntervalCodeEndpoints`, `IntervalVectorWitnesses` | It returns for all operands; the two results decode to those of `Primitives.directedSub`, the corner where the error of `two_sum` is not finite included | `SubRefines` of `binary64-directed`, proved under `Primitives.Refines` and the hypotheses of that target. Review: the two texts agree |
| `binary64-interval` | `directed::mul` | `DeliversMul`: `ProductRefines`, `IntervalMultiplyRefines`, `IntervalCodeInclusion`, `IntervalCodeEndpoints`, `IntervalVectorWitnesses` | It returns for all operands; the two results decode to those of `Primitives.directedMul` | `MulRefines` of `binary64-directed`, proved under `Primitives.Refines` and the hypotheses of that target. Review: the two texts agree |
| `binary64-interval` | `directed::div` | `DeliversDiv`: `IntervalReciprocalRefines`, `IntervalDivideRefines`, `IntervalCodeInclusion`, `IntervalCodeEndpoints`, `IntervalVectorWitnesses` | It returns for all operands; the two results decode to those of `Primitives.directedDiv` | `DivRefines` of `binary64-directed`, proved under `Primitives.Refines` and the hypotheses of that target. Review: the two texts agree |
| `binary64-interval` | `directed::sqrt` | `DeliversSqrt`: `IntervalSqrtRefines`, `IntervalCodeInclusion`, `IntervalCodeEndpoints`, `IntervalVectorWitnesses` | It returns for all operands; the two results decode to those of `Primitives.directedSqrt` | `SqrtRefines` of `binary64-directed`, proved under `Primitives.Refines` and the hypotheses of that target. Review: the two texts agree |
| `binary64-interval` | `text` | `TextReturns`: `NewRefines`, `IntervalReciprocalRefines`, `IntervalDivideRefines`, `IntervalSqrtRefines`, `IntervalCodeInclusion`, `IntervalCodeEndpoints`, `IntervalVectorWitnesses` | It returns for every message; what it returns is not said | `String::from` of the standard library. Review: it is one call of it |
| `binary64-double-double` | `nearest_add` | `DeliversAdd`: `AddRefines`, `SubtractRefines`, `MultiplyRefines`, `DoubleDoubleCodeNormalized`, `DoubleDoubleCodeAddBound`, `DoubleDoubleCodeSubBound`, `DoubleDoubleCodeMulBound`, `DoubleDoubleVectorWitnesses` | It returns for all operands; the result decodes to that of `P.add`, under `Primitives.Refines` the sum rounded to nearest, ties to even; when it is NaN, nothing on its bits | The hardware; the [comparisons with exact rationals](#reproducibility-and-test-obligations) and the [symbol check](#compiled-artifact-symbol-check-no-libm-no-library-fma). Review: it is one call of `primitive::add` |
| `binary64-double-double` | `nearest_mul` | `DeliversMul`: `MultiplyRefines`, `DoubleDoubleCodeNormalized`, `DoubleDoubleCodeMulBound`, `DoubleDoubleVectorWitnesses` | It returns for all operands; the result decodes to that of `P.mul`, under `Primitives.Refines` the product rounded to nearest, ties to even; when it is NaN, nothing on its bits | The hardware; the [comparisons with exact rationals](#reproducibility-and-test-obligations) and the [symbol check](#compiled-artifact-symbol-check-no-libm-no-library-fma). Review: it is one call of `primitive::mul` |
| `binary64-double-double` | `nearest_fma` | `DeliversFma`: `MultiplyRefines`, `DoubleDoubleCodeNormalized`, `DoubleDoubleCodeMulBound`, `DoubleDoubleVectorWitnesses` | It returns for all operands; the result decodes to that of `P.fma`, under `Primitives.Refines` $a b + c$ rounded once to nearest, ties to even; when it is NaN, nothing on its bits | The hardware; the [comparisons with exact rationals](#reproducibility-and-test-obligations) and the [symbol check](#compiled-artifact-symbol-check-no-libm-no-library-fma). Review: it is one call of `primitive::fma` |
| `binary64-double-double` | `sum_and_error` | `DeliversTwoSum`: `NormalizeRefines`, `FromPartsRefines`, `AddRefines`, `SubtractRefines`, `MultiplyRefines`, `DoubleDoubleCodeNormalized`, `DoubleDoubleCodeConstruction`, `DoubleDoubleCodeAddBound`, `DoubleDoubleCodeSubBound`, `DoubleDoubleCodeMulBound`, `DoubleDoubleVectorWitnesses` | It returns for all operands; the two results decode to the TwoSum of the operands, the rounded sum and its error. That TwoSum is exact is no part of it | `TwoSumRefines` of `binary64-eft`, proved under `Primitives.Refines` and its hypotheses on `add` and `sub` of the primitive module. Review: it is one call of `two_sum` |
| `binary64-double-double` | `product_and_error` | `DeliversTwoProduct`: `MultiplyRefines`, `DoubleDoubleCodeNormalized`, `DoubleDoubleCodeMulBound`, `DoubleDoubleVectorWitnesses` | It returns for all operands; the two results decode to the TwoProduct of the operands, the rounded product and the fused multiply-add of the operands and the negated product. That TwoProduct is exact, for which `TwoProductExactHolds` states the condition, is no part of it | `TwoProductRefines` of `binary64-eft`, proved under `Primitives.Refines` and its hypotheses on `mul` and `fma` of the primitive module. Review: it is one call of `two_product` |
| `binary64-double-double` | `text` | `TextReturns`: `NonfiniteInputRefines`, `FromBinary64Refines`, `FromPartsRefines`, `DoubleDoubleCodeNormalized`, `DoubleDoubleVectorWitnesses` | It returns for every message; what it returns is not said | `String::from` of the standard library. Review: it is one call of it |

1. A hypothesis that names an operation of `P` is taken for the same provider
   `P` as the conclusion; `DeliversTwoSum`, `DeliversTwoProduct` and
   `TextReturns` name none. The docstring of a statement and the `reason` of a
   cut in `verification/targets.json` say which theorem takes which hypothesis.
   In the first two targets, the refinement statements of the five directed
   helpers, `DirectedCodeRoundings`, `IntervalCodeInclusion`,
   `IntervalCodeEndpoints` and the vectors of the functions that reach a cut
   function other than `text` also take `P.Refines`, which is the hypothesis
   `Primitives.Refines` above. The refinement statements of `binary64-interval`
   do not take it: those that name `P` are stated for every `P` whose directed
   operations the cut functions deliver. In `binary64-double-double`, the
   refinement statements of `normalize`, `from_parts`, `add`, `subtract` and
   `multiply`, `DoubleDoubleCodeNormalized`, the three statements about the
   error bounds and the vectors of `add`, `subtract` and `multiply` take it.
   `DoubleDoubleCodeConstruction` speaks of finite parts alone, for which the
   code builds no fault, so it does not take `TextReturns`.
2. The five hypotheses on the directed helpers are what `AddRefines`,
   `SubRefines`, `MulRefines`, `DivRefines` and `SqrtRefines` state for the same
   `P`. These conclusions are proved in `binary64-directed`, under
   `Primitives.Refines` and the hypotheses of the first six rows, on which these
   five therefore rest as well, and about the translation of that target. Each
   target translates the code on its own, so no theorem joins the two; that the
   texts agree is checked by review, and in `binary64-interval` the five stay
   hypotheses. The same holds for `DeliversTwoSum` and the proved statement
   `TwoSumRefines` of `binary64-eft`, whose hypotheses are `Primitives.Refines`
   and those on `add` and `sub` of the primitive module, and for
   `DeliversTwoProduct` and the proved statement `TwoProductRefines`, whose
   hypotheses are `Primitives.Refines` and those on `mul` and `fma`. So the
   statements of `binary64-double-double` that take `DeliversTwoSum` rest on the
   hardware subtraction too, although `double_double.rs` never calls
   `primitive::sub` and no hypothesis of this target names it.
3. Nothing is assumed or stated about the bits of a NaN that a cut function
   returns. The statements of `binary64-double-double` compare all bits of a
   stored number all the same: a part that comes from a cut function has passed
   a check that it is finite, and two finite patterns of one datum are equal.
4. Where the rounded sum of finite operands is finite and the error of `two_sum`
   is not, `add` and `sub` return the two neighbours of the rounded sum, which
   `AddRefines` and `SubRefines` state; as roundings of the exact sum,
   `DirectedCodeRoundings` and `IntervalCodeInclusion` state only that it lies
   between them. In `double_double.rs` such a sum gives `None`, as
   `NormalizeRefines` states; the error of `two_sum` depends on the order of its
   operands, so the exchanged operands may have a result.
5. The kind of a fault, and that it has no span and no cause frame, is stated
   and follows from the translated `Error::new`. Its message is not stated,
   because the function `text` of either file is assumed only to return.
6. `DirectedPremisesSatisfiable`, `IntervalPremisesSatisfiable` and
   `DoubleDoublePremisesSatisfiable`, which are proved without a hypothesis,
   state for their target that the hypotheses can be met together and that each
   excludes some wrong function; they do not show that the functions of Rust
   meet them.

## Not yet

| Capability | Planned release | Notes |
| --- | --- | --- |
| Public `RealBall` bridge exposure (`Binary64Interval::{from_real_ball, to_real_ball}`, `DoubleDouble::to_real_ball`) | 0.3 | Remains `pub(crate)` in `src/binary64/conversion.rs` until `RealBall` is exposed publicly. |
| Double-double division and square root | 0.6 | Outside the release 0.3 double-double core (`add`, `sub`, `mul`); planned for release 0.6. |
| Binary64 matrices, numerical linear algebra, and the a-posteriori verification bridge | 0.6 | Planned for release 0.6. |

## Current deviations

None: all implemented binary64 scalar modules (`src/binary64.rs`,
`src/binary64/primitive.rs`, `src/binary64/error_free.rs`,
`src/binary64/directed.rs`, `src/binary64/normalize.rs`,
`src/binary64/interval.rs`, `src/binary64/double_double.rs`,
`src/binary64/elementary.rs`, `src/binary64/elementary/`,
`src/binary64/conversion.rs`) and their tests follow every rule above (0
deviations).
