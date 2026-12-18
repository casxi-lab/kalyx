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

**Status.** Crate-internal foundation (`pub(crate) mod binary64;`) covering
IEEE 754 bit-pattern data and integer bit operations (`src/binary64.rs`), the
sole `f64` primitive module (`src/binary64/primitive.rs`), error-free
transformations (`src/binary64/error_free.rs`), directed-rounding helpers
(`src/binary64/directed.rs`), and positive finite normalization
(`src/binary64/normalize.rs`), together with the exact-rational oracle in
`src/test_support/binary64.rs` and unit/property tests in
`src/binary64/tests.rs`, `src/binary64/directed.rs`, and
`src/binary64/normalize.rs`. Outward-rounded intervals, double-double
arithmetic, reproducible elementary functions, and explicit rational
conversions follow in release 0.3.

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
- **Bit-pattern representation.** A datum is held in a crate-internal `Copy`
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
- **NaN class only.** The path distinguishes only whether a datum is NaN. No
  function reads, stores, or branches on the sign bit or payload bits of a NaN,
  and a NaN returned by a scalar operation may carry any NaN bit pattern.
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
  preserves the exact sign. At future public boundaries, non-finite inputs are
  rejected as `OutsideDomain` errors and non-finite results from finite inputs
  are reported as a result state (`NonFinite`) without storing or returning
  non-finite data.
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
  for nonzero finite values (away from zero for clear sign bit, toward zero for
  set sign bit), map both zeros to $\pm 2^{-1074}$, map
  $\pm\mathit{maxFinite}$ to $\pm\infty$, keep $\pm\infty$ fixed in their own
  direction, and return NaN unchanged.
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
  most 52 iterations. Separating `normalize_positive` into
  `src/binary64/normalize.rs` isolates a pure integer proof target with zero
  floating-point primitives or elementary lookup tables.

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

`src/binary64/primitive.rs` is intentionally excluded from the module list and
cut during extraction: Charon and Aeneas do not translate raw `f64` arithmetic,
so the six hardware primitives enter refinement theorems as external
declarations over `Binary64` backed by a primitive-agreement hypothesis (never
a Lean axiom), while all statements quantify over decoded values so NaN bit
patterns never constrain determinism. Because `src/binary64/primitive.rs` is
cut during extraction and carries no refinement mutants, primitive rounding and
special-value faults (ties-to-odd rounding, `infinity * 0`, and `(+0) + (-0)`
sign) are guarded by the exact-rational oracle and negative tests.

The module list of the component checked by the `subset` step of
`cargo xtask check` holds the four extractable modules:

```paths
src/binary64.rs
src/binary64/error_free.rs
src/binary64/directed.rs
src/binary64/normalize.rs
```

## Not yet

| Capability | Planned release | Notes |
| --- | --- | --- |
| Outward-rounded `Binary64Interval`, `DoubleDouble` (`add`, `sub`, `mul`), reproducible scalar elementary functions, and explicit rational/ball conversions | 0.3 | Remaining release 0.3 binary64 scalar modules and tests. |
| Double-double division and square root | 0.6 | Outside the release 0.3 double-double core (`add`, `sub`, `mul`); planned for release 0.6. |
| Binary64 matrices, numerical linear algebra, and the a-posteriori verification bridge | 0.6 | Planned for release 0.6. |
| Lean 4 specification and A3 refinement targets for the scalar cores | 0.3 | Follows once the scalar modules are complete. |

## Current deviations

None: all implemented binary64 scalar modules (`src/binary64.rs`,
`src/binary64/primitive.rs`, `src/binary64/error_free.rs`,
`src/binary64/directed.rs`, `src/binary64/normalize.rs`) and their tests follow
every rule above (0 deviations).
