# Binary64 scalars

This contract states the controlled floating-point guardrails and mechanical
checks for the binary64 scalar path (`src/binary64/`). The
[architecture](../../architecture.md#components) places binary64 scalars among
the planned release 0.3 foundations, and [AGENTS](../../../AGENTS.md) and
[CONTRIBUTING](../../../CONTRIBUTING.md#guard) state the repository-wide rules
and checks.

**Status.** Guardrails and mechanical checks are in place ahead of the
implementation; no `src/binary64/` modules are implemented yet. The binary64
primitive module, error-free transformations, directed rounding, outward-rounded
intervals, double-double arithmetic, reproducible elementary functions,
rational conversions and full component requirements are planned for release
0.3.

## Guardrails

Every rule below is enforced mechanically by `cargo xtask check` before any
binary64 implementation code enters `src/`.

### Floating-point lint allowlist

- `Cargo.toml` and `src/lib.rs` deny `clippy::float_arithmetic` across every
  target of the package.
- The `guard` step of `cargo xtask check` registers a single-entry allowlist,
  `["src/binary64/primitive.rs"]`, for non-test suppressions of
  `clippy::float_arithmetic`.
- Outside `src/binary64/primitive.rs`, any non-test `allow` or `expect`
  attribute (directly, inside a non-test `cfg_attr`, or inside a macro body)
  that suppresses `clippy::float_arithmetic` or `float_arithmetic` fails the
  `guard` step.
- Broad lint groups (`clippy::restriction`, `clippy::style`, `clippy::all`,
  and `warnings`) are rejected in non-test `allow` and `expect` attributes
  across the entire package, including `src/binary64/primitive.rs`.

### Exact-path isolation

- Non-test code outside `src/binary64.rs` and `src/binary64/` must not
  reference the `binary64` module or the `Binary64` type through `use` imports,
  qualified paths, type references, macro tokens, or nested module declarations.
- The crate root `src/lib.rs` may declare `mod binary64;` when the module
  lands, without importing or referencing `binary64` items inside exact-path
  code.
- Struct fields named `binary64` (such as the registry slot field holding
  `FunctionBinary64`) are distinct from module and `Binary64` type references.

### Standard-library and disallowed-method boundaries

- [guard/std-paths.txt](../../../guard/std-paths.txt) admits only two
  `std`-only `f64` primitive methods, `f64::mul_add` and `f64::sqrt`, in
  addition to the allowed `std::...` paths. Any `f64::...` entry naming a
  transcendental function of the platform math library is rejected even if
  listed.
- [clippy.toml](../../../clippy.toml) disallows 115 methods across every target
  (including tests): the 25 transcendental functions of the platform math
  library on `f32`, `f64`, `num_traits::float::Float` and
  `num_traits::real::Real` (100 entries), plus 15 `f64` methods forbidden on
  the reproducible path:
  - `f64::powi`;
  - eight rounding and Euclidean division/remainder methods: `f64::floor`,
    `f64::ceil`, `f64::round`, `f64::round_ties_even`, `f64::trunc`,
    `f64::fract`, `f64::rem_euclid`, `f64::div_euclid`;
  - five min/max/clamp methods whose NaN and signed-zero semantics do not match
    the binary64 contract: `f64::min`, `f64::max`, `f64::minimum`,
    `f64::maximum`, `f64::clamp`;
  - `f64::mul_add`.
- Non-test calls to `mul_add` (`.mul_add(` or `f64::mul_add`) and non-test
  `allow`/`expect` attributes for `clippy::disallowed_methods` are permitted
  only inside the top-level `fn fma` of `src/binary64/primitive.rs`. Inside
  that `fn fma`, the `guard` step still rejects calls to any of the other 14
  disallowed `f64` methods as well as all platform math transcendental
  functions.

### Compiled artifact symbol check (no libm, no library `fma`)

Source-level linting cannot alone guarantee that LLVM lowers `f64::mul_add` and
`f64::sqrt` to hardware instructions rather than external library calls on a
given build target. The `kalyx-symbols` step of `cargo xtask check`
(`xtask/src/symbols.rs`) verifies the compiled library artifacts mechanically:

1. **Artifacts built.** The step runs `cargo build --lib --locked` (`dev`
   profile) and `cargo build --lib --release --locked` (`release` profile) with
   JSON artifact output and collects every `.rlib` produced for the `kalyx`
   library target.
2. **Archive and symbol-table inspection.** Each `.rlib` is parsed directly in
   `xtask` without depending on host `nm` flags or LLVM bitcode readers:
   - The `ar` container parser supports both BSD extended filenames (`#1/<len>`,
     used on macOS) and GNU extended filename tables (`//` and `/<offset>`,
     used on Linux), skips symbol-index and Rust metadata members
     (`lib.rmeta`, `lib.rmeta-link`), and inspects every compiled object member.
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
   - any platform math library (`libm`) transcendental function (`sin`, `cos`,
     `tan`, `sincos`, `__sincos_stret`, `asin`, `acos`, `atan`, `atan2`,
     `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `exp`, `exp2`, `expm1`,
     `log`, `log2`, `log10`, `log1p`, `pow`, `cbrt`, `hypot`, their `f`/`l`
     precision variants, and compiler-rt `__powidf2`/`__powisf2`);
   - any platform math rounding, remainder, or library square-root symbol
     (`fmod`, `remainder`, `floor`, `ceil`, `round`, `roundeven`, `trunc`,
     `rint`, `nearbyint`, `sqrt`, and their `f`/`l` variants);
   - any library fused multiply-add symbol (`fma`, `fmaf`, `fmal`, `__fma`,
     `__fmaf`, `__fmal`, or a Rust-mangled `libm`/`compiler_builtins` FMA
     symbol). Rust-mangled symbols defined by `kalyx` itself (such as a future
     `kalyx::binary64::primitive::fma` wrapper that lowers to hardware `fmadd`)
     do not match these names.
4. **Fail-closed behavior.** The step fails if either profile produces no
   `.rlib`, if an archive contains zero compiled object members, or if any
   non-metadata member cannot be parsed as a 64-bit ELF or 64-bit Mach-O
   object.
5. **Hardware lowering expectation and scope.** On supported 64-bit targets
   with hardware FMA and square root (AArch64 and x86-64 with the FMA target
   feature), `f64::mul_add` lowers to hardware `fmadd` / `vfmadd*sd` and
   `f64::sqrt` lowers to hardware `fsqrt` / `sqrtsd`, emitting zero `fma` or
   `sqrt` symbols. A build targeting an architecture or feature set that falls
   back to library `fma` emits an undefined `fma` symbol and fails the check.
   This check covers reproducible library builds on the build host; floating-point
   environment verification on target hardware devices belongs to the host
   system's acceptance checks and is outside this check's scope.

## Not yet

- `src/binary64/` modules (primitives, error-free transformations, directed
  rounding, intervals, double-double arithmetic, reproducible elementary
  functions, and rational conversions): planned for release 0.3.
- Detailed requirements, interface signatures, extractability module list, and
  vector replay entries: added together with the implementation modules in
  release 0.3.
- Binary64 matrices and numerical linear algebra: planned for release 0.6.
