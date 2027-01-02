# Repository instructions

- kalyx is the computer algebra library of casξ: the Rust package `kalyx` at
  the repository root, with a library and a command-line program, built from
  its foundations. The Rust workspace `xtask/` holds the repository checks,
  which CI runs as `cargo xtask check`, and the proof tooling of
  `cargo xtask formal`; one of the checks, the allocation check in
  `checks/allocation/`, is a workspace of its own, and so is the crate `repl/`
  of the interactive session. The counting allocator of the allocation check and
  the libc calls of the checks and proof tooling, in
  `xtask/src/formal/process.rs` and in the tests of `xtask/src/check.rs` and
  `xtask/src/formal/run.rs`, are the only `unsafe` code that the checks build.
- The library is an ordinary Rust `std` library for 64-bit targets. Keep exact
  values exact. Pass a request-local context through parsing and computation,
  and check limits, the deadline and cancellation before potentially expensive
  work; these checks are cooperative.
- Library code follows these rules. `unsafe` code is forbidden, and
  floating-point arithmetic operators are denied everywhere except the single
  registered binary64 primitive module (`src/binary64/primitive.rs`); non-test
  code in the frozen 0.1-0.2 exact-path modules (all 17 baseline module roots
  under `src/` plus `src/lib.rs` and `src/main.rs`) must not reference
  `binary64` or `Binary64` (except a plain non-inline `mod binary64;` without
  `#[path]` in `src/lib.rs`), and non-test calls to `mul_add` (and
  `allow`/`expect` of `clippy::disallowed_methods`) are restricted to direct
  top-level `fn fma` of `src/binary64/primitive.rs`. The compiled library and
  those of its dependencies must not reference platform math library (`libm`),
  compiler-rt `powi`, or library `fma` symbols, nor `libkalyx*.rlib` and
  `libsha2-*.rlib` runtime CPU-probing / hardware SHA-256 backend symbols. The release profile keeps overflow checks. Non-test
  code uses no threads, hash containers, `RandomState`, `SystemTime`,
  `thread_local!`, `catch_unwind`, `static mut` or the transcendental functions
  of the platform math library, and constructs the context only in the command
  entry and the program. Non-test code makes no explicit panic (`unwrap`,
  `expect`, `panic!`, `unreachable!`, `todo!`, `unimplemented!`), and every
  `#[allow]` states its reason. Non-test code uses only the `std` paths and
  `std`-only `f64` primitive methods listed in
  [guard/std-paths.txt](guard/std-paths.txt), and `src/main.rs` alone also
  those of [guard/bin-std-paths.txt](guard/bin-std-paths.txt). The library
  without `src/main.rs` uses nothing below `std::env`, `std::io` and
  `std::process`, which `cargo xtask interfaces` checks when it
  [exports](CONTRIBUTING.md#standard-library-interfaces) the interfaces that
  the library and its dependencies use. The library's
  only direct third-party dependencies are num-bigint, num-rational and
  num-traits (wrapped by the `number` module) and `sha2` (exact-pinned to
  `=0.11.1` with `default-features = false` and compiled with the software
  backend via `.cargo/config.toml`, wrapped solely by `src/digest.rs`);
  `Cargo.lock` may hold only the packages listed in
  [guard/crates.txt](guard/crates.txt), and adding a dependency is a reviewed
  change of its own. The packages that handle a signal belong to `repl/` alone,
  whose lock file holds the packages of
  [guard/repl-crates.txt](guard/repl-crates.txt). `cargo xtask check` enforces
  these rules, within the limits that [CONTRIBUTING](CONTRIBUTING.md#guard)
  states: the compiler and Clippy check the attributes and lints in
  `Cargo.toml`, `src/lib.rs` and `clippy.toml` (where the 15 `f64` entries
  resolve inherent `f64` methods), the `kalyx-symbols` step checks the
  compiled libraries of the dependency closure for `libm`, compiler-rt `powi`
  and library `fma` symbols, and those of `kalyx` and `sha2` for runtime
  CPU-probing / hardware SHA-256 backend symbols, and the
  guard step checks trait-path forms, exact-path isolation, single-caller
  `sha2` isolation, lint suppressions, and the rest, including the release
  profile, the license and the rules of `repl/`. Extending any of the lists is
  a reviewed change of its own.
- Public interfaces follow the
  [public API conventions](docs/conventions/public-api.md). Components follow
  the tiers and design rules of the [architecture](docs/architecture.md);
  a change to a component's tier, first caller or foundation rule updates
  that document in the same change.
- Code that is to become a proof target is written in the subset of Rust that
  Charon and Aeneas translate into Lean 4, and its files are listed in the
  module list of its contract, which the `subset` step of `cargo xtask check`
  checks; [formal verification](docs/formal-verification.md) describes the
  proof tooling. No proof target is registered yet.
- Code taken over from the earlier implementation of the casξ computer algebra
  system is ported module by module, never copied wholesale. Each port adds a
  row to [PORTING.md](PORTING.md) in the same change, with its source written
  as `cas-project@<full commit SHA>:<path>`, where `cas-project` names the
  earlier implementation. A known deviation of the source is either corrected,
  with a test that rejects it, or recorded as a limitation; it is never
  carried over silently. Ported code is tested again here: tests, proofs and
  results of the earlier implementation are not evidence for kalyx.
- The proof tooling is taken over from krepi at a fixed commit, file by
  file, either byte for byte or with only the names of kalyx, except for the
  parts that kalyx needs of its own; each file is recorded in
  [PORTING.md](PORTING.md) in the same change, with its source written as
  `krepi@<full commit SHA>:<path>`. Third-party files of the tooling keep
  their own license.
- Write all documentation and code comments in English, for a person who uses
  or builds on the library: what it does, how to run it, its limits, and
  commands that actually run. Present as available only what the library ships
  today, and mark plans as plans. Call the device casξ; use `casxi` where only
  ASCII is allowed, such as identifiers and paths. Write mathematics in
  Markdown as LaTeX: `$...$` inline and `math` fenced blocks for display.
- Requirement identifiers that label requirements within a component may
  appear in documents and code. Milestone, task, proposal and decision
  numbers, stage codes, agent narratives, review histories and evidence
  ledgers are kept in the project's coordination records outside this
  repository and appear in no document here.
- Use English Conventional Commit subjects of at most 72 characters and the
  local `.githooks/commit-msg` hook; the check applies the same header rules
  to every commit of a change. Preserve history. Do not change global Git
  configuration, create remotes, tags or releases, or publish without
  authorization.
- Write the library and the repository checks in Rust 2024, formatted with
  rustfmt and free of Clippy warnings, with unit tests in `#[cfg(test)]`
  modules next to the code. A change to a check adds tests for the cases it
  rejects.
- Before committing, run `git diff --check` and `git diff --cached --check`
  and review the staged diff. Continuous integration runs the lanes of
  `cargo xtask check` on every pull request, and that run decides: its checks
  must pass on the head of the pull request before it merges, and a local run
  does not replace them. They format-check, lint and test the package, the
  interactive session and the checks, check the Lean sources and the provable
  subset, run the guard and run the formal step;
  [CONTRIBUTING](CONTRIBUTING.md#checks) describes the lanes and steps, and
  lists every required check.
