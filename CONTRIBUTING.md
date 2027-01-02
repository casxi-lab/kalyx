# Contributing

kalyx is built from its foundations in this repository. The Rust package
`kalyx` at the repository root holds the library and the command-line
program. The Rust workspace `xtask/` holds the repository checks, with the
`xtask` alias in `.cargo/config.toml`, `rust-toolchain.toml`, the allow lists
of the guard in `guard/` and the CI workflow `.github/workflows/check.yml`; the
package `checks/allocation/`, a workspace of its own, holds the [allocation
check](#allocation-check) that the checks run, and `repl/`, another, the crate
of the [interactive session](#interactive-session). The proof tooling in
`xtask/src/formal/` and `verification/`, with its CI workflow
`.github/workflows/formal.yml`, is described in [formal
verification](docs/formal-verification.md).
These are the commands that apply today, run from the repository root:

```sh
git config --local core.hooksPath .githooks
rustup toolchain install
cargo build --locked
cargo xtask check
git diff --check
git diff --cached --check
```

The first command enables the commit message hook in `.githooks/commit-msg`.
The second installs the Rust toolchain that `rust-toolchain.toml` pins. The
third builds the library and the program, and `cargo xtask check` runs the
[checks](#checks), which format-check, lint and test the package, the
interactive session and the checks, check the Lean sources and the provable
subset, run the guard and run the formal step. The formal step runs
`cargo xtask formal check` and replays the vector fixture inside the pinned
proof-tool image, which runs host-built executables and therefore needs a
`linux-aarch64` host with Docker and the pinned image; on other hosts run
`cargo xtask check --skip-formal` and `cargo xtask formal check`. The last two
commands report whitespace errors in unstaged and staged changes.

A full local run of `cargo xtask check` is optional. Continuous integration
runs its lanes on every pull request, and the merge depends on that run, as
[Checks](#checks) describes.

## Library rules

[AGENTS](AGENTS.md) lists the rules that library code follows: interfaces,
panics and dependencies, the porting record, and documentation. Public
interfaces follow the
[public API conventions](docs/conventions/public-api.md), and components
follow the verification tiers and the foundation design rules of the
[architecture](docs/architecture.md). The
`kalyx-clippy`, `kalyx-symbols` and `guard` steps of the [checks](#checks)
enforce the rules for code, compiled library symbols, dependencies, the
release profile and the license, within the limits that the [guard](#guard)
section and the
[binary64 contract](docs/components/binary64/contract.md#guardrails) state.

## Porting record

Code taken over from the earlier implementation of the casξ computer algebra
system, which is not public, and the proof tooling taken over from krepi are
recorded in [PORTING.md](PORTING.md): one row per module or file, added in the
same change as the code. The record states where the code came from, what
changed and which tests were not carried over.

## Checks

`cargo xtask check` runs its steps in two segments of lanes (`lint` first,
then `debug`, `package` and `formal` in parallel), stopping all lanes on the
first failure or a stop signal (`--sequential` runs every step in one lane in
order; `--lanes <list>` selects a comma-separated subset of `lint`, `debug`,
`package` and `formal`; `--skip-formal` records the `formal` step as not run,
which CI does not accept; `--help` lists all options):

1. `lint` lane (segment 1): `fmt` and `clippy` with warnings as errors in
   the `xtask` workspace (`xtask/clippy.toml` keeps `xtask` independent of
   the root package's `clippy.toml`), followed by `kalyx-fmt` and
   `kalyx-clippy` with warnings as errors on the kalyx package at the
   repository root. For every target of the package, `Cargo.toml` forbids
   `unsafe` code and denies floating-point arithmetic
   (`clippy::float_arithmetic`, also denied on the library crate root in
   `src/lib.rs`), `unwrap`, `expect`, `panic!`, `unreachable!`, `todo!`,
   `unimplemented!` and an `#[allow]` without a `reason` (non-test
   suppression of `clippy::float_arithmetic` is restricted by the `guard`
   step solely to `src/binary64/primitive.rs`); `clippy.toml` allows
   `unwrap`, `expect` and `panic!` in tests, and disallows 115 methods
   across every target (including tests): the 25 transcendental functions of
   the platform math library (listed [below](#guard)) as methods of `f32` and
   `f64` and of the `Float` and `Real` traits of num-traits, plus 15 inherent
   `f64` methods forbidden on the reproducible floating-point path (`powi`,
   `floor`, `ceil`, `round`, `round_ties_even`, `trunc`, `fract`,
   `rem_euclid`, `div_euclid`, `min`, `max`, `minimum`, `maximum`, `clamp`,
   and `mul_add`, where `mul_add` may only be allowed inside direct top-level
   `fn fma` of `src/binary64/primitive.rs`). Clippy resolves the type, so
   calls resolving to inherent `f64` methods (including through a type alias)
   and to the 100 `f32`/`f64`/`Float`/`Real` libm entries are caught too; the
   `guard` step additionally catches trait-path forms (`Float::*`,
   `FloatCore::*`, `Real::*`, `MulAdd::*`, `::mul_add`) in non-test code;
2. `debug` lane (segment 2):
   - `test` (`cargo test --workspace --locked`) in the `xtask` workspace, which
     also compares the
     [standard library interfaces](#standard-library-interfaces) with their
     list and for that reads the sources of the dependencies;
   - `kalyx-allocation`: `cargo fmt --all --check`, `cargo clippy
     --all-targets --locked` with warnings as errors, `cargo test --locked`,
     which tests the verdict of the check on the runs that it rejects, and
     `cargo run --locked` on the [allocation check](#allocation-check) in
     `checks/allocation/`;
   - `kalyx-repl`: `cargo fmt --all --check`, `cargo clippy --all-targets
     --locked` with warnings as errors and `cargo test --locked` on the crate
     of the [interactive session](#interactive-session) in `repl/`;
   - `docs`: every relative link, image source and anchor in a Markdown file
     resolves to a tracked file or directory and, in a Markdown file, to a
     heading;
   - `commits`: every commit from the base to `HEAD` has a header that
     `.githooks/commit-msg` accepts. The base is the revision that the
     environment variable `CHECK_BASE` names; when it is unset, empty or all
     zeros, the base is the merge base of `origin/main` and `HEAD`;
   - `workflows`: every `.yml` or `.yaml` file below `.github/workflows/` is
     UTF-8 and one YAML document without anchors, aliases, merge keys,
     repeated keys or characters that YAML parsers read differently, and
     never mentions `pull_request_target` in any letter case, not even in a
     comment or through an escape; every job sets its own `permissions`; in
     a workflow that runs on `pull_request`, or whose `on` is missing, empty
     or unreadable, no job requests write access, references `secrets`,
     saves a cache (`actions/cache` or `actions/cache/save`) or calls a
     reusable workflow or local action, one of these workflows names the
     proof-tool image of `verification/image-pin.json` by its reference, and
     every mention of the image's repository in them is that reference;
   - `lean`: the source rules of the hand-written Lean in `verification/`,
     as [formal verification](docs/formal-verification.md#source-rules)
     states;
   - `subset`: the mechanical checks of the provable subset on the files of
     the module list of the contracts, and the compile-fail cases of the
     package, as
     [formal verification](docs/formal-verification.md#checks-in-cargo-xtask-check)
     states;
   - `guard`: the rules of the package that the compiler and Clippy do not
     check, described [below](#guard);
3. `package` lane (segment 2):
   - `kalyx-test` (`cargo test --locked`) on the kalyx package at the
     repository root. On the pinned stable toolchain, `compile_fail`
     documentation tests verify that the example fails to compile without
     checking annotated compiler error codes; `#[non_exhaustive]` is checked
     mechanically by `tests/root_names.rs`;
   - `kalyx-symbols`: builds the `kalyx` library target in both `dev` and
     `release` profiles (`cargo build --lib --locked` and `cargo build --lib
     --release --locked`) on supported 64-bit hosts (64-bit ELF on Linux and
     64-bit Mach-O on macOS) and inspects every compiled object member inside
     the `.rlib` archives of the library and of all its dependencies
     (`LC_SYMTAB` for 64-bit Mach-O and `SHT_SYMTAB`/`SHT_DYNSYM` for 64-bit
     ELF), failing if any object references or exports a platform math library
     (`libm`), compiler-rt `powi`, or library `fma`/`fmaf` symbol, or if one
     of `libkalyx*.rlib` and `libsha2-*.rlib` references or defines a runtime
     CPU-probing or hardware SHA-256/SHA-512 backend symbol, as the
     [binary64 contract](docs/components/binary64/contract.md#guardrails) and
     [encoding contract](docs/components/encoding/contract.md#content-digests)
     describe;
4. `formal` lane (segment 2): `formal`, which runs `cargo xtask formal check`
   on the host, probes Lake in the pinned proof-tool image, builds the xtask
   test executable and replays the vector fixture in the image
   ([Vectors in CI](docs/formal-verification.md#vectors-in-ci)).

The `docs`, `workflows`, `lean` and `guard` steps read only files that Git
tracks, so build output and ignored files do not change the result. The
`subset` step reads the tracked files too, but takes the targets of the root
package from `cargo metadata` on the working copy, and builds its compile-fail
cases in a copy of the tracked files. Add a new file to the index with
`git add` before running the check.

### Allocation check

The allocation check runs each of the 58 cases of
[the answer vectors](vectors/README.md), a request with an operand table, and
its number-field, numerical, value-model and session cases, each 100 times,
under the limits of the case and under a counting global allocator, and fails
unless every run leaves the live bytes of the process at their baseline, as the
[contract of the command entry](docs/components/command/contract.md#the-allocation-check)
states. It also checks the value encoding: it decodes 2,000 mutated encodings
within a bound on the live bytes, and encodes and decodes a value of every kind
100 times, also with a failure on the way, as the
[encoding contract](docs/components/encoding/contract.md#testing-obligations)
states. A global allocator implements the unsafe trait `GlobalAlloc`, and
the kalyx package forbids `unsafe` code in every target, so the check is the
package `checks/allocation/`, a workspace of its own outside the package that
depends on it by path, like `xtask/`. Its allocator wrapper and the libc
calls of the checks and proof tooling, in `xtask/src/formal/process.rs` and
in the tests of `xtask/src/check.rs` and `xtask/src/formal/run.rs`, are the
only `unsafe` code that the checks build: the manifest of the check denies
`unsafe`
code and undocumented unsafe blocks, and only the wrapper allows `unsafe`
code, with its reason, and states why each unsafe block is sound. The guard
does not scan the check, which is not code of the package, and checks its
lock file as [below](#guard).

The same program measures the [resource profile](docs/resource-profile.md)
of the library, the heap and the stack of each case and of deep inputs, when
it is run by hand with
`cargo run --locked --release --manifest-path checks/allocation/Cargo.toml -- profile`;
`cargo xtask check` does not run the profile.

### Interactive session

The program `kalyx-repl` is the
[interactive session](docs/components/repl/contract.md) of kalyx. Its crate,
`repl/`, is a workspace of its own that depends on kalyx by path, because the
handler of Ctrl-C comes from packages that the library must not have. Its lock
file is its own too, and holds the version and the packages of kalyx: when
`Cargo.lock` changes, so must `repl/Cargo.lock`. To keep the versions that the
root lock file has, start from it:

```sh
cp Cargo.lock repl/Cargo.lock
cargo metadata --format-version 1 --manifest-path repl/Cargo.toml > /dev/null
git diff repl/Cargo.lock
```

The second command adds the session and the packages that only it uses, each
at the newest version that its dependents admit, so review the difference.

### Guard

The guard reads every tracked `.rs` file outside `repl/`, `xtask/`,
`checks/allocation/`, `verification/`, `tests/`, `benches/` and `examples/`,
such as the files below `src/`, a build script and any other file under
`checks/`; such a file that is a symbolic link, a submodule or not UTF-8 is a
finding. It skips test code: an item, module, associated item, `let` statement
or macro statement marked `#[test]` or with a `#[cfg(...)]` that holds only in
test builds, such as `#[cfg(test)]`, and the file of a module that only test
code declares, as `#[cfg(test)] mod name;`, with the files of its submodules. A
`#[cfg(test)]` on an expression, field, variant or match arm does not exempt
it, and a file that scanned code also declares as `mod name;` is scanned, as
are always the roots of the crates of the package: `src/lib.rs`, `src/main.rs`,
`build.rs` and the files below `src/bin/`. The files are parsed as Rust, so
comments and string literals never count; the bodies of macros are read token
by token. The step fails, listing every finding with its file and line, when
non-test code holds:

- `std::thread` or a path below it; the identifiers `HashMap`, `HashSet`,
  `RandomState`, `SystemTime`, `thread_local`, `catch_unwind` and `include`
  wherever they appear, including names that the package defines; or a
  `static mut` item;
- a `#[path]` attribute, also inside a non-test `cfg_attr` or a macro; a macro
  metavariable `$` in an attribute; a macro that names a file module by a
  metavariable; or a file module named `main`. Like `include!`, each could
  compile `src/main.rs`, which has a list of `std` paths of its own, as a part
  of the library;
- a call `.name(` or a path `f32::name` or `f64::name`, where `name` is a
  transcendental function of the platform math library: `sin`, `cos`, `tan`,
  `sin_cos`, `asin`, `acos`, `atan`, `atan2`, `sinh`, `cosh`, `tanh`,
  `asinh`, `acosh`, `atanh`, `exp`, `exp2`, `exp_m1`, `ln`, `log`, `log2`,
  `log10`, `ln_1p`, `powf`, `cbrt` or `hypot`, or `.abs_sub(` /
  `f32|f64|Float|FloatCore|Real::abs_sub` (which lowers to `fdim`). The guard
  matches names, so `.log(` on any value counts; calls resolving through type
  aliases or generic bounds are checked by Clippy, as step 5 describes;
- outside `src/main.rs`, `src/command.rs` and `src/command/`, a path
  `Context::name` or `<Context as Trait>::name` with any `name`, so every
  associated function counts as constructing the context; a struct
  expression `Context { .. }`; an import that renames `Context`; or a type
  alias of `Context`. Inside the impl blocks of the context type, its
  constructors build the value as `Self`. The guard does not see a value
  built as `Self`, through an inferred `Default::default()` or through a
  conversion such as `From`; review keeps those to the command entry and
  the program;
- a path that starts with `std`, or a `std`-only `f64` primitive method
  (`f64::sqrt`, `f64::mul_add`), that
  [guard/std-paths.txt](guard/std-paths.txt) does not permit, except that
  `src/main.rs` may also use the paths of
  [guard/bin-std-paths.txt](guard/bin-std-paths.txt);
- outside `src/binary64/primitive.rs`, any non-test `allow` or `expect`
  attribute (directly, inside a non-test `cfg_attr`, or inside a macro body)
  suppressing `clippy::float_arithmetic` or `float_arithmetic`; anywhere in
  non-test code, an `allow` or `expect` of the broad lint groups
  `clippy::restriction`, `clippy::style`, `clippy::all`, or `warnings`, macro
  metavariable `$` indirection inside `allow(...)`/`expect(...)`, or forbidden
  lint tokens inside macro token streams outside `deny`/`warn`/`forbid`;
- in the frozen 0.1-0.2 exact-path modules (all 17 baseline module roots under
  `src/` plus `src/lib.rs` and `src/main.rs`), any reference to the `binary64`
  module or `Binary64` type (`use` import, qualified path, type reference,
  macro token, `#[path = "..."]`, `include!`, or module declaration other than
  a plain non-inline `mod binary64;` without `#[path]` in `src/lib.rs`), and
  inside `src/binary64.rs` or `src/binary64/`, any inherent `impl` on a type
  outside `binary64`;
- outside direct top-level `fn fma` of `src/binary64/primitive.rs`, any call
  `.mul_add(`, any path ending in `::mul_add` (including `f32::mul_add`,
  `f64::mul_add`, `Float::mul_add`, `MulAdd::mul_add`, and
  `<T as Float>::mul_add`), or `allow`/`expect` of
  `clippy::disallowed_methods`; anywhere inside or nested under that `fn fma`,
  any of the other 14 disallowed `f64` methods (`powi`, `floor`, `ceil`,
  `round`, `round_ties_even`, `trunc`, `fract`, `rem_euclid`, `div_euclid`,
  `min`, `max`, `minimum`, `maximum`, `clamp`) as method calls or qualified
  paths; and anywhere in non-test code, a path `f64::name`, `Float::name`,
  `FloatCore::name`, or `Real::name` for any of those 14 methods;
- outside `src/digest.rs`, any non-test reference, import, path, macro token,
  or `extern crate` naming the `sha2` crate.

An entry of `guard/std-paths.txt` is either a `std::...` path of at least two
segments or an `f64::...` path of two segments naming one of the two permitted
`std`-only `f64` primitive methods (`f64::mul_add`, `f64::sqrt`). A `std::`
entry permits that path and every path below it: `std::fmt` permits
`std::fmt::Display`, and `std::io::Write` permits `std::io::Write::flush` but
not `std::io::WriteFmt`. The guard checks the paths in `use` declarations,
expressions, types, patterns, macros and attributes, and expands `use` trees
first: `use std::{fmt, io::Write};` names `std::fmt` and `std::io::Write`,
and a glob `use std::fmt::*;` names `std::fmt`. Importing a module, as in
`use std::io;`, therefore needs the module itself in the list. The list holds
the process interface of the program (arguments, standard streams, the exit
code and `std::time::Instant`), the std re-exports of basic types and traits
of core and alloc, and the two permitted `std`-only `f64` primitive methods
(`f64::mul_add` and `f64::sqrt`). It never holds, and the guard rejects an
entry that would permit, `std::thread`, `std::thread_local`, `HashMap`,
`HashSet`, the rest of `hash_map` and `hash_set`, `RandomState`, `SystemTime`,
`UNIX_EPOCH`, `catch_unwind`, or any other `f64` method (including all
transcendental and disallowed `f64` methods). `guard/bin-std-paths.txt` has
the same form without `f64::` entries. It holds the paths with which the
program starts `kalyx-repl`, and an entry of `guard/std-paths.txt` that
permits one of them, or a part of one, is a finding.

`Cargo.lock` may hold only the package itself and the packages named in
[guard/crates.txt](guard/crates.txt), one name per line: today the `num-*`
packages for arbitrary-precision integers and rationals (which the `number`
module uses), their build dependency `autocfg`, and `sha2` with its transitive
closure for SHA-256 content digests. The lock file of the
allocation check, `checks/allocation/Cargo.lock`, may hold only the same
packages, the package itself and the check crate, and a `Cargo.toml` or
`Cargo.lock` elsewhere under `checks/` is a finding. `getrandom` and the
`rand`, `rayon` and `crossbeam` families (`rand_core`, `crossbeam-utils` and
the like) are rejected even if listed. The `license` field of the package in
`Cargo.toml` must be exactly `MIT`, and its `[profile.release]` table must
set `overflow-checks = true`. Extending any of the lists is a reviewed change
of its own.

The crate of the interactive session has rules of its own, which its
[contract](docs/components/repl/contract.md#guard-allowlist-and-repository-check-policy)
lists: `repl/Cargo.lock` holds kalyx, the session and exactly the packages of
[guard/repl-crates.txt](guard/repl-crates.txt); the manifest has only the
keys and the dependencies that the guard knows; no Rust source file from
elsewhere is compiled into the session; and none of the packages that handle a
signal is in the library.

In each of these lock files, the packages of the repository appear once, and
every other package has a source, which Cargo leaves out for a package from a
directory. The guard reads the lock files line by line, so one whose packages
it would read otherwise than Cargo, as in a form that Cargo reads but does not
write, is a finding.

`cargo xtask check --receipt <path>` also writes a format-3 JSON receipt of
the run to `<path>`, whether the check passes, fails or is interrupted. It
records the mode (`parallel` or `sequential`), the commit, whether the
working tree was clean before and after the run, the result and stop signal,
the `rustc` version, the lane layout and selected lanes, each step with its
lane, status (`passed`, `failed`, `tool failure`, `cancelled` or `not run`),
start offset, duration, detail and facts (such as the base and the number of
commits that the commits step checked, or the source files that the guard
read and the number of entries in each allow list), the runner image
(`ImageOS`, `ImageVersion`) and the GitHub Actions run (`GITHUB_RUN_ID`,
`GITHUB_RUN_ATTEMPT`, `GITHUB_EVENT_NAME`, `GITHUB_REF`, `GITHUB_SHA`); a
value the environment does not provide is `null`.

CI runs `.github/workflows/check.yml` on GitHub-hosted `ubuntu-24.04-arm`
runners for the head commit of every pull request to `main` and for every
push to `main`. The workflow splits into four jobs: `cargo xtask check`
runs `cargo xtask check --lanes lint,debug` under `.github/scripts/deadline.sh`
with `CHECK_BASE` set to the base commit of the pull request or the previous
head of `main` and uploads `check-receipt-<commit>-<attempt>`;
`package checks` runs `cargo xtask check --lanes package` under
`.github/scripts/deadline.sh` and uploads
`check-receipt-package-<commit>-<attempt>`; `formal step`
pulls the pinned proof-tool image, runs `cargo xtask check --lanes formal`
under `.github/scripts/deadline.sh`, requires the `formal` step in the
receipt to have passed and uploads `check-receipt-formal-<commit>-<attempt>`;
and `check summary` requires every other job to succeed. The workflow `formal`
runs the sharded proof gate as
[formal verification](docs/formal-verification.md#ci-job) describes. Eight
checks are required on `main`: `cargo xtask check`, `check summary`,
`formal fast`, `formal guard` and the four verdict checks `formal merge`,
`formal axioms`, `formal leanchecker` and `formal comparator`.
`package checks` and `formal step` are required through `check summary`. The
verdict checks pass on a pull request that does not affect the gate. On one
that does, they pass only in the run that adding the label `full-check`
starts: they fail before it, which is expected, and again after any later
event until the label is removed and added again.

### Standard library interfaces

`cargo xtask interfaces` exports the interfaces of the standard library that
the library and its dependencies name, and compares them with
[api/std-interfaces.txt](api/std-interfaces.txt). A host that brings its own
standard library reads from that file which paths, macros and `f64` methods of
`std` it has to provide, beside all of `core`, `alloc` and the prelude, which
the list takes for granted. Of the `std` paths listed today, only
`std::time::Instant` is more than a re-export of `core` or `alloc`.

The command reads the non-test code of the library from `src/lib.rs` on,
without the program `src/main.rs` and the interactive session, and of every
package that `cargo metadata` resolves for it outside tests, build scripts and
procedural macros, on any target. A package is listed as `core` when it is
`#![no_std]`, its features compile no `extern crate std`, and it needs no
package that loads `std`. The compiler then loads no `std` for it, and it has
no interface in the list. For every other package, the list holds the paths of
`std`, each as the entry of `guard/std-paths.txt` that permits it or, where
none does, as written, the macros that detect features of the processor, and
the methods of `f64` and `f32` that only `std` has. In a dependency the
methods are found by name, also where they belong to another type or where no
call from the library reaches them. Today every dependency is `core`, which
`default-features = false` in `Cargo.toml` keeps so for the packages of
numbers.

The list, and the rule that the library and its dependencies call no function
of the platform math library, hold for a build in which no other package turns
on the feature `std` of `num-bigint`, `num-integer`, `num-rational` or
`num-traits`: Cargo builds a package once with the features that all its users
ask for. `kalyx-symbols` checks only the build of this repository, so a
program that uses kalyx has to check its own, for example with
`cargo tree --edges features --invert num-traits`.

The command fails when the library or a dependency uses a path below
`std::env`, `std::fs`, `std::io`, `std::net`, `std::os`, `std::process` or
`std::thread`, one of the names and paths that the guard denies, such as
`HashMap`, a macro that prints, or `std` as a whole, as through `use std::*`
or under another name, and when the library uses a macro that detects features
of the processor. So the library itself writes no output and reads no
argument; only the message of a panic, which the panic handler of `std`
writes, is not covered. The command also fails when a file could go unread,
which is when a macro declares a file module, or a dependency with `std` has
an `include!` or a `#[path]` attribute, and when the export differs from the
file, which `cargo xtask interfaces --write` brings up to date. A test of
xtask makes the same comparison in `cargo xtask check`, so a change of the
code, of a dependency or of an entry of `guard/std-paths.txt` that changes the
list changes the file in the same pull request.

## Proof fields

A pull request with the label `spec` or `proof` gives the proof fields of
`.github/pull_request_template.md` at the end of its description, which
`cargo xtask formal guard` reads as
[formal verification](docs/formal-verification.md#guard) states. When
opening a pull request that is to carry `full-check`, open the pull request
first and add the label afterwards: opening a pull request with a label
triggers `opened` and `labeled` events in the same pull-request concurrency
group of `.github/workflows/formal.yml`, and one run can cancel the other,
also the one that would run the gate. The labels `spec` and `proof` may be
given at once, since the job `formal guard` judges the labels that the pull
request has when the job reads them. The guard
requires `Review`, `Approval` and `Approved-Statement-Hash` on every pull
request with the label `spec`. For a component at tier A2, whose
specification is checked and whose code is not proved, `Approval` gives the id of the same
A2 review as `Review`, and the owner checks such reviews by sampling; the
other fields are given as the template says. A pull request that removes an
entry of the module list of a contract, or makes one narrower, gives
`Module-List-Approval: <id>`, the id of the owner's approval of that change,
on a line of its own at the end of the description; a new entry needs none.

## Commit messages

Commit messages use English Conventional Commits with a header of at most 72
characters (counted in Unicode scalar values, not bytes), for example
`docs(readme): describe the build`. When a message has a body, leave a blank
line between the header and the body (ignoring `#` comment lines and any
content below the `git commit -v` scissors line); both `.githooks/commit-msg`
and the `commits` step of `cargo xtask check` enforce this. The accepted types
are `feat`, `fix`, `docs`, `style`, `refactor`, `perf`, `test`, `build`, `ci`,
`chore` and `revert`. Headers that start with `Merge `, `Revert `, `fixup! `
or `squash! ` are accepted as they are. Do not bypass the hook or change
global Git configuration.

## Documentation

Documentation is English and written for a person who uses or builds on the
library. It presents as available only what the library ships today, marks
plans as plans and shows only commands that run from this repository. Code
comments are English too, and mathematics is written as LaTeX. Milestone,
task, proposal and decision numbers, stage codes, agent narratives, review
histories and evidence ledgers belong in the project's coordination records
outside this repository and appear in no document here.

## License

kalyx is released under the [MIT License](LICENSE). The copyright holders are
the casξ Authors, listed in [AUTHORS](AUTHORS). Contributions are accepted
under the same license. Third-party files keep their own license: the patch
of Aeneas in `verification/tooling/` is under the
[Apache License 2.0](verification/tooling/LICENSE-Apache-2.0).
