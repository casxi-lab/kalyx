<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/logo-dark.svg">
  <img alt="kalyx" src=".github/assets/logo.svg" height="64">
</picture>

# kalyx

kalyx is the computer algebra library of casξ, a portable workstation for
mathematics, science and programming built on the Raspberry Pi 5. It is being
built to compute exact symbolic algebra, controlled-precision numerics and
typed continuous calculation for the casξ applications: kosmo, the casξ user
interface, will send it what you type and show what it computes. The name
comes from the Greek κάλυξ.

## What kalyx can do now

kalyx 0.2 delivers the first set of shared foundations and their exact symbolic
and algebraic capabilities, exposed through the Rust library (`kalyx`), the
library command entry (`kalyx::execute`, 65 registered operations in a single
[dispatch table](docs/components/command/contract.md#the-dispatch-table)), and
the command-line program `kalyx`:

- **Exact numbers, integer kernel and coefficient fields.** Arbitrary-precision
  integers and rationals (`kalyx::number`) with checked arithmetic, GCD/LCM,
  extended GCD, modular inverses and powers, and Chinese remaindering; the
  `CoefficientRing` and `CoefficientField` traits (`kalyx::coefficient`) over
  $\mathbb{Q}$, $\mathbb{Z}$, residue rings $\mathbb{Z}/n$, machine-word prime
  fields $\mathbb F_p$, polynomial rings over coefficient rings, and number
  fields $\mathbb{Q}(a)$ constructed from checked irreducible certificates.
- **Canonical term core, assumptions and function expressions.** Canonical
  terms (`kalyx::term`) with exact rationals, symbols, named constants $\pi$
  and $i$, real and complex algebraic constants (`root(p, k)`, `croot(p, k)`),
  registered calls over eleven elementary functions (`sin`, `cos`, `tan`,
  `asin`, `acos`, `atan`, `exp`, `log`, `sqrt`, `rootn`, `abs`), formal calls
  (`piecewise`, `derivative`, `substitute`), and conditions; an assumption
  system (`kalyx::assumptions`); and function values (`kalyx::functions`) with
  branch-safe local normalization (`simplify`, `fexpr`), scope-aware refinement
  (`f-refine`), assumption queries (`ask`, `f-ask`), simultaneous substitution
  and evaluation (`f-subs`, `subs`, `at`), symbolic differentiation (`f-diff`,
  `rat-diff`), and Taylor/Laurent series expansion (`f-series`).
- **Exact polynomial algebra over $\mathbb{Q}$.** Univariate expansion and
  differentiation (`expand`, `diff`), division with remainder (`divrem`),
  multimodular GCD and extended GCD (`gcd`, `gcdex`), resultant and
  discriminant (`resultant`, `discriminant`), composition (`compose`),
  square-free decomposition (`squarefree`), complete deterministic
  factorization via Berlekamp and Hensel lifting (`factor`), and partial
  fraction decomposition (`apart`); multivariate polynomial rings
  (`kalyx::multivariate`) with `lex`, `grlex`, `grevlex` and block elimination
  orders, ordered division (`mdiv`), evaluation (`mp-at`), substitution
  (`msubs`), partial derivatives (`mdiff`), multimodular GCD (`mgcd`), and
  complete factorization (`mfactor`).
- **Real roots, algebraic numbers, number fields and inequalities.** Real root
  isolation and interval refinement (`roots`, `count-roots`, `refine`) with
  `Completeness`; exact real and complex algebraic numbers (`alg`, `alg-root`,
  `radical`, `alg-compare`, `minpoly`, `alg-at`, `complex`, `complex-roots`,
  `complex-root`, `conjugate`, `norm2`, `principal-root`, `complex-minpoly`,
  `complex-at`, `complex-equal`, `complex-real`, `complex-imag`) with
  three-valued `Evidence` zero testing; embedded number fields and field
  elements (`number-field`, `field-element`, `field-value`); and canonical real
  sets and univariate rational inequalities with Boolean combinations
  (`interval`, `set`, `set-union`, `set-intersect`, `set-difference`,
  `set-complement`, `contains`, `ineq`, `rel-and`, `rel-or`, `rel-not`).
- **Shared result types and bounded execution.** `Evidence`, `Truth`,
  `Completeness` and `Guarantee` are defined once at the crate root. Every
  request runs under explicit `Limits` on work, input and output bytes,
  nesting depth, value node count and storage bytes, integer bits, exponents
  and frames, with cooperative deadlines and cancellation; exceeding a limit
  returns `ResourceLimit` naming the limit. Results serialize through
  `kalyx::command::serialize` as one tab-separated line per request (`value`,
  `answer`, `state`, `error`, `error-at` or, for a request that commits in a
  session, `committed`), specified byte for byte in
  [output lines](docs/semantics.md#output-lines).

The command-line program `kalyx` runs every operation of the dispatch table
except the nine that need a session, `session-set`, `session-get`,
`session-vars`, `session-clear`, `assume`, `assumptions`, `fn`, `call` and
`series-coeff`, which fail with `Unsupported` there. An
operation name, an optional variable and one input expression make a
request; operations that take additional operands (such as scopes, properties,
bindings, second polynomials, multivariate ring specifications, root indices
or interval bounds) take each by its role, with the option `--operand` or in
the fifth field of a line in line mode, as the library does with
`Request::with_operand`. `kalyx repl` starts the
[interactive session](#the-interactive-session), in which the nine run too.

The repository holds the Rust package `kalyx` (library and `kalyx` binary);
the crate `repl/` of the interactive session, the program `kalyx-repl`;
the repository checks run by CI on every pull request to `main` and every push
to `main`; the [porting record](PORTING.md) of code taken over from an earlier
implementation of the casξ computer algebra system and of proof tooling taken
over from krepi; and the [answer vectors](vectors/README.md) (58 base cases in
`vectors/r02.tsv` plus the full capability slices in `vectors/`), all replayed
by `cargo test --locked`. The proof tooling in `verification/` and
`xtask/src/formal/` provides `cargo xtask formal` (`run`, `guard`,
`toolchain-check`, `check`, `vectors`, `mutants`, `impact`, `merge` and
`receipt`) and the `lean`, `subset` and `formal` steps of `cargo xtask check`,
and CI runs the sharded proof gate; the four tier-A2 Lean specifications
(coefficient fields, term core, univariate polynomials, and multivariate
polynomials and monomial orders) register 155 proved statements (0 planned),
five tier-A3 targets carry 9 open obligations to release 0.3, and no Rust
implementation code of kalyx is proved yet
([formal verification](docs/formal-verification.md)).

## Build and run

Building needs the Rust toolchain that `rust-toolchain.toml` pins and a 64-bit
target; the crate does not compile for other pointer widths.

```sh
rustup toolchain install
cargo build --locked
cargo test --locked
cargo run --quiet -- eval '1/3 + 1/6'
```

The program is built as `target/debug/kalyx`; `cargo build --locked
--release` builds `target/release/kalyx`. `kalyx --version` prints the name
and the version of the package, and `kalyx --help` the usage and the list of
the operations with their operands. The interactive session is a program of its
own, [built separately](#the-interactive-session).

## The command-line program

The program writes the result of each request as one line on standard
output. In the examples below, `⇥` stands for a tab. The first four fields of
every line are its kind (`value`, `answer`, `state`, `error` or `error-at`)
and the input, context and settings versions of the request, which the program
always sets to 0; the remaining fields carry the result (value text; answer
kind, text, condition and assumptions; state name; or error kind, span, limit,
scope, allowed value, amount, message and optional location).

**Argument mode.** Given an operation, the program runs that one request:

```sh
kalyx eval '1/3 + 1/6'
kalyx expand x '(x + 1)^5'
kalyx diff x 'x^3 - 2*x + 7'
kalyx factor x 'x^4 - 1'
kalyx roots x 'x^2 - 2'
kalyx ineq x 'x^2 - 1 <= 0'
kalyx eval '1/0'
```

```text
value⇥0⇥0⇥0⇥1/2
value⇥0⇥0⇥0⇥1 + 5*x + 10*x^2 + 10*x^3 + 5*x^4 + x^5
value⇥0⇥0⇥0⇥-2 + 3*x^2
answer⇥0⇥0⇥0⇥factorization⇥(-1 + x)*(1 + x)*(1 + x^2)⇥-⇥-
answer⇥0⇥0⇥0⇥roots⇥root(-2 + x^2, (-2, -1)); multiplicity: 1; root(-2 + x^2, (1, 2)); multiplicity: 1⇥-⇥-
answer⇥0⇥0⇥0⇥relation⇥completeness=complete; solutions=Icc(-1, 1); domain=reals()⇥-⇥-
error⇥0⇥0⇥0⇥DivisionByZero⇥0..3⇥-⇥-⇥-⇥-⇥division by zero
```

The forms are `kalyx OPERATION INPUT` and `kalyx OPERATION VARIABLE INPUT`.
Quote the input for the shell. An operation that takes more operands, such as
the divisor of `divrem`, takes each as `--operand ROLE=TEXT` before the
operation; `kalyx --help` lists the roles of every operation, and the
[dispatch table](docs/components/command/contract.md#the-dispatch-table) links
the contract of each. An operation without an operand that it requires is a
usage error. The operations that read no input take no `INPUT`: `poly-ring` and
`iter-product` (whose sources come from `--operand source=TEXT`), and
`session-get`, `session-vars`, `session-clear` and `assumptions`, which work
only in a session.

```sh
kalyx --operand divisor='x - 1' divrem x 'x^2 + 1'
kalyx --operand binding='x=2' --operand binding='y=3' subs 'x*y + 1'
```

```text
answer⇥0⇥0⇥0⇥divrem⇥quotient: 1 + x; remainder: 2⇥-⇥-
value⇥0⇥0⇥0⇥7
```

All options come before the operation; every argument after it is an operand,
so `kalyx eval -2` evaluates $-2$. The options and their rules are in the
[command-line forms](docs/semantics.md#the-command-line-program):

| Option | Meaning |
| --- | --- |
| `--limits LIMITS` | The limits of the request, as `field=value` settings separated by `;`. |
| `--work N` | The limit `max_work=N`, beside the other limits. |
| `--deadline DURATION` | The time that the request may take, with its unit: `ns`, `us`, `ms` or `s`, such as `500ms`. |
| `--var NAME` | The variable, in place of `VARIABLE`. |
| `--operand ROLE=TEXT` | An operand by its role; may be repeated. |

A request that exceeds a limit has an error line that names the limit:

```sh
kalyx --limits max_exponent=256 expand x 'x^257'
```

```text
error⇥0⇥0⇥0⇥ResourceLimit⇥2..5⇥Field(max_exponent)⇥-⇥256⇥Required(257)⇥resource limit exceeded: max_exponent
```

**Line mode.** Without arguments, the program reads requests from standard
input, one per line, and writes one line for each, in order, as soon as it
is computed. A line holds the operation, the variable, the input and,
optionally, the limits and the operands by role, as `ROLE=TEXT` entries,
separated by tabs:

```sh
printf 'eval\tx\t2^64\nexpand\ty\t(y - 1)^3\ndiff\tx\t(x^2 + 1)^2\n' | kalyx
printf 'expand\tx\t(x + 1)^300\tmax_exponent=256\n' | kalyx
printf 'divrem\tx\tx^2 + 1\t-\tdivisor=x - 1\n' | kalyx
```

```text
value⇥0⇥0⇥0⇥18446744073709551616
value⇥0⇥0⇥0⇥-1 + 3*y - 3*y^2 + y^3
value⇥0⇥0⇥0⇥4*x + 4*x^3
error⇥0⇥0⇥0⇥ResourceLimit⇥8..11⇥Field(max_exponent)⇥-⇥256⇥Required(300)⇥resource limit exceeded: max_exponent
answer⇥0⇥0⇥0⇥divrem⇥quotient: 1 + x; remainder: 2⇥-⇥-
```

Limits are `-` for the defaults or `field=value` settings separated by `;`,
such as `max_work=1000000;max_depth=32`, with the field names of `Limits` and
`work` as another name of `max_work`. The entries of the fifth field are
separated by `;`, and a `TEXT` writes a backslash, a `;`, a tab, a line feed and
a carriage return as `\\`, `\;`, `\t`, `\n` and `\r`.
The [command-line forms](docs/semantics.md#the-command-line-program) state
the forms, the line format and the rules for invalid lines.

**Exit status.**

| Status | Meaning |
| --- | --- |
| 0 | Every request gave a value or a state, or `--version` or `--help` was written. |
| 1 | Some request ended with an error, written as its error line, also when its deadline passed; or its value or state has no line, since writing it did not fit the limits or the deadline of the request. |
| 2 | A usage error: arguments that the program does not accept, an operation without an operand that it requires, or a line of line mode that is not a request. Nothing is written for it on standard output. |
| 3 | Reading standard input or writing standard output failed, for example because the reader of a pipe closed it, or `kalyx repl` could not start the session. The program stops at once. |

In line mode the status is the highest status of its lines. Diagnostics
go to standard error, prefixed with `kalyx:`. A line that is not a request has
a diagnostic with the place in the whole line, as `bytes A..B`, and so has an
error with a span in a line that has the fifth field; the result lines stay the
same.

## The interactive session

`kalyx repl` starts a session in the terminal: it reads a line at a time and
keeps the values that you bind to names, until `:quit` or Ctrl-D. The session is
the program `kalyx-repl`, a crate of its own in `repl/`, because the library has
no package that handles a signal. `kalyx` looks for it beside itself, then in
`PATH`:

```sh
cargo build --release --locked
cargo build --release --locked --manifest-path repl/Cargo.toml
cp repl/target/release/kalyx-repl target/release/
target/release/kalyx repl
```

```text
kalyx> let a = 1/3
committed⇥0⇥0⇥0⇥1⇥term⇥1/3⇥-⇥-
kalyx> a + 1/6
value⇥0⇥1⇥0⇥1/2
kalyx> --var x let p = expand (x + a)^2
committed⇥0⇥1⇥0⇥2⇥term⇥1/9 + 2/3*x + x^2⇥-⇥-
kalyx> --var x diff p
value⇥0⇥2⇥0⇥2/3 + 2*x
kalyx> :quit
```

The third field of a line is the version of the session that the request read;
the fifth field of a `committed` line is the version after it. The prompt goes to
standard error, and only in a terminal.

A line is an operation with its operands, an expression, a binding or a command:

| Line | What it does |
| --- | --- |
| `--var x gcd x^2 - 1; right=x - 1` | Runs an operation, here in the variable `x`. The input comes first, and every other operand after it with the name of its role, separated by `;`. |
| `1/3 + 1/6`, `[1, 2]` | A line that starts with no operation is an expression or another literal, such as a list. |
| `let a = 1/3` | Binds a name to the value of an operation or an expression. |
| `:get a`, `:vars` | Writes the value of a name; writes the names that are bound. |
| `:clear a`, `:clear` | Removes one binding; removes all of them. |
| `:help`, `:help gcd` | Writes the whole help; writes that of an operation. |
| `:quit`, `:exit` | Ends the session. |

Options come first on the line and hold for its request alone, such as
`--var x --deadline 500ms factor x^4 - 1`; `--limits`, `--work` and
`--deadline` before `repl` hold for the whole session. Ctrl-C stops the request
that is running, and the session goes on. The exit status is the highest one of
the lines, with the meanings above. The
[contract of the session](docs/components/repl/contract.md) states the line
syntax and what Ctrl-C does in every case.

## Limitations

This release builds the exact symbolic and algebraic foundations and a first
numerical evaluation on top of them. Its limits are:

- **Numerical evaluation.** `approx` encloses the value of one function
  expression, `precision` and `ball` build values for it, and `round` rounds a
  rational number. There is no numerical solution of equations, integration or
  linear algebra yet.
- **General symbolic powers and general simplification.** Exponents in `^` must
  be integer constants (use `sqrt(u)` or `rootn(u, n)` for rational roots;
  `x^y` and `2^(1/2)` fail with `NonIntegerExponent`), and `simplify` performs
  canonicalization only rather than general rewriting.
- **Symbolic integration, limits, ODEs and polynomial systems.** Symbolic
  calculus covers differentiation and Taylor/Laurent series only; Groebner
  bases, polynomial system solving, rational function fields $K(t)$ and
  arbitrary-precision finite fields are planned for later releases.
- **Inequality scope.** `ineq` solves univariate rational inequalities;
  transcendental atoms return `PartialWithResidual` or `Unsolved`
  `Completeness`.
- **Sessions and REPL.** The library has a session (`kalyx::session::Session`),
  which binds names to the values that operations return and holds assumptions
  about symbols. A name can stand in an expression for a value that an
  expression can express, such as an algebraic number or a rational function,
  and for a whole operand that takes its kind, such as a set, a list of roots, a
  scope or a precision. `fn` defines a function in a session, which `call`, `program`
  and the expressions and literals in the operands of other operations can call, but
  not a condition, a set or a scope. Argument mode and line mode answer each request
  independently. The interactive session has no editing of a line beyond that of the
  terminal and no history, and after a Ctrl-C while it waits for a line it does not
  write its prompt again.
- **Value encoding.** The library and the operations `encode-value`,
  `decode-value` and `value-digest` cover all 53 value kinds of the library.
  `kalyx::encoding::compute_cache_key` gives the key under which a host can
  store a result, and `kalyx::dependencies` together with the `deps` operation
  extracts the direct session binding names that a compiled unit reads; there
  is no public entry for stored values.
- **Random numbers.** The library (`kalyx::random`) and the operations
  `rand-stream`, `rand-fork`, `rand-int` and `rand-permute` give reproducible
  random streams, uniform integers and permutations from a seed. There are no
  probability distributions yet, and the streams are not for keys or passwords.
- **Line buffering.** The command-line program reads one line into memory at a
  time and does not bound the length of a line before reading it; the request
  then checks the input against `max_input_bytes`.
- **Formal proofs of Rust code.** Four components have checked tier-A2 Lean
  specifications (155 proved statements, 0 planned), but no Rust implementation
  code is extracted or proved at tier A3 yet.

## Rules the library is built to

`cargo xtask check`, which continuous integration runs, enforces the parts of
these rules that can be checked mechanically: forbidden `unsafe` code,
floating-point arithmetic denied outside the registered binary64 primitive
module with exact-path isolation, compiled library artifacts free of platform
math library (`libm`) and library `fma` symbols, the interfaces and functions
the library may not use, the standard library interfaces it may use, and its
dependencies and license. It does so with the compiler, Clippy, a compiled
artifact symbol check, and a guard over the source, the lock file and the
manifest; [CONTRIBUTING](CONTRIBUTING.md#checks) describes the checks and
their limits.

- Values stay exact unless an operation explicitly computes an enclosure or an
  approximation; the library code forbids `unsafe` code, denies
  floating-point arithmetic everywhere except the single registered binary64
  primitive module (`src/binary64/primitive.rs`), isolates exact-path modules
  from `binary64`, and verifies compiled library artifacts against platform
  math library (`libm`) and library `fma` symbols.
- Every request will run under explicit limits, a deadline and cancellation,
  checked cooperatively; the library uses no threads, hash containers,
  wall-clock time, thread-local state or unwinding recovery, and no
  transcendental functions of the platform math library.
- Library code uses only the standard library interfaces listed in
  [guard/std-paths.txt](guard/std-paths.txt); which of them the library
  without its program uses, and what its dependencies use, is exported to
  [api/std-interfaces.txt](api/std-interfaces.txt). Its only direct third-party
  dependencies are num-bigint, num-rational and num-traits (for
  arbitrary-precision integers and rationals) and `sha2` (exact-pinned to
  `0.11.1` with default features disabled, for planned SHA-256 content
  digests); adding one is a reviewed change of its own.
- Code taken over from the earlier implementation is recorded in
  [PORTING.md](PORTING.md) and tested again here; its tests, proofs and
  results are not evidence for kalyx.

## What kalyx aims to cover

The target scope of the library is divided into subject domains. A domain
page describing the complete feature set of a domain is added when work on that
domain starts.

| Domain | Scope |
| --- | --- |
| Functions | Elementary, discrete and distribution functions, the gamma family, error and exponential integrals, with symbolic forms, identities, derivatives, series and enclosed numerical values |
| Special functions | Bessel, elliptic, hypergeometric and zeta families, polylogarithms, Lambert W, orthogonal polynomials, formal functions and held operators |
| Simplification and assumption reasoning | Named canonical forms, trigonometric, logarithmic, radical and special-function simplification, zero testing with evidence, assumption reasoning, user rules, step-by-step derivations |
| Symbolic calculus | Indefinite integration by decision procedures, definite and multiple integrals with conditions, limits, generalized series, sums and products, integral transforms, singularity analysis |
| Equations, inequalities and recurrences | Transcendental equations, positive-dimensional polynomial systems, multivariate inequalities and quantifier elimination, Diophantine and recurrence equations, inverse functions |
| Symbolic differential equations | Classification, first-order and higher-order methods, linear systems, transform methods, boundary-value and eigenvalue problems, restricted partial differential equations |
| Algebraic structures and number theory | Finite fields, polynomials over general coefficient domains, ideals and varieties, matrices and lattices over integral domains, number-theoretic functions, factorization and primality certificates, combinatorics, permutation groups, Boolean algebra |
| Linear algebra | Spectra of parameter and symbolic matrices, generalized eigenproblems, further decompositions and matrix equations, polynomial matrices, large sparse problems, structured matrices, vector spaces and linear maps, verified numerical results |
| Vector calculus and tensors | Curvilinear coordinates, differential operators, field integrals, multidimensional arrays, indexed tensor algebra, differential geometry, differential forms |
| Numerical approximation, quadrature and transforms | Interpolation and approximation, quadrature, numerical and automatic differentiation, global scalar root finding, sequence acceleration, discrete transforms, the machine floating-point path |
| Optimization | Constrained nonlinear programming, derivative-free and large-scale methods, linear and quadratic programming, small integer programs, certified global optimization, symbolic extrema, fitting |
| Numerical differential equations | Explicit and implicit method families, events and discontinuities, differential-algebraic equations, boundary-value problems, verified integration, sensitivities and continuation, dynamical-systems analysis |
| Dimensions, units and constants | Dimension system, unit library and conversion, affine and logarithmic units, constants with their sources, uncertainty propagation, unit-aware operations |
| Data, probability and statistics | Data values, descriptive statistics, distributions, symbolic probability, reproducible random numbers, estimation and intervals, hypothesis tests, regression |
| Finance and dates | Time value of money, cash-flow measures, amortization and depreciation, interest-rate conversion, bonds, dates and day counts |
| Language, collections and workflow | Collection values, controlled iteration, function abstraction, modules and libraries, reactive dependencies, persistent sessions, jobs, the settings context |
| Serialization and interchange | Structured input and output, stable value encoding, an inter-process protocol, language bindings, compiled evaluation and code generation, checkable certificates, external data |
| Graphics and geometry | Reliable sampling, curves and regions, graph analysis, three-dimensional sampling, plot data for differential equations and statistics, an exact geometry kernel |

Shared components that several domains build on, such as the context budget,
coefficient fields, the function registry, numerical evaluators, rewriting,
collections, the machine floating-point path, stable encoding and fast
arithmetic, are built first;
each gets its requirements, contract, specification and proof path when it is
added.

Across all domains, a result that is not exact is to state its guarantee
level: exact, certified, estimated or heuristic. A solution set or search is to
state whether it is complete, partial with a residual, or unsolved, and a
decision its evidence: proved, refuted, numerical evidence or unknown. Settings
such as the angle unit, number base and exact or approximate mode are to be
inputs of the request, echoed in the result, and every random operation is to
take an explicit seed or stream.

The domains cover only what the mathematical core computes. Editing,
typesetting, rendering, interaction, documents and permissions belong to the
applications built on the library; for finance, graphics and geometry the
library provides the mathematical kernel only. Outside the target scope are
symbolic solution of general partial differential equations and complete
symbolic solution of general nonlinear systems, Markov chain Monte Carlo and
machine-learning models, finitely presented groups, representation theory and
homological algebra, a library of graph algorithms and optimal control,
noncommutative and operator algebras and dedicated physics modules, automated
theorem proving beyond the restricted geometric and inequality proofs of the
domains, and natural-language input.

## kalyx in casξ

- **krepi** ([casxi-lab/krepi](https://github.com/casxi-lab/krepi)) is the
  casξ operating system, a microkernel for the Raspberry Pi 5. kalyx will run
  on it as an ordinary user program, outside the kernel. krepi is planned to
  supply what the library leaves to its host: running a calculation as a job
  with its own resource budget, cancellation, a forced stop and reclamation of
  its resources. Its first release is planned to run the casξ calculator,
  built from a pinned commit of this library, as such a job over the serial
  console, with the same output bytes on a development host, on QEMU and on
  the Raspberry Pi 5. krepi is at an early stage, and none of this works yet.
- **kosmo** ([casxi-lab/kosmo](https://github.com/casxi-lab/kosmo)) is the
  casξ user interface and shell. It will turn what you type into expressions
  for kalyx and show the results it computes, with formula editing,
  typesetting, graphs and documents. kalyx has no GUI and does not depend on
  kosmo. kosmo is at an early stage as well.

| Repository | Role |
| --- | --- |
| [casxi-lab/krepi](https://github.com/casxi-lab/krepi) | The casξ operating system |
| [casxi-lab/kosmo](https://github.com/casxi-lab/kosmo) | The casξ user interface and shell |

## Documentation

- [Architecture](docs/architecture.md): the components with their verification
  tiers and first production callers, and the design rules of the foundations:
  term representation, function values, coefficient fields, algebraic numbers,
  requests and results, the context and error kinds. Release 0.2 implements
  errors and result states, the shared result types `Evidence`, `Truth` and
  `Completeness`, the context and limits, exact numbers with the integer kernel
  and coefficient-field trait ($\mathbb{Q}$, $\mathbb{Z}$, $\mathbb{Z}/n$,
  $\mathbb F_p$, $\mathbb{Q}(a)$), the term core and assumption system, the
  function registry and function values, the parser, univariate and
  multivariate polynomials, the elimination skeleton, exact polynomial algebra
  over $\mathbb{Q}$, real root isolation and algebraic numbers, real sets and
  univariate rational inequalities, and the command entry.
- [Input syntax and semantics](docs/semantics.md): the one grammar of the
  library's input, its precedence and lexical rules, how an expression
  becomes a term, the output lines and the forms of the command-line
  program.
- [Public API conventions](docs/conventions/public-api.md): the rules that
  every public interface of the library is to follow.
- [Answer vectors](vectors/README.md): the format of the test vectors and
  their result kinds and limits.
- [Resource profile](docs/resource-profile.md): the heap and the stack that
  the requests of the answer vectors and deep inputs use, measured on one
  host, with the commands that measure them.
- [Formal verification](docs/formal-verification.md): the proof tooling
  taken over from krepi, its commands, the Lean specifications and their
  statements, the module list of the proof-target modules and the CI job of
  the proof gate; no code of kalyx is proved yet.
- Rules for this repository: [AGENTS](AGENTS.md) and
  [CONTRIBUTING](CONTRIBUTING.md); code taken over from the earlier
  implementation and from krepi: [PORTING](PORTING.md).

The rest of the library documentation (the semantics of further operations,
feature documents, subject domains and validation) is added as each part is
built.

## License

kalyx is released under the [MIT License](LICENSE). Copyright (c) 2026 The
casξ Authors; see [AUTHORS](AUTHORS). The patch of Aeneas in
`verification/tooling/` keeps its
[Apache License 2.0](verification/tooling/LICENSE-Apache-2.0).
