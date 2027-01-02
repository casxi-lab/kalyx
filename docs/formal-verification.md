# Formal verification

Selected functions of kalyx are to be proved in Lean 4: Charon extracts the
Rust source of the library, Aeneas translates the extraction into Lean
definitions, and hand-written proofs show that those definitions satisfy
independently written specifications. The proof tooling that does this is
taken over from krepi at a fixed commit, file by file, as the
[porting record](../PORTING.md) lists; this page describes it as it runs in
kalyx.

No code of kalyx is proved. The specifications of the coefficient fields, of
the term core, of the polynomials and of the multivariate polynomials register
their statements, whose state `verification/statements.json` records; no
proof target, model, library axiom or trusted item is registered, and no code
of the library has been extracted.

## Status

What exists today:

- the commands `cargo xtask formal run`, `guard`, `toolchain-check`,
  `check`, `vectors`, `mutants`, `impact`, `merge`, `receipt` and `vendor`
  ([commands](#commands));
- the `lean`, `subset`, `workflows` (image references and pull-request cache
  rules) and `formal` steps of `cargo xtask check`
  ([checks](#checks-in-cargo-xtask-check));
- the sharded workflow `formal`, with fourteen job classes covering fast path
  impact, guard checks, shard limits, qualification, base lanes, target shards,
  scoped planned targets, receipt merging, hard-gate verdicts, merged-head
  receipt review and source-mutant runs ([CI job](#ci-job));
- the Lake project in `verification/` with the qualification proofs, the
  qualification crate and its cases, the reviewed external declarations,
  the tool manifest, the Aeneas patch, the image pin, the four component lanes
  (`lanes.json`) and shard measurement record (`shards.json`), an empty waiver
  registry (`waivers.json`) and the registries, of which only the statements have
  entries ([layout](#layout));
- the specifications of the coefficient fields, of the term core, of the
  polynomials and of the multivariate polynomials, each with its statements,
  the replays of its vectors and the theorems of its statements, whose state
  `verification/statements.json` records
  ([layout](#layout), [statements and proofs](#statements-and-proofs));
- the module list in the contracts of the components that are to become
  proof targets ([module list](#module-list)).

The gate runs the [qualification](#qualification) of the pinned tools, the
[base round](#base-round) and, for each target whose state in
`verification/targets.json` is `formal`, a target round, which extracts the
functions of the target, audits the theorems of its obligations and checks that
each of its registered mutants is rejected. The base round builds, audits and
replays the hand-written Lean: today the qualification proofs and the
definitions that they use, and the specifications of the coefficient fields, of
the term core, of the polynomials and of the multivariate polynomials with their
statements, replays and the theorems of their statements, whose state
`verification/statements.json` records (462 proved statements and no planned
one).
`verification/open.json` holds 24 open obligations, in the contracts of three of
the five carried A3 target components, all deferred to release `0.4`;
`cargo xtask formal check` checks those tables, `open.json` (up to stage `0.4`),
the A3 coverage ratchet (`inventory::RATCHET`), and the target, lane, shard,
waiver, axiom, derived-item and survivor registries, passing with 0 problems (27
files, 293 functions, 326 derived, 24 open). Before these counts its report
names, for each formal target with functions in `unclosed`, those functions,
about which the target has no theorem, and after them each list of
[source mutants](#source-mutants) that does not
record which functions it tried. A2-only modules stay in the contract `paths`
module list and the `subset` check without per-function inventory coverage or
`open.json` entries. The `formal` step of `cargo xtask check` runs
`cargo xtask formal check` and replays the vector fixture in the pinned image.
All fourteen registered proof targets are formal;
`verification/targets.json` records the state of each.

## Release 0.3 statement

Release 0.3 synchronizes the proof tooling, closes the sharded proof gate, and
updates the carried open obligations to function-level `0.3` and `0.4` stages.
The code proved at tier A3 is that of the fourteen formal targets of
`verification/targets.json`: `monomial-orders` (13 functions of
`src/multivariate/order.rs`), `prime-field` (6 functions of
`src/coefficient/prime.rs`), `result-states` (4 functions of `src/error.rs`,
one of which calls `String::from`, whose result is trusted), `binary64-eft`
(7 functions of `src/binary64.rs`, and `two_sum` and `two_product` of
`src/binary64/error_free.rs`, whose proofs take the behaviour of the four
floating-point primitives that they call as a premise, which is not proved),
`binary64-positive-normalization` (`normalize_positive` of
`src/binary64/normalize.rs`), `collection-tree-text` (`starts_character`,
`char_count` and `char_offset` of `src/value/collection/text.rs`, and `smaller`,
`slice_bounds`, `compare_keys`, `finish`, `copy_items`, `equal_items` and
`equal_walk` of `src/value/collection/tree.rs`; the proofs about six of them take
as premises, which are not proved, how the functions that the extraction leaves
without a body behave: `charge`, `Vec::pop`, four operations of `String`,
`str::as_bytes` and the three methods of `Key` for `MapKey`, as the
[value contract](components/value/contract.md#proof-target-of-the-tree-and-text-core)
states), `series-summer` (`sum_series` and `sum_series_steps` of
`src/numerical/summer.rs`), `series-kernels` (35 functions of
`src/numerical/elementary.rs`, 6 of `src/numerical.rs` and 4 of
`src/numerical/summer.rs`, whose proofs take the behaviour of the 40 functions
that the extraction cuts as a premise, which is not proved),
`context-budget-core` (31 functions of `src/context.rs`, 3 each of
`src/context/observer.rs` and `src/context/storage.rs`, `Limits::get` of
`src/context/limits.rs` and 5 of `src/error.rs`; that the four functions that
the extraction cuts, the readings of the clock and of the cancellation probe and
the two that build the texts of errors, return normally is a premise, which is
not proved, as the
[context contract](components/context/contract.md#refinement-of-the-accounting-core)
states), `binary64-directed` (9 functions of `src/binary64.rs`, and `overflow`,
`residuals`, `add`, `sub`, `mul`, `div` and `sqrt` of
`src/binary64/directed.rs`; the proofs about the last five take as premises,
which are not proved, `Primitives.Refines` and how the six private functions
that the extraction cuts behave), `binary64-interval` (16 functions of
`src/binary64/interval.rs`; the proofs about `product` and seven methods of
`Binary64Interval`, `new`, `add`, `subtract`, `multiply`, `reciprocal`, `divide`
and `sqrt`, take as premises, which are not proved in that target, how the five
directed helpers and `text`, which the extraction cuts, behave, and the
statements that the results enclose the exact ones and which endpoints they
have, like the vectors of the functions that reach a directed helper, also take
`Primitives.Refines`, as the
[binary64 contract](components/binary64/contract.md#hypotheses-of-the-targets-for-directed-rounding-intervals-and-double-double-arithmetic)
states), `binary64-double-double` (11 functions of
`src/binary64/double_double.rs`; the extraction cuts six private functions, and
how each of them behaves is a premise, which is not proved, of the proofs that
reach it: those about `normalize`, `nonfinite_input` and the methods
`from_binary64`, `from_parts`, `add`, `subtract` and `multiply` of
`DoubleDouble`, and those of the invariant, of the exact construction and of the
error bounds; all of these but the proofs about `nonfinite_input`,
`from_binary64` and the exact construction, like the vectors of `add`,
`subtract` and `multiply`, also take `Primitives.Refines`; the error bounds are
for operands $a$ and $b$ that satisfy the invariant, that of a product only
where $a b = 0$ or $\lvert a b \rvert \ge 2^{-916}$, and a result is proved to
exist where $\lvert a \rvert + \lvert b \rvert$, or $\lvert a b \rvert$ for a
product, is at most $2^{1022}$, as the same contract states),
`function-registry-lookup` (`lookup`, `resolve` and `record` of
`src/registry.rs`, and `named` of the same file for records with a length of at
most 8, the capacity of a name; the extraction cuts `text`, which builds the
message of the error of `resolve`, and the proofs assume nothing about it: that
it returns, and with it `resolve` for a name that the registry does not hold, is
trusted after review, not proved, as the
[registry contract](components/registry/contract.md#refinement-of-the-lookup-and-the-items)
states) and `function-registry-items` (`items` and `identity` of the same file,
whose proofs take no premise either).
`verification/statements.json` registers 462 proved statements and no planned
statement (`sorry` count 0, statement hash
`8e0b31b397013dbbce1f1cb0a740ff797939c681`) across the registered
specifications. An A2 component is described as "specification checked", never
as "verified". Composition and linking theorems (tier A4) remain unassigned
and unclosed.

### Component verification tiers

| Component | Current tier | Planned / target tier and open obligations |
| --- | --- | --- |
| Repository checks and guard, answer vectors, command-line program (`src/main.rs`), interactive session (`repl/`), exact numbers (`src/number.rs`, excluding the integer kernel), formal verification tooling (`xtask/src/formal/`, `verification/`) | A0 (tested) | None (no A3 upgrade) |
| Parser (`syntax`), command entry and output serialization (`command`), integer kernel (`number`), exact polynomial algebra over $\mathbb{Q}$ (`algebra`), elimination skeleton (`elimination`), assumption system (`assumptions`), shared result types (`shared`, including `Guarantee`), function values (`functions`), real root isolation and algebraic numbers (`real_roots`), real sets and inequalities (`real_sets`), dependency extraction (`dependencies`) | A1 (tested with a written contract) | None (no A3 target; Chinese remaindering in `number` is planned for A2 in release `0.4`) |
| Errors and result states (`error`) | A3 (implementation proved) for 9 functions: the 4 of the result-state core under the formal target `result-states`, with 13 proved statements in `Kalyx.Proofs.ResultStates.*` (7 about the specification, 6 of the refinement), and the 5 that build and read the errors of the request context (`Error::resource_limit`, `cancelled` and `deadline_exceeded`, `LimitExceeded::new` and `id`) under `context-budget-core`, where it is a premise and not proved that the two functions that build the texts return normally; A1 (tested with a written contract) for the rest | No open obligation ([errors contract](components/errors/contract.md#open-obligations)) |
| Context and limits (`context`) | A3 (implementation proved) for 38 functions under the formal target `context-budget-core`, with 19 proved statements in `Kalyx.Proofs.ContextBudgetCore.*`: the 31 of the accounting core in `src/context.rs` and 7 in `src/context/` that they reach, where it is a premise and not proved that the four functions that the extraction cuts return normally ([context contract](components/context/contract.md#refinement-of-the-accounting-core)); A1 (tested with a written contract) for the rest | 16 [open entries](components/context/contract.md#open-obligations), all deferred to `0.4`: the frame table, the two constructors and `Context::fmt` |
| Function registry (`registry`) | A3 (implementation proved) for 6 functions of `src/registry.rs`: `named`, `lookup`, `resolve` and `record` under the formal target `function-registry-lookup`, with 7 proved statements in `Kalyx.Proofs.RegistryLookup.*`, where it is trusted after review and not proved that `text`, which the extraction cuts, returns normally, and with it `resolve` for a name that the registry does not hold, and `items` and `identity` under `function-registry-items`, with 6 proved statements in `Kalyx.Proofs.RegistryItems.*`; A1 (tested with a written contract) for the rest; its specification has 17 proved statements in `Kalyx.Proofs.Registry.*` | No open obligation ([registry contract](components/registry/contract.md#open-obligations)) |
| Coefficient-field interface and fields (`coefficient`) | A2 (specification checked; 28 proved statements in `Kalyx.Proofs.Fields`); A3 (implementation proved) for the 6 functions of the `u32` prime-field core, under the formal target `prime-field` | 7 open entries for the rest of the prime fields, all deferred to `0.4` ([numbers contract](components/numbers/contract.md#open-obligations)) |
| Term core and canonical forms (`term`) | A2 (specification checked; 42 proved statements in `Kalyx.Proofs.Terms.*`) for canonical forms; A1 for the rest | None (no A3 target) |
| Univariate polynomials (`polynomial`) | A2 (specification checked; 58 proved statements in `Kalyx.Proofs.Polynomials.*`) for univariate polynomials and the polynomial ring as a coefficient ring; A1 for the rest | None (no A3 target) |
| Multivariate polynomials and monomial orders (`multivariate`) | A2 (specification checked; 30 proved statements in `Kalyx.Proofs.Multivariate.*`); A3 (implementation proved) for the 13 functions of the monomial-order comparison core, under the formal target `monomial-orders` | 1 open entry, deferred to `0.4`: `MonomialOrder::fmt`, outside the comparison core ([multivariate contract](components/multivariate/contract.md#open-obligations)) |
| Numerical kernel and evaluation framework (`numerical`) | Kernel implemented (`src/numerical.rs`, `src/numerical/`, checked by `subset`); A3 (implementation proved) for 47 functions of the series summer and of the series kernels `exp`, `log`, `atan` and `pi`, 2 under the formal target `series-summer` and 45 under `series-kernels`, where the behaviour of the 40 functions that the extraction cuts is a premise and not proved; evaluation framework planned | Target tiers in release `0.3`: A2 for inclusion, A1 for the framework, A3 for the series summer and the series kernels (`series-summer` and `series-kernels`, formal; [numerical contract](components/numerical/contract.md#refinement-of-the-series-summer-and-the-series-kernels)) |
| binary64 scalars (`binary64`) | Implemented (`src/binary64.rs` and, in `src/binary64/`, `primitive.rs`, `error_free.rs`, `directed.rs`, `normalize.rs`, `interval.rs` and `double_double.rs`, checked by `subset`, and `elementary.rs` with `elementary/` and `conversion.rs`; of the proof targets, `binary64-eft` cuts the four functions of `primitive.rs` that its code calls, and `binary64-directed` cuts the six private functions of `directed.rs` through which its code reaches `primitive.rs` and `two_sum`; `binary64-interval` cuts the five directed helpers and `text` of `interval.rs`, and `binary64-double-double` cuts the six private functions of `double_double.rs` through which its code reaches `primitive.rs`, `two_sum`, `two_product` and `String::from`); A3 (implementation proved) for 53 functions, 9 under the formal target `binary64-eft`, where the behaviour of the four primitives that `two_sum` and `two_product` call is a premise and not proved, 1 under `binary64-positive-normalization`, 16 under `binary64-directed`, where the behaviour of the six private functions that `add`, `sub`, `mul`, `div` and `sqrt` reach is a premise and not proved, 16 under `binary64-interval`, where the behaviour of the five directed helpers and of `text`, which 8 of the 16 reach, is a premise and not proved there, and 11 under `binary64-double-double`, where the behaviour of the six private functions of `double_double.rs` that the target cuts, which 7 of the 11 reach, is a premise and not proved; A1 (tested with a written contract) overall; the public bridge to `RealBall` planned | Target tiers in release `0.3`: A1 overall with A3 upgrades for four scalar cores in five targets (`binary64-eft`, `binary64-positive-normalization`, `binary64-directed`, `binary64-interval` and `binary64-double-double`, formal; [binary64 contract](components/binary64/contract.md)) |
| Value model, collection values and controlled iteration (`value`) | Value model, collection values with their operations, display and literals, and iterators with their steps implemented (`src/value.rs`, `src/value/`); A3 (implementation proved) for 10 functions of the collection tree and text core, under the formal target `collection-tree-text`, where the behaviour of the functions that the extraction leaves without a body is a premise and not proved; A1 (tested with a written contract) for the rest of the collection values and for the iterators | Target tiers in release `0.3`: A2 for the value model, A1 overall with A3 upgrade for the collection tree and text core (target `collection-tree-text`, formal; [value contract](components/value/contract.md)) |
| Stable value encoding and digests (`encoding`) | A2 (specification checked; 35 proved statements in `Kalyx.Proofs.Encoding.*`) for the 53 value kinds of the library (`src/encoding.rs`, `src/encoding/`, checked by `subset`); the internal SHA-256 wrapper (`src/digest.rs`) and the cache key (`src/encoding/cache_key.rs`, tier A1) are tested and outside the specification | Every value kind and every stage of an iterator is implemented; the snapshot format is planned for release 1.0 ([encoding contract](components/encoding/contract.md#not-yet)) |
| Reproducible random streams (`random`) | A1 (tested with a written contract) for the generator, the streams, their forks, sampling and permutation (`src/random.rs`, `src/random/`); their wire encoding at A2 in `encoding` | No higher tier is planned ([random-stream contract](components/random-stream/contract.md)) |

See [architecture](architecture.md#components) for first production callers
and planned foundations beyond release `0.3`.

### Open obligations and target releases

`verification/open.json` holds **24** open obligations, in the contracts of
three of the five carried A3 target components (`cargo xtask formal check`
reports `27 files, 293 functions, 326 derived, 24 open` and `0 problems`).
None is targeted at release `0.3`, and all **24** are deferred to release `0.4`.

| Contract | Total | Stage `0.3` | Stage `0.4` | Scope breakdown |
| --- | --- | --- | --- | --- |
| [numbers/contract.md](components/numbers/contract.md#open-obligations) | 7 | 0 | 7 | `0.3`: none; the formal target `prime-field` closed the 6 `u32` prime-field core functions in `src/coefficient/prime.rs` (`PrimeField::add`, `sub`, `mul`, `inverse`, `modulus`, `PrimeResidue::value`). `0.4`: `src/coefficient/prime` (charging trait implementations, which need [premises](#premises) that kalyx does not yet admit, and `from_integer`, which needs library-model differential checking) and 6 `num-bigint` constructor/primality functions in `src/coefficient/prime.rs` (`PrimeField::new`, `not_prime`, `integer`, `passes_every_base`, `passes_base`, `squares_reach`) |
| [context/contract.md](components/context/contract.md#open-obligations) | 16 | 0 | 16 | `0.3`: none; the formal target `context-budget-core` closed the 31 accounting-core functions in `src/context.rs`. `0.4`: 13 frame-table functions (`Vec::truncate` library-model differential checking), 2 observer-adapter constructors (`Context::new`, `Context::with_observers`, `Box<dyn Clock>` / `Box<dyn CancelProbe>` boundary unsupported by the pinned extractor) and `Context::fmt` (the trait object `&dyn Debug` of `DebugStruct::field`, unsupported likewise) |
| [errors/contract.md](components/errors/contract.md#open-obligations) | 0 | 0 | 0 | None; the formal target `result-states` closed the 4 functions of the result-state core (`src/error.rs#Cap::message`, `Halt::from`, `evaluation_stop`, `settle`) |
| [multivariate/contract.md](components/multivariate/contract.md#open-obligations) | 1 | 0 | 1 | `0.4`: `src/multivariate/order.rs#MonomialOrder::fmt`, outside the comparison core that the formal target `monomial-orders` proves |
| [registry/contract.md](components/registry/contract.md#open-obligations) | 0 | 0 | 0 | None; the formal targets `function-registry-lookup` and `function-registry-items` closed the function registry core (`src/registry.rs`), 6 functions in their `proves` lists and `text` in the `unclosed` list of the first |
| **Total** | **24** | **0** | **24** | Three of the five carried A3 target components; `inventory::RATCHET` lists the code of all five, and of the binary64 and series targets and `collection-tree-text` |

- `docs/components/numbers/contract.md` and
  `docs/components/context/contract.md` record updated per-group carriers
  matching the synchronized gate, all at stage `0.4`. The contract of
  `multivariate` keeps one at stage `0.4`, `MonomialOrder::fmt`, which is
  outside the comparison core of the formal target `monomial-orders`. The
  `errors` and `registry` contracts have none left. The entry that `registry`
  had, `src/registry.rs`, was for the whole file; the `proves` and `unclosed`
  lists of its two formal targets, `function-registry-lookup` and
  `function-registry-items`, now account for all its functions but the derived
  ones.
- The target `context-budget-core` of the carried component `context` is a
  formal target of `verification/targets.json`. The 31 functions of
  `src/context.rs` that it proves have no entry in `verification/open.json` any
  more. The functions that it reaches in `src/context/` and `src/error.rs` are
  in its `proves` and `unclosed` lists and have no entry either; the derived
  equality of `Storage`, which `reserve` calls, stands under `derived`.
- The A3 targets that are new in release `0.3`, `binary64-eft`,
  `binary64-positive-normalization`, `binary64-directed`, `binary64-interval`,
  `binary64-double-double`, `collection-tree-text`, `series-summer` and
  `series-kernels`, are formal targets of `verification/targets.json`, whose
  `proves` and `unclosed` lists account for all their functions but the derived
  ones, which stand under `derived`: the equality of `CauseFrame` for
  `collection-tree-text`, and the copies of `RealBall` and `Rational` for
  `series-kernels`. None of these targets has entries in
  `verification/open.json`.

### Sharded proof gate status

- **Closed in release `0.3` and verified.** The release `0.2` open obligation
  for the sharded proof gate was closed at merge commit
  `bb92faaa3e0562d9d16b1271437b1a03e7145075` (tree-identical to commit
  `7518c5ac5fd705a0965f11dc0225d41a8046e256`), verified by hosted four-lane
  `full-check` run `50405118929` (`formal merge` verdict `VERIFIED`,
  `complete = true`, 315 units, 0 planned statements, 0 problems). That run
  verified `qualification`, all four component lanes, `formal merge`,
  `formal axioms`, `formal leanchecker`, and `formal comparator`.
- **Active shard calibration.** `verification/lanes.json` partitions the
  hand-written Lean into four component base lanes with budgets calibrated
  from hosted run `50396935367` (commit
  `9a99347d4a64afe80d99245eda5312d9c2f92fa3`): `fields` (600 s), `terms`
  (900 s), `polynomials` (840 s), and `multivariate` (780 s).
  `verification/shards.json` records the measured wall time, disk peak, and
  cgroup memory peak of each part of the gate that has an entry; the entry
  names the hosted run and the commit it comes from.
- **Ported target-gate tooling.** Tooling for target sharding, per-target
  budgets, trusted-base classification, time-bounded waivers, source mutants,
  offline dependency vendoring (`cargo xtask formal vendor`), and the
  `REQUIRED`-mode pull-request workflow is ported and checked by unit tests,
  with 0 proof targets registered in `verification/targets.json` yet.
- **Required-check status on `main`.** The formal checks are required on
  `main`; the section [CI job](#ci-job) lists the required checks.

## Release 0.2 declaration

Release 0.2 established the proof tooling and four tier-A2 specifications, and
proved no Rust implementation code at tier A3. An A2 component is described as
"specification checked", never as "verified". The current release `0.3` state
and expanded open-obligation counts are in
[Release 0.3 statement](#release-03-statement).

### Component tiers and open obligations

| Component | Tier in 0.2 | A3 / open obligations (updated for 0.3) |
| --- | --- | --- |
| Repository checks and guard, answer vectors, command-line program, exact numbers (`src/number.rs`, excluding the integer kernel), formal verification tooling (`xtask/src/formal/`, `verification/`) | A0 (tested) | None |
| Parser (`syntax`), command entry and output serialization (`command`), integer kernel (`number`), exact polynomial algebra over $\mathbb{Q}$ (`algebra`), elimination skeleton (`elimination`), assumption system (`assumptions`), shared result types (`shared`), function values (`functions`), real root isolation and algebraic numbers (`real_roots`), real sets and inequalities (`real_sets`) | A1 (tested with a written contract) | None |
| Errors and result states (`error`) | A1 (tested with a written contract) | Originally 4 open entries for the result-state core (`src/error.rs#Cap::message`, `src/error.rs#Halt::from`, `src/error.rs#evaluation_stop`, `src/error.rs#settle`); closed in 0.3 by the formal target `result-states` ([errors contract](components/errors/contract.md#open-obligations)) |
| Context and limits (`context`) | A1 (tested with a written contract) | Originally 1 coarse entry (`src/context.rs`) in 0.2; expanded in 0.3 to 47 open entries (31 at `0.3`, 16 deferred to `0.4`); the 31 closed in 0.3 by the formal target `context-budget-core`, so that `verification/open.json` holds the 16 at `0.4` ([context contract](components/context/contract.md#open-obligations)) |
| Function registry (`registry`) | A1 (tested with a written contract) | Originally 1 coarse entry (`src/registry.rs`); closed in 0.3 by the formal targets `function-registry-lookup` and `function-registry-items` ([registry contract](components/registry/contract.md#open-obligations)) |
| Coefficient-field interface and fields (`coefficient`) | A2 (specification checked) | Originally 2 coarse entries (`src/coefficient/prime.rs`, `src/coefficient/prime`) in 0.2; expanded in 0.3 to 13 open entries in `verification/open.json` (6 at `0.3`, 7 deferred to `0.4`; [numbers contract](components/numbers/contract.md#open-obligations)) |
| Term core and canonical forms (`term`) | A2 (specification checked) for canonical forms; A1 for the rest | None (no A3 target) |
| Univariate polynomials (`polynomial`) | A2 (specification checked) | None (no A3 target) |
| Multivariate polynomials and monomial orders (`multivariate`) | A2 (specification checked) | 1 open entry in `verification/open.json` for monomial orders (`src/multivariate/order.rs#MonomialOrder::fmt`), stage `0.4` ([multivariate contract](components/multivariate/contract.md#open-obligations)) |
| Sharded proof gate (gate capability, no component contract) | Not yet in place | CLOSED in release `0.3` at merge commit `bb92faaa3e0562d9d16b1271437b1a03e7145075` (tree-identical to commit `7518c5ac5fd705a0965f11dc0225d41a8046e256` checked by hosted four-lane `full-check` run `50405118929`, `VERIFIED`, 315 units, 0 problems): the four component lanes (`fields`, `terms`, `polynomials`, `multivariate`), `qualification`, `formal merge`, axioms, `leanchecker`, and comparator checks were verified in that run; tooling for target sharding, per-target budgets, trusted-base classification, waivers, mutants, and the `REQUIRED`-mode pull-request gate workflow is ported (no proof target is registered yet) |

- **Registered statements.** `verification/statements.json` registers 155
  proved statements and 0 planned statements (`sorry` count 0), with statement
  hash `f2c6e95971ec7e0953f692e750861177aaa728a2`:
  - coefficient fields (`Kalyx.Proofs.Fields`): 28 proved statements;
  - term core (`Kalyx.Proofs.Terms.*`): 39 proved statements;
  - univariate polynomials (`Kalyx.Proofs.Polynomials.*`): 58 proved statements;
  - multivariate polynomials and monomial orders
    (`Kalyx.Proofs.Multivariate.*`): 30 proved statements.
- **Open obligations.** Five carried A3 target components (context accounting
  core, result-state core, function registry, machine-word prime field, and
  monomial orders) originally registered 9 coarse entries at release `0.2`. In
  release `0.3`, `context/contract.md` and `numbers/contract.md` were expanded
  to function-level entries and split across stages `0.3` and `0.4`, bringing
  `verification/open.json` to 67 entries (45 at `0.3`, 22 at `0.4`; see
  [Open obligations and target releases](#open-obligations-and-target-releases)).
  The sharded proof gate row above is CLOSED in release `0.3` (merge commit
  `bb92faaa3e0562d9d16b1271437b1a03e7145075`, hosted `full-check` run
  `50405118929`, `VERIFIED`).
- **Known specification-to-code note (`Term.freeSymbols` and `substitute`,
  resolved in release 0.3).** In the release 0.2 term-core specification,
  `Term.freeSymbols` in `verification/Kalyx/Spec/Terms/Eval.lean` skipped
  argument positions of special forms without filtering bound symbol names out
  of the body $u$ of `substitute(u, x_1 = v_1, ...)`, whereas the
  implementation and contract treated bound names in $u$ as non-free and
  symbols in the right-hand sides $v_i$ as free. In release 0.3, `Eval.lean`
  is aligned with the Rust implementation (tracking bound symbol names in
  `substitute` bodies, visiting right-hand sides under the outer bound set,
  and skipping only the variable slot of `derivative`), and
  `verification/statements.json` proves all 42 term-core statements
  (`FreeSymbolsRespectBindings`, `EvalRespectsFreeScope`,
  `LogicalBytesOfConstantsAndCalls`, and the restated
  `MergingAddsCoefficientsAndExponents` included).
- **Tier A4.** Composition and linking theorems (tier A4) are unclosed and not
  assigned to any component in release 0.2.
- **Coverage ratchet scope.** The `subset` check covers every module listed
  in the `paths` blocks of the component contracts
  ([module list](#module-list)), both A3 proof targets and A2-only
  specification modules. The per-function coverage ratchet
  (`cargo xtask formal check`) inventories only the A3 proof-target modules
  named in `inventory::RATCHET`; A2-only modules stay in the `paths` blocks
  and `subset` check without per-function inventory coverage or `open.json`
  entries, and non-target A0 and A1 feature modules are outside both.
  `inventory::RATCHET` is append-only: entries are only added, and shrinking
  or removing an entry requires review approval.

## Layout

| Path | Content |
| --- | --- |
| `verification/toolchain.json` | The tool manifest: Lean, Aeneas with its reviewed patch and the Lake lock of its Lean library, Charon, the Rust nightly of Charon, opam and GMP, with the downloads of each host |
| `verification/tooling/` | The reviewed Aeneas patch, named by the manifest, under the [Apache License 2.0](../verification/tooling/LICENSE-Apache-2.0) |
| `verification/image-pin.json` | The proof-tool image that the CI job runs, by its digest ([tools](#tools)) |
| `verification/lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | The Lake project of the hand-written Lean and of the generated definitions, with the library `KalyxRoot` of the root module that the base round writes |
| `verification/extraction.toml` | How Charon compiles each extracted crate ([extraction](#extraction)) |
| `verification/Kalyx/Qualification/` | The proofs about the qualification shapes, with the definitions in `Models/` that the reviewed external declarations of three qualification cases use |
| `verification/externals/` | The reviewed external declarations of the qualification cases |
| `verification/qualification/` | The qualification crate, a workspace of its own, and its cases, `cases.json` ([qualification](#qualification)) |
| `verification/targets.json`, `models.json`, `axioms.json`, `tcb.json` | The registry of proof targets (schema 3), with the state of each, and the registries of models, of library axioms and of the trusted base, which are empty |
| `verification/lanes.json` | Schema-1 lane partition of the hand-written Lean into 17 component lanes, each with its components and its budget: `fields` (600 s), `terms` (900 s), `polynomials` (840 s), `multivariate` (780 s), `value` (900 s), `context` (600 s), `context-budget` (900 s), `binary64` (900 s), `binary64-intervals` (900 s), `binary64-double-double` (900 s), `encoding` (900 s), `enclosures` (900 s), `result-states` (600 s), `series` (900 s), `collections` (900 s), `registry` (900 s) and `registry-code` (900 s); the first five also list their own two-segment `Statements`, `SpecTests` and (for `fields`) `Proofs` modules, and the budgets of the first four come from hosted run `50396935367` (`9a99347d4a64afe80d99245eda5312d9c2f92fa3`) |
| `verification/shards.json` | Schema-1 shard measurement record, with an entry for each measured part of the gate (the qualification, a component lane or a part of a proof target): its wall time, disk peak and cgroup memory peak, and the hosted run and the commit they come from |
| `verification/waivers.json` | Schema-1 registry of time-bounded target waivers; empty (0 entries) |
| `verification/statements.json` | The statement hash (`8e0b31b397013dbbce1f1cb0a740ff797939c681`) and the 462 proved statements of the registered specifications, none of which is planned ([statements and proofs](#statements-and-proofs)) |
| `verification/open.json` | The 24 open obligations (all at stage `0.4`) that the contracts of three of the five carried A3 target components list, generated by `cargo xtask formal check --write` ([module list](#module-list)) |
| `verification/mutants/` | The lists of the source mutants that `cargo xtask formal mutants` generated for a formal target on `main`, one file for each target, with the counts, the run, the functions that were searched, where the tool recorded them, and a class and a reason for each survivor. `result-states` has no list, since its functions hold nothing that the tool edits, and `binary64-double-double`, `function-registry-lookup` and `function-registry-items` have none, since the tool has not run on them. No list has a survivor; `formal check` names the functions with one of the class `no-theorem`. For every list but that of `prime-field`, what it leaves out, and which rejected edits a caller cannot observe, is in the [binary64](components/binary64/contract.md#generated-source-mutants-of-the-formal-targets), [numerical](components/numerical/contract.md#generated-source-mutants-of-the-series-targets), [context](components/context/contract.md#generated-source-mutants-of-the-accounting-core), [value](components/value/contract.md#generated-source-mutants-of-the-tree-and-text-core) and [multivariate](components/multivariate/contract.md#generated-source-mutants-of-the-comparison-core) contracts; for that of `prime-field` it is under [source mutants](#source-mutants) |
| `xtask/src/formal/` | The commands of `cargo xtask formal` |
| `xtask/src/subset.rs` | The `subset` step of `cargo xtask check` |

Specifications go below `verification/Kalyx/Spec/`, the registered
statements about them below `verification/Kalyx/Statements/`, the replays
of vectors through a specification, `#guard` commands that the build checks,
below `verification/Kalyx/SpecTests/`, and the proofs of the statements below
`verification/Kalyx/Proofs/`. Today these are the specification of the
coefficient fields in `verification/Kalyx/Spec/Fields/`, with
`Statements/Fields.lean`, `SpecTests/Fields.lean` and `Proofs/Fields.lean`,
the specification of the term core in `verification/Kalyx/Spec/Terms/`,
with `Statements/Terms.lean`, `Statements/Terms/Constructors.lean`,
`SpecTests/Terms.lean`, the modules of `SpecTests/Terms/` and the modules of
`Proofs/Terms/`, the specification of the polynomials in
`verification/Kalyx/Spec/Polynomials/`, with `Statements/Polynomials.lean`,
`SpecTests/Polynomials.lean` and the modules of `Proofs/Polynomials/`, and
the specification of the multivariate polynomials and the monomial orders in
`verification/Kalyx/Spec/Multivariate/`, with `Statements/Multivariate.lean`,
`SpecTests/Multivariate.lean` and the modules of `Proofs/Multivariate/`; the
[numbers contract](components/numbers/contract.md#requirements-and-statements),
the [terms contract](components/terms/contract.md#requirements-and-statements),
the
[polynomials contract](components/polynomials/contract.md#requirements-and-statements)
and the
[multivariate contract](components/multivariate/contract.md#requirements-and-statements)
name the statements of each of their requirements. Generated Lean, logs and
receipts go to the ignored directory `artifacts/formal/`, and the Lake build
directory `verification/.lake/` is ignored as well. Each run of the gate has
a directory `artifacts/formal/runs/<id>/`, named by the Unix time of its
start, its process number and a count, with `receipt.json`, `logs/` with the
output files of each command, and `work/` with the export of the gate
inputs, the home and temporary directories of the tools, the extraction and
the Lake stage of each qualification case in `cases/` and the stage of the
base round in `base/`. Generated definitions are never edited.

## Tools

The proof tools have one set of pinned versions for two hosts:
`linux-aarch64`, where CI runs them in a container image on a GitHub-hosted
`ubuntu-24.04-arm` runner, and `darwin-arm64`, whose column of the manifest
names a local installation at `artifacts/formal/tools`, which this
repository does not provide. Only runs in the image are evidence.

The image is the one that krepi builds and publishes,
`ghcr.io/casxi-lab/krepi-formal`, taken by the digest that
`verification/image-pin.json` pins; kalyx does not build images. Its tools
are installed below `/opt/krepi-formal`, the prefix of the `linux-aarch64`
column, and its `versions.json` records what it holds. On `linux-aarch64`,
`cargo xtask formal run` compares that record with the tool manifest and the
reference of the image that the job names with the pin before any tool
runs, and refuses to run as a user that is root or can write the
installation.

After a change of the pin is merged, a pull request runs the workflow of its
merge with `main`, and so the new image, while the gate compares that image
with the pin of the pull request's head. On a pull request that does not yet
contain the change, the gate stops as a tool failure, whose message ends with
`the snapshot pins no image or another than the job's`. When the tool manifest
changed together with the pin, as it does for a new Aeneas patch, the message
first lists each entry of `versions.json` that differs from the manifest of
the pull request's head. Update the pull request from `main`, then remove the
label `full-check` and add it again: the update alone does not run the gate
([CI job](#ci-job)). A pull request that changes the tool manifest,
`verification/extraction.toml` or a file below `verification/tooling/` needs the
label `spec` and its fields ([guard](#guard)); one that changes the image pin
alone does not.

`cargo xtask formal toolchain-check --aeneas DIR --charon DIR` checks
checkouts of Aeneas and Charon and the Aeneas patch against the manifest:
the Lean toolchain that Aeneas names, the Charon commit of its `charon-pin`,
the Rust nightly of Charon's `rust-toolchain`, the digests of the patch and
of the Lake lock of the Aeneas Lean library and its Mathlib commit, the
commits of both trees, the Lean archive of each host, the Rust targets (the
extraction triple `aarch64-unknown-linux-gnu`, the triple of the image's
host, needs none) and the two host columns. Each tool command of the gate
runs with exactly the variables that the gate gives it: offline Cargo with the Cargo and rustup
homes of the installation, Lake's artifact cache turned off, Git without
system or global configuration, a `PATH` of the installation and the system
directories, and a home and a temporary directory of the run.

## Commands

| Command | What it does |
| --- | --- |
| `cargo xtask formal run [--target NAME]... [--shard PART] [--comparator] [--keep]` | Runs the proof gate or one shard part (`qualification`, `lane/<name>`, `target/<name>/<i>`) on a snapshot of the gate inputs and writes its receipt ([gate run](#gate-run)); `--comparator` runs the comparator on a kept stage (`--keep`), and `--target` runs only named targets, of which none is registered |
| `cargo xtask formal guard --event PATH` | Checks a pull request, given by the JSON of its `pull_request` event, against the rules for changes of statements, proofs, sources, registries, the module list and the tool pins ([guard](#guard)) |
| `cargo xtask formal toolchain-check --aeneas DIR --charon DIR` | Checks Aeneas and Charon checkouts and the Aeneas patch against the tool manifest ([tools](#tools)) |
| `cargo xtask formal check [--write]` | Checks that every production function of the A3 target modules in `inventory::RATCHET` is in the `proves` or `unclosed` list of a target or in `verification/open.json` (up to stage `0.4`), that `open.json` matches the contracts, and that the target, lane, shard, waiver, axiom, derived-item and survivor registries hold no problem, that no hand-written module without a planned statement imports one with a planned statement, directly or through others ([base round](#base-round)), and that no target has a premise ([premises](#premises)); `--write` first writes `open.json`. It runs no tool and proves nothing |
| `cargo xtask formal vectors [COMPONENT]` | Replays the test vectors of a component, or of each component whose contract names a replay, through its specification with the pinned Lean and compares the results line by line with its host results ([test vectors](#test-vectors)); no contract names vectors yet |
| `cargo xtask formal mutants TARGET [OPTIONS]` | Generates source mutants of the functions in `proves` of a formal target, runs them against a verified qualification receipt and records any surviving mutants ([source mutants](#source-mutants)) |
| `cargo xtask formal impact --base REV` | Lists the paths changed since the merge base of `REV` and `HEAD`, whether they affect the proof gate, and the registered targets that they affect |
| `cargo xtask formal merge RECEIPT...` | Merges the receipts of the gate parts into `artifacts/formal/merge/record.json` and `summary.md`, checking completeness, shard coverage and waivers |
| `cargo xtask formal receipt [RECORD] [--require-fresh]` | Judges a merge record (by default `artifacts/formal/merge/record.json`) against the current checkout and, with `--require-fresh`, requires a fresh CI record |
| `cargo xtask formal vendor --out DIR [--cache DIR]` | Fetches (or reads from `--cache`) every crates.io dependency locked in `Cargo.lock` against `guard/crates.txt`, verifies its SHA-256 before unpacking, and writes `.cargo-checksum.json` into `DIR` for read-only mounting inside the offline proof container ([extraction](#extraction)) |

`cargo xtask formal` alone lists these commands. `cargo xtask check` includes
the `formal` step, which runs `cargo xtask formal check` and replays the
vector fixture in the pinned image; on hosts other than `linux-aarch64`
without Docker and the image, run `cargo xtask check --skip-formal` and
`cargo xtask formal check`.

## Checks in cargo xtask check

The `lean` step reads each tracked `.lean` file below `verification/`, which
must be a UTF-8 regular file, and `verification/tcb.json`, and applies the
[source rules](#source-rules).

The `subset` step reads the files of the [module list](#module-list), apart
from those that the targets of the root package reach only as test code,
and reports, with its file and line, each `static mut`, each use of an
interior-mutability type (`Cell`, `RefCell`, `UnsafeCell`, `OnceCell`, or a
path through `cell` or `atomic`), each `cfg` attribute but `#[cfg(test)]`
in exactly this form on a module, and each macro that holds one of these
names, `cfg` or `static`. It reads the targets from
`cargo metadata --format-version 1 --locked --offline --no-deps --manifest-path Cargo.toml`.
Each TOML file in a directory named `compile-fail` is a compile-fail case,
with the fields `file`, `find`, `replace` and `error`: the step builds a
copy of the tracked files with `cargo check`, which must succeed, and a copy
with the case applied, which must fail with the error code `error`. There is
no case yet. Files outside the module list are not checked.

The `workflows` step also requires that one of the workflows that run on
pull requests names the image of `verification/image-pin.json` by its
reference, that every mention of the image's repository in them is that
reference, and that no pull-request workflow saves a cache or calls a
reusable workflow or local action whose steps the check does not read.

The `formal` step runs in its own lane beside the `debug` and `package`
lanes: it runs `cargo xtask formal check` on the host, then probes Lake in
the pinned proof-tool image, builds the xtask test executable and replays the
[fixture](#fixture) inside the image ([Vectors in CI](#vectors-in-ci)).

## Gate run

`cargo xtask formal run` runs the gate on the commit checked out and writes
a receipt of the run, whether it passes, fails or stops on an internal
error.

### Gate inputs and snapshot

The gate inputs are `Cargo.toml`, `Cargo.lock` and `src/` of the root
package, which is the input of extraction, `.cargo/config.toml`,
`verification/`, `xtask/`, `.github/workflows/`, `.github/scripts/`, whose
scripts run the commands of the workflows, and `rust-toolchain.toml`. A run

1. takes the snapshot: the commit checked out, its root tree and the Git
   object of each gate input, or none for a gate input that the commit does
   not have;
2. stops unless no gate input has a staged or unstaged change or an
   untracked file that Git does not ignore;
3. exports the gate inputs of the snapshot commit with `git archive` into
   `work/source` and checks that the export holds every file with its mode
   and object name, so that attributes such as `export-ignore` cannot change
   what the run reads; the tool manifest of the export must be the one that
   the run read at its start, the image is checked on `linux-aarch64` as
   [tools](#tools) says, and `verification/targets.json` must register every
   name given with `--target`;
4. rejects the run when a gate input is a Python source, a Lean file below
   `verification/KalyxGen/`, the directory of the generated definitions, or
   a Cargo configuration in a directory other than the root;
5. fails when Cargo would read a Cargo configuration in the export, or in a
   directory above it, other than the snapshot's own `.cargo/config.toml`;
6. checks the root package from the `Cargo.toml` and `Cargo.lock` of the
   export alone, without running Cargo or reading the sources of its
   dependencies: the lock must hold the package that the manifest names and
   no other package without a source, and its registry packages must be
   exactly those that `guard/crates.txt` of the snapshot commit lists, which
   the run reads through Git. A package from another source, a package of
   the lock that the list does not name and a name of the list that the lock
   does not hold reject the run.

Every later step reads the gate inputs from the export. At the end the run
takes the snapshot again: a gate input whose object differs, or that is not
clean, makes the run `STALE`.

### Deadlines and processes

Each command runs in a process group of its own, with its input from a file
or from nothing and its two output streams written to files of `logs/`. Its
limit is the smallest of the cap of its call site (1,800 s for Charon,
3,600 s for Aeneas, 7,200 s for each `lake build` and 1,800 s for each
`lake env lean`; none for `leanchecker` and Git), the rest of the budget of
its phase and the rest of the gate's budget of 7,200 s. The steps after the
phases have 300 s more. When a command ends or reaches its limit, the run
kills its process group; a process of the group that is still there 60 s
later makes the command a tool failure. SIGINT and SIGTERM, and SIGHUP
unless it was ignored, stop the run: it kills the group of the running
command and ends by the same signal, without a receipt.

### Extraction

An extraction runs Charon on a crate of the export, with the roots and the
opaque items that it is given, and Aeneas on Charon's output, in a work
directory of its own with a Cargo target directory of its own.
`verification/extraction.toml`, schema 1, says how Charon compiles each
crate: the qualification crate for the host, with a triple recorded for each
host of the tool manifest and no features or `cfg` settings, and the root
package, in `[package]`, for `aarch64-unknown-linux-gnu` with no features
and no `cfg` settings. A configuration that the gate cannot follow stops the
run. No target is registered, so nothing of the root package is extracted.

#### Offline dependency sources

The proof-tool image holds no crates.io sources, and every container of the gate
runs with `--network none`, a read-only root file system, and
`CARGO_NET_OFFLINE=true`. To let Charon and the `cargo build` of a
[source mutant](#source-mutants) compile the root package's registry
dependencies (every registry package listed in `guard/crates.txt`) without
opening network access inside the container, each workflow job that can extract
or check the root package (`lane`, `shard`, `scoped`, `mutants`) runs
`cargo xtask formal vendor --out "$RUNNER_TEMP/vendor"` on the host runner
before starting the container:

1. `formal vendor` parses `Cargo.lock` and `guard/crates.txt`, requiring exact
   bidirectional agreement and rejecting non-registry sources or missing
   checksums.
2. Each locked `<name>-<version>.crate` archive is fetched over HTTPS from
   `static.crates.io` (or read from `--cache` in local offline tests) and its
   SHA-256 is compared against `Cargo.lock` before decompression; any checksum
   mismatch fails immediately and leaves no unpacked crate directory behind.
3. Each verified archive is unpacked safely (rejecting symlinks, hardlinks,
   absolute paths, `..` traversal, and entries outside `<name>-<version>/`)
   with a generated `.cargo-checksum.json` recording the package digest and
   every unpacked file's SHA-256.
4. The workflow mounts `"$RUNNER_TEMP/vendor"` read-only at `/kalyx-vendor`
   (`--volume "$RUNNER_TEMP/vendor:/kalyx-vendor:ro"`) and passes
   `KALYX_FORMAL_VENDOR=/kalyx-vendor` into the container.
5. Inside the container, the container probe and `formal run` verify that
   `/kalyx-vendor` is not writable and that its directories and
   `.cargo-checksum.json` package and file digests match the snapshot's
   `Cargo.lock` and `guard/crates.txt`. Root-package Cargo and Charon
   invocations then pass `--config source.crates-io.replace-with="vendored-sources"`
   and `--config source.vendored-sources.directory="/kalyx-vendor"` while
   keeping `CARGO_NET_OFFLINE=true` and leaving the zero-dependency
   qualification crate unchanged. On `linux-aarch64` inside the minimal
   proof-tool container (which ships no system `cc`), offline vendored Cargo
   invocations also pass
   `--config target.aarch64-unknown-linux-gnu.linker="<prefix>/lean/bin/leanc"`
   so Cargo uses the pinned Lean toolchain's bundled C compiler/linker wrapper
   when linking vendored build scripts.

### Qualification

The qualification phase checks the pinned tools against the code shapes of
the qualification crate, `verification/qualification/`, before anything
relies on them; every run has it, with a budget of 3,600 s. The crate
depends on no crate and is a workspace of its own. Each case of
`verification/qualification/cases.json` names a module below `KalyxGen`,
the roots of its extraction and whether it is to translate, to translate
into ill-typed Lean or to be rejected, with the exact diagnostics, external
functions and types and, where it records them, loops of its extraction. A
case may name reviewed external declarations below `verification/externals/`
and theorems below `Kalyx.Qualification` that it proves about its
translation. Each case is a unit of the run: it is extracted, compared with
its expectation and, unless it expects a rejection, built in a Lake stage of
its own. Each theorem of a case is a unit too, built and audited.

### Base round

The base round builds, audits and replays the hand-written Lean of the
snapshot with the generated modules of the qualification cases that have
proofs, in a stage of its own, with a budget of 3,600 s. It rejects the
round when `statements.json` records another statement hash than that of
the snapshot, and checks every `.lean` file of the snapshot against the
[source rules](#source-rules). It writes the root module `Kalyx`, which
imports every module below `Kalyx` and `KalyxGen` of the stage, builds it
with `lake build --no-cache --wfail`, audits the axioms of every theorem
with `lake env lean`, replays the build with `leanchecker` and counts the
heartbeats of each own file with theorems. Its units are `base` and one for
each statement registered as proved. The round of the qualification job, and
that of a run without a part, has one more, `premises`, the check of the text of
the [premises](#premises): it is `VERIFIED` when no target has one, as today.
The target round of a formal target audits its theorems in the target's own
build, where the type of each theorem of its obligations that proves a
registered statement must again be that statement; any other type rejects the
target.

When statements are registered as planned, the base round builds every module
but the modules of the planned statements with `--wfail` first and then the root
without it; a module of a planned statement may have no message but
``declaration uses `sorry` ``, and the audit skips the theorems of planned
statements. No other module may import the module of a planned statement,
directly or through others: `cargo xtask formal check` refuses such an import
before any build and gives its path. A module whose proof is finished may be
imported once `statements.json` registers its statement as proved.

### Source rules

The rules of the `lean` step and of the base round read Lean's tokens, so
comments and string literals do not count:

- a file lies below `verification/Kalyx/` or `verification/externals/` and
  is a module file: its header starts with `module`;
- `native_decide`, `bv_decide` and the name `native`, which `decide` takes as an
  option, also in a configuration that is defined elsewhere, appear only in a
  file that a `native-decision` item of `verification/tcb.json` names. Right
  after `|` on its line `native` is a constructor, and right after `.` on its
  line, unless `:` follows, it is a constructor or a field that is read; both
  are allowed. A dotted name is one name, so `{ w with cfg.native := true }`
  passes, and so does a configuration that gives its fields by position, as
  `⟨false, true, …⟩` does; only the audit and the comparator reject an axiom
  that these lead to. An item admits an axiom only when its `file` is the path
  of the hand-written module that declares the axiom;
- `axiom` appears only below `verification/externals/`;
- a file of the statement side imports neither the root module `Kalyx` nor
  a module below `Kalyx.Proofs`.

### Premises

A premise of a target would restate, over the generated types of the target, a
theorem that another formal target proves about a function that this one leaves
in `unclosed`. The proof tooling holds the checks of premises that krepi has:
`cargo xtask formal check` and the unit `premises` of the qualification job
compare the text of a premise with the statement that it restates, and each of
the two targets prints the terms of its side, which the merge compares.

kalyx does not use them yet. `cargo xtask formal check`, which the formal step
of `cargo xtask check` runs on every pull request, reports a problem for every
target of `verification/targets.json` whose `premises` is not empty, also for a
premise that the checks would accept, and no target has one. The gate itself
makes the two comparisons and has no such refusal. The checks leave gaps, which
the
[limitations of krepi](https://github.com/casxi-lab/krepi/blob/40e8b82ca22a3a18fa66c8bbf954d25ee79b2484/docs/formal-verification.md#limitations)
state: no check compares the build in which a statement is proved with the build
whose terms are compared, and two generated declarations with one name and type
count as one. What a target assumes of a function that it cuts stays a
hypothesis of its theorems, stated in the contract of its component.

### Guard

`cargo xtask formal guard --event PATH` checks a pull request against the
rules below. `PATH` is the JSON of a `pull_request` event as GitHub writes
it; in CI its labels are those that the pull request has when the job reads
them ([CI job](#ci-job)), and everything else is that of the event. The guard
reads the base and head commits, the names of the labels and the description,
and runs Git itself in the repository root without the caller's Git variables
and configuration. It prints `PASSED <rule>` or
`FAILED <rule>: <why>` for each rule, the labels and the statement hash of
the head, and exits with 0 when every rule holds and with 1 when a rule
fails or an input cannot be read.

From the merge base of the two commits to the head, the guard finds the changed
paths of the statement side, the proof files (the `.lean` files below
`verification/Kalyx/Proofs/`), the sources (the `.rs` files below `src/`) and
the tool pins (`verification/toolchain.json`, `verification/extraction.toml` and
every path below `verification/tooling/`, by their paths alone, so that a change
of a comment counts too); the statements no longer proved and those added,
removed or renamed in `statements.json`; the newly raised heartbeat limits in
the changed files of the statement side and proof files; and the entries of the
[module list](#module-list) at the merge base that the head no longer lists.

The description gives these fields, each on a line of its own as
`Name: value`; a field given twice, or with a value of another form, counts
as missing. The ids are opaque, and the records that they name are kept
outside this repository. The pull request template,
`.github/pull_request_template.md`, ends with the fields of this table but
`Module-List-Approval`, empty.

| Field | Value |
| --- | --- |
| `Review` | The id of the review of a statement change: 1 to 64 ASCII letters and digits |
| `Approval` | The id of the approval of the change, in the same form; [CONTRIBUTING](../CONTRIBUTING.md#proof-fields) says what it names for a component at tier A2 |
| `Approved-Statement-Hash` | The statement hash that was approved, 40 lowercase hexadecimal digits |
| `Heartbeats-Review` | The id of the review of a raised heartbeat limit |
| `Phase` | `statement`, `proof` or `rewrite` |
| `Author` | The opaque id of the author |
| `Module-List-Approval` | The id of the owner's approval of a removed or narrowed entry of the module list |

The labels are `spec` for a change of statements, of the tool pins and for the
registry changes below, `proof` for a change of proofs, and `ai-proof` for
proofs that an AI system wrote, which the guard records without judging it.

| Rule | Fails when |
| --- | --- |
| `statement-change-needs-spec` | A path of the statement side changed, or a statement is no longer proved, and the label `spec` is missing |
| `spec-approval` | The label `spec` is present and `Review`, `Approval` or `Approved-Statement-Hash` is missing, or the approved hash is not the statement hash of the head |
| `no-sources-with-proofs-or-statements` | A source changed together with the label `proof`, a changed proof file or a changed path of the statement side |
| `heartbeats-need-review` | A heartbeat limit is newly raised and `Heartbeats-Review` is missing |
| `phase-and-author` | The label `spec` or `proof` is present and `Phase` or `Author` is missing or malformed |
| `proof-of-registered-statements` | A statement is added, removed or renamed and the label `spec` is missing |
| `module-list` | An entry of the module list at the merge base is not an entry at the head, because it, its block, its section or its contract was removed or it was made narrower, and `Module-List-Approval` is missing; a new entry needs no approval |
| `tool-pins-need-spec` | `verification/toolchain.json`, `verification/extraction.toml` or a path below `verification/tooling/` changed and the label `spec` is missing; the image pin is no tool pin |

Nineteen additional `registry-*` rules (bringing `RULES` to 27) fail without
the label `spec` when a pull request removes a target, theorem or mutant,
narrows `proves`, makes a formal target planned, adds an `unconstrained` item,
cut point (`opaque`), trusted axiom or model, changes obligations,
`start_from`, mutant edits (`file`, `find`, `replace`), mutant names, mutant
`fails` sets or trusted reasons, registers a premise at only one of the two
commits or changes its `restates`, `function`, `copies` or `parameters`, or
leaves `targets.json`, `models.json` or
`tcb.json` unreadable: `registry-target-removed`, `registry-theorem-removed`,
`registry-mutant-removed`, `registry-proves-narrowed`,
`registry-formal-made-planned`, `registry-unconstrained-added`,
`registry-opaque-added`, `registry-trusted-axiom-added`,
`registry-model-added`, `registry-obligation-changed`,
`registry-start-from-changed`, `registry-mutant-file-changed`,
`registry-mutant-find-changed`, `registry-mutant-replace-changed`,
`registry-mutant-renamed`, `registry-mutant-fails-grown`,
`registry-trusted-reason-changed`, `registry-premise-changed` and
`registry-unreadable`. The approved statement hash covers neither the
registries nor the tool pins, so the reviewer checks those of the head that
carries the label.

On a pull request, `cargo xtask formal run` runs the same check through the
gate's Git in a first phase, `guard`, and records it in the receipt; a rule
that fails there does not change the status of the run.

### Source mutants

`cargo xtask formal mutants TARGET` makes small edits of the functions that a
formal target lists in `proves`, and runs each: Cargo builds the edited package
as Charon does, the tools extract it, and the proofs of the target are built on
it. No theorem of the target is about a function of `unclosed`, so none is
edited there; a registered mutant may still edit one.

- **What it edits.** Operators, integer literals, some integer methods, and the
  conditions of `if` and of the guards of `match` arms. It replaces no condition
  or guard that is a single `let` and no condition of a `while`, and it edits
  nothing in a pattern, a type, a macro call, a nested item, an array length or
  a generic argument.
- **Where.** An edit replaces the shortest text within its lines that occurs
  once in the file, or else those lines with the fewest more, at most 8, that
  occur once. A point without such a text is not generated and is counted in
  `not_unique`.
- **What does not build.** An edit that Cargo refuses with an error in the code
  is counted in `unbuildable`. A build that fails and names no place in the code
  is a tool failure.
- **What tells nothing.** An error outside the proofs and the generated files of
  the target, such as one in a statement, is no verdict on the edit. An edit of a
  condition can cause one: with `false` for a condition, code may become
  unreachable, and a generated function may lose a parameter that a statement
  gives it. The tool then calls the edit inconclusive, rejects the run and writes
  no list. The
  [value contract](components/value/contract.md#generated-source-mutants-of-the-tree-and-text-core)
  has two such edits.
- **What is recorded.** The list in `verification/mutants/` gives in `functions`
  the functions that were searched. `cargo xtask formal check` names the
  functions of `proves` that a list did not try, and each list that does not
  record them; neither fails the check.
- **Parallel work.** Two workers run the mutants of a target, registered or
  generated. Together they run at most two preparations, or one preparation
  beside at most two builds, and a build that is ready goes first. The work
  directory of a mutant is removed once it is judged; for a registered mutant,
  `--keep` keeps it.

The lists of `prime-field`, `binary64-positive-normalization` and
`series-summer` come from an earlier version of the tool, which edited the
functions of `unclosed` too, took the text that an edit replaces from within one
line, did not edit the guard of a `match` arm and recorded no `functions`. In
each of them `not_unique` is 0 and there is no survivor, and for these three
targets the present version makes the same edits, 24, 21 and 6. No contract has
a section on the list of `prime-field`. Its edits are in `add`, `sub`, `mul` and
`inverse` of `PrimeField`, and one of them changes no result: `true` for the
second `n != 0` of `inverse`, which squares once more a number that is not read
again. The tool finds nothing to edit in `PrimeField::modulus` and
`PrimeResidue::value`, which registered mutants edit.

### Results

Every command of the gate gets one class from one function,
`outcome::classify`, which every call site uses: `PASSED`, `PROOF_FAILURE`,
`TOOL_FAILURE` or `NOT_RUN`, and `BUDGET`, a tool failure at the limit of a
phase or of the gate rather than at the cap of the call site. A tool failure
is never a statement about the code. The conventions:

| Result of the command | Call sites | Class |
| --- | --- | --- |
| Ran until its cap | All | `TOOL_FAILURE` |
| Ran until the rest of a budget | All | `BUDGET` |
| Ended by a signal | All | `TOOL_FAILURE` |
| Exited with a status above 128 | All | `TOOL_FAILURE` |
| Prints `error: Lean exited with code N` with `N` above 128 | The builds and the audits | `TOOL_FAILURE` |
| Exits with 255 | Charon, the `cargo build` of a source mutant | `TOOL_FAILURE` |
| Cargo reports a process ended by a signal, as in `(signal: 9, SIGKILL: kill)` | Charon, the `cargo build` of a source mutant | `TOOL_FAILURE` |
| Exits with an error, and no error names a place in the code | The `cargo build` of a source mutant | `TOOL_FAILURE` |
| Exits with another status than 0, or prints no terms of a premise or not as many lines as Lean counted | The terms of the premises of a target | `TOOL_FAILURE` |
| Could not start or could not keep its output | All | `TOOL_FAILURE` |
| Ended by itself, and an output file that the gate reads, `translation.json` or a generated Lean file, cannot be read or is not what the tool writes, or `translation.json` is missing after an exit with 0 | Aeneas | `TOOL_FAILURE` |
| The base build fails with errors or warnings in kalyx's own modules | The base build | `PROOF_FAILURE` |
| The base build fails without an error or a warning in kalyx's own modules | The base build | `TOOL_FAILURE` |
| The comparator exits with 1 and prints a line that starts with `error: Child exited with ` | The comparator | `TOOL_FAILURE` |
| The comparator exits with 1 otherwise | The comparator | `PROOF_FAILURE` |

A process of the group that survives the kill is a tool failure as well, and
so is any failure of Git, which the gate runs itself, and any status of the
comparator but 0 and 1. Any other non-zero status of a tool is a
`PROOF_FAILURE`, which its call site compares with what it expects. The call
sites are Charon and Aeneas, the qualification builds, the ill-typed builds
and the case audits of the [qualification](#qualification), the base build,
the axiom audit and `leanchecker` of the [base round](#base-round), the terms
of the [premises](#premises) of a target, the `cargo build` of a
[source mutant](#source-mutants), and the comparator.

kalyx's own modules, in the rows of the base build, are every module below
`Kalyx` but the root module, and the reviewed external declarations
installed for qualification cases. A message counts for them when its
`error:` or `warning:` line names the file of one of them; a message in a
generated file, Lake's own `error: build failed`, a `trace:` line and a
message without a position do not.

A command that does not start because the command before it did not write
what it needs, such as Aeneas after a Charon that failed, is `NOT_RUN` with
the reason `not started:`. It decides nothing: the command before it does.
A command whose limit is used up before it starts is `NOT_RUN` for the
budget.

A unit is a registered piece of work that gets exactly one conclusion: a
qualification case, an audited theorem, the base round. A unit with a
command that was a tool failure is concluded `TOOL_FAILURE`, and one with a
command that met a budget, or did not start because its limit was used up,
`BUDGET`, whatever its phase concludes. The status of a run is the first of
`TOOL_FAILURE`, `BUDGET`, `STALE` and `REJECTED` that its failures and the
conclusions of its units give, `TOOL_FAILURE` when a unit is `NOT_RUN` and
none of these is given, `SCOPED` for a run of named targets, and otherwise
`VERIFIED`. A planned target that `--target` names is checked against its whole
registration, as a formal one is, when its `proves` has an entry and its
extraction is complete; a problem concludes it `REJECTED`. A run of the whole
gate is complete when its only failures are `STALE` and no unit is `NOT_RUN` or
`BUDGET`.

The command exits with 0 for `VERIFIED` and `SCOPED` and with 1 for any
other status, printing each failure on standard error; with 2 on a usage
error; and by the signal after a stop signal. When the receipt cannot be
written, it writes the receipt to standard error and exits with 120.

### Receipt

`receipt.json`, schema 7 (`xtask/src/formal/receipt.rs`), records the trigger
of the run, the shard part, the host and, on `linux-aarch64`, the image, the
snapshot commit and tree with the objects of the gate inputs at the start and
at the end, the budgets, the resources, each phase with its time, each unit
with its conclusion, every command with its call site, class, limit and output
files, the qualification, the base round and lane records, target-part,
source-mutant and extracted proof-target records, the guard on a pull request,
and the failures. It is the pretty form of `serde_json`, with its fields in
this order and every map sorted by its keys; times are seconds, rounded to
milliseconds.

| Field | Content |
| --- | --- |
| `schema` | `7` |
| `command` | `cargo xtask formal run` |
| `status` | `VERIFIED`, `REJECTED`, `STALE`, `TOOL_FAILURE`, `BUDGET` or `SCOPED` |
| `complete` | Whether the run is complete, as [results](#results) defines it |
| `trigger` | `mode` (`REQUIRED`, `FORCED_FULL`, `WEEKLY`, `SCOPED` or `MANUAL`), and `event`, `ref`, `run_id` and `attempt` from `GITHUB_EVENT_NAME`, `GITHUB_REF`, `GITHUB_RUN_ID` and `GITHUB_RUN_ATTEMPT`, or `null` |
| `targets` | The names given with `--target`, sorted; empty for a run of the whole gate |
| `shard` | The shard part given with `--shard` (`qualification`, `lane/<name>` or `target/<name>/<i>`), or `null` |
| `host` | `linux-aarch64` or `darwin-arm64`, or `null` on another host |
| `image` | On `linux-aarch64`, the reference in `KALYX_FORMAL_IMAGE`, the user ID of the run, whether it could write the installation, and the text and SHA-256 of `versions.json` and the text of `/etc/os-release`; `null` on another host |
| `run`, `directory` | The identifier of the run, and its directory relative to the repository root |
| `started`, `seconds` | The Unix time in seconds at which the run started, and how long it took |
| `commit`, `tree` | The snapshot commit and its root tree, or `null` |
| `inputs` | `before` and `after`, the object of each gate input at the start and at the end, or `null` when they were not taken; `clean_after`, whether the gate inputs were clean at the end, or `null` |
| `budgets` | `gate_seconds`, 7200, and `receipt_margin_seconds`, 300 |
| `resources` | The disk space of the run directory, the largest resident set of one process and the memory peak of the run's cgroup, each `null` when the host does not report it |
| `phases` | For each phase, `budget_seconds`, `seconds` and `ran` |
| `units` | For each unit, its `phase`, its `status` and the `reason` for it, with its paths written as in `failures`, or `null` |
| `qualification` | What the qualification found, or `null` when it did not start |
| `base` | What the base round found, or `null` when the round stopped before it recorded it |
| `base_record` | For a lane comparator run, the digest and timing of the base run's `base.json`, or `null` |
| `lane` | For a lane or qualification base round, its name, components, own modules, waived modules, public constants and extracted target roles, or `null` |
| `handwritten`, `left_out` | For the qualification job, the hand-written modules with their homes and the modules left out under active waivers, or `null` |
| `part` | For a target shard run (`target/<name>/<i>`), the target, part index and count, budget, whether it judges the unit, and seed build metadata, or `null` |
| `source_mutants` | What `cargo xtask formal mutants` recorded, or `null` |
| `proof_targets` | For each extracted target, its unit, state, budget, elapsed time, extraction summary, generated file digests, declarations, proof modules, `premises` (the terms that it printed of the [premises](#premises) that it takes or proves; always empty, since kalyx registers none), mutant timings and problems |
| `guard` | What the [guard](#guard) found on a pull request, or `null` without a pull request event or when its phase did not finish; its `labels` are those of the event of the run, while the job `formal guard` judges those that the pull request has instead |
| `commands` | Every command, in the order in which they ran, with its sequence number, phase, unit, call site, arguments, working directory, class and reason, with its paths written as in `failures`, exit status or signal, whether it ran until its limit, the limit and what set it, its time, whether processes of its group survived the kill, and its output files |
| `failures` | Every failure that is not the conclusion of a unit, with its `status` and `message`; a path in the checkout is written relative to the repository root, and any other path as it is |

## CI job

The workflow `formal`, `.github/workflows/formal.yml`, runs the sharded proof
gate in fourteen job classes on GitHub-hosted `ubuntu-24.04-arm` runners,
with read-only repository permissions and no stored credentials:

- on every pull request event to `main` (`opened`, `synchronize`, `reopened`,
  `labeled`, `unlabeled`, `edited`), `formal fast` computes path impact
  (`cargo xtask formal impact`) and `formal guard` runs
  `cargo xtask formal guard`. A step before the guard replaces the labels of the
  event by those that the API gives the pull request at that time; it fails when
  the request fails, when the pull request has another head than the event, and
  when its labels lack the one that the event added or hold the one that it
  removed;
- when the label `full-check` is added (the `labeled` event) on a pull
  request whose change affects the gate (a later event on the pull request
  does not re-run the gate, and the verdict checks then fail until the label
  is removed and added again), on a manual `workflow_dispatch` run on `main`
  (`full` or `weekly`, with an optional `mutants` input), or on the weekly
  schedule (Tuesdays at 12:37 UTC), `formal limits` computes the lane, shard
  and mutant matrices and per-part deadlines from `verification/lanes.json`
  and `verification/targets.json`;
- `formal run` runs the qualification shard (`--shard qualification`) in the
  pinned image; beside it, `formal lane <name>` runs each lane of
  `verification/lanes.json` and then its comparator (`--comparator`) on the kept
  stage, `formal shard <name>/<i>` runs each part of each formal target, and
  `formal scoped <name>` runs each affected planned target alone, with its
  registration checked when its `proves` has an entry, and concludes it
  `SCOPED`, or `REJECTED` with a problem. Its receipt is no part of the merge
  record and the job is no required check, so a `REJECTED` there does not keep
  the pull request from being merged, and its conclusion is read on its own;
- `formal parts` downloads the part receipts and merges them with
  `cargo xtask formal merge`, and `formal merge`, `formal axioms`,
  `formal leanchecker` and `formal comparator` judge the merge record with
  `cargo xtask formal receipt`;
- on a push to `main`, `formal receipt review` reviews the merge record of
  the merged head;
- on a manual run on `main` whose `mutants` input names formal targets,
  `formal mutants <target> <n>` runs `cargo xtask formal mutants` after the
  qualification job. At most twelve items of the input may name one target, each
  for every operator, for several operators or for the `i`-th of `k` parts of
  one, with `k` at most 4.

The required checks on `main` are `cargo xtask check`, `check summary` (which
requires `package checks` and `formal step`), `formal fast`, `formal guard`,
`formal merge`, `formal axioms`, `formal leanchecker` and `formal comparator`.

### Vectors in CI

The `formal` step of `cargo xtask check` (run on pull requests and pushes to
`main` by the `formal step` job of `.github/workflows/check.yml`) runs
`cargo xtask formal check` on the host, probes Lake in the pinned proof-tool
image, builds the test executable of xtask and replays the
[fixture](#fixture) inside the image with `--exact --ignored --nocapture`,
requiring its output to hold a line starting with
`test result: ok. 1 passed; 0 failed`. Locally on a host other than
`linux-aarch64` or without Docker and the pinned image, `--skip-formal`
records the formal step as not run; no CI workflow passes it, and the
`formal step` job requires the `formal` step in its receipt to have passed.

## Module list

The module list names the files that are to become proof targets, the
proof-target modules. The contract of a component,
`docs/components/<name>/contract.md`, may hold in its `Extractability`
section a fenced block with the info string `paths`, whose lines are
repository paths of a tracked `.rs` file or of a directory that holds one;
a line that names no tracked `.rs` file is a problem. The list holds the
term core, the exact numbers, the coefficient-field trait with the prime
fields, the integers, the residue rings and the maps, the polynomials, the
multivariate polynomials, the errors and result states, the accounting core
of the context with its limits, storage costs, observer adapter and handles, the
function registry, the numerical kernel, the extractable binary64 scalar
modules, and the value encoding, as the contracts of the
[terms](components/terms/contract.md#extractability),
[numbers](components/numbers/contract.md#extractability),
[polynomials](components/polynomials/contract.md#extractability),
[multivariate](components/multivariate/contract.md#extractability),
[errors](components/errors/contract.md#extractability),
[context](components/context/contract.md#extractability),
[function registry](components/registry/contract.md#extractability),
[numerical](components/numerical/contract.md#extractability),
[binary64](components/binary64/contract.md#extractability) and
[encoding](components/encoding/contract.md#extractability)
components state. Files outside the list are neither checked by the
`subset` step nor inventoried. The `module-list` rule of the
[guard](#guard) lets an entry be removed or narrowed only with an approval;
a new proof-target module adds its entry in the same change.

`cargo xtask formal check` inventories the production functions of the A3
proof-target modules listed in `inventory::RATCHET` (a subset of the module
list; A2-only modules remain in the `paths` blocks and the `subset` check
without per-function inventory coverage or `open.json` entries).
`inventory::RATCHET` is append-only: new A3 target modules are added as they
are adopted, and shrinking or removing an entry requires review approval.
From the targets of the root package, which `cargo metadata` gives, the check
follows the `mod` declarations of the source and keys each function that
production code reaches as `<file>#<name>`, with the owner of a method. Each
must be in the `proves` or `unclosed` list of a target or be covered by an
open obligation. The open obligations are the rows of the tables
`Open obligations` of the contracts, with the columns `Obligation`, `Kind`,
`Verified state`, `Carrier` and `Stage`; an obligation names a file, a
function of a file or a directory within an entry of the module list, and
its stage, the release by which it is to be closed, is 0.4 at the latest.
`verification/open.json` holds them as `cargo xtask formal check --write`
generates them, and a file that differs fails the check.

## Statements and proofs

The statement side is the hand-written part of the Lake project that decides
what statements mean: every tracked `.lean` file below `verification/`
outside `verification/Kalyx/Proofs/`, the registry of library axioms
`verification/axioms.json`, and the Lake project files
`verification/lakefile.*`, `lean-toolchain` and `lake-manifest.json`. The
statement hash of a commit is the Git tree of exactly its paths of the
statement side; `verification/statements.json` records it and is not on the
statement side itself. In a checkout of a commit, these commands print it:

```sh
(
  export GIT_INDEX_FILE="$(mktemp -d)/index"
  git read-tree HEAD
  git rm -r --cached --quiet -- . \
    ':(exclude,glob)verification/**/*.lean' \
    ':(exclude)verification/axioms.json' \
    ':(exclude,glob)verification/lakefile.*' \
    ':(exclude)verification/lean-toolchain' \
    ':(exclude)verification/lake-manifest.json'
  git rm -r --cached --quiet --ignore-unmatch -- verification/Kalyx/Proofs
  git write-tree
)
```

A change of the statement side changes the hash: the base round rejects a
snapshot whose `statements.json` records another, and the guard requires the
label `spec` and an approval of the new hash.

In the `@[expose] public section` of its module, a registered statement is a
line that begins with `def S : Prop := ...`, without parameters and with no
attribute or modifier before `def`; a unit test requires this line of every
registered statement. The same test reads all hand-written modules: no name may
be declared twice in them, except by private declarations of two modules, and
every declaration must be one that the test can read. A module that breaks
either rule fails `cargo xtask check`.

## Test vectors

A contract names its vectors in its section `Legacy test vectors`, in a
fenced block with the info string `vectors` that gives, in TOML, the vector
file as `vectors` and, once it exists, the replay module of the statement
side below `Kalyx` as `replay`. `cargo xtask formal vectors` builds the
replay module in a stage of a run directory, runs it on the vector file with
the pinned Lean, and compares its result lines in order with the host
results in `artifacts/formal/vectors/<component>.results`. No contract has
such a block, and no test of the library writes host results yet.

### Fixture

The fixture of the tests, in `xtask/src/formal/fixtures/vectors/`, is a
replay of the sum of two natural numbers with its vectors and results. A
local replay with the pinned Lean needs the `darwin-arm64` installation at
`artifacts/formal/tools`:

```sh
cargo test --manifest-path xtask/Cargo.toml --bin xtask -- --ignored --exact \
  formal::vectors::tests::the_fixture_replays_with_the_pinned_lean
```

## Provable subset and design rules

Code of a proof-target module is written in the subset of Rust that Charon and
Aeneas translate, by the constructs, loop shapes and design rules of the
[provable Rust subset convention](conventions/provable-subset.md) that the
contracts cite; the `subset` step checks the parts of it that a scan of the
source can check, and review checks the rest. Several targets may extract the
same enumeration, but no two targets may both reach one external item, as
[rule R6](conventions/provable-subset.md#enumeration-names-across-targets-r6)
states, and new code avoids the
[names that Lean takes for its own](conventions/provable-subset.md#names-that-lean-takes-for-its-own-r8-r9).
Two of the design rules are met as follows:

- **Rule 2, no allocation at run time.** The context is an accepted
  deviation: it allocates its frame table and the texts of its failures at run
  time, as the [context contract](components/context/contract.md#extractability)
  states. A proof of the functions of the frame table will need models of `Vec`
  and `Box`; the proof target of the accounting core reaches none of these
  functions, and it cuts the two functions that build the texts.
- **Rule 8, no interior mutability.** The `AtomicBool` of the cancellation
  flag `CancelFlag` is the only atomic or cell type in the non-test code of
  the library. It lies in `src/context/defaults.rs`, which holds the default
  clock and probe, is not in the module list, and is reached by no proof
  target; the `subset` step checks that the files of the module list use none.

## Limitations

- The image and its tools are krepi's, taken by digest; a change of a tool
  needs a new image from krepi.
- No target can take a theorem of another target as a premise: the proof tooling
  has the checks, but `cargo xtask formal check` refuses every premise
  ([premises](#premises)).
- `cargo xtask formal check` refuses a target with `models`, since installing
  the reviewed external declarations does not check that a file holds only the
  declarations of its template.
