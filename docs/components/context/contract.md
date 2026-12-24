# Context and limits

The paragraph "Co-signed" at the start of the
[contract of the command entry](../command/contract.md#command-entry) states
which parts of this contract krepi has co-signed and when a change to them
needs krepi's co-signature again. The paragraph "Changes without co-signature"
there states when a correction of a charge or of a check against a limit is
co-signed.

This contract states how a kalyx request is accounted for: the `Limits` of
the request, the `Context` that every stage of the request charges, how a
charge observes cancellation and the deadline, how output is bounded, and
how the costs of open frames and reserved temporaries are kept within the
limits. It applies to the module `src/context.rs` with its submodules
`src/context/limits.rs`, `src/context/storage.rs`, `src/context/observer.rs`,
`src/context/handle.rs` and `src/context/defaults.rs`, and to every function
of the library that takes a context. The
[architecture](../../architecture.md#context-api) places the component among
the foundations, and the
[public API conventions](../../conventions/public-api.md) state the rules that
every public interface follows; conventions
[1](../../conventions/public-api.md#1-request-context-last),
[4](../../conventions/public-api.md#4-limits-built-from-defaults),
[6](../../conventions/public-api.md#6-no-hidden-caps),
[8](../../conventions/public-api.md#8-determinism),
[9](../../conventions/public-api.md#9-no-global-state) and
[10](../../conventions/public-api.md#10-bounded-output) concern the context
and are not restated here. The errors that the context reports are those of
the [errors and result states](../errors/contract.md).

**Status.** Implemented in `src/context.rs`, at tier A1 (tested with a written
contract). Its first caller in the library is the exact numbers
(`kalyx::number` and `kalyx::coefficient`), which check `max_integer_bits`
and `max_exponent` and charge work; the integer kernel of `kalyx::number`
also checks the cost of every value that it returns with `check_storage` at
scope `Value`. The term core (`kalyx::term`) checks
`max_depth`, `max_integer_bits` and `max_exponent`, checks the cost of every
new term with `check_storage` at scope `Value`, and charges work and output.
The parser (`kalyx::syntax`) checks `max_input_bytes` and `max_depth`, checks
the count of its syntax nodes with `check_storage` at scope `Value`, and
charges work. The polynomials (`kalyx::polynomial`) check `max_depth` and
`max_exponent`, check the cost of every polynomial with `check_storage` at
scope `Value`, and charge work; their map coefficient by coefficient holds
the image that it builds in a frame and restores the mark of its entry when
it stops. The command entry (`kalyx::command`) runs
these under the context of its request, charges one unit of work for each
entry of the operand table and for each required role of a signature,
checks the byte sum of a nonempty operand table against `max_input_bytes`
and charges every byte of the lines that it writes with `charge_output`; it
creates no context. The command-line program creates one context for each
request that it runs.

## Interface

The crate root re-exports `Context` and `Limits`. The module
`kalyx::context` holds them and the rest of the component:

- `Limits`, a `#[non_exhaustive]` record of nine public `u64` fields, with
  `Limits::new()`, `Default`, one `with_<field>` method per field and
  `get(LimitField)`;
- `Context`, with the constructors `Context::new(limits, cancel)`, which uses
  the monotonic clock and the cancellation flag `cancel`, and
  `Context::with_observers(limits, clock, probe)`, which takes any clock and
  probe; the builders `with_deadline(at)` and `with_timeout(nanos)`; the
  readers `limits()`, `work_used()`, `output_used()`, `open_frames()`,
  `frame_cost(&frame)` and `retained()`; the charge points `charge(units)`,
  `charge_output(bytes)`, `enter_frame()` and `set_frame_cost(&frame, cost)`;
  `leave_frame(frame)`, `reserve(cost)` and `release(reserved)`; `mark()`
  and `restore(mark)`; and the checks `check(field, value)`,
  `check_parameter(name, allowed, value)` and `check_storage(cost, scope)`;
- the tokens `Frame` and `Reserved`, with `Reserved::cost()`, and `Mark`,
  which `mark()` returns: `Clone`, `Copy` and `Debug`, with private fields;
- `Storage { nodes, bytes }`, `#[non_exhaustive]`, with `Storage::new`,
  `Storage::ZERO`, `saturating_add` and `saturating_sub`, and the trait
  `StorageCost`;
- the traits `Clock` and `CancelProbe` and their default implementations
  `MonotonicClock` and `CancelFlag`;
- the constants `POLL_WINDOW` (64) and `LARGE_CHARGE` (64) and the function
  `overrun_bound(last_large)`.

Crate-internal: `charge_at`, `check_at` and `check_storage_at`, which put the
caller's span on the error; `check_bound_at`, which is `check_at` for an
amount that may not fit in a `u64` and rejects such an amount under every
limit with `LimitAmount::Bound(u64::MAX)`; `check_width_at`, which is
`check_bound_at` for a quantity that a machine width bounds as well as a
field, such as an exponent stored as an `i64`: it checks the amount against
the smaller of the field and the width, and an excess names the field with
that effective value as `allowed`, as the
[errors](../errors/contract.md#bounds-set-by-a-machine-width) state, while
`Nodes` and `StorageBytes` keep the exact retained totals of
`check_bound_at`; and the `Observer` adapter, which holds the clock and the
probe behind the handles `ClockHandle` and `ProbeHandle`, each of which wraps
one boxed trait object and forwards one call.

Every charge point and check returns `Result<_>` with the library's `Error`.
Only this component builds `Cancelled` and `DeadlineExceeded`, and it builds
most `ResourceLimit` errors, all through the crate-internal constructors of
the errors component. The algebra modules build a `ResourceLimit` of their
own for the caps on their primes, which are fixed bounds of the library, and
for the size of a matrix that does not fit in a `u64`. The session rebuilds a
`ResourceLimit` to add to its amount the storage of the bindings for which
the limits had no room.

## Requirements

The requirement identifiers are those of the earlier implementation of the
casξ computer algebra system; they are never renumbered or reused. CTX-R03
is rewritten here, as its entry states, and so is the first sentence of
CTX-R07. Each entry states the requirement as
kalyx implements it, where it is implemented and the tests that are its
evidence; all tests named below are in `tests/context.rs` unless the entry
names `src/context/tests.rs`.

### CTX-R01

**Work charges.** A charge succeeds when it observes no cancellation and no
expiry and the work used plus the amount does not exceed `max_work`; the work
used then grows by exactly the amount. A failed charge leaves the work used
unchanged, and the work used never exceeds `max_work`. This holds for every
`u64` amount, including sums that do not fit in a `u64`, which fail with the
amount `LimitAmount::Bound(u64::MAX)`.

- **Implemented here.** `Context::charge`, and the work part of
  `charge_output`, `enter_frame` and `set_frame_cost`: each computes the new
  total with a checked addition, compares it with `max_work` and writes it
  only after every check of the entry has passed.
- **Evidence.** Positive: `ctx_r01_charges_add_exactly_within_max_work`.
  Negative: `ctx_r01_a_failed_charge_changes_no_work`. Also
  `ex1_charges_accumulate_within_the_budget`,
  `ex2_exhausted_budget_is_a_resource_error` and
  `exact_budget_is_accepted_and_overflow_rejected`.

### CTX-R02

**Priority of failures.** A charge polls the cancellation probe first and
fails with `Cancelled` when it reports cancellation. Otherwise, when the
deadline has been observed to pass, it fails with `DeadlineExceeded`.
Otherwise, when the work does not fit: with a deadline set, the clock is read
once more, and a reached deadline fails the charge with `DeadlineExceeded`
and records the expiry; otherwise the charge fails with `ResourceLimit`
naming `max_work`. Only a failed work check reads the clock once more: a
failed check of an entry's own limit (`max_output_bytes`, `max_frames` or
the retained totals) reports that limit without a reading, so an expiry that
the polling step did not observe does not take precedence over it. The order
of the checks within each entry is stated under [charging](#charging). The
error carries the span that the caller of the charge
gave (none through the public entries); its message is not part of the
requirement.

- **Implemented here.** The private `observe` and `exhausted` steps of every
  charge point.
- **Evidence.** Positive:
  `ctx_r02_failures_are_reported_cancellation_then_deadline_then_work`.
  Negative: `ctx_r02_without_an_expiry_exhausted_work_is_a_resource_limit`.
  Also `cancellation_takes_priority_over_an_exhausted_budget`,
  `expired_deadline_takes_priority_over_an_exhausted_budget`,
  `each_entry_checks_its_limits_in_a_fixed_order`, and in
  `src/context/tests.rs` `an_unobserved_expiry_still_precedes_work_exhaustion`,
  `cancellation_precedes_an_expired_deadline` and
  `request_failures_carry_the_span_of_the_caller`.

### CTX-R03

**Clock readings.** Rewritten: a large charge no longer leaves a full window
of charges without a reading behind it. While a deadline is set and no
expiry has been observed, a charge that observes no cancellation reads the
clock when it is the first charge after the deadline was set, when its amount
is zero, when its amount is at least `LARGE_CHARGE` (64 units), before the
work it pays for, when it is the next charge after such a large charge, and
when the 63 counted charges before it made no polling reading. When the work
does not fit, the clock is read once more ([CTX-R02](#ctx-r02)); that reading
leaves the credit unchanged, so it neither starts nor shortens a window. A
charge that observes
cancellation reads no clock, changes nothing and is not counted. Entering a
frame and recording a frame cost poll as charges of one unit, and charging
output polls as a charge of its byte count. After an expiry is observed the
clock is not read again until a deadline is set again. The work charged after
the deadline passes is bounded as [reading the clock](#reading-the-clock)
states. NUM-R10 and COL-R11, which cite this requirement, follow the
rewritten rule when their components arrive.

- **Implemented here.** The private `poll_deadline` step, with a credit of
  `POLL_WINDOW - 1` small charges after a small or zero reading and none
  after a large one.
- **Evidence.** Positive:
  `ctx_r03_the_charge_after_a_large_charge_reads_the_clock`. Negative:
  `ctx_r03_at_most_63_small_charges_pass_without_a_reading`. Also
  `the_clock_is_read_on_a_fixed_schedule`,
  `without_a_deadline_no_clock_is_read`,
  `a_deadline_right_after_a_large_charge_reading_overruns_by_at_most_the_bound`,
  `a_deadline_right_after_a_small_charge_reading_overruns_by_at_most_the_bound`,
  `frame_operations_alone_observe_a_deadline_within_the_bound`, and in
  `src/context/tests.rs` `an_expired_deadline_stops_the_first_charge_and_stays_final`,
  `replacing_the_deadline_reads_the_clock_on_the_next_charge`,
  `small_charges_are_bounded_between_clock_reads`,
  `zero_and_large_charges_read_the_clock_immediately`,
  `every_clock_read_restarts_the_interval`,
  `a_timeout_counts_from_one_reading_of_the_clock` and
  `contexts_without_a_deadline_are_unchanged`.

### CTX-R04

**Cancellation.** Every charge point polls the cancellation probe first. A
cancellation becomes visible to the probe eventually: the default
`CancelFlag` is an atomic flag that its clones share, from any thread, and
nothing is stated about the delay with which a flag set by another thread
becomes visible. Once the cancellation is visible to the probe, the next
charge point polls it and fails with `Cancelled`. A reservation is not a charge point.

- **Implemented here.** The first step of `observe`, at `charge`,
  `charge_output`, `enter_frame` and `set_frame_cost`.
- **Evidence.** Positive:
  `ctx_r04_cancellation_is_observed_at_the_next_charge_point`. Negative:
  `ctx_r04_cancelling_one_flag_does_not_stop_another_request`. Also
  `ex3_cancellation_is_shared_by_clones_of_the_flag`,
  `cancellation_is_shared_but_does_not_cancel_unrelated_requests`,
  `host_cancelled_between_two_evaluations`, and in `src/context/tests.rs`
  `a_selected_poll_reads_the_shared_cancellation_flag`,
  `other_contexts_and_threads_do_not_consume_polls` and
  `simultaneous_probes_keep_independent_poll_counts`.

### CTX-R07

**Integer bits.** An entry passes when the bound on the bits of its result
that it computes from its operands is at most `max_integer_bits`, and is
otherwise rejected with `ResourceLimit` naming `max_integer_bits`. The
checks of `max_integer_bits` do not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
each entry compares a bound of its own on the bits of its result, such as
$\max(\lvert a \rvert, \lvert b \rvert) + 1$ for a sum, which only its
documentation states, and the amount of the error does not name the bound.

- **Implemented here.** `Context::check(LimitField::IntegerBits, b)`. Its
  callers are the operations of `Rational` and the new elements of
  `Rationals`, which check a bound on the bits of their results, as the
  [exact numbers](../numbers/contract.md#checks-and-charges) state, and the
  operations of `Integer` and the functions of the integer kernel, which
  check a bound on entry and the bounds of their steps, as the
  [integer kernel](../numbers/contract.md#the-integer-kernel) states, and
  the constructor and the element operations of `PrimeField`, which check
  bounds computed from the modulus, as the
  [prime fields](../numbers/contract.md#prime-fields) state, and the new
  elements of `Integers` and the constructor and the element operations of
  `ResidueRing`, which check the bounds that the
  [integers](../numbers/contract.md#integers) and the
  [residue rings](../numbers/contract.md#residue-rings) state.
- **Evidence.** Positive: `ctx_r07_an_integer_of_max_integer_bits_is_admitted`.
  Negative: `ctx_r07_one_bit_more_is_a_resource_limit`.

### CTX-R08

**No panics.** The operations of the context return on every input that their
types can represent: no arithmetic overflow, index or allocation size of the
context's own makes them panic. Sums that do not fit in a `u64` are limit
breaches, tokens of closed frames are ignored, and a release never takes the
temporaries below zero.

- **Implemented here.** Every entry of `src/context.rs`: checked additions
  for every total that is compared with a limit, saturating arithmetic only
  where an invariant makes the result exact, indexing only after a bounds
  check. Allocation failure of the frame table is outside this requirement,
  as it is for every allocation of the library.
- **Evidence.** Positive: `ctx_r08_extreme_inputs_return_without_panicking`.
  Negative: `ctx_r08_overflowing_sums_and_stale_tokens_are_reported_not_panics`.
  Both the test and the release profiles keep overflow checks, so an
  overflow in any test would fail it rather than wrap.

### Requirements of the earlier implementation kept elsewhere

- **CTX-R05, nested calculation commands,** is not carried over: the earlier
  implementation bounded the depth of commands by the smaller of its parse
  depth and 8. Entering a nested operation, by a step of a
  [nested category](../command/contract.md#the-fallback-line) or by
  [`session-set`](../session/contract.md#roles-of-the-implemented-operations)
  for the operation that it runs, opens no frame and does not count against
  `max_frames`. That field bounds the frames that an operation opens in its
  own steps or in the reading of its operands, the frames that the nested
  steps open themselves among them, and the frames of user-function calls and
  program blocks, which come with user functions and programs, planned for
  0.3.
- **CTX-R06, user-function frames,** is split. Its generic part is the frame
  accounting of this contract. The frame semantics of user functions come
  with user functions and programs, planned for 0.3, which rewrite its
  wording on these rules.
- **CTX-R09, iteration caps are result states,** belongs to the
  [errors and result states](../errors/contract.md#ctx-r09) and is implemented
  in the [numerical kernel and evaluation framework](../numerical/contract.md):
  reaching an iteration cap settles to `Settled::State(MathState::IterationLimit)`
  without escalating precision or turning the cap into an error, and every
  future iterative method follows this rule.

## Rules

### Limits

`Limits` has nine fields. Each bounds exactly one quantity and has a default,
and the checkpoints of the context apply its value as it is given: no code
bounds a field by another field. Some operations have a fixed bound of the
library besides, such as a machine width, the order of a series, or the
number and the size of primes. Some of these bounds are reported as a
`ResourceLimit` that names a field and has the bound as its allowed value;
**Fixed bounds** after
[Table 1](../command/contract.md#table-1-outcomes-and-the-terminal-states-of-a-job)
of the command entry lists those.

| Field | Bounds | Default |
| --- | --- | --- |
| `max_work` | work units charged by the request | 100000 |
| `max_input_bytes` | bytes of the request's input; with a nonempty operand table, of all its text operands together | 65536 |
| `max_output_bytes` | bytes of all display and serialization of the request, cumulative | 65536 |
| `max_depth` | nesting depth of syntax, terms and values | 128 |
| `max_nodes` | nodes retained at one time: the costs of the open frames, the reserved temporaries and the value being admitted | 8192 |
| `max_storage_bytes` | logical storage bytes retained at one time, over the same parts as `max_nodes` | 262144 |
| `max_integer_bits` | bits of one integer | 4096 |
| `max_exponent` | absolute value of one integer exponent; also degrees and orders of derivatives | 4096 |
| `max_frames` | frames open at one time | 32 |

The bytes that `max_input_bytes` bounds are those of the input alone, which
the parser checks before it reads it, when the operand table of the request
is empty; with a nonempty table, they are the byte sum of every text
operand, the input and each entry of the table, which the
[command entry](../command/contract.md#the-request-and-its-order) adds with
checked addition and reports as `Bound(u64::MAX)` when it does not fit in a
`u64`. This measure does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
only the documentation states it, such as that of the command entry, of
`Limits::max_input_bytes` and of `LimitField::InputBytes`, and the amount
of the error does not name it.

- **The number of fields.** `LimitField` has one variant per field.
  Compile-time assertions in `src/context/limits.rs` fix that its list
  `LimitField::ALL` has as many entries as `Limits` has fields (a pattern
  that names every field without `..`) and that there are at most ten, so
  one field is left for a future limit. A new limit is a new field with a
  default.
- **Derived bounds.** The scale bounds of features are derived from the
  fields and are reported with the field they derive from. The exceptions are
  the fixed bounds of the library, which are written as constants; those that
  are reported with a field are listed under **Fixed bounds** after
  [Table 1](../command/contract.md#table-1-outcomes-and-the-terminal-states-of-a-job)
  of the command entry. The derived bounds are:
  - degrees, orders and powers from `max_exponent`;
  - the number of terms, collection elements, matrix cells and temporary
    elements from `max_nodes`, at least one node per element: a count is
    checked as `check_storage(Storage::new(count, 0), LimitScope::Value)`,
    or with the cost of its value kind when that kind has a formula, so open
    frames and temporaries count as well, and an excess has the scope
    `Value`;
  - the logical bytes of a value, a frame cost or a temporary from
    `max_storage_bytes`; the size of one value is a special case of the
    retained total;
  - the bits of a working precision from `max_integer_bits`;
  - the frames that an operation opens in its own steps or in the reading of
    its operands, and the frames of user-function calls and program blocks,
    planned for 0.3, from `max_frames`. Entering a nested operation opens no
    frame and does not count; the frames that the nested steps open
    themselves do.
- **Parameters.** A bound that is neither derived nor fixed is an explicit
  parameter of the request, checked by `check_parameter(name, allowed, value)`
  and reported with `LimitId::Parameter(name)`. A size parameter without
  elements, such as the dimensions of an empty matrix, is such a parameter.
  An iteration cap is a parameter of its method, and reaching it is a result
  state, not a limit.

### Three choices

- **No separate limit on elements.** The number of elements is bounded by
  `max_nodes`, since every element is at least one node.
- **A separate `max_output_bytes`.** Output is a fixed byte format and cannot
  be derived from nodes. Its default is no larger than that of `max_work`, so
  under the default limits output reaches its own limit before the work.
- **A separate `max_storage_bytes`.** It bounds the same retained parts as
  `max_nodes`, measured in logical bytes instead of nodes; each field still
  bounds one quantity. Which of the two is reached first depends on the byte
  formulas of the value kinds, so the formulas are part of the contract. When
  both are exceeded, `Nodes` is reported. Logical bytes are computed from bit
  lengths and are not the memory a value occupies; the host, such as a krepi
  job, bounds real memory.

### Storage costs

- **Interface.** The cost of a retained value is a `Storage { nodes, bytes }`.
  Each value kind has one formula: a value that carries everything the
  formula needs implements `StorageCost`, and a value whose formula needs
  its parent structure takes its cost from a method of the parent, a
  coefficient from `measure` of its coefficient ring and a polynomial from
  `storage` of its polynomial ring. The context takes the computed `Storage`
  and never computes a formula or calls back.
- **Arithmetic.** `Storage::saturating_add` and `saturating_sub` are for the
  formulas and for reported amounts. The totals that the context compares
  with `max_nodes` and `max_storage_bytes` are exact sums with checked
  additions; a sum that does not fit in a `u64` exceeds the limit of its
  component and is reported with the amount `LimitAmount::Bound(u64::MAX)`.
- **Formulas.** Each formula depends only on the value and, for a coefficient
  or a polynomial, its parent structure, never on the platform or the memory
  layout. A rational $n/d$ costs
  $(1, \lvert n \rvert + \lvert d \rvert + 3)$ wherever it occurs, where
  $\lvert x \rvert$ is the bit length of $x$. The formulas of terms and of
  univariate polynomials are fixed by the contracts of the term core and of
  the polynomials, as the
  [architecture](../../architecture.md#storage-bytes) states them; those of
  later value kinds are fixed with them. This component ships no value kind
  and so no implementation of `StorageCost`.
- **Compatibility.** A formula becomes part of the compatibility contract with
  the release tag of its component. Changing one changes which limit is
  reached first, so it is a change of the answer vectors, made on purpose.

### Charging

- The amount of a charge depends only on the operation it pays for, never on
  the limits or on the remaining work.
- Each charge point polls cancellation, then the deadline. `charge`,
  `enter_frame` and `set_frame_cost` then check the work limit and after it
  their own limit (`max_frames`, or the retained totals at scope `Frame`);
  `charge_output` checks `max_output_bytes` before the work limit. Only a
  failed work check reads the clock once more; a failed check of an entry's
  own limit reports that limit without a reading, so an expiry that the
  polling step did not observe does not take precedence over it. An entry
  writes only when every check has passed, and a failed charge changes only
  the polling state: the credit of small charges and an observed expiry.
- The charge points are `charge`, `charge_output`, `enter_frame` and
  `set_frame_cost`. `reserve`, `release`, `leave_frame`, `mark`, `restore`
  and the checks are not charge points: they poll neither the probe nor the
  clock.
- A charge pays for work that is cooperative: a running primitive operation,
  allocation or formatting is not interrupted, and the context makes no
  promise about CPU time or memory.

### Reading the clock

- **When.** While a deadline is set and no expiry has been observed, a charge
  that observes no cancellation reads the clock when it is the first charge
  after the deadline was set, when its amount is zero, when its amount is at
  least 64 units (before the work it pays for), when it follows such a large
  charge, and when the 63 counted charges before it made no polling reading.
  So at most 63 consecutive charges make no polling reading, and none follows
  a large charge. When the work does not fit, the clock is read once more,
  without changing the credit, and an expired deadline takes precedence over
  exhausted work.
- **An observed expiry is final.** Every later charge fails with
  `DeadlineExceeded` without reading the clock, until `with_deadline` or
  `with_timeout` sets a deadline again; setting one resets the credit, so the
  next charge reads the clock.
- **Overrun bound.** The work charged after the deadline passes, before a
  charge fails with `DeadlineExceeded`, is at most $\max(4032, L)$ units,
  plus one primitive operation that is running when the deadline passes.
  Here $L$ is the amount of the last large charge that read the clock before
  the deadline, and $L \le$ `max_work`. A small or zero charge that read the
  clock is followed by at most 63 small charges without a reading, each below
  64 units, so its own work and theirs are at most $64 \cdot 63 = 4032$
  units; a large charge reads before its work, and the next charge reads
  again, so the work after its reading is its own amount $L$.
  `overrun_bound(L)` computes the bound.
- **Without a deadline** no clock is read.

### Injection

- `Clock::now()` returns nanoseconds as a `u64`, from an origin of the clock's
  own choosing, and never decreases. `CancelProbe::is_cancelled()` is polled
  first at every charge point; once it answers `true` it keeps doing so. Both
  traits are `Send` and keep a `fork()` method, which the context of this
  release never calls, for the sub-budgets of a later release.
- The defaults are `MonotonicClock`, based on `std::time::Instant` and
  measured from its creation, and `CancelFlag`, a shared `Arc<AtomicBool>`.
  The context holds the clock and the probe in an opaque adapter, each behind
  a handle of `src/context/handle.rs`; the only shared state of the component
  is that flag, in `src/context/defaults.rs`.
- `with_deadline(at)` takes a reading of the context's own clock;
  `with_timeout(nanos)` reads the clock once and sets the deadline `nanos`
  later, stopping at `u64::MAX`. `with_deadline` and `Clock::now` do not
  follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  they state only in their documentation that a reading counts nanoseconds
  from an origin of the clock's own choosing, and neither `at` nor a reading
  names its unit. No documentation states whether a reading equal to `at`
  reaches the deadline; the context counts it as reached.
- Tests that depend on when the deadline passes or on the count of polls
  inject a fake clock and a fake probe through `Context::with_observers`. The
  tests of the default flag, the two host tests and the carried-over examples
  whose deadline is the current reading or an hour away use `Context::new`;
  no test depends on the speed of a clock. There are no test hooks inside
  charging and no global or thread-local state.

### Frames and temporaries

The context keeps one frame table, allocated at the first frame and keeping
its capacity, with one entry per open frame: its cost, a `Storage`, and its
generation number. Plain fields hold the sum of the frame costs,
`frames_total`, the sum of the reserved temporaries and the count of frames
entered, which numbers the generations. Four invariants hold after every
operation:

1. `frames_total` equals the sum of the costs in the frame table;
2. `frames_total` plus the temporaries is at most `max_nodes` in nodes and
   at most `max_storage_bytes` in bytes, so that sum never overflows;
3. the count of frames entered is at most the work used, since every frame
   entered charged one unit, so it never overflows;
4. the generation numbers in the frame table strictly increase from the
   outermost frame to the innermost, and each is below the count of frames
   entered, since every frame takes that count as its generation number and
   only the innermost frames are closed.

| Operation | Charge | Check | Effect |
| --- | --- | --- | --- |
| `enter_frame()` | 1 unit | fewer than `max_frames` frames are open; otherwise `Field(Frames)`, no scope | opens a frame of cost zero and returns a `Frame` |
| `set_frame_cost(&frame, cost)` | 1 unit | the other frames, the temporaries and `cost`; scope `Frame` | replaces the cost of an open frame |
| `reserve(cost)` | none; not a charge point | the frames, the temporaries and `cost`; scope `Temporary` | returns a `Reserved` |
| `release(reserved)` | none | none | returns the reservation |
| `leave_frame(frame)` | none | none | closes the frame and every frame opened after it |
| `mark()` | none; not a charge point | none | returns a `Mark` of the number of open frames, the generation number of the next frame and the temporaries |
| `restore(mark)` | none; not a charge point | none | closes every frame opened since the mark and lowers each component of the temporaries to at most its value at the mark |
| `check_storage(cost, scope)` | none | the frames, the temporaries and `cost`; scope `scope` | none |
| `retained()` | none | none | reads the frames plus the temporaries |

- **Check, then write.** Every operation polls, charges and checks before it
  writes anything. A rejected frame or frame cost is not charged, and the
  frame table and `frames_total` stay unchanged. Recording a cost replaces
  the earlier cost and may target any open frame, not only the innermost. A
  zero reservation is not checked; since every write is checked first, the
  retained total never exceeds the limits, so this cannot be observed.
- **Reporting.** A storage check compares the nodes with `max_nodes`, then
  the bytes with `max_storage_bytes`, and fails with `Field(Nodes)` or
  `Field(StorageBytes)` and the scope of the check; when both are exceeded it
  reports `Nodes`. The amount is the exact total that was needed, or
  `Bound(u64::MAX)` when it does not fit in a `u64`.
- **Scope.** Exactly the two retained totals are reported with a scope. In
  this component a single private function builds every limit record with a
  scope, and it takes one of those two fields. Elsewhere, the algebra modules
  build the records for the size of a matrix that does not fit in a `u64`,
  with one of the same two fields and the scope `Temporary`, and the session
  keeps the scope of a record that it rebuilds. Work, output bytes, frames, the
  other fields of `check` and parameters have no scope.
- **Bounded work.** `check_storage`, `reserve`, `set_frame_cost`, `mark`
  and `retained` take constant time, whatever the number of open frames.
  `leave_frame` and `restore` are the only loops: `leave_frame` takes one
  step per frame it closes, and `restore` at most two per frame it closes
  and one more, and each of those frames was charged one unit when it was
  entered. So the work budget bounds the work of the context, up to a
  constant factor.
- **Tokens and generation numbers.** `Frame` and `Reserved` cannot be cloned,
  and compile-time guards keep it so. A `Frame` records the index of its frame
  and its generation number, the count of frames entered before it in the
  context. A token whose frame is no longer open, because its generation does
  not match the entry at its index or the index is past the open frames, is
  stale: `set_frame_cost` charges one unit and writes nothing, `leave_frame`
  closes nothing, and `frame_cost` is `None`. A stale inner token therefore
  never reaches a frame that was opened after its own frame was closed. A
  `Frame` issued after a mark is stale once the mark is restored: `restore`
  does not lower the count of frames entered, so a frame opened later at the
  same index has another generation number. Tokens and marks belong to the
  context that issued them.
- **Exits that do not end the request.** A method that holds tokens and ends
  without ending the request must return them; only a request failure on the
  `Err` side may leave tokens unreturned. A method that holds tokens and can
  stop with a result state takes a `mark()` on entry and calls
  `restore(mark)` when it stops. `mark()` records the number of open frames,
  the generation number of the next frame and the temporaries.
  `restore(mark)` closes every frame whose generation number is at least
  that of the mark, which are the innermost frames, as `leave_frame` closes
  them, and lowers each component of the temporaries to the smaller of its
  present value and its value at the mark, so it never raises them and
  invariant 2 holds after every restore, also of a mark restored twice. It
  does not lower the count of frames entered, leaves the work, the output
  and the polling state as they are, and cannot fail, so it also returns
  after `Cancelled` and `DeadlineExceeded`. After it, a `Frame` issued since
  the mark is stale, and a `Reserved` issued since the mark must not be
  released; its holder drops it. When, between the mark and the restore, no
  frame open at the mark is closed or given a new cost, no reservation made
  before the mark is released and no mark taken before it is restored, the
  restore gives back what the reservations issued since the mark still
  count, and `retained()` and `open_frames()` return to their values at the
  mark. Otherwise part of those costs may stay counted until the restore of
  an earlier mark or the end of the request. While no such `Reserved` is
  released, the temporaries are never below the sum of the reservations
  held, those neither released nor issued since a mark that has been
  restored, though they may be above it; nothing detects such a release,
  which may take them below. The
  first such method is the map coefficient by coefficient of the
  [polynomials](../polynomials/contract.md#maps-coefficient-by-coefficient),
  which restores the mark of its entry when it stops outside the domain of
  its map and when the map of a coefficient, a zero test or the cost of its
  frame fails, so that `retained()` is the same after every outcome of
  it.

### Bounded output

`charge_output(bytes)` polls as a charge of `bytes` units, then checks the
request's cumulative output against `max_output_bytes`, then charges one work
unit per byte, and records both only when every check has passed. A caller
writes bytes only after every charge for them has succeeded, so a failure
leaves no partial output.

### Sub-computations

A sub-computation charges the same `&mut Context` as its caller, in a fixed
order. The total work is the sum of the parts, and the result is
deterministic, but which part fails first depends on the order. There is no
way to allot a budget to a part and no `remaining_work()`. Until sub-budgets
arrive, sub-computations that share a context never run in parallel, and the
library starts no threads.

### What the context does not hold

- `settings` and `settings_version` are inputs of the request, and a progress
  receiver is a separate parameter of a streaming entry.
- Within the package, only the command entry and the command-line program
  may create a `Context`; the command entry never does: the caller of
  `execute`, such as the command-line program, creates one context per
  request. The guard of
  `cargo xtask check` rejects every path `Context::name` elsewhere in
  non-test code, so library code reaches the context only through the methods
  of the value it was given. `check` and `check_parameter` are `&self`
  methods for that reason.
- A `Context` cannot be cloned and does not implement `Default`.

## Testing obligations

1. **Requirements.** One positive and one negative test per requirement, as
   each entry above names them.
2. **No hidden caps.** One test per field, `no_hidden_cap_on_<field>`, sets the
   field beyond the caps of the earlier implementation (depth and frames 9,
   65, 129 and 257; the other fields $2^{40}$, and the exponent also 257) and
   checks that the value is admitted and the next one rejected, naming the
   field.
3. **Determinism.**
   `the_same_request_twice_charges_the_same_work_and_gives_the_same_result`
   runs one request twice under the same limits and compares the result, the
   work, the clock readings, the polls and the retained total;
   `charges_do_not_depend_on_the_budget` checks that the charges do not
   depend on `max_work`.
4. **Deadline.** With a fake clock,
   `a_deadline_right_after_a_large_charge_reading_overruns_by_at_most_the_bound`
   lets the deadline pass right after the reading of a large charge and checks
   that the overrun is the large amount and within `overrun_bound`.
5. **Host.** `host_cancelled_between_two_evaluations` cancels the default flag
   from another thread between two evaluations, and `host_deadline_expires`
   lets a deadline of one millisecond on the monotonic clock pass.
6. **Frames and temporaries.** The tests of `tests/context.rs` and
   `src/context/tests.rs` check the scopes, the replacement of costs,
   truncation, stale tokens, exact sums at the `u64` width and the
   invariants of the frame table. The unit tests of marks in
   `src/context/tests.rs` check that a restore closes exactly the frames
   opened since its mark, for nested marks restored in either order and for
   a frame opened again below the count of the mark
   (`a_restore_closes_the_frames_opened_since_its_mark`,
   `a_restore_closes_a_frame_reopened_below_the_count_of_its_mark`), that a
   frame issued after a mark is stale after its restore
   (`a_frame_issued_after_a_mark_is_stale_after_its_restore`), that the
   temporaries return to the mark and are never raised, also for a mark
   restored twice
   (`a_restore_returns_the_temporaries_and_never_raises_them`), that a
   restore of a later mark after that of an earlier one closes the frames
   opened since the later mark and does not count again a reservation that
   the earlier restore gave back
   (`crossing_marks_restore_the_frames_and_temporaries_of_each`), and that
   `mark` and `restore` charge and poll nothing and keep the polling state,
   also after `Cancelled` and after an observed expiry
   (`mark_and_restore_charge_and_poll_nothing`);
   `a_map_stopped_outside_its_domain_restores_the_entry_mark` in
   `src/polynomial/tests.rs` reads `retained()` at each step of a map of
   polynomials that stops outside its domain and after it.
7. **No message text.** No test asserts the message of an error.

## Extractability

The core of the component is written to follow the provable subset of Rust
that Charon and Aeneas translate into Lean 4. It is, all in
`src/context.rs`:

- charging: `charge`, `charge_at`, `charge_output` and the private steps
  `observe`, `poll_deadline`, `admit_work`, `exhausted`,
  `deadline_reached` and `admit_output`;
- the deadline: `with_deadline`, and `with_timeout`, which reads the clock;
- the accounting of frames and temporaries: `enter_frame`, `push_frame`,
  `set_frame_cost`, `write_frame_cost`, `leave_frame`, `truncate_frames`,
  `without_frames`, `frame_cost`, `frame_count`, `retained`, `reserve`,
  `release`, `mark`, `restore`, `opened_since` and `lower`;
- the checks: `check`, `check_at`, `check_bound_at`, `check_width_at`,
  `check_parameter`, `check_storage`, `check_storage_at`, `admit`, `fit`,
  `retained_exceeded` and `field_exceeded`.

The core uses `match` instead of combinators with closures and instead of
`if let`, no iterators and no closures, each index loop in a helper of its
own, checks before the first write, no mutable borrow of the frame table
across a write to another field, and no interior mutability, which only the
default flag in `src/context/defaults.rs` has. Three parts do not follow
the subset's design rules. The frame table allocates at run time (a
`Box<Vec<..>>`), which needs proof models of `Vec` and `Box`; its functions are
[open obligations](#open-obligations). Every request failure allocates its
text, and `check_parameter` copies the name of the parameter, through the
functions `text` and `limit_message` of `src/error.rs`, which need a model of
`String`. The clock and the probe are boxed trait objects, which the pinned
tools do not translate; the `Observer` of `src/context/observer.rs` holds them
behind the handles of `src/context/handle.rs`. The planned proof target of the
accounting core cuts the two functions and the two handles, not the `Observer`;
[its section](#refinement-of-the-accounting-core) states what it assumes of
them.

The module list of the component, the files that the `subset` step of
`cargo xtask check` checks against the provable subset and that
`cargo xtask formal check` inventories, holds the accounting core, the limits,
the storage costs, the observer adapter and the handles of the clock and the
probe. Of the functions in the four files below `src/context/`, only those that
the planned proof target proves or cuts are part of the tier A3 coverage
ratchet. `src/context/defaults.rs`, with the default clock and the atomic flag,
is not listed, and no proof target reaches it:

```paths
src/context.rs
src/context/handle.rs
src/context/limits.rs
src/context/observer.rs
src/context/storage.rs
```

### Refinement of the accounting core

The target `context-budget-core` of `verification/targets.json` is about the
accounting core as Charon and Aeneas translate it. It is planned: its statements
and source mutants are registered, and no function of it is proved yet. The
statements are in `verification/Kalyx/Statements/ContextBudgetCore/`. They
compare the code with the specification
[`verification/Kalyx/Spec/Context/Core.lean`](../../../verification/Kalyx/Spec/Context/Core.lean),
which is written from the rules of this contract.

**What it covers.** The 31 functions of `src/context.rs` that charge, poll, set
a deadline, check a limit or a storage cost, reserve and release temporaries,
read the accounting or give the overrun bound, and the 12 functions that they
reach: `cancelled`, `reached` and `now` of `Observer`, `Limits::get`,
`Storage::new`, `saturating_add` and `saturating_sub`, and in `src/error.rs`
`Error::resource_limit`, `Error::cancelled`, `Error::deadline_exceeded`,
`LimitExceeded::new` and `LimitExceeded::id`. The statements say of each
function that, under the assumptions that they take, it returns normally, so it
neither panics nor runs forever, and that its result and the context after it
are those of the specification. For `with_timeout`, `charge_output` and the
private steps that poll the deadline or admit work, a clause of its own takes no
assumption and says the same of every call that returns. The laws of
`ChargeLawsHold` and `CoreInvariantHolds` also speak of the calls that return.
An error is compared by its kind, its span, its limit with the scope, the
allowed value and the amount, and by having no cause frame. The span and the
cause frames are not part of the specification: the span is the one that the
call was given, or none. The specification has no place either for four parts of
the context: the value of the deadline, the frame table, the number of the
frames entered and the observer. The first three are said to be kept wherever a
call does not set them. Of the observer the statements say which readings a call
makes and which handles it leaves.

| Statement | What it says |
| --- | --- |
| `ContextAbstractionFaithful` | Reading a `Context` as a state of the specification keeps the limits, the work, the output, whether a deadline is set, the polling credit, an observed expiry and the retained totals apart |
| `PremisesSatisfiable` | The assumptions below can hold together |
| `ReadingsRefine` | Each method of `Observer` makes one reading; a reading equal to the deadline reaches it |
| `ErrorConstructorsRefine` | The errors of the context have the kind, the limit, the scope, the allowed value and the amount of the specification, the span that the constructor was given, and no cause frame |
| `StorageArithmeticRefines`, `AccessorsRefine`, `OverrunBoundRefines` | `Storage::new`, the saturating sum and difference, `lower`, which takes the smaller amount of each component, and the derived equality of `Storage`; the readers of the context, `Reserved::cost` and `Limits::get`; `overrun_bound` and the two public constants |
| `DeadlineRefines`, `PollRefines` | Setting a deadline; one polling step: cancellation, then the deadline, with the [schedule of the readings](#reading-the-clock) |
| `WorkAdmissionRefines`, `ChargeRefines`, `ChargeOutputRefines` | The work check with its second reading; `charge` and `charge_at`; `charge_output` with the order of its checks |
| `StorageAdmissionRefines`, `ChecksRefine`, `CheckParameterRefines` | The checks of storage costs, of the fields and of a request parameter |
| `ReservationsRefine` | `reserve` and `release` |
| `ChargeLawsHold` | `charge_at`, with every span, satisfies the laws of a charge that the specification states for other components |
| `CoreInvariantHolds` | Every call of `charge_at`, `charge_output`, `reserve`, `release`, `with_deadline` and `with_timeout` that returns keeps the work, the output and the retained totals within the limits and the polling credit below its window |
| `ContextVectorWitnesses` | The written-out results of 44 fixed inputs, for every context in the state that the input names; where such a call reads the clock or the probe, the answers of those readings are supposed. Lean cannot show that such a context exists, since the handles are declared types without content |

**What it assumes.** The extraction leaves four functions without a body: one
reading of the clock, one reading of the probe, the copy of a text into a
`String`, and the text of an exceeded limit. A statement takes an assumption of
the table as a hypothesis only in the clauses that say that a call returns. The
checks of fields, parameters and storage costs, `admit_output` and `reserve`
take the one about texts only for a call that fails. So does
`ContextVectorWitnesses`, which takes no assumption about the readings but
supposes their answers. Every other clause that takes an assumption takes it
for all calls, also for one that makes no reading or builds no text: a charge
without a deadline reads no clock, and one that succeeds builds no text. The
clock and the probe share one assumption, so where a function reads only the
clock, as `with_timeout` does, the clause that it returns supposes that the
probe returns as well. Each assumption says that the function returns normally
and nothing about what it returns.

| Function | Assumption | Reached by | Why the code meets it |
| --- | --- | --- | --- |
| `ClockHandle::now` of `src/context/handle.rs` | `ReadingsReturn`: every call returns some `u64` and the handle after it | `Observer::reached`, `Observer::now` | It makes one call of `Clock::now`. `MonotonicClock::now` returns; a clock of the caller has to |
| `ProbeHandle::cancelled` of `src/context/handle.rs` | `ReadingsReturn`: every call returns some truth value and the handle after it | `Observer::cancelled` | It makes one call of `CancelProbe::is_cancelled`. `CancelFlag::is_cancelled` returns; a probe of the caller has to |
| `text` of `src/error.rs` | `TextReturns`: every call returns some `String` | `Error::cancelled`, `Error::deadline_exceeded`, `Context::check_parameter` | It only calls `String::from` of the standard library |
| `limit_message` of `src/error.rs` | `TextReturns`: every call returns some `String` | `Error::resource_limit` | It only appends the name of the limit to a fixed text |

- **The caller's own clock and probe.** `ReadingsReturn` also covers every
  implementation of `Clock` and `CancelProbe` that a caller passes to
  `Context::with_observers`. kalyx cannot check this, so the assumption is a
  condition on the caller and not only on the code of kalyx. An implementation
  that panics or does not return does not meet it. The statements then still
  say, of every call of `charge`, `charge_at`, `charge_output` and
  `with_timeout` that returns, that its result and the context after it are
  those of the specification for the readings that it got.
- **The probe before the clock.** The clock and the probe are two separate
  values in the translated code. That the probe is polled first shows only in
  what a cancelled charge does: it reads no clock and keeps the credit.
- **The values of the readings.** Nothing is assumed of them: neither that the
  clock never decreases nor that a cancelled probe stays cancelled. The
  statements hold for whatever the calls return. The bound on the
  [overrun](#reading-the-clock) of a sequence of charges is a statement about
  the specification, `ClockScheduleAndOverrun`; the refinement is about one
  charge.
- **Readings as functions.** The translated code treats a reading as a function
  of its handle, although the answer of a clock or of a shared flag changes
  while a request runs. One run allows this: a context and its handles cannot be
  cloned, no context calls `fork`, every reading takes the handle that the one
  before it left, and nothing is assumed of the handles, so some functions give
  the readings of that run. This is an argument about one run and no theorem.
  The law `budget` of `ChargeLaws` compares a charge that succeeds with the same
  charge under another work limit, made from the same handles. It says what the
  second one does on the same readings, not that two charges that both take
  place get the same readings.
- **Texts and parameter names.** No statement says which message an error holds
  or which name `LimitId::Parameter` carries. `CheckParameterRefines` says only
  that this name is the `String` that `text` returned; that it is the name given
  to `check_parameter` is tested
  (`derived_limits_name_their_field_and_parameters_their_name`) and not stated.
- **What satisfiability shows.** `PremisesSatisfiable` gives one choice of
  functions that meets both assumptions together, so no statement holds for want
  of such a choice. It does not show that the functions of Rust meet them. Nor
  can Lean show that the declared types of the handles have an element, so it
  cannot show that there is a context at all.
- **Exhausted memory** has no model: the statements take for granted that the
  allocation of a text succeeds.
- **Not covered.** The functions of the frame table, among them `enter_frame`,
  `set_frame_cost`, `mark` and `restore`, and so that `frames_total` is the sum
  of the costs in the table; `Context::new` and `Context::with_observers`, and
  so that a new context satisfies the invariant that `CoreInvariantHolds` says
  is kept; `Context::fmt`; the default values and the `with_max_*` functions of
  `Limits`; `MonotonicClock` and `CancelFlag` in `src/context/defaults.rs`; and
  the public functions that read an error, `kind`, `span`, `frames`, `message`
  and `exceeded` of `Error` and `scope`, `allowed` and `amount` of
  `LimitExceeded`, since the statements look at the fields themselves. These
  rest on the tests, and the functions of `src/context.rs` among them are
  [open obligations](#open-obligations). Nor does a statement speak of the
  running time of a call, such as the constant time of `check_storage`,
  `reserve` and `retained` whatever the number of open frames.

## Open obligations

The accounting core of `Context` is planned for tier A3 (implementation
proved). The 31 accounting-core functions in `src/context.rs` belong to the
target `context-budget-core`, which is registered as planned
([refinement](#refinement-of-the-accounting-core)); they remain open in release
0.3 until their proofs are complete and the target is formal. The four functions
that it cuts are assumptions of its statements and have no entry here. The 13
frame-table functions are deferred to release 0.4 because library-model
differential checking for `Vec::truncate` is not yet implemented in the proof
gate; the two constructors `Context::new`
and `Context::with_observers` are deferred to release 0.4 due to the dynamic
trait object observer adapter boundary (`Box<dyn Clock>` and
`Box<dyn CancelProbe>`), which the pinned extractor does not support; and
`Context::fmt` is deferred to release 0.4 because it formats its fields through
`DebugStruct::field`, which takes a `&dyn Debug`, a trait object as well.

| Obligation | Kind | Verified state | Carrier | Stage |
| --- | --- | --- | --- | --- |
| `src/context.rs#overrun_bound` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Reserved::cost` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::with_deadline` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::with_timeout` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::limits` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::work_used` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::output_used` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::retained` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::charge` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::charge_at` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::charge_output` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::observe` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::poll_deadline` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::admit_work` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::exhausted` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::deadline_reached` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::admit_output` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::check` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::check_at` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::check_bound_at` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::check_width_at` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::check_parameter` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::check_storage` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::check_storage_at` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::admit` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::reserve` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::release` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#lower` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#fit` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#retained_exceeded` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#field_exceeded` | `code` | Neither | Proof target registration and Lean refinement proof for the `Context` accounting core remain to be completed in release 0.3. | `0.3` |
| `src/context.rs#Context::fmt` | `code` | Neither | Formats through `DebugStruct::field`, which takes a `&dyn Debug`; the pinned Charon/Aeneas extractor does not support trait objects. | `0.4` |
| `src/context.rs#Context::open_frames` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::frame_cost` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::enter_frame` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::push_frame` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::set_frame_cost` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::write_frame_cost` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::leave_frame` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::truncate_frames` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::mark` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::restore` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::frame_count` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#without_frames` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#opened_since` | `code` | Neither | The proof gate does not yet support library-model differential checking for `Vec::truncate`. | `0.4` |
| `src/context.rs#Context::new` | `code` | Neither | Constructs the dynamic trait object observer adapter boundary (`Box<dyn Clock>` and `Box<dyn CancelProbe>`), which the pinned Charon/Aeneas extractor does not support. | `0.4` |
| `src/context.rs#Context::with_observers` | `code` | Neither | Constructs the dynamic trait object observer adapter boundary (`Box<dyn Clock>` and `Box<dyn CancelProbe>`), which the pinned Charon/Aeneas extractor does not support. | `0.4` |

## Current deviations

None: the code and the tests follow every rule above.
