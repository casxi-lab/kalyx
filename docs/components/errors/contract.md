# Errors and result states

This contract states how a kalyx request reports that it has no answer, an
`Error`, and how a method reports a meaningful outcome that is not a complete
answer, a mathematical state carried by `Settled<T>`. It applies to the types
in `src/error.rs` and to every function of the library that returns them. The
[architecture](../../architecture.md#error-kinds) places the component among
the foundations, and the
[public API conventions](../../conventions/public-api.md) state the rules that
every public interface follows; conventions
[2](../../conventions/public-api.md#2-errors-separate-from-result-states),
[6](../../conventions/public-api.md#6-no-hidden-caps),
[7](../../conventions/public-api.md#7-iteration-caps-are-result-states),
[11](../../conventions/public-api.md#11-no-unchecked-constructors) and
[14](../../conventions/public-api.md#14-canonical-representation-and-equality)
concern errors and states and are not restated here.

**Status.** Implemented in `src/error.rs`, at tier A1 (tested with a written
contract). Only nine of its functions are at tier A3 (implementation proved),
under two formal targets of `verification/targets.json`. `result-states` covers
the four of the result-state core, `settle`, `evaluation_stop`, `Cap::message`
and `From<Error> for Halt`; [Requirements and
statements](#requirements-and-statements) says what is proved and what is
trusted. `context-budget-core` covers five that build and read the errors of
the request context, `Error::resource_limit`, `Error::cancelled`,
`Error::deadline_exceeded`, `LimitExceeded::new` and `LimitExceeded::id`; the
[context contract](../context/contract.md#refinement-of-the-accounting-core)
says what is proved and what is assumed. Only code of the library constructs
request failures. The request context returns them from its charge points and
checks, and `Cancelled` and `DeadlineExceeded` come only from it; the algebra
modules and the session construct `ResourceLimit` as well. The exact numbers
(`kalyx::number` and `kalyx::coefficient`) are the first entries of the
library that compute: they return the faults `DivisionByZero`, `Syntax` and
`Internal` and the request failures of the context, and the integer kernel,
the prime fields and the residue rings of the exact numbers return
`OutsideDomain` as well. The crate-internal pair check of the coefficient
fields returns `VariableMismatch`; the methods `equals`, `add`, `subtract`,
`multiply` and `divide` of a number field element
(`kalyx::real_roots::FieldElement`) call it. Three other types
return `VariableMismatch` from a check of their own: an erased polynomial
(`kalyx::value::ErasedPolynomial`) in its parent check, sum, difference and
product, a real relation (`kalyx::real_sets::RealRelation`) in its conjunction
and disjunction, and a factorization (`kalyx::algebra::Factorization`) in
`recompose`. In a session the command entry returns it for a stored value in
another variable, monomial order or number field than its operand must have, as
[bound names in operands](../session/contract.md#bound-names-in-operands)
states. No operation of the dispatch table returns it otherwise.
Real root isolation (`kalyx::real_roots`) returns `InvalidInterval` for
reversed interval endpoints or a non-positive refinement width.
The assumption system (`kalyx::assumptions`) returns
`ContradictoryAssumptions` for inconsistent symbol facts or conflicting
assumption scopes.
The operations `msubs`, `subs`, `f-subs` and `approx` of the command entry
return `InvalidBinding` for a binding that is malformed, binds a reserved name
or binds a name a second time, and `approx` also for a malformed ball literal.
The [parser](../syntax/contract.md#errors) (`kalyx::syntax`) returns it for a
key that a record or map literal repeats, for a function that is defined under a
built-in name that is not reserved, and for a parameter with the name of its
function or of an earlier parameter.
The value model (`kalyx::value`) returns `InvalidEncoding` for a binary64 bit
pattern that is not finite, for an unassigned wire tag that it resolves, for
an extension kind whose wire tag is outside `0x60..=0xBF` and for registering
a kind that is not an extension as one; for a reserved wire tag
(`0xC0..=0xC3`) it returns `Unsupported` instead.
The [value encoding](../encoding/contract.md) returns `InvalidEncoding` for bytes
that are not canonical and, inside the crate only, `VerificationFailure` for a
decoded value that fails a check of its receiver.
A slice of a value (`Value::slice`) whose start lies after its end and the
constructors of an [iterator](../value/contract.md#iterators) with a step of
zero (`IteratorValue::range` and `IteratorValue::counter`) return
`InvalidInterval`; `iter-range` and `iter-counter` report the same error at
their `step` operand. The check of the positions of an enumeration, which every
[step](../value/contract.md#steps-and-materialization) that moves them calls,
returns `DimensionMismatch` for lengths and positions that do not match. The
constructors of iterators make no such enumeration and a step leaves none, so
`DimensionMismatch` comes only from the check itself, called on such a state.
The [session environment](../session/contract.md) returns `StaleEnvironment`
for a request, or a call of one of its typed methods, that names another
version of the session.
The rings that are not fields and the maps return an outcome of their own
inside `Ok`, such as `Inexact`, `NonUnit` or `NotInDomain`: an enum of the
answer that refines a `MathState` for one operation, not a `Settled` value.
An error carries
the [cause frames](#cause-frames) that `Error::frames` lists: the command
entry adds the entry frame to the errors of the entries of the operand
table, of the reading of the operands and of the operation itself, and an
error that concerns no operand has none; an operation that enters a nested
category, such as `alg-at` or `contains`, adds a [nested frame](#cause-frames).
Public functions such as `factor_univariate` and `partial_fractions` of
`kalyx::algebra` return `Settled`, and so do the
[command entry](../command/contract.md) and the
[numerical kernel](../numerical/contract.md). The crate-internal channel and
its boundaries, and the cause frames, are exercised by the unit tests of
`src/error.rs`.

## Interface

The crate root re-exports every public item of the component:

- `Error`, with the accessors `kind()`, `span()`, `message()`, `frames()`
  and `exceeded()`, the constructor
  `Error::new(kind: FaultKind, span, message)`, `Display` and
  `std::error::Error`;
- `CauseFrame`, a `#[non_exhaustive]` record of the name of an operation, or
  of a fixed step of the library, and the index of an operand there, with
  the accessors `name()`, a `&str`, and `operand_index()`, a `u64`, and no
  public constructor.
  `Error::frames()` returns the cause frames of an error as
  `&[CauseFrame]`, outer first. They do not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  only their documentation states that the index counts the operands from
  0, with 0 the input of an operation, that an index $k \ge 1$ is the entry
  `operands[k-1]` of the operand table of the request for the entry frame,
  that the index of a nested frame is the operand $k$ of the signature of
  its operation, or, for a fixed step of the library, of the operands of
  that step, which the contract of the component that delivers the step
  numbers from 0, and that the outer frame comes first, and neither the
  record nor `frames()` names the base of the index, its numbering or the
  order. The location of an `error-at` line, which the
  [output lines](../../semantics.md#output-lines) state, writes the index
  of the entry frame and then `>name#index` for each nested frame, and does
  not name them either;
- `ErrorKind` (`ResourceLimit`, `Cancelled`, `DeadlineExceeded`,
  `Fault(FaultKind)`), `FaultKind` and `ErrorClass`, with `class()` on both
  kind enums;
- `LimitExceeded`, with the accessors `id()`, `scope()`, `allowed()` and
  `amount()`, and `LimitId`, `LimitField`, `LimitScope` and `LimitAmount`;
- `Span`, a half-open byte range with `Span::new(start, end)`, which is `None`
  when `end < start`. It does not follow
  [convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
  only its documentation states that its offsets count bytes from 0 and that
  `end` is excluded, and neither `start()` nor `end()` names the unit. The
  span of an error counts bytes of the text of the operand that its
  innermost cause frame names, and with no frame, or with only an outer
  frame of the operand index 0, of the text that the entry was given: the
  input of a request, or the source text of a library function that is
  called directly. This origin does not follow convention 17 either: only
  the documentation of `Error::span` states it, and the span does not name
  the operand;
- `MathState` and `Settled<T>`, with the accessors `value()`, `into_value()`,
  `state()`, `is_value()` and `is_state()`;
- `Result<T>`, which is `std::result::Result<T, Error>`.

Crate-internal, for the request context, for the parser, for the layers that
add cause frames and for methods with states:

- the constructors of the three request failures, `Error::resource_limit`,
  `Error::cancelled` and `Error::deadline_exceeded`, and
  `LimitExceeded::new`;
- `text(source)`, an owned copy of `source`, which `Error::cancelled` and
  `Error::deadline_exceeded` use for their messages and the request context
  uses for the name of a parameter;
- `Error::with_default_span(span)`, which gives an error that has no span the
  span `span` and keeps the span of an error that has one, and changes
  nothing else: the [parser](../syntax/contract.md#spans) gives each error of
  the term core, which carries no span, the span of the syntax node whose
  term failed, and the building of a
  [function value](../functions/contract.md#fex-r08) from text gives the errors
  of its steps that have no span the span of the syntax node that it was
  building, or of the whole text for the steps after the last node;
- `Error::with_span_offset(offset)`, which shifts an error's present span
  right by `offset` bytes (leaving a missing span as `None`) and changes
  nothing else, used when a sub-slice of an operand (such as the right-hand
  side of a binding in `msubs`) is parsed separately;
- `CauseFrame::new(name, operand_index)`, which takes the name as a
  `&'static str` and stores it as an owned string, and
  `Error::with_outer_frame(frame)`, which puts `frame` before the cause
  frames of an error and changes nothing else. The command entry calls them
  to add the entry frame of an error, and the operations that enter a nested
  category call them to add the frame after it;
- the internal channel `Run<T>`, a `Result` whose error type `Halt` is either
  `Error(Error)` or `Stop(MathState, Cap)`, with `From<Error> for Halt`;
- `Cap` and its diagnostic text `Cap::message`;
- the boundaries `settle` and `evaluation_stop`.

## Requirements

The requirement identifiers are those of the earlier implementation of the
casξ computer algebra system; they are never renumbered or reused. Each entry
states the part of the requirement that concerns errors and result states,
where kalyx implements it and which component owns the rest.

### CTX-R09

**Iteration caps are result states.** Reaching an iteration cap that belongs
to a method or its options returns `Ok` with a state of the result; it is
never an error and never causes one. No `ErrorKind` stands for a cap or for
any other state. A cap reached in an inner computation becomes a state of the
outer result, a request failure of an inner computation stays the same error,
and a classification of the outer method never applies to an error of a
request kind and never turns an error into the state of a cap.

- **Implemented here.** `ErrorKind` has no state among its kinds, and
  `MathState` has no request failure among its states. The internal channel
  carries a stop as `Halt::Stop(state, cap)`, `?` ends the computation at the
  first halt, and there is no conversion from `Halt` to `Error`. The
  boundaries `settle` and `evaluation_stop` turn a stop into a state and keep
  every error with its kind, span, cause frames, exceeded limit and message.
  Since `Error::new` cannot build a request failure, an error of a request
  kind that a classification sees is always a real request failure, built by
  code of the library.
- **Owned elsewhere.** The iterative methods with caps of their own, their
  inner caps (`Cap::ElementarySeries`), the public numerical evaluation
  framework, and the single precision-escalation driver are in place in the
  [numerical kernel and evaluation framework](../numerical/contract.md); every
  future iterative method family follows this rule in later releases.
- **Evidence.** `settle_partitions_runs_into_values_states_and_errors`,
  `evaluation_stop_keeps_stops_and_errors_and_names_caps`,
  `each_math_state_settles_into_a_state` and
  `a_math_state_is_never_an_error_and_a_value_never_a_state`, and, for
  errors with cause frames, `causal_frames_are_records_without_charges`, in
  `src/error.rs`.

### NUM-R10

**Request failures take precedence over every state.** Of this accounting
requirement, the clause that concerns errors and states is: a failure of the
request context takes precedence over every result state.

- **Implemented here.** Request failures are on the `Err` side and states
  inside `Ok`, so the precedence holds by the types: a computation that meets
  a request failure returns it, whatever state it would otherwise have
  reached, and `settle` and `evaluation_stop` never turn an error into a
  state.
- **Owned elsewhere.** The charges themselves belong to the
  [request context](../context/contract.md); every operation, series step,
  evaluation-framework dispatch, and precision-escalation attempt in the
  [numerical kernel and evaluation framework](../numerical/contract.md) charges
  the shared context.
- **Evidence.** `faults_are_never_of_the_context_class_and_errors_never_states`
  in `src/error.rs`.

### NUM-R02

**An undecided interval operation is a state.** Of this interval-arithmetic
requirement, the clause that concerns errors and states is: the reciprocal of
an interval that contains zero but is not the point zero is the undecided
state, while the point zero is a `DivisionByZero` error.

- **Implemented here.** The state `MathState::Undecided` and the fault
  `FaultKind::DivisionByZero`. No error kind stands for an undecided outcome,
  so the earlier implementation's report of this state as an error cannot
  recur.
- **Owned elsewhere.** Interval arithmetic, elementary enclosures, and the
  public numerical evaluation framework are in place in the
  [numerical kernel and evaluation framework](../numerical/contract.md)
  (`src/numerical/interval.rs`, `src/numerical/elementary.rs`,
  `src/numerical/framework.rs`, and `src/numerical/driver.rs`).
- **Evidence.** `each_math_state_settles_into_a_state` in `src/error.rs`.

### CTX-R02

**Priority of request failures.** When one charge of the request context
meets several request failures, it reports cancellation, then a deadline
that the context has observed to pass, then an exhausted limit; when the
context reads its clock is part of its contract. The error carries the span
that the caller of the charge gave; its message is not part of the
requirement.

- **Implemented here.** The three request kinds, and their crate-internal
  constructors, which take the caller's span.
- **Owned elsewhere.** The order of the checks belongs to the request
  context, whose [contract](../context/contract.md#ctx-r02) states it.
- **Evidence.** `request_failures_are_errors_of_the_context_class` in
  `src/error.rs`.

## Rules

### Request failures and faults

- An `Error` means that the request has no answer. Its kind is a request
  failure (`ResourceLimit`, `Cancelled` or `DeadlineExceeded`) or a
  `Fault(FaultKind)`.
- The foundation faults are `Syntax`, `UnknownSymbol`, `DivisionByZero`,
  `NonIntegerExponent` (the exponent is not an integer constant),
  `NotPolynomial`, `Unsupported` and `Internal`. A feature adds a kind of its
  own in the release that brings the feature, after the kinds before it:
  in release 0.2 the integer kernel of the exact numbers added `OutsideDomain`,
  an argument outside the domain of an operation, the coefficient fields
  added `VariableMismatch` after it, values that must belong to the same
  parent structure and belong to different ones, real root isolation added
  `InvalidInterval`, an interval with reversed endpoints or a non-positive
  refinement width, and since release 0.3 also a slice whose start lies after its
  end and an iteration in steps of zero, the assumption system added
  `ContradictoryAssumptions`, inconsistent facts or conflicting scopes for a
  symbol, and the substitution operations of the command entry (`msubs`,
  `subs` and `f-subs`) added `InvalidBinding`, a malformed or duplicate
  binding, and since release 0.3 also such a binding of `approx`, an invalid
  name to bind in the session, an invalid or duplicate name or key in the value
  model, and in the parser a repeated key in a collection literal, the
  definition of a function under a
  [built-in name](../syntax/contract.md#names-of-functions-and-parameters) that
  is not reserved, and a parameter with the name of its function or of an
  earlier parameter.
  Release 0.3 appended four kinds together, ahead of their first producers:
  `StaleEnvironment` (the context version of a request, or the
  `expected_version` of a typed method of `Session`, is not the current version
  of the session), `DimensionMismatch` (mismatched dimensions, shapes or
  iteration positions), `InvalidEncoding` (malformed or non-canonical encoded
  bytes) and `VerificationFailure` (a decoded value failed structural or
  certificate verification). All four have producers now: the session
  environment, controlled iteration, the value model and the value encoding
  (see the [table below](#kinds-of-the-earlier-implementation)). `ErrorKind` and
  `FaultKind` are `#[non_exhaustive]`, so code outside the library matches
  them with a wildcard arm.
- `class()` sorts every kind into one of three classes: `Context` for the
  request failures, which a larger limit, a later deadline or no cancellation
  may lift; `Internal` for `FaultKind::Internal`, a defect of the library; and
  `Input` for every other fault. A fault is never of class `Context`.
- The fields of `Error` are private. `exceeded()` is `Some` exactly when the
  kind is `ResourceLimit`; the representation keeps the record inside that
  case, so no error has one without the other.
- Programs act on `kind()`, `span()`, `frames()` and `exceeded()`. The
  message is text for people, and its wording is not part of the interface, so
  `Error` implements neither `PartialEq`, `Eq` nor `Hash`. Most tests compare
  only those parts. The tests of the command entry and of the session also
  check a part of some messages or their length, as **No message text** in the
  [testing obligations of the command entry](../command/contract.md#testing-obligations)
  lists; three tests, two of the multivariate algebra and one of the collection
  values, compare messages with the fixed texts of the library; and tests of the
  command-line program compare whole result lines and diagnostics, messages
  included, with fixed texts.

### Constructing errors

- `Error::new(kind: FaultKind, span, message)` takes only a `FaultKind`.
  `Error::new(ErrorKind::Cancelled, ..)` does not compile, failing with error
  `E0308` (mismatched types); the documentation of `Error::new` holds this
  call as a `compile_fail,E0308` test, next to the same call with a
  `FaultKind`, which compiles.
- Only code of the library constructs request failures, through
  crate-internal constructors that take the span of the caller of the failed
  check and build a fixed message. `Cancelled` and `DeadlineExceeded` come
  only from the request context, `ResourceLimit` also from the algebra modules
  and from the session. Code outside the library cannot construct a request
  failure; it gets one from a public check of the context, such as
  `Context::check`.
- `LimitExceeded` has no public constructor.

### Limit identifiers

A `ResourceLimit` error carries a `LimitExceeded`: the limit's identifier, its
scope, the allowed value and the amount.

- **Identifier.** `LimitId::Field(field)` names a field of `Limits`; the nine
  variants of `LimitField` correspond to the nine fields, and
  `LimitField::name` gives the field name, such as `max_work`. A bound
  derived from a field names that field. `LimitId::Parameter(name)` names an
  explicit parameter of the request, with the name as an owned string.
- **Allowed value.** The `u64` value of the limit that was in force, or, for a
  fixed bound of the library, that bound, as **Bounds set by a machine width**
  [below](#bounds-set-by-a-machine-width) states.
- **Amount.** `LimitAmount::Used` is the total at the check that failed,
  `Required` the exact amount needed, and `Bound` a reliable upper estimate
  beyond the allowed value, `u64::MAX` when the amount does not fit.
- **Scope.** For `Nodes` and `StorageBytes`, `scope()` says where the limit
  was reached: `Value` (building or admitting a value, or checking what a
  session would hold after a commit), `Frame` (the cost of an open frame) or
  `Temporary` (a temporary of a computation, reserved or only checked). The
  frame limit and
  the temporary limit are the same totals checked at two places, so they are
  told apart by the scope, not by the identifier. For every other field and
  for a parameter the scope is `None`; the number of open frames is the
  separate field `Frames`.
- The record derives `PartialEq` and `Eq`, so tests compare it whole.

### Cause frames

- An error carries a list of cause frames, which `frames()` returns outer
  first. A frame records the name of an operation, or of a fixed step of the
  library that an operation enters, and the index of the operand of that
  operation or step in which the error arose, counted from 0; for an
  operation, 0 is its input. The outermost frame, the entry frame, is that
  of the operation of the request, whose index $k \ge 1$ is the entry
  `operands[k-1]` of the operand table of the request, and each later frame,
  a nested frame, is one that the frame before it entered, whose index
  counts the operands of the signature of its operation, or, for a fixed
  step, the operands of that step, which the contract of the component that
  delivers the step numbers from 0.
- Frames are records only. Adding one charges nothing, opens no frame of
  the request context with `enter_frame` and does not count against
  `max_frames`.
- A frame name is a name that the library defines, of the form
  `[a-z][a-z0-9-]*`, never text of a request. `CauseFrame::new` takes it as
  a `&'static str`, a static name of the library, and stores it as an owned
  string, as a message is stored. Text of a request could reach it only by
  leaking a string into a `&'static str`, which the library never does and
  review rejects. The constructor is crate-internal, so code outside the
  library can neither build a frame nor add one to an error; the
  `compile_fail,E0624` documentation test of `CauseFrame` holds such a call.
  `Error::new` and the constructors of the request failures give an error
  without frames.
- The span of an error counts bytes of the text of the operand that the
  innermost frame names; with no frame, or with only an outer frame of the
  operand index 0, it counts bytes of the text that the entry was given:
  the input of a request, or the source text of a library function that is
  called directly. Adding a frame does not change the span.
- `CauseFrame` derives `PartialEq`, `Eq` and `Hash`, so tests compare frames
  whole.
- The [command entry](../command/contract.md#the-outcome) adds the entry
  frame, for the operand in which the error arose, to the errors of the
  entries of the operand table, of the reading of the operands and of the
  operation itself; an error that concerns no operand has none. The
  operations that enter another operation or a fixed step of the library add
  the frame after it, by the list of nested categories of the
  [fallback line](../command/contract.md#the-fallback-line): `alg-at`,
  `field-value`, `contains`, `rel-and`, `rel-or` and `rel-not`, and
  `session-set` when it runs one of these, with its own name in the entry
  frame. An error of a library function that is called directly has no frame.

### Bounds set by a machine width

A bound that a machine width imposes is reported as the field or parameter
that dominates it, with `allowed` its effective value. The caps on the primes
of the modular algorithms for greatest common divisors and of the choice of a
prime in a factorization, which no field dominates, are reported as `max_work`,
with `allowed` the cap, by every operation that runs one of them, such as
`gcd`, `mgcd`, `factor`, `squarefree` and `roots`. Any other bound
that no field or parameter dominates is never a `ResourceLimit`: a method that
gives up returns the state `NotApplicable`, as the
[irreducibility check](../algebra/contract.md#alg-r09) of a factor of degree 5
does when it runs out of primes, and an unreachable counter overflow is an
`Internal` error.

So a larger value of the named field or parameter usually lifts a
`ResourceLimit` error. It does not when the bound is a fixed bound of the
library, where `allowed` is the bound and not the value of the field, as
**Fixed bounds** after
[Table 1](../command/contract.md#table-1-outcomes-and-the-terminal-states-of-a-job)
of the command entry states, nor when the amount does not fit in a `u64`.

The rule on a machine width does not follow
[convention 17](../../conventions/public-api.md#17-no-implicit-conventions):
only the documentation says that `allowed` is then the effective value and
not the value of the field, and the record does not name the width.

### Mathematical states

- `MathState` is `NotConverged`, `Unevaluated`, `NotApplicable`, `Undecided`
  or `IterationLimit`, and is `#[non_exhaustive]`. A state is a value inside
  `Ok`, never a request failure.
- `Settled<T>` is `Value(T)` or `State(MathState)`, `#[non_exhaustive]` and
  `#[must_use]`. A method without states returns `Result<T>`, and a method
  with states returns `Result<Settled<T>>`.
- Inside the library, a computation that can stop in a state returns
  `Run<T>`. A stop is `Halt::Stop(state, cap)`: the state that the stop means
  for the method, and the cap at which it stopped. `?` converts an `Error`
  into a `Halt`, so the first failure or stop ends the computation and nothing
  after it runs.
- There is no conversion from `Halt` to `Error`. Each method decides at a
  boundary what a stop means for its result.
- **Boundary rule.** At every boundary a stop becomes a state, never an
  error, and every error stays the same error, with its kind, span, cause
  frames, exceeded limit and message, never a state. `settle` turns a value
  into `Settled::Value` and a stop into `Settled::State` with the stop's
  state.
  `evaluation_stop(run, capped)` keeps the stop value that a method reached
  and turns a stop of one of its evaluations into the method's own stop value
  `capped`.
- **Precedence.** A request failure is on the `Err` side, so it takes
  precedence over every state by its type.

### Caps in this release

`Cap` names where a cap was reached and gives its diagnostic text. It has one
variant, `ElementarySeries`: an elementary series did not reach its error
target within the iteration bound. Its fixed diagnostic text is
`elementary series did not reach its error target within the iteration bound`.
A method that reaches `Cap::ElementarySeries` stops with
`MathState::IterationLimit`. The other cap of the earlier implementation, the
scaling steps of a matrix exponential, belongs to a feature that kalyx does not
have yet. A method family that brings a cap adds a variant naming its place,
with a fixed text, in the release that brings it.

### Messages

- Messages are English and built as owned strings, by `String::from` from a
  fixed text or by appending a name to one. Code meant to be proved returns no
  string literal. No message embeds the `Debug` rendering of a value.
- The request failures read `computation cancelled`, `deadline exceeded` and
  `resource limit exceeded: ` followed by the name of the limit, the field
  name or the parameter name.
- The diagnostic text of a cap, which `Cap::message` gives, is fixed per
  variant.
- Messages are not part of the interface, except that the result-state
  functions that a contract gives a fixed text keep it.
- **The inner integrations of a dynamic fit.** This function belongs to a
  later release; the rule for its message is fixed now. When an inner
  integration of a dynamic fit ends with a stop other than reaching its end, a
  stop of an evaluation or one of the step, rejection and event limits, the
  fit reports it with the fixed text
  `dynamic fit inner integration incomplete`, built by `String::from`, with
  nothing appended: in particular not the `Debug` name of the stop, which
  turned the message of the earlier implementation into text that varied with
  the stop. A program that needs the stop reads it from a structured field,
  not from the text. The kind or state that reports it follows the
  [mapping](#kinds-of-the-earlier-implementation) of the former
  `IntegrationFailure` and is fixed by the contract of the component that
  brings dynamic fitting. If that is an error, the fixed text is its message.
  If that is a state, which carries no text, the fixed text is the diagnostic
  text, `Cap::message`, of the cap variant at which the fit stops.

### Requirements and statements

The Lean specification of the result-state core, the functions `settle`,
`evaluation_stop`, `Cap::message` and `From<Error> for Halt`, is
[`verification/Kalyx/Spec/ResultStates/Core.lean`](../../../verification/Kalyx/Spec/ResultStates/Core.lean).
It is written from the rules of this contract, not from code. An error there
has the five parts that the [boundary rule](#mathematical-states) names, and
offsets, operand indices and amounts are natural numbers without a machine
width. The propositions of
[`verification/Kalyx/Statements/ResultStates/Core.lean`](../../../verification/Kalyx/Statements/ResultStates/Core.lean)
state the rules about the specification:

| Rule | Statement |
| --- | --- |
| The parts of an error, [boundary rule](#mathematical-states) | `SameErrorHasFiveParts` |
| [Boundary rule](#mathematical-states) | `BoundaryRule` |
| [CTX-R09](#ctx-r09), `settle` | `SettleOutcomes` |
| [CTX-R09](#ctx-r09), `evaluation_stop` | `EvaluationStopOutcomes` |
| [CTX-R09](#ctx-r09) for inner computations, and the precedence of [NUM-R10](#num-r10) | `FirstHaltEndsComputation` |
| `?` on a computation without states, [mathematical states](#mathematical-states) | `ErrorEntersUnchanged` |
| [Caps in this release](#caps-in-this-release) | `CapTextAndState` |

The propositions of
[`verification/Kalyx/Statements/ResultStates/Refinement.lean`](../../../verification/Kalyx/Statements/ResultStates/Refinement.lean)
relate the code to the specification, for the four functions as Charon and
Aeneas translate them from `src/error.rs`:

| Statement | Content |
| --- | --- |
| `SettleRefines`, `EvaluationStopRefines` | The two boundaries return normally on every run, for every type of its values, with the outcome that the specification gives |
| `HaltFromRefines` | `From<Error> for Halt` returns normally for every error, with the halt that holds the same error |
| `CapMessageRefines` | `Cap::message` passes the fixed text of the cap to `String::from` and does nothing else; whether that call returns, and with which text, is not stated |
| `ErrorAbstractionFaithful` | The reading of the extracted types as types of the specification keeps the five parts of an error and the five states apart |
| `FrozenVectorWitnesses` | The four functions on 13 written-out inputs |

The extraction leaves `String::from` without a definition, and nothing is
assumed about it, so that it returns normally, with the text that it is given,
is trusted, not proved. That `?` runs nothing after a halt is stated about the
specification alone, since it concerns no function of the core.
`verification/statements.json` registers all statements with their theorems,
which are in
[`verification/Kalyx/Proofs/ResultStates/`](../../../verification/Kalyx/Proofs/ResultStates),
and records the state of each: all of them, those about the specification and
those of the refinement, are proved. The modules of
[`verification/Kalyx/SpecTests/ResultStates/`](../../../verification/Kalyx/SpecTests/ResultStates)
hold 26 tests of the specification, check the extracted functions on the 13
inputs of the witnesses, and compare the constructors of the extracted types
with those of the specification by name, all when they are built.

None of the four functions decides which stop a computation gives when it
reaches a cap, so the proofs do not cover that choice. It is made where the cap
is reached: `sum_series` in `src/numerical/summer.rs` ends with
`Halt::Stop(MathState::IterationLimit, Cap::ElementarySeries)` when a series
has not stopped within its bound. Tests check this, among them
`zero_bound_reaches_the_cap_without_a_charge` and
`endless_series_runs_exactly_the_bound` in `src/numerical/summer/tests.rs`; it
is not proved.

## Kinds of the earlier implementation

The earlier implementation had one enum of 25 error kinds that mixed request
failures with mathematical outcomes. Each kind has this place in kalyx. The
table also lists the kinds that are new in kalyx, with `—` in the first
column, for their first producer:

| Former kinds | In kalyx | First producer |
| --- | --- | --- |
| `ResourceLimit`, `Cancelled`, `DeadlineExceeded` | `ErrorKind`, same names (request failures); `ResourceLimit` carries a `LimitExceeded` | the request context, 0.1 |
| `Syntax`, `DivisionByZero`, `UnknownSymbol`, `NotPolynomial`, `NonIntegerExponent` | `FaultKind`, same names (foundation faults) | the parser, exact numbers, the term core and the polynomials over $\mathbb{Q}$, 0.1 |
| `UnsupportedSymbolic`, `UnsupportedValue` | merged into `FaultKind::Unsupported`; collection values may add a finer kind of their own | the term core (reserved names), the parser and the command entry, 0.1 |
| `NonConstantExponent` | merged into `NonIntegerExponent`, which means that the exponent is not an integer constant | the parser, 0.1, since the powers of the term core take an integer exponent |
| `OutsideDomain` | `FaultKind::OutsideDomain`, a feature kind appended under the same name | the integer kernel of the exact numbers, 0.2 |
| `VariableMismatch` | `FaultKind::VariableMismatch`, a feature kind appended under the same name | the pair check of the coefficient fields, 0.2 |
| `ContradictoryAssumptions` | `FaultKind::ContradictoryAssumptions`, a feature kind appended under the same name | the assumption system (`kalyx::assumptions`), 0.2 |
| `InvalidBinding` | `FaultKind::InvalidBinding`, a feature kind appended under the same name | the substitution operations of the command entry, `msubs`, `subs` and `f-subs`, 0.2 |
| `InvalidInterval` | `FaultKind::InvalidInterval`, a feature kind appended under the same name | real root isolation, and real sets and inequalities, 0.2; the slices and the iterators of the value model, 0.3 |
| `StaleEnvironment` | `FaultKind::StaleEnvironment`, appended under the same name (class `Input`) | the check of the version in the session environment, 0.3 (implemented; `src/session/tests.rs::an_old_context_version_is_stale`) |
| `DimensionMismatch` | `FaultKind::DimensionMismatch`, appended under the same name (class `Input`) | the check of the positions of an enumeration in controlled iteration, 0.3 (implemented; `src/value/collection/iteration/enumeration.rs::tests::malformed_enumeration_states_are_refused`) |
| — (new in kalyx) | `FaultKind::InvalidEncoding`, appended for malformed or non-canonical encoded bytes (class `Input`) | the value model (binary64 bit patterns and wire tags), 0.3 (implemented) |
| — (new in kalyx) | `FaultKind::VerificationFailure`, appended for decoded values failing structural or certificate verification (class `Input`) | value encoding decoding, 0.3 (implemented) |
| `InvalidMatrix`, `SingularMatrix` | feature kinds, appended under the same names | exact rational matrices and linear systems, 0.4 |
| `FactorizationFailure`, `RootIsolationFailure` | `FaultKind::Internal` when a self-check fails; `MathState::NotApplicable` when the method legitimately gives up | polynomial factorization and real root isolation, 0.2 |
| `InfiniteRoots` | `OutsideDomain`; the shared result type `Completeness` has no variant for "everything" | real root isolation, 0.2 |
| `Indeterminate` | `MathState::Undecided`, which removes the deviation recorded for NUM-R02; also where the predicate of a `filter` gives no decided truth value, which the reference fails on. A predicate that gives a value of another kind fails with `Unsupported` | the numerical kernel and the iterators, 0.3 |
| `IntegrationFailure` | `FaultKind::Internal` when the check of an exact antiderivative fails; `MathState::NotConverged` when numerical integration misses its tolerance | symbolic calculus, 0.5 |

The merges change the kinds that the answer vectors of later releases expect;
the mapping above is fixed, so each difference is accepted by its row.

The two-stage [parser](../syntax/contract.md#errors) also reports failures in
reading order before building any term or scope: all syntax rules, call heads,
arities, duplicate bindings, reserved symbol-slot names and parser limits are
checked during reading before any domain, division-by-zero, exponent or
contradiction check runs during building. When an input breaks more than one
rule—for example, a domain fault followed by an unknown call head such as
`rootn(x, 0) + foo(y)`—kalyx reports the reading-stage `FaultKind::Syntax`
error rather than the building-stage `FaultKind::OutsideDomain` fault that a
single-pass implementation might report first.

## Testing obligations

1. **Boundaries.** The unit tests in `src/error.rs` check that `settle` keeps
   values, turns a stop in each of the five states into that state for every
   cap variant and keeps every request failure, a domain error and an invalid
   input with its kind, span, cause frames and exceeded limit, and that no
   fault kind becomes a state;
   that `evaluation_stop` keeps stops and errors and turns every stop into the
   given stop; the fixed text of each cap (`caps_have_fixed_messages`); that
   an elementary-series stop settles to its state and preserves its cap
   (`an_elementary_series_stop_settles_to_its_state`); the accessors of
   `Settled`; and that `with_default_span` fills only a missing span
   (`a_default_span_fills_only_a_missing_span`).
2. **Two types.** For request failures and for mathematical states, one
   positive and one negative test each:
   `request_failures_are_errors_of_the_context_class`,
   `faults_are_never_of_the_context_class_and_errors_never_states`,
   `each_math_state_settles_into_a_state` and
   `a_math_state_is_never_an_error_and_a_value_never_a_state`.
3. **Limit identifiers.** `resource_limits_carry_structured_identifiers`,
   `frame_and_temporary_limits_differ_by_scope`,
   `a_request_parameter_limit_names_the_parameter` and
   `only_a_resource_limit_has_an_exceeded_limit` assert the identifier, the
   scope, the allowed value and the amount structurally.
4. **Construction.** The `compile_fail,E0308` documentation test of
   `Error::new` rejects a request kind, and
   `error_new_builds_faults_and_never_request_failures` in `tests/errors.rs`
   builds every fault kind.
5. **Public interface.** `tests/errors.rs` checks the public interface as code
   outside the library sees it: errors that such code constructs, the
   standard error trait, the `Display` form (the message, then the span,
   including all four release-0.3 `FaultKind` variants), spans, the names of
   the limit fields and `Settled`. `src/command/tests.rs` checks
   `Error::Display`, `ErrorClass::Input`, `command::serialize` error-line
   output, and that the outcome is an `Err` of a fault of class `Input`, which
   the command-line program maps to exit status 1 and Table 1 of the command
   entry to `failed`, for each of `StaleEnvironment`, `DimensionMismatch`,
   `InvalidEncoding` and `VerificationFailure`.
   `tests/host_wildcard_compile.rs` verifies that host code matching only
   `Ok(_)`, `Err(e)` and `e.kind()` with a wildcard arm compiles unchanged.
6. **No message text.** No test of the component, in `tests/errors.rs` or in
   `src/error.rs`, compares a message of an `Error` with a fixed text.
7. **Cause frames.** `causal_frames_are_records_without_charges` in
   `src/error.rs` checks that every constructor gives an error without
   frames, that `with_outer_frame` puts its frame first and keeps the kind,
   the span and the exceeded limit, that adding frames leaves the work, the
   output, the open frames and the retained storage of the context as they
   were, also beyond a `max_frames` of 0, and that clones, default spans and
   both boundaries keep the frames, and it reads the accessors of
   `CauseFrame`.
   `error_new_builds_faults_and_never_request_failures` in `tests/errors.rs`
   checks that an error that code outside the library builds has no frame,
   and the `compile_fail,E0624` documentation test of `CauseFrame` that such
   code cannot build one.

## Extractability

The four functions of the result-state core, `settle`, `evaluation_stop`,
`Cap::message` and `From<Error> for Halt`, are written to follow the provable
subset of Rust that Charon and Aeneas translate into Lean 4. `settle`,
`evaluation_stop` and `Cap::message` are each one `match` on an argument taken
by value, and `From<Error> for Halt` is one constructor. None has a loop,
closure, combinator, function value, borrow or `?`, and the only allocation is
the owned string of `Cap::message`, built by `String::from`. The proof gate
translates all four with the pinned tools, without a change of the source. They
are registered as the formal target `result-states` of
`verification/targets.json`, with the statements that
[Requirements and statements](#requirements-and-statements) names.

The request context reaches other functions of this module: the constructors
`Error::resource_limit`, `Error::cancelled`, `Error::deadline_exceeded` and
`LimitExceeded::new`, and `LimitExceeded::id`. They are proved under the formal
target `context-budget-core`; the
[context contract](../context/contract.md#refinement-of-the-accounting-core)
states what its statements say and assume. Two small functions build the texts:
`text` copies the fixed message of a cancelled request or of a passed deadline,
and the name of a request parameter, and `limit_message` appends the name of a
limit to its fixed text. That target cuts both and assumes only that they return
normally, so none of its statements speaks of a message. Two targets may not
both reach one external item
([rule R6](../../conventions/provable-subset.md#enumeration-names-across-targets-r6)),
and `result-states` reaches `String::from`. The lists of a target account for
these functions, so they have no [open obligation](#open-obligations).

The cause frames are written for the subset as well, and the qualification
cases of the proof tooling cover part of their shapes. A frame stores its
name as an owned string, which `CauseFrame::new` builds by `String::from`,
the conversion of the case `str_from`, and its index as a `u64`.
`CauseFrame::name` returns a borrow of the stored string as a `&str`, as the
case `moving-if-join` does, and the derived `PartialEq` compares two names
with `String::eq`, which the case `collection-hand-traits` translates. A
name stored as a `&'static str` and compared with `==` is the shape that
the cases `registry-str-names` and `const-str-names` record as rejected for
nested borrows. No case covers the derived `Hash`, which `LimitId` also
derives over an owned string, or the boxed slice of the frames.
`CauseFrame::operand_index` and `Error::frames` read a field, and
`Error::with_outer_frame` takes the error by value, turns its frames into a
`Vec`, inserts the frame at index 0 and stores them back as a boxed slice;
none of these functions has a loop, closure, combinator, function value or
`?`. The frames are a `Box<[CauseFrame]>` rather than a `Vec`, which keeps
`Error` below the size at which Clippy's `result_large_err` lint, an error
under `cargo xtask check`, rejects every function that returns it, and an
error without frames allocates nothing for them. A proof of `Error::frames`
and `with_outer_frame` will need models of `Vec` and `Box`, as the frame
table of the [context](../context/contract.md#extractability) does. They
have not been extracted.

The module list of the component, the files that the `subset` step of
`cargo xtask check` checks against the provable subset and that
`cargo xtask formal check` inventories, holds the errors and result states:

```paths
src/error.rs
```

## Open obligations

None. The four functions of the result-state core are proved at tier A3 under
the formal target `result-states` of `verification/targets.json`; that
`String::from` returns normally, with the text that it is given, is trusted, not
proved, as [Requirements and statements](#requirements-and-statements) states.
The five functions that build and read the errors of the request context are
proved at tier A3 under the formal target `context-budget-core`; that `text`
and `limit_message` return normally is assumed there, not proved, as the
[context contract](../context/contract.md#refinement-of-the-accounting-core)
states.

## Current deviations

None: the code and the tests follow every rule above.
