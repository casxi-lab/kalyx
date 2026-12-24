module

public import Kalyx.Statements.SeriesKernels.Reductions
public import Mathlib.Data.Int.Log

/-!
# The elementary kernels

`exp_point`, `log_point`, `atan_point` and the functions they are made of, in
`src/numerical/elementary.rs`, the logarithm to the base 2 of
`src/numerical.rs`, and the four runs of `RealBall` with the validation of the
precision.

Every statement says that its functions always return normally, for valid
arguments and under the premises that it names, and gives the calls of each in
order. A chain names another function of the extracted code only if that
function has a statement of its own: `power_two`, `floor_log2`, `halve`,
`enclose`, `square_repeatedly`, the series, `pi_run`, and the kernels of a point.
`sum_series` is translated too, in this extraction for a second time; a chain
says that it returns normally and that the rest follows from what it returned,
with the argument `maximum` of the kernel passed on as it is.

The error of a cut function reaches the caller in the constructor `Halt.Error`,
which the chains write out. A halt of a series comes back as it is, so a `Stop`
stays a `Stop`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Spec.Context (LimitAmount counterMax fieldExceeded)
open Kalyx.Spec.Enclosures
  (seriesRemainder expPoint logAtanhArg atanUnitArg logPlacement)

namespace Kalyx.Statements.SeriesKernels

/-! ## The exponential of a point -/

/-- The amount that a check reports for the amount that it is given: `none`
stands for one that no `u64` holds. -/
def requested : Option U64 -> LimitAmount
  | some n => .required n.val
  | none => .bound counterMax

/-- `copy` has the values and the precision of `b`. -/
def Copies (read : Integer -> Int) (b copy : RealBall) : Prop :=
  Reads codeOps read copy.lower (value codeOps read b.lower) /\
  Reads codeOps read copy.upper (value codeOps read b.upper) /\ copy.bits = b.bits

/-- Compares an absolute value with the limit of the context, and goes on with
`next`. -/
def ExpCompared (read : Integer -> Int) (magnitude : Rat) (limit : U64) (c : Context)
    (next : Context -> Chain RealBall error.Halt) : Chain RealBall error.Halt :=
  Number read magnitude fun a =>
  Number read limit.val fun b =>
  After (Rational.compare a b c) .Error fun _ => next

/-- The end of `exp_point` at an argument above the limit: it checks the amount
that the specification requires, `|q|` rounded up, against the field
`IntegerBits`. If the check admits it, the error is an internal one. -/
def ExpOversized (q : Rat) (limit : U64) (c : Context) : Chain RealBall error.Halt := fun code =>
  exists needed : Option U64,
    (forall eval, expPoint limit.val q eval =
      .err (.resource (fieldExceeded .integerBits limit.val (requested needed)))) /\
    Checked (Context.check_bound_at c .IntegerBits needed none) .Error c
      (Faulted .Internal
        (toStr "numeric exponential magnitude check did not reject oversized argument") c) code

/-- The end of `exp_point` at an argument within the limit: it halves the
argument, sums the series at the enclosure of the result from the first term 1,
encloses the remainder, squares as often as it halved, and inverts the result of
a negative argument. -/
def ExpReduced (read : Integer -> Int) (q : Rational) (bits : U32) (maximum : Usize)
    (c : Context) : Chain RealBall error.Halt :=
  After (numerical.elementary.halve q c) .Error fun reduced c1 =>
  After (RealBall.from_rational reduced.1 bits c1) .Error fun x c2 =>
  Point read 1 bits c2 fun one c3 code =>
  exists initial, Copies read one initial /\
    Summed (numerical.summer.sum_series contextHooks expHooks { x := x, term := one } initial
        bits maximum c3)
      (fun partialSum c4 =>
        After (numerical.elementary.enclose partialSum.sum partialSum.tail
            (remainderCode (seriesRemainder .expSeries)) bits c4) .Error fun b c5 =>
        After (numerical.elementary.square_repeatedly b reduced.2 bits c5) .Error fun power c6 =>
        if value codeOps read q < 0 then Inverted read power bits c6 Gives else Gives power c6)
      code

/-- `exp_point` always returns normally. At zero it returns an enclosure of 1 and
reads no limit. Otherwise it compares `|q|` with the limit `max_integer_bits` of
the context. If `|q|` is greater, it checks the amount that the specification
`expPoint` requires, `|q|` rounded up, against the field `IntegerBits`, and
returns the error of that check; if the check admits the amount, the error is an
internal one. If `|q|` is not greater, it reduces the argument by halving, sums
the series, squares the result back, and inverts it for a negative argument.

`NumberDelivers` gives the constants, the copy of the first term, the signs, the
absolute value, the comparisons, the exact halves and the rounding up,
`BallReturns` the return of the enclosures, `ContextReturns` that of the
functions of the context, also in the series, and `FaultReturns` the internal
errors. It rejects a limit of another field, a comparison whose error is taken
for either answer, and a negative argument whose result is not inverted. -/
def ExpPointRefines : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    ContextReturns codeOps -> FaultReturns codeOps ->
    forall (q : Rational) (bits : U32) (maximum : Usize) (c : Context),
      ValidRational codeOps read q ->
      (if value codeOps read q = 0 then Point read 1 bits c Gives
      else fun code => Returns (Context.limits c) fun limits =>
        ExpCompared read |value codeOps read q| limits.max_integer_bits c
          (if (limits.max_integer_bits.val : Rat) < |value codeOps read q| then
            ExpOversized (value codeOps read q) limits.max_integer_bits
          else ExpReduced read q bits maximum) code)
        (numerical.elementary.exp_point q bits maximum c)

/-! ## The logarithm of a point -/

/-- `log_series` at `z`: an enclosure of 0 at zero, and otherwise twice the sum
of the series at `z`, with a nonnegative remainder. The tail is not doubled. -/
def LogSeriesRuns (read : Integer -> Int) (z : Rational) (bits : U32) (maximum : Usize)
    (c : Context) : Chain RealBall error.Halt :=
  if value codeOps read z = 0 then Point read 0 bits c Gives
  else
    After (RealBall.from_rational z bits c) .Error fun power c1 =>
    After (RealBall.square power bits c1) .Error fun square c2 =>
    Point read 0 bits c2 fun initial c3 =>
    Summed (numerical.summer.sum_series contextHooks logHooks { square := square, term := power }
      initial bits maximum c3) fun partialSum c4 =>
    Point read 2 bits c4 fun two c5 =>
    After (RealBall.multiply partialSum.sum two bits c5) .Error fun sum c6 =>
    After (numerical.elementary.enclose sum partialSum.tail
      (remainderCode (seriesRemainder .logSeries)) bits c6) .Error Gives

/-- `floor_log2` at `q`: it checks the bit lengths of the numerator and then of
the denominator against the largest `i64`, compares `q` with the power of two of
their difference, and returns the floor of the logarithm to the base 2. -/
def FloorLogRuns (read : Integer -> Int) (q : Rational) (c : Context) :
    Chain I64 error.Error := fun code =>
  exists (width numeratorBits denominatorBits : U64) (guess : I64),
    width.val = 2 ^ 63 - 1 /\ numeratorBits.val = Nat.size (read q.numerator).natAbs /\
    denominatorBits.val = Nat.size (read q.denominator).natAbs /\
    Checked (Context.check_width_at c .IntegerBits width (some numeratorBits) none) id c
      (Checked (Context.check_width_at c .IntegerBits width (some denominatorBits) none) id c
        fun code => guess.val = (numeratorBits.val : Int) - denominatorBits.val /\
          After (numerical.power_two guess c) id
            (fun power c1 => After (Rational.compare q power c1) id fun _ c2 code =>
              exists exponent : I64, exponent.val = Int.log 2 (value codeOps read q) /\
                Gives exponent c2 code) code) code

/-- `log_point` at a positive `q`, for its exponent and its reduced argument `z`:
it divides `q` by the power of two of the exponent, takes the quotient of that
less 1 and that plus 1, and sums the series there. Unless the exponent is 0, it
adds the exponent times the series at 1/3, which is `log 2`. -/
def LogReduced (read : Integer -> Int) (q : Rational) (exponent : Int) (z : Rat) (bits : U32)
    (maximum : Usize) (c : Context) : Chain RealBall error.Halt :=
  After (numerical.floor_log2 q c) .Error fun e c1 code => e.val = exponent /\
  After (numerical.power_two e c1) .Error (fun power c2 =>
  After (Rational.divide q power c2) .Error fun m c3 =>
  Number read 1 fun one =>
  After (Rational.subtract m one c3) .Error fun num c4 =>
  After (Rational.add m one c4) .Error fun den c5 =>
  After (Rational.divide num den c5) .Error fun reduced c6 code =>
  value codeOps read reduced = z /\
  After (numerical.elementary.log_series reduced bits maximum c6) id (fun main c7 =>
    if exponent = 0 then Gives main c7
    else
      After (numerical.elementary.fraction 1#i64 3#i64 c7) .Error fun third c8 =>
      After (numerical.elementary.log_series third bits maximum c8) id fun logTwo c9 =>
      Point read exponent bits c9 fun factor c10 =>
      After (RealBall.multiply logTwo factor bits c10) .Error fun scaled c11 =>
      After (RealBall.add main scaled bits c11) .Error Gives) code) code

/-- The logarithm of a point and its parts always return normally, `floor_log2`
for a positive argument, which it asserts.

- `log_series` sums the series at its argument, and makes no sum at zero.
- `floor_log2` returns the floor of the logarithm to the base 2. It checks both
  bit lengths before the power, and an error of a check comes back with the
  context of the call.
- `log_point` reports the fault `OutsideDomain`, in `Halt.Error`, for an argument
  that is not positive, and calls nothing else for it, so nothing is charged.
  Otherwise its exponent is the floor of the logarithm to the base 2, and its
  reduced argument is `logAtanhArg` of `q / 2 ^ exponent`.

`NumberDelivers` gives the constants, the bit lengths, the comparison and the
exact quotients, `BallReturns` and `ContextReturns` the return of the cut
functions, `FaultReturns` the errors of the domain and of a divisor, and
`WidthBounded` that the bit lengths fit an `i64`, so their difference is exact,
and that the shift of a power of two fits the `usize` it is converted to. It
rejects a reduction in the wrong direction, `log 2` from the series at 1/5, an
exponent 1 taken for 0, an error of `floor_log2` taken for an exponent, and a
fault of the domain, or any error, that is turned into a `Stop`. -/
def LogKernelsRefine : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    ContextReturns codeOps -> FaultReturns codeOps -> WidthBounded codeOps ->
    forall (q : Rational) (bits : U32) (maximum : Usize) (c : Context),
      ValidRational codeOps read q ->
      LogSeriesRuns read q bits maximum c (numerical.elementary.log_series q bits maximum c) /\
      (0 < value codeOps read q -> FloorLogRuns read q c (numerical.floor_log2 q c)) /\
      (if 0 < value codeOps read q then
        LogReduced read q (Int.log 2 (value codeOps read q))
          (logAtanhArg (value codeOps read q / 2 ^ Int.log 2 (value codeOps read q)))
          bits maximum c
      else Faulted .OutsideDomain (toStr "real logarithm requires a positive value") c)
        (numerical.elementary.log_point q bits maximum c)

/-! ## Pi, and the arctangent of a point -/

/-- `check_precision_bits` in a function that halts: precision 0 is the fault
`OutsideDomain`, and any other is checked against the field `IntegerBits`.
Nothing is charged. -/
def Validated {A : Type} (bits : U32) (c : Context) (next : Chain A error.Halt) :
    Chain A error.Halt :=
  if bits.val = 0 then Faulted .OutsideDomain (toStr "numeric precision must be positive") c
  else fun code => exists amount : U64, amount.val = bits.val /\
    Checked (Context.check c .IntegerBits amount) .Error c next code

/-- `precision_bits` in a function that halts: the validation, and then a charge
of one unit of work. -/
def Precise {A : Type} (bits : U32) (c : Context) (next : Context -> Chain A error.Halt) :
    Chain A error.Halt :=
  Validated bits c (After (Context.charge c 1#u64) .Error fun _ => next)

/-- `pi_run`: the validation and the charge, the two arguments, the two series, and
their combination in Machin's formula. -/
def PiRuns (read : Integer -> Int) (bits : U32) (maximum : Usize) (c : Context) :
    Chain RealBall error.Halt :=
  Precise bits c fun c1 =>
  After (numerical.elementary.fraction 1#i64 5#i64 c1) .Error fun fifth c2 =>
  After (numerical.elementary.fraction 1#i64 239#i64 c2) .Error fun small c3 =>
  After (numerical.elementary.atan_series fifth bits maximum c3) id fun a c4 =>
  After (numerical.elementary.atan_series small bits maximum c4) id fun b c5 =>
  Point read 16 bits c5 fun sixteen c6 =>
  After (RealBall.multiply a sixteen bits c6) .Error fun first c7 =>
  Point read 4 bits c7 fun four c8 =>
  After (RealBall.multiply b four bits c8) .Error fun second c9 =>
  After (RealBall.subtract first second bits c9) .Error Gives

/-- `pi_run` always returns normally. It validates the precision, charges one
unit of work, makes 1/5 and 1/239, and returns 16 times the arctangent series at
1/5 minus 4 times the one at 1/239, in Machin's formula. The series at 1/5 is
summed first, and both get the bound of the caller.

`NumberDelivers` gives the factors, `BallReturns` and `ContextReturns` the return
of the cut functions, also in the series, and `FaultReturns` the fault of
precision 0 and that of a divisor in the series. It rejects another factor or
argument, and the two series in the other order. -/
def PiRunRefines : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    ContextReturns codeOps -> FaultReturns codeOps ->
    forall (bits : U32) (maximum : Usize) (c : Context),
      PiRuns read bits maximum c (numerical.elementary.RealBall.pi_run bits maximum c)

/-- `atan_series` at `q`: an enclosure of 0 at zero, and otherwise the sum of the
series at `|q|`, with a symmetric remainder, negated for a negative `q`. -/
def AtanSeriesRuns (read : Integer -> Int) (q : Rational) (bits : U32) (maximum : Usize)
    (c : Context) : Chain RealBall error.Halt :=
  if value codeOps read q = 0 then Point read 0 bits c Gives
  else
    Point read |value codeOps read q| bits c fun power c1 =>
    After (RealBall.square power bits c1) .Error fun square c2 =>
    Point read 0 bits c2 fun initial c3 =>
    Summed (numerical.summer.sum_series contextHooks atanHooks { square := square, term := power }
      initial bits maximum c3) fun partialSum c4 =>
    After (numerical.elementary.enclose partialSum.sum partialSum.tail
      (remainderCode (seriesRemainder .atanSeries)) bits c4) .Error fun b c5 =>
    if value codeOps read q < 0 then After (RealBall.negate b c5) .Error Gives else Gives b c5

/-- An enclosure of pi divided by `divisor`, which is 2 or 4. -/
def PiOver (read : Integer -> Int) (divisor : Rat) (bits : U32) (maximum : Usize) (c : Context)
    (next : RealBall -> Context -> Chain RealBall error.Halt) : Chain RealBall error.Halt :=
  After (numerical.elementary.RealBall.pi_run bits maximum c) id fun pi c1 =>
  Point read divisor bits c1 fun d c2 =>
  Divided read pi d bits c2 next

/-- `atan_unit` at `q`, with the bound `half` and the unit `one`. If it reduces `q`,
to `reduced`, it returns pi/4 plus the series there, and otherwise the series at
`q`. -/
def AtanUnitRuns (read : Integer -> Int) (q half one : Rational) (reduced : Option Rat)
    (bits : U32) (maximum : Usize) (c : Context) : Chain RealBall error.Halt :=
  After (Rational.compare q half c) .Error fun _ c1 =>
  match reduced with
  | some v =>
    PiOver read 4 bits maximum c1 fun quarterPi c2 =>
    After (Rational.subtract q one c2) .Error fun num c3 =>
    After (Rational.add q one c3) .Error fun den c4 =>
    After (Rational.divide num den c4) .Error fun z c5 code =>
    value codeOps read z = v /\
    After (numerical.elementary.atan_series z bits maximum c5) id
      (fun tail c6 => After (RealBall.add quarterPi tail bits c6) .Error Gives) code
  | none => After (numerical.elementary.atan_series q bits maximum c1) id Gives

/-- `atan_positive` at `q`. If it reduces `q`, to `inverse`, it returns pi/2 minus
the arctangent there, and otherwise the arctangent of `q`, both by `atan_unit`
with the bound 1/2 and the unit 1. -/
def AtanPositiveRuns (read : Integer -> Int) (q : Rational) (inverse : Option Rat)
    (bits : U32) (maximum : Usize) (c : Context) : Chain RealBall error.Halt :=
  Number read (1 / 2) fun half =>
  Number read 1 fun one =>
  After (Rational.compare q one c) .Error fun _ c1 =>
  match inverse with
  | some v =>
    PiOver read 2 bits maximum c1 fun halfPi c2 =>
    After (Rational.divide one q c2) .Error fun z c3 code =>
    value codeOps read z = v /\
    After (numerical.elementary.atan_unit z half one bits maximum c3) id
      (fun inner c4 => After (RealBall.subtract halfPi inner bits c4) .Error Gives) code
  | none => After (numerical.elementary.atan_unit q half one bits maximum c1) id Gives

/-- The arctangent of a point and its parts always return normally.

- `atan_series` sums the series at the absolute value, makes no sum at zero, and
  negates the result of a negative argument.
- `atan_unit` reduces an argument greater than its bound by pi/4, to
  `atanUnitArg`. The bound and the unit are arguments.
- `atan_positive` reduces an argument greater than 1 by pi/2, to its inverse, and
  passes the bound 1/2 and the unit 1 to `atan_unit`.
- `atan_point` reduces a negative argument to its absolute value, and negates the
  result.

An argument equal to one of the bounds is not reduced there. Pi is computed
before the reduced argument, and again by each reduction.

`NumberDelivers` gives the constants, the comparisons and the exact quotients,
`BallReturns` and `ContextReturns` the return of the cut functions, and
`FaultReturns` the fault of a divisor and that of precision 0 in `pi_run`. It
rejects a negative argument whose result is not negated, an argument greater
than 1 that is not inverted, pi/4 for pi/2, a difference for the sum with pi/4,
the bound 1/3, and an error of a comparison that is read as an answer. -/
def AtanKernelsRefine : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    ContextReturns codeOps -> FaultReturns codeOps ->
    forall (q : Rational) (bits : U32) (maximum : Usize) (c : Context),
      ValidRational codeOps read q ->
      AtanSeriesRuns read q bits maximum c (numerical.elementary.atan_series q bits maximum c) /\
      (forall half one : Rational,
        ValidRational codeOps read half -> Reads codeOps read one 1 ->
        AtanUnitRuns read q half one
          (if value codeOps read half < value codeOps read q then
            some (atanUnitArg (value codeOps read q)) else none) bits maximum c
          (numerical.elementary.atan_unit q half one bits maximum c)) /\
      AtanPositiveRuns read q
        (if 1 < value codeOps read q then some (1 / value codeOps read q) else none) bits maximum c
        (numerical.elementary.atan_positive q bits maximum c) /\
      (if value codeOps read q < 0 then
        Number read |value codeOps read q| fun magnitude =>
        After (numerical.elementary.atan_positive magnitude bits maximum c) id fun positive c1 =>
        After (RealBall.negate positive c1) .Error Gives
      else After (numerical.elementary.atan_positive q bits maximum c) id Gives)
        (numerical.elementary.atan_point q bits maximum c)

/-! ## The runs of an enclosure -/

/-- Validates the precision, asks for the storage cost of `b`, whose value is not
used, validates the precision again in the context after that, and charges one
unit of work. -/
def Prepared {A : Type} (b : RealBall) (bits : U32) (c : Context)
    (next : Context -> Chain A error.Halt) : Chain A error.Halt :=
  Validated bits c
    (After (RealBall.storage_cost b c) .Error fun _ c1 => Precise bits c1 next)

/-- `kernel` at the lower endpoint and then at the upper one, and the lower
endpoint of the first result with the upper endpoint of the second. A halt at the
lower endpoint comes back before the upper one is looked at. -/
def Endpoints {A : Type}
    (kernel : Rational -> U32 -> Usize -> Context -> Run RealBall error.Halt Context)
    (b : RealBall) (bits : U32) (maximum : Usize)
    (next : RealBall -> Context -> Chain A error.Halt) (c : Context) : Chain A error.Halt :=
  After (kernel b.lower bits maximum c) id fun lo c1 =>
  After (kernel b.upper bits maximum c1) id fun hi c2 =>
  After (RealBall.from_bounds lo.lower hi.upper bits c2) .Error next

/-- `exp_run`, `atan_run` and `log_run` always return normally, for a valid
enclosure. They validate the precision before anything else, charging nothing,
then ask for the storage cost, validate the precision again and charge one unit
of work, and then evaluate the lower endpoint before the upper one.

`log_run` follows `logPlacement` of the specification. An enclosure without a
positive number is the fault `OutsideDomain`, after the first validation of the
precision and before the storage cost, with the context of the call. One that
contains zero and positive numbers settles to the state `Undecided`, after the
charge: it is a value of the run and no error. Only one with positive endpoints
is evaluated.

`NumberDelivers` gives the signs of the endpoints, and with `BallReturns` and
`ContextReturns` the return of the kernels, `FaultReturns` the faults, and
`WidthBounded` the return of `floor_log2` in `log_run`. It rejects the upper
endpoint before the lower one, an enclosure around zero reported as an error,
and a charge before the validation of the precision. -/
def KernelRunsRefine : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    ContextReturns codeOps -> FaultReturns codeOps -> WidthBounded codeOps ->
    forall (self : RealBall) (bits : U32) (maximum : Usize) (c : Context)
      (valid : ValidBall codeOps read self),
      Prepared self bits c (Endpoints numerical.elementary.exp_point self bits maximum Gives)
        (numerical.elementary.RealBall.exp_run self bits maximum c) /\
      Prepared self bits c (Endpoints numerical.elementary.atan_point self bits maximum Gives)
        (numerical.elementary.RealBall.atan_run self bits maximum c) /\
      (match logPlacement (ballOf codeOps read self valid) with
        | .outside => Validated bits c
          (Faulted .OutsideDomain (toStr "real logarithm requires positive values") c)
        | .straddling => Prepared self bits c (Gives (error.Settled.State .Undecided))
        | .inside => Prepared self bits c
          (Endpoints numerical.elementary.log_point self bits maximum
            fun b => Gives (error.Settled.Value b)))
        (numerical.elementary.RealBall.log_run self bits maximum c)

end Kalyx.Statements.SeriesKernels

end
