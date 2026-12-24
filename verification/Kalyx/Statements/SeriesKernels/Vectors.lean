module

public import Kalyx.Statements.SeriesKernels.Hooks
public import Kalyx.Statements.SeriesKernels.Refinement

/-!
# Vectors of the elementary kernels

The vectors V15 to V62, at fixed arguments and with their numbers written out.
The kernels call functions without a body, so the vectors are statements under
the premises and cannot be evaluated; `Kalyx.SpecTests.SeriesKernels.VectorTests`
evaluates the same numbers on the definitions of the specification.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary

namespace Kalyx.Statements.SeriesKernels

/-- `small` at `bits` checks and charges `amount`, compares with `threshold`, and
is true exactly at most there. -/
def StopVector (read : Integer -> Int) (bits : U32) (amount : U64) (threshold : Rat) : Prop :=
  forall (q : Rational) (c : Context), ValidRational codeOps read q ->
    Checked (Context.check c .IntegerBits amount) id c
      (After (Context.charge c amount) id fun _ c1 =>
        Number read threshold fun t =>
        After (Rational.compare q t c1) id fun _ =>
        Gives (decide (value codeOps read q <= threshold)))
      (numerical.summer.small q bits c)

/-- `power_two` at `exponent` checks and charges `amount`, and returns `power`. -/
def PowerVector (read : Integer -> Int) (exponent : I64) (amount : U64) (power : Rat) : Prop :=
  forall c : Context,
    Checked (Context.check c .IntegerBits amount) id c
      (After (Context.charge c amount) id fun _ c1 => Number read power fun p => Gives p c1)
      (numerical.power_two exponent c)

/-- The divisor `step` at `index` is an enclosure of `divisor`. -/
def StepVector (read : Integer -> Int)
    (step : Usize -> U32 -> Context -> Run RealBall error.Error Context)
    (index divisor : Nat) : Prop :=
  forall (i : Usize) (bits : U32) (c : Context), i.val = index ->
    exists d, Reads codeOps read d divisor /\ step i bits c = RealBall.from_rational d bits c

/-- The tail bound `call` of a term with the upper endpoint 1/8 is `bound`, its
product with `factor`. -/
def TailVector (read : Integer -> Int) (factor bound : Rat)
    (call : RealBall -> Context -> Run Rational error.Halt Context) : Prop :=
  forall (term : RealBall) (c : Context), Reads codeOps read term.upper (1 / 8) ->
    Number read factor
      (fun k => After (Rational.multiply term.upper k c) .Error fun t c1 code =>
        value codeOps read t = bound /\ Gives t c1 code) (call term c)

/-- `halve` at `argument` makes `count` rounds and returns `reduced` and `count`. -/
def HalveVector (read : Integer -> Int) (argument reduced : Rat) (count : Nat) : Prop :=
  forall (q : Rational) (c : Context), Reads codeOps read q argument ->
    Number read |argument|
      (fun x => Number read (1 / 2) fun half => Number read 2 fun two =>
        Rounds (Halving half two)
          (fun y c1 => After (Rational.compare y half c1) id fun _ c2 code =>
            value codeOps read y = reduced /\
            exists squares : U32, squares.val = count /\ Gives (y, squares) c2 code)
          count x c) (numerical.elementary.halve q c)

/-- `log_point` at `argument` has the exponent `exponent` and sums the series at `z`. -/
def LogVector (read : Integer -> Int) (argument : Rat) (exponent : Int) (z : Rat) : Prop :=
  forall (q : Rational) (bits : U32) (maximum : Usize) (c : Context),
    Reads codeOps read q argument ->
    LogReduced read q exponent z bits maximum c (numerical.elementary.log_point q bits maximum c)

/-- `atan_point` at a nonnegative `argument` is `atan_positive`, which reduces it to
`inverse`, if that is given; the `atan_unit` that this calls reduces its argument to
`reduced`, if that is given. -/
def AtanVector (read : Integer -> Int) (argument : Rat) (inverse reduced : Option Rat) : Prop :=
  forall (q : Rational) (bits : U32) (maximum : Usize) (c : Context),
    Reads codeOps read q argument ->
    After (numerical.elementary.atan_positive q bits maximum c) id Gives
      (numerical.elementary.atan_point q bits maximum c) /\
    AtanPositiveRuns read q inverse bits maximum c
      (numerical.elementary.atan_positive q bits maximum c) /\
    forall unit half one : Rational, Reads codeOps read unit (inverse.getD argument) ->
      Reads codeOps read half (1 / 2) -> Reads codeOps read one 1 ->
      AtanUnitRuns read unit half one reduced bits maximum c
        (numerical.elementary.atan_unit unit half one bits maximum c)

/-- The vectors of the kernels.

- V15 to V21: the threshold and the powers of two, with the amounts checked and
  charged. V17 and V21 need a `usize` of 64 bits, which holds their shift.
- V22 to V34: the divisors, also where the index plus 1 or twice the index
  overflows a `u64`, the signs of the arctangent series at the steps 0 to 3, and
  the tail bounds. The index of V24 and of V27 is one that only a `usize` of 64
  bits holds.
- V35 to V39: the halvings of 0, 1/2, 3/4, -3 and 100.
- V40 to V52: the reductions of the logarithm at 1, 2, 3 and 1/3 and of the
  arctangent at 0, 1/2, 3/4, 1, 2, 4/3 and -3/4. A series at 0 is an enclosure
  of 0, without a sum. The logarithm at 0 and at -1 is a fault, and the context
  that comes back is that of the call: nothing is charged.
- V53 to V57: the exponential at 0, at 1/2, at -3, at the limit of the context
  and at 1/2 past it. V54 to V56 assume a limit of at least 1, 3 and 1, which
  admits the argument; at the limit 0 the argument of V56 is that of V53. V36 and
  V38 give the reduction of 1/2 and of -3. The amount past the limit is the limit
  plus 1, or `none` if no `u64` holds this.
- V58 to V61: the run of the logarithm on [1, 2], [-1, 1], [0, 1] and [-2, 0].
  The last is a fault with the context of the call, if the precision passes its
  check.
- V62: pi, with the values of its two arguments.

It uses the premises `NumberDelivers`, `BallReturns`, `ContextReturns` and
`FaultReturns`. It does not need `WidthBounded`: where a vector states a power or
an exponent, the shifts and the bit lengths are small, or a `usize` of 64 bits is
assumed, and of the stop rule inside `sum_series` it states only that it returns.

It rejects a wrong number, branch or order of calls only where a vector writes it
out, at the arguments given. A function that a chain only names, such as
`log_series` at a nonzero argument, `square_repeatedly` or the hooks inside
`sum_series`, is fixed by its own statement and not here; so are `exp_run`,
`atan_run` and the width check of `power_two`. -/
def KernelVectorWitnesses : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    ContextReturns codeOps -> FaultReturns codeOps ->
    -- V15 to V17
    StopVector read 1#u32 6#u64 (1 / 32) /\
    StopVector read 53#u32 58#u64 (1 / 2 ^ 57) /\
    (System.Platform.numBits = 64 ->
      StopVector read 4294967295#u32 4294967300#u64 (2 ^ (-4294967299 : Int))) /\
    -- V18 to V21
    PowerVector read 0#i64 1#u64 1 /\
    PowerVector read (-5)#i64 6#u64 (1 / 32) /\
    PowerVector read 10#i64 11#u64 1024 /\
    (System.Platform.numBits = 64 ->
      PowerVector read (-9223372036854775808)#i64 9223372036854775809#u64
        (2 ^ (-9223372036854775808 : Int))) /\
    -- V22 to V27
    StepVector read numerical.elementary.step_plus_one 0 1 /\
    StepVector read numerical.elementary.step_plus_one 1 2 /\
    StepVector read numerical.elementary.step_plus_one 18446744073709551615
      18446744073709551616 /\
    StepVector read numerical.elementary.step_odd 0 1 /\
    StepVector read numerical.elementary.step_odd 1 3 /\
    StepVector read numerical.elementary.step_odd 9223372036854775808
      18446744073709551617 /\
    -- V28 to V31
    (forall (self : AtanSeries) (index : Usize) (sum term : RealBall) (bits : U32) (c : Context),
      (index.val = 0 \/ index.val = 2 -> After (RealBall.add sum term bits c) .Error Gives
        (atanHooks.accumulate self index sum term bits c)) /\
      (index.val = 1 \/ index.val = 3 -> After (RealBall.subtract sum term bits c) .Error Gives
        (atanHooks.accumulate self index sum term bits c))) /\
    -- V32 to V34
    (forall self index, TailVector read 2 (1 / 4) (expHooks.tail self index)) /\
    (forall self index, TailVector read 3 (3 / 8) (logHooks.tail self index)) /\
    (forall self index, TailVector read 2 (1 / 4) (atanHooks.tail self index)) /\
    -- V35 to V39
    HalveVector read 0 0 0 /\ HalveVector read (1 / 2) (1 / 2) 0 /\
    HalveVector read (3 / 4) (3 / 8) 1 /\ HalveVector read (-3) (3 / 8) 3 /\
    HalveVector read 100 (25 / 64) 8 /\
    -- V40 to V43
    LogVector read 1 0 0 /\ LogVector read 2 1 0 /\ LogVector read 3 1 (1 / 5) /\
    LogVector read (1 / 3) (-2) (1 / 7) /\
    -- V46 to V51
    AtanVector read 0 none none /\ AtanVector read (1 / 2) none none /\
    AtanVector read (3 / 4) none (some (-(1 / 7))) /\ AtanVector read 1 none (some 0) /\
    AtanVector read 2 (some (1 / 2)) none /\
    AtanVector read (4 / 3) (some (3 / 4)) (some (-(1 / 7))) /\
    (forall (q : Rational) (bits : U32) (maximum : Usize) (c : Context),
      -- V40, V41, V46 and V49: the series at 0
      (Reads codeOps read q 0 ->
        Point read 0 bits c Gives (numerical.elementary.log_series q bits maximum c) /\
        Point read 0 bits c Gives (numerical.elementary.atan_series q bits maximum c)) /\
      -- V44 and V45
      (Reads codeOps read q 0 \/ Reads codeOps read q (-1) ->
        Faulted .OutsideDomain (toStr "real logarithm requires a positive value") c
          (numerical.elementary.log_point q bits maximum c)) /\
      -- V52
      (Reads codeOps read q (-(3 / 4)) ->
        Number read (3 / 4)
          (fun a => After (numerical.elementary.atan_positive a bits maximum c) id fun b c1 =>
            After (RealBall.negate b c1) .Error Gives)
          (numerical.elementary.atan_point q bits maximum c)) /\
      -- V53
      (Reads codeOps read q 0 ->
        Point read 1 bits c Gives (numerical.elementary.exp_point q bits maximum c)) /\
      forall limits, Context.limits c = ok limits ->
        -- V54, V55 and V56
        (forall v : Rat, v = 1 / 2 /\ 1 <= limits.max_integer_bits.val \/
            v = -3 /\ 3 <= limits.max_integer_bits.val \/
            v = limits.max_integer_bits.val /\ 1 <= limits.max_integer_bits.val ->
          Reads codeOps read q v ->
          ExpCompared read |v| limits.max_integer_bits c (ExpReduced read q bits maximum)
            (numerical.elementary.exp_point q bits maximum c)) /\
        -- V57
        (forall v : Rat, |v| = limits.max_integer_bits.val + 1 / 2 -> Reads codeOps read q v ->
          exists needed : Option U64,
            (limits.max_integer_bits.val < 18446744073709551615 ->
              exists n, needed = some n /\ n.val = limits.max_integer_bits.val + 1) /\
            (limits.max_integer_bits.val = 18446744073709551615 -> needed = none) /\
            ExpCompared read (limits.max_integer_bits.val + 1 / 2) limits.max_integer_bits c
              (fun c1 => Checked (Context.check_bound_at c1 .IntegerBits needed none) .Error c1
                (Faulted .Internal
                  (toStr "numeric exponential magnitude check did not reject oversized argument")
                  c1))
              (numerical.elementary.exp_point q bits maximum c))) /\
    (forall (self : RealBall) (bits : U32) (maximum : Usize) (c : Context),
      -- V58
      (Reads codeOps read self.lower 1 -> Reads codeOps read self.upper 2 ->
        Prepared self bits c
          (Endpoints numerical.elementary.log_point self bits maximum
            fun b => Gives (error.Settled.Value b))
          (numerical.elementary.RealBall.log_run self bits maximum c)) /\
      -- V59 and V60
      (Reads codeOps read self.lower (-1) \/ Reads codeOps read self.lower 0 ->
        Reads codeOps read self.upper 1 ->
        Prepared self bits c (Gives (error.Settled.State .Undecided))
          (numerical.elementary.RealBall.log_run self bits maximum c)) /\
      -- V61
      (Reads codeOps read self.lower (-2) -> Reads codeOps read self.upper 0 -> Ne bits.val 0 ->
        (forall n : U64, n.val = bits.val -> Context.check c .IntegerBits n = ok (.Ok ())) ->
        Faulted .OutsideDomain (toStr "real logarithm requires positive values") c
          (numerical.elementary.RealBall.log_run self bits maximum c))) /\
    -- V62
    (forall (bits : U32) (maximum : Usize) (c c1 : Context) (x : Rational),
      PiRuns read bits maximum c (numerical.elementary.RealBall.pi_run bits maximum c) /\
      (numerical.elementary.fraction 1#i64 5#i64 c = ok (.Ok x, c1) ->
        value codeOps read x = 1 / 5) /\
      (numerical.elementary.fraction 1#i64 239#i64 c = ok (.Ok x, c1) ->
        value codeOps read x = 1 / 239))

end Kalyx.Statements.SeriesKernels

end
