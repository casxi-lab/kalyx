module

public import Kalyx.Statements.SeriesKernels.Premises

/-!
# The elementary kernels enclose the true values

`KernelInclusion` says what the results of the kernels are good for: a result
that is returned without an error contains the value of the function. The
statements about the single functions say how it is computed.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Spec.Enclosures
  (ElementarySeriesKind KernelResult tailMultiplier expSeriesTerm logSeriesTerm atanSeriesTerm
   machinPi logPlacement)

namespace Kalyx.Statements.SeriesKernels

/-- If `call`, a summation of the series `kind`, returns a partial sum, then it
stopped at some step `n` below `maximum`: the sum encloses `sums n`, and the tail
bound is at least `tailMultiplier kind` times `next n`. -/
def Truncates {S : Type} (read : Integer -> Int) (kind : ElementarySeriesKind) (maximum : Usize)
    (sums next : Nat -> Real)
    (call : Result (Prod (core.result.Result
      (numerical.summer.PartialSum RealBall Rational) error.Halt) (Prod S Context))) : Prop :=
  forall p series c, call = ok (.Ok p, series, c) -> exists n, n < maximum.val /\
    Encloses codeOps read p.sum (sums n) /\
    (tailMultiplier kind : Real) * next n <= (value codeOps read p.tail : Real)

/-- A result of a kernel encloses the true value. This speaks only of a call that
returns a result; that the calls return, and with which errors, is said by the
statements about the single functions.

- `exp_point`, `log_point` and `atan_point` enclose the function at their
  argument, which is positive if `log_point` returns a result.
- `pi_run` encloses `machinPi`, which is pi.
- `exp_run`, `log_run` and `atan_run` give a `KernelResult` of the specification:
  the lower endpoint is at most the function at the lower endpoint of the
  argument, and the upper one at least the function at the upper endpoint, so for
  these increasing functions the result encloses the function on the argument.
- A summation of one of the three series stops with an enclosure of the exact
  partial sum and with a tail bound that the exact next term meets. For the
  logarithm both are half of those of `logSeriesTerm`.

`NumberDelivers` gives the exact values of the reductions, `BallDelivers`, in
full, the enclosures, and `WidthBounded` the exact exponent of `log_point`. It
rejects every change after which a returned enclosure misses the value, such as
flipped signs of the arctangent series. It does not reject a tail bound that is
larger than needed; the statements about the hooks do. -/
def KernelInclusion : Prop :=
  forall read, NumberDelivers codeOps read -> BallDelivers codeOps read ->
    WidthBounded codeOps ->
    forall (bits : U32) (maximum : Usize) (c c1 : Context),
      (forall (q : Rational) (b : RealBall), ValidRational codeOps read q ->
        (numerical.elementary.exp_point q bits maximum c = ok (.Ok b, c1) ->
          Encloses codeOps read b (Real.exp (value codeOps read q))) /\
        (numerical.elementary.log_point q bits maximum c = ok (.Ok b, c1) ->
          0 < value codeOps read q /\ Encloses codeOps read b (Real.log (value codeOps read q))) /\
        (numerical.elementary.atan_point q bits maximum c = ok (.Ok b, c1) ->
          Encloses codeOps read b (Real.arctan (value codeOps read q)))) /\
      (forall b : RealBall, numerical.elementary.RealBall.pi_run bits maximum c = ok (.Ok b, c1) ->
        Encloses codeOps read b machinPi) /\
      (forall (self b : RealBall) (valid : ValidBall codeOps read self),
        (numerical.elementary.RealBall.exp_run self bits maximum c = ok (.Ok b, c1) ->
          exists h, KernelResult Real.exp (ballOf codeOps read self valid)
            (ballOf codeOps read b h)) /\
        (numerical.elementary.RealBall.log_run self bits maximum c = ok (.Ok (.Value b), c1) ->
          logPlacement (ballOf codeOps read self valid) = .inside /\
          exists h, KernelResult Real.log (ballOf codeOps read self valid)
            (ballOf codeOps read b h)) /\
        (numerical.elementary.RealBall.atan_run self bits maximum c = ok (.Ok b, c1) ->
          exists h, KernelResult Real.arctan (ballOf codeOps read self valid)
            (ballOf codeOps read b h))) /\
      (forall (power factor initial : RealBall) (x : Real),
        (Encloses codeOps read factor x -> Encloses codeOps read power 1 ->
          Encloses codeOps read initial 1 ->
          Truncates read .expSeries maximum
            (fun n => (Finset.range (n + 1)).sum (expSeriesTerm x))
            (fun n => expSeriesTerm x (n + 1))
            (numerical.summer.sum_series contextHooks expHooks { x := factor, term := power }
              initial bits maximum c)) /\
        (Encloses codeOps read power x -> Encloses codeOps read factor (x ^ 2) ->
          Encloses codeOps read initial 0 ->
          Truncates read .logSeries maximum
            (fun n => (Finset.range n).sum (logSeriesTerm x) / 2) (fun n => logSeriesTerm x n / 2)
            (numerical.summer.sum_series contextHooks logHooks { square := factor, term := power }
              initial bits maximum c) /\
          Truncates read .atanSeries maximum
            (fun n => (Finset.range n).sum fun k => (-1) ^ k * atanSeriesTerm x k)
            (atanSeriesTerm x)
            (numerical.summer.sum_series contextHooks atanHooks { square := factor, term := power }
              initial bits maximum c)))

end Kalyx.Statements.SeriesKernels

end
