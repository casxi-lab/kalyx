module

public import Kalyx.Statements.SeriesKernels.Premises

/-!
# The hooks of the summation loop

What the summation loop calls when the elementary kernels run it: the stop rule
of `src/numerical/summer.rs` with the power of two of `src/numerical.rs`, and
the four hooks of the exponential, logarithm and arctangent series of
`src/numerical/elementary.rs`.

Every statement says that its functions always return normally, under the
premises that it names, and says it as a chain of calls: the order of the calls,
the amounts charged and checked, and the source of each error. The threshold,
the divisor, the factor of the tail bound and the sign of a step are those of
`Kalyx.Spec.Enclosures`.

The loop itself is a statement of `Kalyx.Statements.SeriesSummer`, about the
extraction of another target. No theorem joins the two extractions.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Spec.Enclosures
  (ElementarySeriesKind threshold tailMultiplier subtractsAtStep stepDivisor)

namespace Kalyx.Statements.SeriesKernels

/-! ## The stop rule and the power of two -/

/-- The end of `power_two`: it charges `amount` and returns `2 ^ exponent`. -/
def PowerCharged (read : Integer -> Int) (exponent : Int) (amount : U64) (c : Context) :
    Chain Rational error.Error :=
  After (Context.charge c amount) id fun _ c1 =>
    Number read ((2 : Rat) ^ exponent) fun p => Gives p c1

/-- `power_two` always returns normally. For the shift `|exponent|`, it checks
`|exponent| + 1` against the field `IntegerBits`; then, only for a shift that a
`usize` does not hold, it checks the width of the shift itself against the
largest `usize`; then it charges `|exponent| + 1` units of work; and then it
returns `2 ^ exponent`, exactly. An error of a check comes back unchanged with
the context of the call, before anything is charged, and an error of the charge
with the context that the charge returned.

`NumberDelivers` gives the power, `ContextReturns` the return of the checks and
of the charge, and `WidthBounded` that the width check rejects every shift that
does not fit the `usize`, so no shift is cut off. It rejects a charge before the
check of the bits, a charge whose error is ignored or replaced, and a shift that
is truncated. -/
def PowerTwoRefines : Prop :=
  forall read, NumberDelivers codeOps read -> ContextReturns codeOps -> WidthBounded codeOps ->
    forall (exponent : I64) (c : Context), exists shift amount width : U64,
      shift.val = exponent.val.natAbs /\ amount.val = shift.val + 1 /\
      width.val = 2 ^ System.Platform.numBits - 1 /\
      Checked (Context.check c .IntegerBits amount) id c
        (if width.val < shift.val then
          Checked (Context.check_width_at c .IntegerBits width (some shift) none) id c
            (PowerCharged read exponent.val amount c)
        else PowerCharged read exponent.val amount c)
        (numerical.power_two exponent c)

/-- For a valid tail bound `q`, the stop rule `small` always returns normally. It
makes the power of two of the exponent `-(bits) - 4`, which is `threshold bits`,
compares the tail bound with it, and answers as the stop rule of the
specification: true exactly if the bound is at most the threshold. An error of
the power or of the comparison comes back unchanged, with the context after it.

The `SummationContext` instance of the request context adds nothing: for such a
`q`, `stops` is `small` with its error in the constructor `Halt.Error`, and
`mark` and `restore` are those of the context.

`NumberDelivers` gives the value of the power and the truth of the comparison,
`ContextReturns` the return of the checks and of the charge in `power_two`, and
that of `mark` and `restore`, and `WidthBounded` that the width check rejects
every shift that does not fit the `usize`, so no shift is cut off and the power
is the threshold. It rejects a threshold with fewer guard bits, a rule that goes
on at equality, and an error of the comparison that is read as an answer. -/
def StopRuleRefines : Prop :=
  forall read, NumberDelivers codeOps read -> ContextReturns codeOps -> WidthBounded codeOps ->
    (forall (q : Rational) (bits : U32) (c : Context), ValidRational codeOps read q ->
      (exists exponent : I64, exponent.val = -(bits.val : Int) - 4 /\
        After (numerical.power_two exponent c) id
          (fun t c1 code =>
            value codeOps read t = threshold bits.val /\
            (contract codeOps read).small q t =
              Kalyx.Spec.Enclosures.small (value codeOps read q) bits.val /\
            After (Rational.compare q t c1) id
              (fun _ => Gives ((contract codeOps read).small q t)) code)
          (numerical.summer.small q bits c)) /\
      After (numerical.summer.small q bits c) .Error Gives (contextHooks.stops c q bits)) /\
    (forall c : Context, Returns (contextHooks.mark c) fun m => Context.mark c = ok m) /\
    (forall (c : Context) (m : context.Mark),
      Returns (contextHooks.restore c m) fun c1 => Context.restore c m = ok c1)

/-! ## The hooks of the three series -/

/-- `call` returns normally, with the series it was given, and its result and
context are those of `chain`. -/
def Keeps {A S : Type} (series : S) (chain : Chain A error.Halt)
    (call : Result (Prod (core.result.Result A error.Halt) (Prod S Context))) : Prop :=
  Returns call fun
    | (r, after, c) => after = series /\ chain (ok (r, c))

/-- Divides `dividend` by the divisor of step `index`, an enclosure of the
natural number `stepDivisor kind index`. -/
def StepDivided (read : Integer -> Int) (kind : ElementarySeriesKind) (index : Usize)
    (dividend : RealBall) (bits : U32) (c : Context) : Chain RealBall error.Halt :=
  Point read (stepDivisor kind index.val) bits c fun divisor c1 =>
    Divided read dividend divisor bits c1 Gives

/-- The tail bound: the upper endpoint of the candidate term, times
`tailMultiplier kind`. -/
def TailBound (read : Integer -> Int) (kind : ElementarySeriesKind) (term : RealBall)
    (c : Context) : Chain Rational error.Halt :=
  Number read (tailMultiplier kind) fun factor =>
    After (Rational.multiply term.upper factor c) .Error Gives

/-- The next partial sum: `sum - term` at a step of `subtractsAtStep`, and
`sum + term` at any other. -/
def Accumulated (kind : ElementarySeriesKind) (index : Usize) (sum term : RealBall) (bits : U32)
    (c : Context) : Chain RealBall error.Halt :=
  After (if subtractsAtStep kind index.val then RealBall.subtract sum term bits c
    else RealBall.add sum term bits c) .Error Gives

/-- `call` returns normally. It multiplies `power` by `square`; the series after
it is `next` at the product, or `series`, unchanged, if the product fails. -/
def PowerAdvanced {S : Type} (power square : RealBall) (bits : U32) (c : Context) (series : S)
    (next : RealBall -> S)
    (call : Result (Prod (core.result.Result Unit error.Halt) (Prod S Context))) : Prop :=
  Returns (RealBall.multiply power square bits c) fun
    | (.Ok product, c1) => call = ok (.Ok (), next product, c1)
    | (.Err e, c1) => call = ok (.Err (.Error e), series, c1)

/-- The hooks of the exponential series always return normally.

- `term` charges one unit of work, multiplies the current term by `x`, and
  divides the product by `index + 1`; it leaves the series alone.
- `tail` is twice the upper endpoint of the candidate term.
- `accumulate` adds the candidate term.
- `advance` makes the candidate the current term, calls nothing, and leaves the
  context alone.

The divisor is that of the specification for every `usize`, also at the largest
one, where `index + 1` overflows. If the interval of the divisor contains zero
and `divide` returns a state, the error is `Internal`; an error of `divide`
itself, such as the one for the divisor `[0, 0]`, comes back as it is.

`ContextReturns` gives the return of the charge, `NumberDelivers` the divisor
and the factor, `BallReturns` the return of the enclosures and the condition for
a state, and `FaultReturns` the internal error. It rejects a step that charges
nothing, a tail bound with the factor 3, and a divisor off by one. -/
def ExpHooksRefine : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    ContextReturns codeOps -> FaultReturns codeOps ->
    forall (self : ExpSeries) (index : Usize) (bits : U32) (c : Context),
      Keeps self
        (After (Context.charge c 1#u64) .Error fun _ c1 =>
          After (RealBall.multiply self.term self.x bits c1) .Error fun product c2 =>
          StepDivided read .expSeries index product bits c2)
        (expHooks.term self index bits c) /\
      forall term : RealBall,
        TailBound read .expSeries term c (expHooks.tail self index term c) /\
        (forall sum : RealBall, Accumulated .expSeries index sum term bits c
          (expHooks.accumulate self index sum term bits c)) /\
        expHooks.advance self index term bits c = ok (.Ok (), { self with term := term }, c)

/-- The hooks of the logarithm series always return normally.

- `term` divides the current power by `2 * index + 1` and leaves the series
  alone; it charges nothing of its own.
- `tail` is three times the upper endpoint of the candidate term.
- `accumulate` adds the candidate term.
- `advance` multiplies the current power, not the candidate, by the square. If
  this fails, the series is unchanged.

The divisor is that of the specification for every `usize`, also where
`2 * index + 1` overflows. The errors are those of `ExpHooksRefine`.

`NumberDelivers` gives the divisor and the factor, `BallReturns` the return of
the enclosures and the condition for a state, and `FaultReturns` the internal
error. It rejects a tail bound with the factor 2, a divisor off by one, and a
power multiplied by itself instead of by the square. -/
def LogHooksRefine : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read -> FaultReturns codeOps ->
    forall (self : LogSeries) (index : Usize) (bits : U32) (c : Context),
      Keeps self (StepDivided read .logSeries index self.term bits c)
        (logHooks.term self index bits c) /\
      forall term : RealBall,
        TailBound read .logSeries term c (logHooks.tail self index term c) /\
        (forall sum : RealBall, Accumulated .logSeries index sum term bits c
          (logHooks.accumulate self index sum term bits c)) /\
        PowerAdvanced self.term self.square bits c self (fun power => { self with term := power })
          (logHooks.advance self index term bits c)

/-- The hooks of the arctangent series always return normally. They are those of
the logarithm series, with the factor 2 in the tail bound, and with
`accumulate` subtracting the candidate term at an odd index.

`NumberDelivers` gives the divisor and the factor, `BallReturns` the return of
the enclosures and the condition for a state, and `FaultReturns` the internal
error. It rejects a subtraction at the even steps, a tail bound with another
factor, and a divisor off by one. -/
def AtanHooksRefine : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read -> FaultReturns codeOps ->
    forall (self : AtanSeries) (index : Usize) (bits : U32) (c : Context),
      Keeps self (StepDivided read .atanSeries index self.term bits c)
        (atanHooks.term self index bits c) /\
      forall term : RealBall,
        TailBound read .atanSeries term c (atanHooks.tail self index term c) /\
        (forall sum : RealBall, Accumulated .atanSeries index sum term bits c
          (atanHooks.accumulate self index sum term bits c)) /\
        PowerAdvanced self.term self.square bits c self (fun power => { self with term := power })
          (atanHooks.advance self index term bits c)

end Kalyx.Statements.SeriesKernels

end
