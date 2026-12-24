module

public import KalyxGen.SeriesKernels.Funs
public import Kalyx.Spec.Enclosures.Series

/-!
# The extracted elementary kernels: operations, values, and chains of calls

The vocabulary in which the statements of `Kalyx.Statements.SeriesKernels`
speak of `src/numerical.rs`, `src/numerical/summer.rs` and
`src/numerical/elementary.rs`, as Aeneas translates them into
`KalyxGen.SeriesKernels`.

- **Operations.** The extraction cuts 40 functions, those of the exact numbers,
  of the enclosures, of the request context and of the errors, so they are
  declarations without a body in the generated code. `Ops` is the record of 40
  such functions, with the four projections of the two number types, over any
  types of integers, rationals, enclosures and contexts, and `codeOps` is the
  record of the generated declarations. The premises of the statements
  (`Kalyx.Statements.SeriesKernels.Premises`) speak of an `Ops`.
- **Values.** The generated `BigInt` is a type without a definition, so nothing
  reads it. Every statement holds for every reading `read : BigInt -> Int` that
  meets the premises. `value` reads a rational through it, `ValidRational` and
  `ValidBall` are the invariants of `src/number.rs` and
  `src/numerical/interval.rs`, and `ballOf` is the enclosure of the
  specification with the same endpoints.
- **Chains.** A `Chain` is what a statement says of a call of the extracted
  code: which calls it makes, in which order, with which arguments and in which
  context, and what it returns. `After call wrap next` says that `call` returns
  normally, that an error of `call` is returned as `wrap` makes it, together
  with the context that `call` returned, and that otherwise the rest is `next`.
  Each chain ends in `Done`, which says that the code returns normally, or in
  `Overflows`, which only one statement uses. A chain therefore says that the
  code always returns normally, unless it names an overflow.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Spec.Enclosures (Ball ValuationContract)

namespace Kalyx.Statements.SeriesKernels

/-! ## Operations -/

/-- A call that takes a context: it returns a result and the context after it. -/
abbrev Run (A E C : Type) := Result (Prod (core.result.Result A E) C)

/-- The 40 cut functions and the four projections, over integers `I`, rationals
`Q`, enclosures `B` and contexts `C`. The names are those of the Rust functions;
where an integer, a rational and an enclosure share a name, `integer` or `ball`
is put before it. The other types are the generated ones. -/
structure Ops (I Q B C : Type) where
  numerator : Q -> I
  denominator : Q -> I
  lower : B -> Q
  upper : B -> Q
  -- `Integer`
  bits : I -> Result U64
  integerIsZero : I -> Result Bool
  magnitudeU64 : I -> Result (Option U64)
  shlBits : I -> Usize -> Result I
  increment : I -> Result I
  divRemRounded : I -> I -> Result (core.result.Result (Prod I I) error.Error)
  -- `Rational`
  clone : Q -> Result Q
  isZero : Q -> Result Bool
  isPositive : Q -> Result Bool
  isNegative : Q -> Result Bool
  add : Q -> Q -> C -> Run Q error.Error C
  subtract : Q -> Q -> C -> Run Q error.Error C
  multiply : Q -> Q -> C -> Run Q error.Error C
  divide : Q -> Q -> C -> Run Q error.Error C
  compare : Q -> Q -> C -> Run Ordering error.Error C
  absUnchecked : Q -> Result Q
  powerOfTwoUnchecked : Bool -> Usize -> Result Q
  -- the constructors of `src/numerical/elementary.rs`
  integer : I64 -> Result Q
  natural : U64 -> Result I
  whole : I -> Result Q
  half : Result Q
  fraction : I64 -> I64 -> C -> Run Q error.Error C
  -- `RealBall`
  fromRational : Q -> U32 -> C -> Run B error.Error C
  fromBounds : Q -> Q -> U32 -> C -> Run B error.Error C
  ballAdd : B -> B -> U32 -> C -> Run B error.Error C
  ballSubtract : B -> B -> U32 -> C -> Run B error.Error C
  ballMultiply : B -> B -> U32 -> C -> Run B error.Error C
  ballDivide : B -> B -> U32 -> C -> Run (error.Settled B) error.Error C
  reciprocal : B -> U32 -> C -> Run (error.Settled B) error.Error C
  square : B -> U32 -> C -> Run B error.Error C
  negate : B -> C -> Run B error.Error C
  storageCost : B -> C -> Run context.storage.Storage error.Error C
  -- `Context`
  limits : C -> Result context.limits.Limits
  charge : C -> U64 -> Run Unit error.Error C
  check : C -> error.LimitField -> U64 -> Result (core.result.Result Unit error.Error)
  checkBoundAt : C -> error.LimitField -> Option U64 -> Option error.Span ->
    Result (core.result.Result Unit error.Error)
  checkWidthAt : C -> error.LimitField -> U64 -> Option U64 -> Option error.Span ->
    Result (core.result.Result Unit error.Error)
  mark : C -> Result context.Mark
  restore : C -> context.Mark -> Result C
  -- `src/numerical.rs`
  fault : error.FaultKind -> Str -> Result error.Error

/-- The generated declarations of the 40 cut functions. -/
noncomputable def codeOps : Ops Integer Rational RealBall Context where
  numerator := Rational.numerator
  denominator := Rational.denominator
  lower := RealBall.lower
  upper := RealBall.upper
  bits := Integer.bits
  integerIsZero := Integer.is_zero
  magnitudeU64 := Integer.magnitude_u64
  shlBits := Integer.shl_bits
  increment := Integer.increment
  divRemRounded := Integer.div_rem_rounded
  clone := Rational.Insts.CoreCloneClone.clone
  isZero := Rational.is_zero
  isPositive := Rational.is_positive
  isNegative := Rational.is_negative
  add := Rational.add
  subtract := Rational.subtract
  multiply := Rational.multiply
  divide := Rational.divide
  compare := Rational.compare
  absUnchecked := Rational.abs_unchecked
  powerOfTwoUnchecked := Rational.power_of_two_unchecked
  integer := numerical.elementary.integer
  natural := numerical.elementary.natural
  whole := numerical.elementary.whole
  half := numerical.elementary.half
  fraction := numerical.elementary.fraction
  fromRational := RealBall.from_rational
  fromBounds := RealBall.from_bounds
  ballAdd := RealBall.add
  ballSubtract := RealBall.subtract
  ballMultiply := RealBall.multiply
  ballDivide := RealBall.divide
  reciprocal := RealBall.reciprocal
  square := RealBall.square
  negate := RealBall.negate
  storageCost := RealBall.storage_cost
  limits := Context.limits
  charge := Context.charge
  check := Context.check
  checkBoundAt := Context.check_bound_at
  checkWidthAt := Context.check_width_at
  mark := Context.mark
  restore := Context.restore
  fault := numerical.fault

/-! ## Values -/

section Values

variable {I Q B C : Type}

/-- The value of a rational: the reading of its numerator over that of its
denominator. -/
def value (ops : Ops I Q B C) (read : I -> Int) (q : Q) : Rat :=
  (read (ops.numerator q) : Rat) / (read (ops.denominator q) : Rat)

/-- The bit length of `n` is less than `2 ^ 64`, so that a `u64` holds it. -/
def Fits (n : Int) : Prop := Nat.size n.natAbs < 2 ^ 64

/-- The invariant of `Rational` in `src/number.rs`: the denominator is positive,
the fraction is in lowest terms, and a `u64` holds the two bit lengths. -/
structure ValidRational (ops : Ops I Q B C) (read : I -> Int) (q : Q) : Prop where
  positive : 0 < read (ops.denominator q)
  coprime : Int.gcd (read (ops.numerator q)) (read (ops.denominator q)) = 1
  numerator : Fits (read (ops.numerator q))
  denominator : Fits (read (ops.denominator q))

/-- The invariant of `RealBall` in `src/numerical/interval.rs`: valid endpoints,
the lower one at most the upper one. -/
structure ValidBall (ops : Ops I Q B C) (read : I -> Int) (b : B) : Prop where
  lower : ValidRational ops read (ops.lower b)
  upper : ValidRational ops read (ops.upper b)
  ordered : value ops read (ops.lower b) <= value ops read (ops.upper b)

/-- `q` is a valid rational of value `v`. -/
def Reads (ops : Ops I Q B C) (read : I -> Int) (q : Q) (v : Rat) : Prop :=
  ValidRational ops read q /\ value ops read q = v

/-- The enclosure of the specification with the endpoints of a valid one. -/
def ballOf (ops : Ops I Q B C) (read : I -> Int) (b : B) (h : ValidBall ops read b) : Ball where
  lo := value ops read (ops.lower b)
  hi := value ops read (ops.upper b)
  le := h.ordered

/-- `b` is a valid enclosure that contains the real number `x`. -/
def Encloses (ops : Ops I Q B C) (read : I -> Int) (b : B) (x : Real) : Prop :=
  exists h : ValidBall ops read b, (ballOf ops read b h).Mem x

/-- The interval of `b` contains zero. The meaning is that of `Ball.containsZero`
of the specification, which cannot be used here, since it needs a proof that the
endpoints are in order. -/
def ContainsZero (ops : Ops I Q B C) (read : I -> Int) (b : B) : Prop :=
  value ops read (ops.lower b) <= 0 /\ 0 <= value ops read (ops.upper b)

/-- The contract of the specification for the order of the opaque rationals. -/
def contract (ops : Ops I Q B C) (read : I -> Int) : ValuationContract Q where
  val := value ops read
  cmp a b := Ord.compare (value ops read a) (value ops read b)
  cmp_sound _ _ := rfl

end Values

/-! ## The instances of the generated traits -/

/-- `SummationContext` of the request context. -/
noncomputable abbrev contextHooks := Context.Insts.KalyxNumericalSummerSummationContextRational

/-- `Series` of the exponential. -/
noncomputable abbrev expHooks := ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext

/-- `Series` of the logarithm. -/
noncomputable abbrev logHooks := LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext

/-- `Series` of the arctangent. -/
noncomputable abbrev atanHooks := AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext

/-! ## Chains of calls -/

/-- `call` returns normally, a value that meets `P`. -/
def Returns {A : Type} (call : Result A) (P : A -> Prop) : Prop :=
  exists a, call = ok a /\ P a

/-- What is said of a call of the extracted code that returns a result with
values in `A` and errors in `E`, and a context. -/
abbrev Chain (A E : Type) := Run A E Context -> Prop

section Chains

variable {A B D E F S : Type}

/-- The code returns `r` and the context `c`. -/
def Done (r : core.result.Result A E) (c : Context) : Chain A E := fun code =>
  code = ok (r, c)

/-- The code returns the value `a` and the context `c`. -/
def Gives (a : A) (c : Context) : Chain A E := Done (.Ok a) c

/-- The code fails with an integer overflow: it does not return. -/
def Overflows : Chain A E := fun code => code = fail .integerOverflow

/-- `call` returns normally. If it returns an error, the code returns this error
as `wrap` makes it, and the context that `call` returned; otherwise the rest is
`next`, at the value and the context that `call` returned. -/
def After (call : Run A E Context) (wrap : E -> F) (next : A -> Context -> Chain B F) :
    Chain B F := fun code =>
  Returns call fun
    | (.Ok a, c) => next a c code
    | (.Err e, c) => Done (.Err (wrap e)) c code

/-- `check`, which returns no context, returns normally. If it returns an error,
the code returns this error as `wrap` makes it, and the context `c`, which is
the one before `check`; otherwise the rest is `next`. -/
def Checked (check : Result (core.result.Result Unit E)) (wrap : E -> F) (c : Context)
    (next : Chain B F) : Chain B F := fun code =>
  Returns check fun
    | .Ok _ => next code
    | .Err e => Done (.Err (wrap e)) c code

/-- The rest is `next` at some valid rational of value `v`. It stands for the
calls that make a constant or an exact value: they charge nothing and return no
error. -/
def Number (read : Integer -> Int) (v : Rat) (next : Rational -> Chain B F) : Chain B F :=
  fun code => exists q, Reads codeOps read q v /\ next q code

/-- The code returns, as `Halt.Error`, the error that `fault` makes of `kind` and
`message`, and the context `c`. The error has the kind `kind` and no span. -/
def Faulted (kind : error.FaultKind) (message : Str) (c : Context) : Chain B error.Halt :=
  fun code =>
    exists e, numerical.fault kind message = ok e /\ e.cause = .Fault kind /\ e.span = none /\
      Done (.Err (.Error e)) c code

/-- Rounds `v` outward to an enclosure at `bits`, in a function that halts, and
goes on with `next`. -/
def Point (read : Integer -> Int) (v : Rat) (bits : U32) (c : Context)
    (next : RealBall -> Context -> Chain B error.Halt) : Chain B error.Halt :=
  Number read v fun q => After (RealBall.from_rational q bits c) .Error next

/-- Goes on with `next` at the value of a settled result. A state, which the
operation returns only if the interval of `divisor` contains zero, becomes the
internal error of `message`. -/
def Settles (read : Integer -> Int) (divisor : RealBall) (message : Str)
    (next : RealBall -> Context -> Chain B error.Halt) (r : error.Settled RealBall)
    (c : Context) : Chain B error.Halt := fun code =>
  match r with
  | .Value b => next b c code
  | .State _ => ContainsZero codeOps read divisor /\ Faulted .Internal message c code

/-- `divide_positive` in a function that halts: divides `x` by `y`. -/
def Divided (read : Integer -> Int) (x y : RealBall) (bits : U32) (c : Context)
    (next : RealBall -> Context -> Chain B error.Halt) : Chain B error.Halt :=
  After (RealBall.divide x y bits c) .Error
    (Settles read y (toStr "positive divisor enclosure contained zero") next)

/-- `reciprocal_positive` in a function that halts: inverts `x`. -/
def Inverted (read : Integer -> Int) (x : RealBall) (bits : U32) (c : Context)
    (next : RealBall -> Context -> Chain B error.Halt) : Chain B error.Halt :=
  After (RealBall.reciprocal x bits c) .Error
    (Settles read x (toStr "positive enclosure contained zero") next)

/-- `call`, which also returns a series, returns normally. If it halts, the code
returns the same halt, and the context that `call` returned; otherwise the rest
is `next`. -/
def Summed (call : Result (Prod (core.result.Result D error.Halt) (Prod S Context)))
    (next : D -> Context -> Chain B error.Halt) : Chain B error.Halt := fun code =>
  Returns call fun
    | (.Ok p, _, c) => next p c code
    | (.Err h, _, c) => Done (.Err h) c code

/-- `count` rounds of `step`, each from the value and the context of the round
before it, and then `next`. -/
def Rounds (step : A -> Context -> (A -> Context -> Chain B F) -> Chain B F)
    (next : A -> Context -> Chain B F) : Nat -> A -> Context -> Chain B F
  | 0, a, c => next a c
  | count + 1, a, c => step a c (Rounds step next count)

end Chains

end Kalyx.Statements.SeriesKernels

end
