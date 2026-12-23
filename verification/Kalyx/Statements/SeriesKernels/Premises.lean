module

public import Kalyx.Statements.SeriesKernels.Code

/-!
# The premises on the operations that the extraction cuts

The elementary kernels call 40 functions whose bodies the extraction cuts:
those of `src/number.rs` over `num-bigint`, the enclosures of
`src/numerical/interval.rs`, the request context of `src/context.rs`, and
`fault`. A statement about a kernel takes what it needs of them from the five
groups below as hypotheses, and none of them is an axiom:

- `NumberDelivers`: the 22 functions of the exact numbers;
- `BallDelivers`: the 10 functions of the enclosures. Its first half,
  `BallReturns`, says that they return normally, and its second half,
  `BallEncloses`, that their results contain the true values;
- `ContextReturns`: the seven functions of the request context;
- `FaultReturns`: `fault`;
- `WidthBounded`: what a success of `check_width_at` says about the width.

Each group except `WidthBounded` says of each of its functions that it returns
normally for all arguments, so these groups exclude a panic and a loop; that
`check_width_at` returns is in `ContextReturns`.

The code does not meet the premises in two cases, and there the statements say
nothing. The first is exhausted memory, which ends the process in Rust. It covers
an integer of more than `2 ^ 64 - 64` bits, which takes `2 ^ 61` bytes:
`BigInt::bits` overflows on it, although `Fits` holds for a bit length up to
`2 ^ 64 - 1`. The second is a clock or a cancellation probe that is injected into
the context and does not return normally.

The premises say what a function returns only for valid arguments, with these
exceptions: `is_zero` of an integer, `magnitude_u64`, `shl_bits` and `increment`
are exact for every integer, the values of `whole` and `power_of_two_unchecked`
are exact for all arguments, and a state from `divide` is explained for any
dividend. They say that a function succeeds only where it cannot fail: an
operation that takes a context may always return an error instead.

Two of the conditions keep the premises consistent. `bits` is exact for an
integer whose bit length a `u64` holds, and nothing is said about it for a
longer one, because `shl_bits` and `increment` are exact for every integer and
so reach such integers. For the same reason the results of `shl_bits`,
`increment`, `whole` and `power_of_two_unchecked` are not said to be valid
without a condition.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels

namespace Kalyx.Statements.SeriesKernels

variable {I Q B C : Type}

/-- `call` returns normally, and a value that it returns without an error meets
`P`. -/
def Yields {A : Type} (call : Run A error.Error C) (P : A -> Prop) : Prop :=
  Returns call fun r => forall a, r.1 = .Ok a -> P a

/-- The exact numbers. The constructors, the sign tests, `abs_unchecked`,
`shl_bits`, `increment` and `power_of_two_unchecked` return no error, and
`div_rem_rounded` returns none for a nonzero divisor if a `u64` holds the bit
lengths of both integers. The operations of `Rational` that take a context may
return an error, and their successes are exact. A `compare` tells the truth. A
success of `divide` or `fraction` shows that the divisor is not zero. -/
structure NumberDelivers (ops : Ops I Q B C) (read : I -> Int) : Prop where
  bits : forall n, Returns (ops.bits n) fun u =>
    Fits (read n) -> u.val = Nat.size (read n).natAbs
  integerIsZero : forall n, ops.integerIsZero n = ok (decide (read n = 0))
  magnitudeU64 : forall n, Returns (ops.magnitudeU64 n) fun o =>
    match o with
    | some u => u.val = (read n).natAbs
    | none => 2 ^ 64 <= (read n).natAbs
  shlBits : forall n s, Returns (ops.shlBits n s) fun m => read m = read n * 2 ^ s.val
  increment : forall n, Returns (ops.increment n) fun m => read m = read n + 1
  divRemRounded : forall n d, Returns (ops.divRemRounded n d) fun r =>
    Fits (read n) -> Fits (read d) -> Ne (read d) 0 ->
      exists quotient rest, r = .Ok (quotient, rest) /\
        read quotient = (read n).tdiv (read d) /\ read rest = (read n).tmod (read d)
  clone : forall x, Returns (ops.clone x) fun y =>
    ValidRational ops read x -> Reads ops read y (value ops read x)
  isZero : forall x, Returns (ops.isZero x) fun b =>
    ValidRational ops read x -> b = decide (value ops read x = 0)
  isPositive : forall x, Returns (ops.isPositive x) fun b =>
    ValidRational ops read x -> b = decide (0 < value ops read x)
  isNegative : forall x, Returns (ops.isNegative x) fun b =>
    ValidRational ops read x -> b = decide (value ops read x < 0)
  add : forall x y c, Yields (ops.add x y c) fun z =>
    ValidRational ops read x -> ValidRational ops read y ->
      Reads ops read z (value ops read x + value ops read y)
  subtract : forall x y c, Yields (ops.subtract x y c) fun z =>
    ValidRational ops read x -> ValidRational ops read y ->
      Reads ops read z (value ops read x - value ops read y)
  multiply : forall x y c, Yields (ops.multiply x y c) fun z =>
    ValidRational ops read x -> ValidRational ops read y ->
      Reads ops read z (value ops read x * value ops read y)
  divide : forall x y c, Yields (ops.divide x y c) fun z =>
    ValidRational ops read x -> ValidRational ops read y ->
      Ne (value ops read y) 0 /\ Reads ops read z (value ops read x / value ops read y)
  compare : forall x y c, Yields (ops.compare x y c) fun o =>
    ValidRational ops read x -> ValidRational ops read y ->
      o = Ord.compare (value ops read x) (value ops read y)
  absUnchecked : forall x, Returns (ops.absUnchecked x) fun y =>
    ValidRational ops read x -> Reads ops read y |value ops read x|
  powerOfTwoUnchecked : forall positive s, Returns (ops.powerOfTwoUnchecked positive s) fun y =>
    value ops read y = (2 : Rat) ^ (if positive then (s.val : Int) else -(s.val : Int)) /\
      (s.val + 1 < 2 ^ 64 -> ValidRational ops read y)
  integer : forall n, Returns (ops.integer n) fun y => Reads ops read y n.val
  natural : forall n, Returns (ops.natural n) fun m => read m = n.val
  whole : forall n, Returns (ops.whole n) fun y =>
    value ops read y = read n /\ (Fits (read n) -> ValidRational ops read y)
  half : Returns ops.half fun y => Reads ops read y (1 / 2)
  fraction : forall n d c, Yields (ops.fraction n d c) fun y =>
    Ne d.val 0 /\ Reads ops read y ((n.val : Rat) / d.val)

/-- The enclosures return normally. A success is a valid enclosure for valid
arguments. For a valid divisor, and any dividend, `divide` and `reciprocal`
return a state only if the interval of the divisor contains zero. Nothing else is
said of `storage_cost`. -/
structure BallReturns (ops : Ops I Q B C) (read : I -> Int) : Prop where
  fromRational : forall q bits c, Yields (ops.fromRational q bits c) fun b =>
    ValidRational ops read q -> ValidBall ops read b
  fromBounds : forall lo hi bits c, Yields (ops.fromBounds lo hi bits c) fun b =>
    ValidRational ops read lo -> ValidRational ops read hi -> ValidBall ops read b
  add : forall x y bits c, Yields (ops.ballAdd x y bits c) fun b =>
    ValidBall ops read x -> ValidBall ops read y -> ValidBall ops read b
  subtract : forall x y bits c, Yields (ops.ballSubtract x y bits c) fun b =>
    ValidBall ops read x -> ValidBall ops read y -> ValidBall ops read b
  multiply : forall x y bits c, Yields (ops.ballMultiply x y bits c) fun b =>
    ValidBall ops read x -> ValidBall ops read y -> ValidBall ops read b
  divide : forall x y bits c, Yields (ops.ballDivide x y bits c) fun r =>
    ValidBall ops read y ->
      match r with
      | .Value b => ValidBall ops read x -> ValidBall ops read b
      | .State _ => ContainsZero ops read y
  reciprocal : forall x bits c, Yields (ops.reciprocal x bits c) fun r =>
    ValidBall ops read x ->
      match r with
      | .Value b => ValidBall ops read b
      | .State _ => ContainsZero ops read x
  square : forall x bits c, Yields (ops.square x bits c) fun b =>
    ValidBall ops read x -> ValidBall ops read b
  negate : forall x c, Yields (ops.negate x c) fun b =>
    ValidBall ops read x -> ValidBall ops read b
  storageCost : forall x c, Yields (ops.storageCost x c) fun _ => True

/-- The enclosures contain the true values: a success on enclosures that contain
the real numbers `u` and `v` contains the result of the operation at `u` and
`v`. A quotient or a reciprocal also shows that the divisor is not zero. -/
structure BallEncloses (ops : Ops I Q B C) (read : I -> Int) : Prop where
  fromRational : forall q bits c, Yields (ops.fromRational q bits c) fun b =>
    ValidRational ops read q -> Encloses ops read b (value ops read q)
  fromBounds : forall lo hi bits c, Yields (ops.fromBounds lo hi bits c) fun b =>
    ValidRational ops read lo -> ValidRational ops read hi ->
      value ops read (ops.lower b) <= value ops read lo /\
      value ops read hi <= value ops read (ops.upper b)
  add : forall x y bits c, Yields (ops.ballAdd x y bits c) fun b =>
    forall u v, Encloses ops read x u -> Encloses ops read y v -> Encloses ops read b (u + v)
  subtract : forall x y bits c, Yields (ops.ballSubtract x y bits c) fun b =>
    forall u v, Encloses ops read x u -> Encloses ops read y v -> Encloses ops read b (u - v)
  multiply : forall x y bits c, Yields (ops.ballMultiply x y bits c) fun b =>
    forall u v, Encloses ops read x u -> Encloses ops read y v -> Encloses ops read b (u * v)
  divide : forall x y bits c b, Yields (ops.ballDivide x y bits c) fun r =>
    r = .Value b -> forall u v, Encloses ops read x u -> Encloses ops read y v ->
      Ne v 0 /\ Encloses ops read b (u / v)
  reciprocal : forall x bits c b, Yields (ops.reciprocal x bits c) fun r =>
    r = .Value b -> forall u, Encloses ops read x u -> Ne u 0 /\ Encloses ops read b (1 / u)
  square : forall x bits c, Yields (ops.square x bits c) fun b =>
    forall u, Encloses ops read x u -> Encloses ops read b (u ^ 2)
  negate : forall x c, Yields (ops.negate x c) fun b =>
    forall u, Encloses ops read x u -> Encloses ops read b (-u)

/-- The enclosures return normally and contain the true values. -/
def BallDelivers (ops : Ops I Q B C) (read : I -> Int) : Prop :=
  BallReturns ops read /\ BallEncloses ops read

/-- The functions of the request context return normally. Whether `charge` or a
check succeeds, and what `limits`, `mark` and `restore` return, is not said. -/
structure ContextReturns (ops : Ops I Q B C) : Prop where
  limits : forall c, Returns (ops.limits c) fun _ => True
  charge : forall c n, Returns (ops.charge c n) fun _ => True
  check : forall c field n, Returns (ops.check c field n) fun _ => True
  checkBoundAt : forall c field n span, Returns (ops.checkBoundAt c field n span) fun _ => True
  checkWidthAt : forall c field width n span,
    Returns (ops.checkWidthAt c field width n span) fun _ => True
  mark : forall c, Returns (ops.mark c) fun _ => True
  restore : forall c m, Returns (ops.restore c m) fun _ => True

/-- `fault` returns an error of the given kind, without a span. Its message is
not said. -/
def FaultReturns (ops : Ops I Q B C) : Prop :=
  forall kind message, Returns (ops.fault kind message) fun e =>
    e.cause = .Fault kind /\ e.span = none

/-- If `check_width_at` admits `n` for the field `IntegerBits`, then `n` is at
most the width. This says nothing about the fields `Nodes` and `StorageBytes`,
nor about an amount that is not given. -/
def WidthBounded (ops : Ops I Q B C) : Prop :=
  forall c width n span,
    ops.checkWidthAt c .IntegerBits width (some n) span = ok (.Ok ()) -> n.val <= width.val

/-- All premises together. -/
def Premises (ops : Ops I Q B C) (read : I -> Int) : Prop :=
  NumberDelivers ops read /\ BallDelivers ops read /\ ContextReturns ops /\ FaultReturns ops /\
    WidthBounded ops

/-- The premises do not contradict each other, and each of them excludes
something. There are types, 40 functions on them and a reading that meet all
five groups. In this model the operations do not only fail: 1, 1/3, their sum,
their comparison, their enclosures and the sum of these are returned. Each group
fails as soon as one function of the model is replaced by a wrong one:
`NumberDelivers` by a product that returns its first operand, `BallDelivers` by
a sum of enclosures that returns one fixed enclosure, whichever it is,
`ContextReturns` by a `charge` that fails, `FaultReturns` by a `fault` that
returns one fixed error, whichever it is, and `WidthBounded` by a width check
that always succeeds.

The model is one over general types. It says nothing about the 40 declarations
of the generated code, over the generated types `BigInt` and `Context`: that
these meet the premises stays an assumption of every statement that names them,
and Lean cannot prove it, because the declarations have no bodies. The code does
not meet them in the two cases named at the top of this file, exhausted memory
and an injected clock or cancellation probe that does not return normally, and
there the statements say nothing.

It rejects premises that contradict each other, such as a `bits` that is exact
for every integer beside a `shl_bits` that never fails. -/
def KernelPremisesSatisfiable : Prop :=
  exists (I Q B C : Type) (ops : Ops I Q B C) (read : I -> Int),
    Premises ops read /\
    (exists (c : C) (one third sum : Q) (x y z : B),
      ops.integer 1#i64 = ok one /\
      ops.fraction 1#i64 3#i64 c = ok (.Ok third, c) /\
      ops.add one third c = ok (.Ok sum, c) /\
      ops.compare one third c = ok (.Ok .gt, c) /\
      ops.fromRational one 53#u32 c = ok (.Ok x, c) /\
      ops.fromRational third 53#u32 c = ok (.Ok y, c) /\
      ops.ballAdd x y 53#u32 c = ok (.Ok z, c)) /\
    Not (NumberDelivers { ops with multiply := fun x _ c => ok (.Ok x, c) } read) /\
    (forall fixed,
      Not (BallDelivers { ops with ballAdd := fun _ _ _ c => ok (.Ok fixed, c) } read)) /\
    Not (ContextReturns { ops with charge := fun _ _ => fail .panic }) /\
    (forall fixed, Not (FaultReturns { ops with fault := fun _ _ => ok fixed })) /\
    Not (WidthBounded { ops with checkWidthAt := fun _ _ _ _ _ => ok (.Ok ()) })

end Kalyx.Statements.SeriesKernels

end
