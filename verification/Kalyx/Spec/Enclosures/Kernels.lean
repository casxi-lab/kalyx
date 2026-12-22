module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Kalyx.Spec.Enclosures.Data

/-!
# Monotone kernels and domain classification

A2 formal specification of monotone real enclosure kernels (`root`, `exp`,
`log`, `atan`, `asin`, `acos`, NUM-R04) and domain trichotomy / endpoint
evaluation order (`Placement`, `rootOutcome`, `logOutcome`, `asinOutcome`,
`expPoint`, `expOutcome`, and `complexLogOutcome`, NUM-R06).

Straddling a domain boundary always settles to `Outcome.state KernelState.undecided`
(`MathState::Undecided`), while intervals wholly outside the domain report
`Error.outsideDomain` (`FaultKind::OutsideDomain`).
-/

@[expose] public section

namespace Kalyx.Spec.Enclosures

open Kalyx.Spec.Context (LimitField LimitAmount amountOf fieldExceeded)

/-! ## Monotone kernels (NUM-R04) -/

/-- Every point of `b` lies in `S`. -/
def Ball.Inside (b : Ball) (S : Set Real) : Prop :=
  forall x, b.Mem x -> S x

/-- No point of `b` lies in `S`. -/
def Ball.Outside (b : Ball) (S : Set Real) : Prop :=
  forall x, b.Mem x -> Not (S x)

/-- Result `r` of a monotone kernel for `f` on `b`: its lower endpoint is at
most `f b.lo` and its upper endpoint is at least `f b.hi`. -/
def KernelResult (f : Real -> Real) (b r : Ball) : Prop :=
  (r.lo : Real) <= f (b.lo : Real) /\ f (b.hi : Real) <= (r.hi : Real)

/-- Real `n`-th root `x ^ (1 / n)` for `n >= 1`. -/
noncomputable def rootFn (n : Nat) (x : Real) : Real :=
  x ^ (1 / (n : Real))

/-! ## Domains of the real and complex kernels (NUM-R06) -/

/-- Placement of an enclosure relative to a kernel's domain. -/
inductive Placement where
  | inside
  | outside
  | straddling
  deriving DecidableEq, Repr

/-- Placement classification from decidable inside and outside predicates. -/
def placement (ic oc : Prop) [Decidable ic] [Decidable oc] : Placement :=
  if ic then .inside else if oc then .outside else .straddling

/-- Placement of `b` relative to `[0, +inf)`, the domain of real `root(n)`. -/
def rootPlacement (b : Ball) : Placement :=
  placement (0 <= b.lo) (b.hi < 0)

/-- Placement of `b` relative to `(0, +inf)`, the domain of real `log`. -/
def logPlacement (b : Ball) : Placement :=
  placement (0 < b.lo) (b.hi <= 0)

/-- Placement of `b` relative to `[-1, 1]`, the domain of real `asin`/`acos`. -/
def asinPlacement (b : Ball) : Placement :=
  placement (-1 <= b.lo /\ b.hi <= 1) (b.hi < -1 \/ 1 < b.lo)

/-- Placement of a complex rectangle relative to `C \ {0}`, the domain of
complex `argument` and `log`: point zero is `outside`, a non-point rectangle
containing zero is `straddling`, and any rectangle excluding zero is `inside`. -/
def complexLogPlacement (r : Rect) : Placement :=
  placement
    (Not ((r.re.lo <= 0 /\ 0 <= r.re.hi) /\ (r.im.lo <= 0 /\ 0 <= r.im.hi)))
    (r.re.lo = 0 /\ r.re.hi = 0 /\ r.im.lo = 0 /\ r.im.hi = 0)

/-- Dispatch on a domain placement: `inside` evaluates, `outside` is
`Error.outsideDomain`, and `straddling` settles to `KernelState.undecided`. -/
def dispatch {A : Type} (p : Placement) (eval : Outcome A) : Outcome A :=
  match p with
  | .inside => eval
  | .outside => .err .outsideDomain
  | .straddling => .state .undecided

/-- Outcome of real `root(n)`: zero degree is `OutsideDomain`, degree above
`maxDegree` is a structured `LimitField.exponent` resource error, and
otherwise `rootPlacement` dispatches between `eval`, `OutsideDomain`, and
`KernelState.undecided`. -/
def rootOutcome (n maxDegree : Nat) (b : Ball) (eval : Outcome Ball) : Outcome Ball :=
  if n = 0 then .err .outsideDomain
  else if maxDegree < n then
    .err (.resource (fieldExceeded .exponent maxDegree (.required n)))
  else dispatch (rootPlacement b) eval

/-- Outcome of real `log`: dispatches on `logPlacement b`. -/
def logOutcome (b : Ball) (eval : Outcome Ball) : Outcome Ball :=
  dispatch (logPlacement b) eval

/-- Outcome of real `asin` / `acos`: dispatches on `asinPlacement b`. -/
def asinOutcome (b : Ball) (eval : Outcome Ball) : Outcome Ball :=
  dispatch (asinPlacement b) eval

/-- Outcome of complex `argument` or `log`: dispatches on
`complexLogPlacement r`. -/
def complexLogOutcome {A : Type} (r : Rect) (eval : Outcome A) : Outcome A :=
  dispatch (complexLogPlacement r) eval

/-- Single-endpoint magnitude check of `exp`: `|q| > maxBits` reports a
structured `LimitField.integerBits` resource limit error with ceiling
magnitude `amountOf (Int.ceil |q|).toNat`; otherwise `eval` runs. -/
def expPoint (maxBits : Nat) (q : Rat) (eval : Outcome Ball) : Outcome Ball :=
  if (maxBits : Rat) < |q| then
    .err (.resource (fieldExceeded .integerBits maxBits (amountOf (Int.ceil |q|).toNat)))
  else eval

/-- Interval `exp` endpoint order: the lower endpoint is checked and evaluated
first, then the upper endpoint, and two successful results are joined by
`Ball.ofBounds lo.lo hi.hi`. An error or state from the lower endpoint (such
as `KernelState.iterationLimit`) short-circuits before examining `b.hi`. -/
def expOutcome (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball) : Outcome Ball :=
  match expPoint maxBits b.lo evalLo with
  | .err e => .err e
  | .state s => .state s
  | .ok lo =>
    match expPoint maxBits b.hi evalHi with
    | .err e => .err e
    | .state s => .state s
    | .ok hi => Ball.ofBounds lo.lo hi.hi

end Kalyx.Spec.Enclosures

end
