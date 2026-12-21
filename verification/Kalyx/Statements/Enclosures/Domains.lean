module

public import Kalyx.Spec.Enclosures.Kernels

/-!
# Statements about kernel domains and endpoint evaluation order

Registered A2 statements covering NUM-R06 and partial NUM-R07:
* `DomainClassificationAndRoot`: placement trichotomy, semantic equivalence of
  `rootPlacement`, `logPlacement`, and `asinPlacement` with `[0, +inf)`,
  `(0, +inf)`, and `[-1, 1]`, and the `rootOutcome` decision order (`n = 0`
  before `maxDegree < n` before placement dispatch, settling straddling
  intervals to `KernelState.undecided`);
* `ExpAndDomainOutcomes`: `expPoint` and `expOutcome` lower-before-upper
  endpoint check and evaluation order, `expOutcome` inclusion, and domain
  dispatch trichotomy for `logOutcome`, `asinOutcome`, and `complexLogOutcome`.
-/

@[expose] public section

namespace Kalyx.Statements.Enclosures

open Kalyx.Spec.Context (LimitField LimitAmount amountOf fieldExceeded)
open Kalyx.Spec.Enclosures

/-- NUM-R06 and partial NUM-R07: interval placement trichotomy, endpoint
characterizations of `Set.Ici`, `Set.Ioi`, and `Set.Icc`, semantic equivalence
of `rootPlacement`, `logPlacement`, and `asinPlacement`, and the full decision
order of `rootOutcome`. -/
def DomainClassificationAndRoot : Prop :=
  (forall (b : Ball) (S : Set Real), Not (b.Inside S /\ b.Outside S)) /\
  (forall (b : Ball) (S : Set Real),
    (b.Inside S /\ Not (b.Outside S)) \/
    (b.Outside S /\ Not (b.Inside S)) \/
    (Not (b.Inside S) /\ Not (b.Outside S))) /\
  (forall (ic oc : Prop) [Decidable ic] [Decidable oc],
    (placement ic oc = .inside <-> ic) /\
    (Not (ic /\ oc) -> (placement ic oc = .outside <-> oc)) /\
    (placement ic oc = .straddling <-> Not ic /\ Not oc)) /\
  (forall (b : Ball) (c : Rat),
    (b.Inside (Set.Ici (c : Real)) <-> c <= b.lo) /\
    (b.Outside (Set.Ici (c : Real)) <-> b.hi < c) /\
    (b.Inside (Set.Ioi (c : Real)) <-> c < b.lo) /\
    (b.Outside (Set.Ioi (c : Real)) <-> b.hi <= c)) /\
  (forall (b : Ball) (c d : Rat),
    (b.Inside (Set.Icc (c : Real) (d : Real)) <-> c <= b.lo /\ b.hi <= d) /\
    (c <= d -> (b.Outside (Set.Icc (c : Real) (d : Real)) <-> b.hi < c \/ d < b.lo))) /\
  (forall b : Ball,
    (rootPlacement b = .inside <-> b.Inside (Set.Ici 0)) /\
    (rootPlacement b = .outside <-> b.Outside (Set.Ici 0)) /\
    (rootPlacement b = .straddling <->
      Not (b.Inside (Set.Ici 0)) /\ Not (b.Outside (Set.Ici 0)))) /\
  (forall b : Ball,
    (logPlacement b = .inside <-> b.Inside (Set.Ioi 0)) /\
    (logPlacement b = .outside <-> b.Outside (Set.Ioi 0)) /\
    (logPlacement b = .straddling <->
      Not (b.Inside (Set.Ioi 0)) /\ Not (b.Outside (Set.Ioi 0)))) /\
  (forall b : Ball,
    (asinPlacement b = .inside <-> b.Inside (Set.Icc (-1) 1)) /\
    (asinPlacement b = .outside <-> b.Outside (Set.Icc (-1) 1)) /\
    (asinPlacement b = .straddling <->
      Not (b.Inside (Set.Icc (-1) 1)) /\ Not (b.Outside (Set.Icc (-1) 1)))) /\
  (forall (maxDegree : Nat) (b : Ball) (eval : Outcome Ball),
    rootOutcome 0 maxDegree b eval = .err .outsideDomain) /\
  (forall (n maxDegree : Nat) (b : Ball) (eval : Outcome Ball),
    Ne n 0 -> maxDegree < n ->
    rootOutcome n maxDegree b eval =
      .err (.resource (fieldExceeded .exponent maxDegree (.required n)))) /\
  (forall (n maxDegree : Nat) (b : Ball) (eval : Outcome Ball),
    Ne n 0 -> n <= maxDegree ->
    (b.Outside (Set.Ici 0) -> rootOutcome n maxDegree b eval = .err .outsideDomain) /\
    (Not (b.Inside (Set.Ici 0)) -> Not (b.Outside (Set.Ici 0)) ->
      rootOutcome n maxDegree b eval = .state .undecided) /\
    (b.Inside (Set.Ici 0) -> rootOutcome n maxDegree b eval = eval))

/-- NUM-R06 and partial NUM-R07: lower-before-upper endpoint check and
evaluation order of `expPoint`/`expOutcome`, inclusion of `expOutcome`, and
domain dispatch trichotomy for `logOutcome`, `asinOutcome`, and
`complexLogOutcome`. -/
def ExpAndDomainOutcomes : Prop :=
  (forall (maxBits : Nat) (q : Rat) (eval : Outcome Ball),
    |q| <= (maxBits : Rat) -> expPoint maxBits q eval = eval) /\
  (forall (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball),
    (maxBits : Rat) < |b.lo| ->
    expOutcome maxBits b evalLo evalHi =
      .err (.resource (fieldExceeded .integerBits maxBits (amountOf (Int.ceil |b.lo|).toNat)))) /\
  (forall (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball) (lo : Ball),
    |b.lo| <= (maxBits : Rat) -> evalLo = .ok lo -> (maxBits : Rat) < |b.hi| ->
    expOutcome maxBits b evalLo evalHi =
      .err (.resource (fieldExceeded .integerBits maxBits (amountOf (Int.ceil |b.hi|).toNat)))) /\
  (forall (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball),
    |b.lo| <= (maxBits : Rat) -> (forall lo, Ne evalLo (.ok lo)) ->
    expOutcome maxBits b evalLo evalHi = evalLo) /\
  (forall (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball) (lo : Ball),
    |b.lo| <= (maxBits : Rat) -> |b.hi| <= (maxBits : Rat) ->
    evalLo = .ok lo -> (forall hi, Ne evalHi (.ok hi)) ->
    expOutcome maxBits b evalLo evalHi = evalHi) /\
  (forall (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball) (lo hi : Ball),
    |b.lo| <= (maxBits : Rat) -> |b.hi| <= (maxBits : Rat) ->
    evalLo = .ok lo -> evalHi = .ok hi ->
    expOutcome maxBits b evalLo evalHi = Ball.ofBounds lo.lo hi.hi) /\
  (forall (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball) (lo hi r : Ball),
    evalLo = .ok lo -> evalHi = .ok hi ->
    lo.Mem (Real.exp (b.lo : Real)) -> hi.Mem (Real.exp (b.hi : Real)) ->
    expOutcome maxBits b evalLo evalHi = .ok r ->
    forall x : Real, b.Mem x -> r.Mem (Real.exp x)) /\
  (forall (b : Ball) (eval : Outcome Ball),
    (b.Outside (Set.Ioi 0) -> logOutcome b eval = .err .outsideDomain) /\
    (Not (b.Inside (Set.Ioi 0)) -> Not (b.Outside (Set.Ioi 0)) ->
      logOutcome b eval = .state .undecided) /\
    (b.Inside (Set.Ioi 0) -> logOutcome b eval = eval)) /\
  (forall (b : Ball) (eval : Outcome Ball),
    (b.Outside (Set.Icc (-1) 1) -> asinOutcome b eval = .err .outsideDomain) /\
    (Not (b.Inside (Set.Icc (-1) 1)) -> Not (b.Outside (Set.Icc (-1) 1)) ->
      asinOutcome b eval = .state .undecided) /\
    (b.Inside (Set.Icc (-1) 1) -> asinOutcome b eval = eval)) /\
  (forall (A : Type) (r : Rect) (eval : Outcome A),
    (r = Rect.point 0 0 -> complexLogOutcome r eval = .err .outsideDomain) /\
    (r.Mem 0 -> Ne r (Rect.point 0 0) ->
      complexLogOutcome r eval = .state .undecided) /\
    (Not (r.Mem 0) -> complexLogOutcome r eval = eval))

end Kalyx.Statements.Enclosures

end
