module

public import Kalyx.Statements.Binary64Interval.Inclusion
import Kalyx.Proofs.Binary64.ExtendedIntervals
import Kalyx.Proofs.Binary64.Interval
import Kalyx.Proofs.Binary64.IntervalBits
import Kalyx.Proofs.Binary64.TwoSumExact
import Kalyx.Proofs.Binary64Interval.Endpoints
import Kalyx.Proofs.Binary64Interval.Operations
import Kalyx.Proofs.Binary64Interval.Outcomes
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, inclusion and exact endpoints: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.Inclusion`, whose type is exactly that statement.

No function of the code is unfolded here. The refinement theorems give each result
the data of the operation on patterns, and `IntervalRepresentation`,
`IntervalInclusion` and `IntervalEndpoints` say what that operation returns. What is
left is the step from the data to the claim about a stored result, which the lemmas
below take for any result of the types of the code, and the outcome without a
decision, of which `IntervalInclusion` does not speak: it comes from the zero test of
the divisor and from `ExtendedIntervalOperations`. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Inclusion

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Interval
open Kalyx.Proofs.Binary64.ExtendedIntervals
open Kalyx.Proofs.Binary64.IntervalBits (intervalRepresentation intervalInclusion)
open Kalyx.Proofs.Binary64.TwoSumExact
open Kalyx.Proofs.Binary64Interval.Endpoints
open Kalyx.Proofs.Binary64Interval.Operations
open Kalyx.Proofs.Binary64Interval.Outcomes

/-! ## From the data of a result to the result -/

/-- A stored interval with the data of a valid one that encloses `z` does so too. -/
private theorem holds_of_data {K : Stored} {L : IntervalBits} {z : Real} (h : SameData K L)
    (hL : L.isValid = true) (hz : L.Contains z) : Holds K z := by
  unfold Holds
  rw [stored_eq h hL]
  exact And.intro hL hz

/-- The endpoints of a stored interval read as those of its data. -/
private theorem reads_of_data {K : Stored} {L : IntervalBits} {Z : XInterval} (h : SameData K L)
    (hZ : L.Denotes Z) : Reads K Z :=
  And.intro ((congrArg Fp.toEReal h.1).trans hZ.1) ((congrArg Fp.toEReal h.2).trans hZ.2)

/-- The three ways in which an outcome of the code settles one of the specification. -/
private theorem settles_cases {A : Type} {same : Stored -> A -> Prop}
    {r : core.result.Result Outcome Failure} {o : IntervalOutcome A} (h : Settles same r o) :
    (exists (K : Stored) (L : A), r = .Ok (.Value K) /\ o = .value L /\ same K L) \/
      (r = .Ok .Undecided /\ o = .undecided) \/
      exists (e : Failure) (k : ScalarFault), r = .Err e /\ o = .fault k /\ Reports k e := by
  cases r with
  | Err e =>
    cases o with
    | fault k => exact Or.inr (Or.inr ⟨e, k, rfl, rfl, h⟩)
    | _ => exact absurd h id
  | Ok v =>
    cases v with
    | Value K =>
      cases o with
      | value L => exact Or.inl ⟨K, L, rfl, rfl, h⟩
      | _ => exact absurd h id
    | Undecided =>
      cases o with
      | undecided => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | _ => exact absurd h id

/-- What a quotient shows follows from what its outcome on patterns shows. -/
private theorem quotient_shows {J : Stored} {y z : Real} {r : core.result.Result Outcome Failure}
    {o : IntervalOutcome IntervalBits} (h : Settles SameData r o)
    (hvalue : forall L : IntervalBits, o = .value L ->
      L.isValid = true /\ Ne y 0 /\ L.Contains z)
    (hundecided : o = .undecided -> (intervalOf J).Contains 0)
    (hfault : forall k : ScalarFault, o = .fault k -> k = .divisionByZero /\ y = 0) :
    QuotientShows J y z r := by
  rcases settles_cases h with ⟨K, L, rfl, ho, hK⟩ | ⟨rfl, ho⟩ | ⟨e, k, rfl, ho, he⟩
  . have h1 := hvalue L ho
    exact And.intro h1.2.1 (holds_of_data hK h1.1 h1.2.2)
  . exact hundecided ho
  . have h1 := hfault k ho
    exact And.intro (h1.1 ▸ he) h1.2

/-- What a square root shows follows from what its outcome on patterns shows. -/
private theorem root_shows {I : Stored} {x : Real} {r : core.result.Result Outcome Failure}
    {o : IntervalOutcome IntervalBits} (h : Settles SameData r o)
    (hvalue : forall L : IntervalBits, o = .value L ->
      L.isValid = true /\ 0 <= x /\ L.Contains (Real.sqrt x))
    (hundecided : o = .undecided -> exists z : Real, (intervalOf I).Contains z /\ z < 0)
    (hfault : forall k : ScalarFault, o = .fault k -> k = .outsideDomain /\ x < 0) :
    RootShows I x r := by
  rcases settles_cases h with ⟨K, L, rfl, ho, hK⟩ | ⟨rfl, ho⟩ | ⟨e, k, rfl, ho, he⟩
  . have h1 := hvalue L ho
    exact And.intro h1.2.1 (holds_of_data hK h1.1 h1.2.2)
  . exact hundecided ho
  . have h1 := hfault k ho
    exact And.intro (h1.1 ▸ he) h1.2

/-- An outcome on patterns that agrees with one on extended endpoints passes this on to
the outcome of the code. -/
private theorem settles_reads {r : core.result.Result Outcome Failure}
    {o : IntervalOutcome IntervalBits} {o' : IntervalOutcome XInterval}
    (h : Settles SameData r o) (ha : o.Agrees IntervalBits.Denotes o') : Settles Reads r o' := by
  rcases settles_cases h with ⟨K, L, rfl, rfl, hK⟩ | ⟨rfl, rfl⟩ | ⟨e, k, rfl, rfl, he⟩
  . cases o' with
    | value Z => exact reads_of_data hK ha
    | undecided => exact absurd ha id
    | fault l => exact absurd ha id
  . cases o' with
    | value Z => exact absurd ha id
    | undecided => exact trivial
    | fault l => exact absurd ha id
  . cases o' with
    | value Z => exact absurd ha id
    | undecided => exact absurd ha id
    | fault l =>
      have hk : k = l := ha
      exact hk ▸ he

/-! ## Outcomes without a decision -/

/-- A quotient on patterns is undecided only where the zero test of the divisor is. -/
private theorem zero_test_undecided {P : Primitives} {I J : IntervalBits}
    (h : P.intervalRecip J = .undecided \/ P.intervalDiv I J = .undecided) :
    intervalIsZero J = .undecided () := by
  unfold Primitives.intervalRecip Primitives.intervalDiv at h
  cases hz : intervalIsZero J with
  | zero => simp only [hz, reduceCtorEq, or_self] at h
  | nonzero => simp only [hz, reduceCtorEq, or_self] at h
  | undecided _ => rfl

/-- A valid interval whose zero test is undecided encloses zero. -/
private theorem contains_zero {J : IntervalBits} (hJ : J.isValid = true)
    (h : intervalIsZero J = .undecided ()) : J.Contains 0 := by
  obtain ⟨Y, hY, hV⟩ := ((intervalRepresentation.1 J).1.1 hJ).1
  have h1 := (Kalyx.Proofs.Binary64.IntervalBits.intervalEndpoints.1 J Y hJ hY).2
  exact ⟨Y, hY, ((isZero_valid hV).2.2.1 (h1.symm.trans h)).1⟩

/-- A valid operand whose square root is undecided encloses a negative real. -/
private theorem contains_negative {P : Primitives} (hP : P.Refines) {I : IntervalBits}
    (hI : I.isValid = true) (h : P.intervalSqrt I = .undecided) :
    exists z : Real, I.Contains z /\ z < 0 := by
  obtain ⟨X, hX, hV⟩ := ((intervalRepresentation.1 I).1.1 hI).1
  have h1 := (Kalyx.Proofs.Binary64.IntervalBits.intervalEndpoints.2 P hP I I X X hI hI
    hX hX).2.2.2.1
  rw [h] at h1
  cases ho : XInterval.sqrt binary64 (Format.directed binary64) X with
  | value Z => rw [ho] at h1; exact absurd h1 id
  | fault k => rw [ho] at h1; exact absurd h1 id
  | undecided =>
    have h2 := Kalyx.Proofs.Binary64.Interval.extendedIntervalOperations.2.2.2.2.2.2.2.2.1
      binary64 (Format.directed binary64) X hV
    obtain ⟨z, hz, h0⟩ := (h2.2.1.1 ho).1
    exact ⟨z, ⟨X, hX, hz⟩, h0⟩

/-! ## The statements -/

/-- Proves `IntervalCodeInclusion`. -/
public theorem intervalCodeInclusion : IntervalCodeInclusion := by
  intro P hP hd ht I J x y hI hJ hx hy
  have hv := intervalRepresentation.2.2.2.2.2 P hP _ _ hI hJ
  have hc := intervalInclusion.2 P hP _ _ x y hI hJ hx hy
  have hT := twoSum_exact binary64
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  . refine spec_mono (intervalNegateRefines I) fun K hK => ?_
    unfold Holds
    rw [hK]
    exact And.intro (intervalRepresentation.2.2.2.2.1 _ hI) (intervalInclusion.1 _ x hI hx).1
  . exact spec_mono (intervalAddRefines P hd.1 I J) fun K hK =>
      holds_of_data hK (hv.1 hT).1 (hc.1 hT).1
  . exact spec_mono (intervalSubtractRefines P hd.2.1 I J) fun K hK =>
      holds_of_data hK (hv.1 hT).2 (hc.1 hT).2
  . exact spec_mono (intervalMultiplyRefines P hd.2.2.1 I J) fun K hK =>
      holds_of_data hK hv.2.1 hc.2.1
  . exact spec_mono (intervalReciprocalRefines P hd.2.2.2.1 ht J) fun r hr => quotient_shows hr
      (fun L hL => And.intro (hv.2.2.1 L hL) (hc.2.2.1 L hL))
      (fun hu => contains_zero hJ (zero_test_undecided (I := intervalOf I) (Or.inl hu)))
      (fun k hk => hc.2.2.2.2.2.1 k (Or.inl hk))
  . exact spec_mono (intervalDivideRefines P hd.2.2.2.1 ht I J) fun r hr => quotient_shows hr
      (fun L hL => And.intro (hv.2.2.2.1 L hL) (hc.2.2.2.1 L hL))
      (fun hu => contains_zero hJ (zero_test_undecided (Or.inr hu)))
      (fun k hk => hc.2.2.2.2.2.1 k (Or.inr hk))
  . exact spec_mono (intervalSqrtRefines P hd.2.2.2.2 ht I) fun r hr => root_shows hr
      (fun L hL => And.intro (hv.2.2.2.2 L hL) (hc.2.2.2.2.1 L hL))
      (contains_negative hP hI)
      hc.2.2.2.2.2.2

/-- Proves `IntervalCodeEndpoints`. -/
public theorem intervalCodeEndpoints : IntervalCodeEndpoints := by
  intro P hP hd ht I J X Y hI hJ hX hY
  have h1 := Kalyx.Proofs.Binary64.IntervalBits.intervalEndpoints.1 _ X hI hX
  have h := Kalyx.Proofs.Binary64.IntervalBits.intervalEndpoints.2 P hP _ _ X Y hI hJ hX hY
  have hs := h.2.2.2.2 (twoSum_exact binary64)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  . refine spec_mono (intervalNegateRefines I) fun K hK => ?_
    unfold Reads
    rw [hK]
    exact h1.1
  . exact spec_mono (intervalIsZeroRefines I) fun r hr => hr.trans h1.2
  . exact spec_mono (intervalMultiplyRefines P hd.2.2.1 I J) fun K hK => reads_of_data hK h.1
  . exact spec_mono (intervalReciprocalRefines P hd.2.2.2.1 ht J) fun r hr =>
      settles_reads hr h.2.1
  . exact spec_mono (intervalDivideRefines P hd.2.2.2.1 ht I J) fun r hr =>
      settles_reads hr h.2.2.1
  . exact spec_mono (intervalSqrtRefines P hd.2.2.2.2 ht I) fun r hr =>
      settles_reads hr h.2.2.2.1
  . exact spec_mono (intervalAddRefines P hd.1 I J) fun K hK => And.intro
      (fun hc => (congrArg Fp.toEReal hK.1).trans (hs.1 hc))
      (fun hc => (congrArg Fp.toEReal hK.2).trans (hs.2.1 hc))
  . exact spec_mono (intervalSubtractRefines P hd.2.1 I J) fun K hK => And.intro
      (fun hc => (congrArg Fp.toEReal hK.1).trans (hs.2.2.1 hc))
      (fun hc => (congrArg Fp.toEReal hK.2).trans (hs.2.2.2 hc))

end Kalyx.Proofs.Binary64Interval.Inclusion
