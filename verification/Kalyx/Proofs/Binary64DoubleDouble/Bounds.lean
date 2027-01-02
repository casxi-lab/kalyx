module

public import Kalyx.Statements.Binary64DoubleDouble.Bounds
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.TwoSumExact
import Kalyx.Proofs.Binary64DoubleDouble.BitFunctions
import Kalyx.Proofs.Binary64DoubleDouble.Construction
import Kalyx.Proofs.Binary64DoubleDouble.Operations
import Kalyx.Proofs.Binary64DoubleDoubleMath.AddBound
import Kalyx.Proofs.Binary64DoubleDoubleMath.MulBound
import Mathlib.Util.CountHeartbeats

/-!
# Double-double numbers, invariant and error bounds: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Bounds`, whose type is exactly that
statement.

The refinement theorems say that the code computes the algorithms of the specification,
so what is proved of these holds of the code: the invariant in `DoubleDoubleNormalization`
of `Kalyx.Statements.Binary64`, and the error bounds and the results on the domains in
`Kalyx.Proofs.Binary64DoubleDoubleMath`. Only the two clauses of
`DoubleDoubleCodeConstruction` walk through the code again, because on finite parts a
constructor does not reach `text`, on which these clauses have no premise. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Bounds

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64DoubleDouble
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.DoubleDouble
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.TwoSumExact
open Kalyx.Proofs.Binary64DoubleDouble.BitFunctions
open Kalyx.Proofs.Binary64DoubleDouble.Construction
open Kalyx.Proofs.Binary64DoubleDouble.Operations
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddBound
open Kalyx.Proofs.Binary64DoubleDoubleMath.MulBound

/-! ## The invariant -/

/-- The number that `ddFromBinary64` gives satisfies the invariant. -/
private theorem ddFromBinary64_standard {w : BitVec 64} {d : DoubleDoubleBits}
    (h : ddFromBinary64 w = .ok d) : exists z : DD, d.Standard z := by
  have hf : isFiniteBits w = true := by
    by_contra hc
    rw [ddFromBinary64, ite_eq_right hc] at h
    cases h
  obtain ⟨e, z, he, -, -, hz, -⟩ := doubleDoubleNormalization.2.2.2.2.1 w hf
  rw [h] at he
  cases he
  exact ⟨z, hz⟩

/-- The number that `ddFromParts` gives satisfies the invariant. -/
private theorem ddFromParts_standard {P : Primitives} (hP : P.Refines) {v w : BitVec 64}
    {d : DoubleDoubleBits} (h : P.ddFromParts v w = .ok (some d)) :
    exists z : DD, d.Standard z := by
  have hf : (isFiniteBits v && isFiniteBits w) = true := by
    by_contra hc
    rw [Primitives.ddFromParts, ite_eq_right hc] at h
    cases h
  rw [Bool.and_eq_true] at hf
  obtain ⟨x, hx⟩ := reading_of_finite hf.1
  obtain ⟨y, hy⟩ := reading_of_finite hf.2
  obtain ⟨z, hz, -⟩ := ((doubleDoubleNormalization.2.2.2.2.2.2 P hP (twoSum_exact binary64)).1
    v w x y hx hy).1 d h
  exact ⟨z, hz⟩

/-- The number with which a constructor answers is that of the specification. -/
private theorem number_of_answers {A B : Type} {read : A -> B} {v : A}
    {s : Except ScalarFault B} (h : Answers read (.Ok v) s) : s = .ok (read v) := by
  cases s with
  | ok w => exact congrArg Except.ok (show read v = w from h).symm
  | error k => exact False.elim h

/-- A function of the code that computes an operation whose results satisfy the invariant
gives numbers that satisfy it. -/
private theorem standard_of_computes {f : Stored -> Stored -> Result (Option Stored)}
    {g : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits} (h : Computes f g)
    (hg : forall a b r : DoubleDoubleBits, g a b = some r -> exists z : DD, r.Standard z)
    (a b : Stored) : spec (f a b) fun r => forall d : Stored, r = some d -> IsStandard d :=
  spec_mono (h a b) fun _ hr _ hd =>
    hg _ _ _ (hr.symm.trans (congrArg (Option.map patternsOf) hd))

/-- Proves `DoubleDoubleCodeNormalized`. -/
public theorem doubleDoubleCodeNormalized : DoubleDoubleCodeNormalized := by
  intro P hP hadd hmul hfma hsum hprod ht
  have hg := (doubleDoubleNormalization.2.2.2.2.2.2 P hP (twoSum_exact binary64)).2
  refine ⟨fun a => ?_, fun h l => ?_, ?_, ?_, ?_, fun a z hz => ?_⟩
  . refine spec_mono (fromBinary64Refines ht a) fun r hr d hd => ?_
    rw [hd] at hr
    exact ddFromBinary64_standard (number_of_answers hr)
  . refine spec_mono (fromPartsRefines P hP hsum ht h l) fun r hr d hd => ?_
    rw [hd] at hr
    exact ddFromParts_standard hP
      (number_of_answers (read := Option.map patternsOf) (v := some d) hr)
  . exact standard_of_computes (addRefines P hP hadd hsum) fun a b r h => hg a b r (.inl h)
  . exact standard_of_computes (subtractRefines P hP hadd hsum) fun a b r h =>
      hg a b r (.inr (.inl h))
  . exact standard_of_computes (multiplyRefines P hP hadd hmul hfma hsum hprod)
      fun a b r h => hg a b r (.inr (.inr h))
  . refine spec_mono (doubleDoubleNegateRefines a) fun d hd => ?_
    rw [hd]
    exact doubleDoubleNormalization.2.2.2.2.2.1 _ _ hz

/-! ## The constructors -/

/-- `from_binary64` keeps a finite datum and its value. -/
public theorem from_binary64_exact (a : Datum) (x : Real) (hx : (datumOf a).toReal = some x) :
    spec (binary64.double_double.DoubleDouble.from_binary64 a) fun r =>
      exists (d : Stored) (z : DD), r = .Ok d /\ (patternsOf d).Standard z /\
        z.value = x /\ patternsOf d = DoubleDoubleBits.mk (bitsOf a) (zeroBits false) := by
  have hz : bitsOf binary64.double_double.ZERO = zeroBits false := by
    unfold binary64.double_double.ZERO
    rfl
  have hp : patternsOf { hi := a, lo := binary64.double_double.ZERO } =
      DoubleDoubleBits.mk (bitsOf a) (zeroBits false) :=
    congrArg (DoubleDoubleBits.mk (bitsOf a)) hz
  unfold binary64.double_double.DoubleDouble.from_binary64
  refine spec_bind (isFiniteRefines a) fun b hb => spec_branch hb (fun _ => ?_) (fun h => ?_)
  . refine (spec_ok _).2 ⟨_, DD.mk x 0, rfl, ?_, add_zero x, hp⟩
    rw [hp]
    exact standard_single hx
  . rw [finite_of_reading hx] at h
    cases h

/-- A result of TwoSum passes the check `finite` exactly when its datum is a real. -/
private theorem finite_iff {w : BitVec 64} {a : Fp binary64} (h : ofBits w = a) :
    isFiniteBits w = true <-> Not (a.toReal = none) := by
  rw [isFiniteBits_iff, h]
  exact Option.isSome_iff_ne_none

/-- `from_parts` of finite parts gives a number of exactly their sum, or `None` where a
result of TwoSum is not finite, which does not happen on the domain of an addition. -/
public theorem from_parts_exact (hsum : DeliversTwoSum) (h l : Datum) (x y : Real)
    (hx : (datumOf h).toReal = some x) (hy : (datumOf l).toReal = some y) :
    spec (binary64.double_double.DoubleDouble.from_parts h l) fun r =>
      exists o : Option Stored, r = .Ok o /\
        (o = none <->
          (binary64.twoSum (datumOf h) (datumOf l)).1.toReal = none \/
            (binary64.twoSum (datumOf h) (datumOf l)).2.toReal = none) /\
        (forall d : Stored, o = some d ->
          exists z : DD, (patternsOf d).Standard z /\ z.value = x + y) /\
        (|x| + |y| <= (2 : Real) ^ (1022 : Int) -> o.isSome = true) := by
  -- No provider is named here, and any one serves.
  obtain ⟨P, hP⟩ := primitiveRefinementBoundary.1
  have hr := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 (bitsOf h) (bitsOf l)
  have hn := (doubleDoubleNormalization.2.2.2.2.2.2 P hP (twoSum_exact binary64)).1
    (bitsOf h) (bitsOf l) x y hx hy
  have he : P.ddFromParts (bitsOf h) (bitsOf l) =
      .ok (P.ddNormalize (bitsOf h) (bitsOf l)) := by
    rw [Primitives.ddFromParts, finite_of_reading hx, finite_of_reading hy, Bool.and_self,
      ite_eq_left rfl]
  simp only [he, Except.ok.injEq] at hn
  unfold binary64.double_double.DoubleDouble.from_parts
  refine spec_bind (isFiniteRefines h) fun b hb => spec_branch hb (fun _ => ?_) (fun hc => ?_)
  . refine spec_bind (isFiniteRefines l) fun c hc => spec_branch hc (fun _ => ?_) (fun hc => ?_)
    . refine spec_bind (normalizeRefines P hP hsum h l) fun o ho =>
        (spec_ok _).2 ⟨o, rfl, ?_, fun d hd => ?_, fun hb => ?_⟩
      . rw [<- Option.map_eq_none_iff (f := patternsOf), ho, hn.2.1, finite_iff hr.1,
          finite_iff hr.2.1, not_and_or, not_not, not_not]
        rfl
      . exact hn.1 _ (ho.symm.trans (congrArg (Option.map patternsOf) hd))
      . obtain ⟨d, hd⟩ := hn.2.2 hb
        rw [<- Option.isSome_map (f := patternsOf), ho, hd]
        rfl
    . rw [finite_of_reading hy] at hc
      cases hc
  . rw [finite_of_reading hx] at hc
    cases hc

/-- Proves `DoubleDoubleCodeConstruction`. -/
public theorem doubleDoubleCodeConstruction : DoubleDoubleCodeConstruction :=
  And.intro from_binary64_exact from_parts_exact

/-! ## The error bounds -/

/-- Proves `DoubleDoubleCodeAddBound`. -/
public theorem doubleDoubleCodeAddBound : DoubleDoubleCodeAddBound := fun P hP hadd hsum =>
  ⟨P.ddAdd, addRefines P hP hadd hsum, ddAdd_bound hP⟩

/-- Proves `DoubleDoubleCodeSubBound`. -/
public theorem doubleDoubleCodeSubBound : DoubleDoubleCodeSubBound := fun P hP hadd hsum =>
  ⟨P.ddSub, subtractRefines P hP hadd hsum, ddSub_bound hP⟩

/-- Proves `DoubleDoubleCodeMulBound`. -/
public theorem doubleDoubleCodeMulBound : DoubleDoubleCodeMulBound :=
  fun P hP hadd hmul hfma hsum hprod =>
    ⟨P.ddMul, multiplyRefines P hP hadd hmul hfma hsum hprod, ddMul_bound hP⟩

end Kalyx.Proofs.Binary64DoubleDouble.Bounds
