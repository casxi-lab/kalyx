module

public import Kalyx.Statements.Binary64Directed.Vectors
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.ConcreteRoundings
import Kalyx.Proofs.Binary64.IntervalWitnesses
import Kalyx.Proofs.Binary64Directed.BitFunctions
import Kalyx.Proofs.Binary64Directed.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Concrete results of directed rounding: proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64Directed.Vectors`, whose type is exactly that statement.

The refinement theorems replace each function of the code by the function of the
specification with the same meaning, and the kernel evaluates the functions on
patterns. The five operations on a provider are not evaluated: the pairs that they
give come from the proofs about concrete roundings, for every provider that meets
`Primitives.Refines`. No lemma here speaks of a function of the code. Mathlib is
imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.Vectors

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed
open Kalyx.Statements.Binary64Directed.Delivery
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.ConcreteRoundings
open Kalyx.Proofs.Binary64.IntervalWitnesses
open Kalyx.Proofs.Binary64Directed.BitFunctions
open Kalyx.Proofs.Binary64Directed.Operations

/-! ## Vectors of a function that the code computes -/

/-- The vectors hold of a run that computes `f` when they hold of `f`. -/
private theorem hold_of {Input Output Expected : Type} {run : Input -> Result Output}
    {read : Output -> Expected} {vectors : List (Prod Input Expected)} (f : Input -> Expected)
    (h : forall w, spec (run w) fun r => read r = f w)
    (hv : forall v, v ∈ vectors -> f v.1 = v.2) : Hold run (fun r e => read r = e) vectors :=
  fun v hm => spec_mono (h v.1) fun _ hr => hr.trans (hv v hm)

/-- A datum other than NaN has one pattern. -/
private theorem pattern_of_data {v w : BitVec 64} (h : ofBits v = ofBits w)
    (hw : isNanBits w = false) : v = w :=
  ofBits_injective_of_ne_nan h fun hc => by
    rw [(isNanBits_iff w).2 hc] at hw
    cases hw

/-- The vectors hold of a run that has the data of `f` when they hold of `f` and no
expected result is NaN. -/
private theorem hold_data {Input : Type} {run : Input -> Result (Prod Datum Datum)}
    {vectors : List (Prod Input (Prod (BitVec 64) (BitVec 64)))}
    (f : Input -> Prod (BitVec 64) (BitVec 64))
    (h : forall w, spec (run w) fun r =>
      (ofBits (bitsOf r.1), ofBits (bitsOf r.2)) = (ofBits (f w).1, ofBits (f w).2))
    (hv : forall v, v ∈ vectors -> f v.1 = v.2)
    (hn : forall v, v ∈ vectors -> isNanBits v.2.1 = false /\ isNanBits v.2.2 = false) :
    Hold run (fun r e => (bitsOf r.1, bitsOf r.2) = e) vectors :=
  fun v hm => spec_mono (h v.1) fun r hr => by
    rw [hv v hm] at hr
    exact Prod.ext (pattern_of_data (congrArg Prod.fst hr) (hn v hm).1)
      (pattern_of_data (congrArg Prod.snd hr) (hn v hm).2)

/-! ## The directed operations of a provider -/

variable {P : Primitives}

/-- The directed sum of finite patterns outside the corner and without overflow. -/
private theorem directedAdd_pattern (hP : P.Refines) {a b s e : BitVec 64}
    (h : binary64.twoSum (ofBits a) (ofBits b) = (ofBits s, ofBits e))
    (ha : isFiniteBits a = true /\ isFiniteBits b = true /\ isNanBits s = false /\
      isNanBits e = false /\ isInfiniteBits s = false /\ isFiniteBits e = true) :
    P.directedAdd a b = (if signBit e then nextDownBits s else s,
      if !signBit e && !isZeroBits e then nextUpBits s else s) := by
  obtain ⟨ha, hb, hs, he, hi, hf⟩ := ha
  have ht := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 a b
  have h1 : P.twoSum a b = (s, e) := Prod.ext
    (pattern_of_data (ht.1.trans (congrArg Prod.fst h)) hs)
    (pattern_of_data (ht.2.1.trans (congrArg Prod.snd h)) he)
  unfold Primitives.directedAdd
  simp only [h1, ha, hb, hi, hf, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]

/-- `1 + 2 ^ (-53)` is a tie that rounds down. -/
private theorem sum_half_ulp (hP : P.Refines) :
    P.directedAdd 0x3ff0000000000000#64 0x3ca0000000000000#64 =
      (0x3ff0000000000000#64, 0x3ff0000000000001#64) := by
  have half := pow_reading (w := 0x3ca0000000000000#64) (k := -53) (by decide)
  exact (directedAdd_pattern hP (twoSum_one half (zpow_pos (by norm_num) _) le_rfl)
    (by decide)).trans (by decide)

/-- `1 + 1` is exact. -/
private theorem sum_one_one (hP : P.Refines) :
    P.directedAdd 0x3ff0000000000000#64 0x3ff0000000000000#64 =
      (0x4000000000000000#64, 0x4000000000000000#64) := by
  have two : (ofBits 0x4000000000000000#64).toReal = some 2 := by
    have h := pow_reading (w := 0x4000000000000000#64) (k := 1) (by decide)
    rwa [zpow_one] at h
  have hmem : binary64.repr ((1 : Real) + 1) := by
    rw [one_add_one_eq_two]
    exact_mod_cast int_mem binary64 2 (by norm_num [binary64])
  have h := errorFreeTransformations.2.2.1 binary64 _ _ 1 1 ofBits_one_toReal ofBits_one_toReal
    hmem
  rw [one_add_one_eq_two] at h
  have hsum : binary64.twoSum (ofBits 0x3ff0000000000000#64) (ofBits 0x3ff0000000000000#64) =
      (ofBits 0x4000000000000000#64, ofBits 0x0000000000000000#64) :=
    Prod.ext (eq_of_toReal h.1 two two_ne_zero) (h.2.2.trans (ofBits_zeroBits false).symm)
  exact (directedAdd_pattern hP hsum (by decide)).trans (by decide)

/-- `(-0) + (-0)` keeps its sign. -/
private theorem sum_negative_zeros (hP : P.Refines) :
    P.directedAdd 0x8000000000000000#64 0x8000000000000000#64 =
      (0x8000000000000000#64, 0x8000000000000000#64) :=
  (directedAdd_pattern hP twoSum_negative_zeros (by decide)).trans (by decide)

private theorem sums_hold (hP : P.Refines) (v) (hv : v ∈ Vectors.sums) :
    P.directedAdd v.1.1 v.1.2 = v.2 := by
  simp only [Vectors.sums, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  . exact (intervalWitnesses.2.2.1 P hP).2.2.2.1
  . exact sum_half_ulp hP
  . exact sum_one_one hP
  . exact sum_negative_zeros hP

private theorem differences_hold (hP : P.Refines) (v) (hv : v ∈ Vectors.differences) :
    P.directedSub v.1.1 v.1.2 = v.2 := by
  simp only [Vectors.differences, List.mem_cons, List.not_mem_nil, or_false] at hv
  subst hv
  unfold Primitives.directedSub
  exact sum_one_one hP

private theorem products_hold (hP : P.Refines) (v) (hv : v ∈ Vectors.products) :
    P.directedMul v.1.1 v.1.2 = v.2 := by
  simp only [Vectors.products, List.mem_cons, List.not_mem_nil, or_false] at hv
  subst hv
  exact (intervalWitnesses.2.2.1 P hP).1.2.2

private theorem quotients_hold (hP : P.Refines) (v) (hv : v ∈ Vectors.quotients) :
    P.directedDiv v.1.1 v.1.2 = v.2 := by
  simp only [Vectors.quotients, List.mem_cons, List.not_mem_nil, or_false] at hv
  subst hv
  exact (intervalWitnesses.2.2.1 P hP).2.1.2.1

private theorem roots_hold (hP : P.Refines) (v) (hv : v ∈ Vectors.roots) :
    P.directedSqrt v.1 = v.2 := by
  simp only [Vectors.roots, List.mem_cons, List.not_mem_nil, or_false] at hv
  subst hv
  exact (intervalWitnesses.2.2.1 P hP).2.1.1

/-- Proves `DirectedVectorWitnesses`. -/
public theorem directedVectorWitnesses : DirectedVectorWitnesses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  . exact hold_of signBit (fun w => signBitRefines (patternOf w)) (by decide)
  . exact hold_of isNanBits (fun w => isNanRefines (patternOf w)) (by decide)
  . exact hold_of isInfiniteBits (fun w => isInfiniteRefines (patternOf w)) (by decide)
  . exact hold_of isFiniteBits (fun w => isFiniteRefines (patternOf w)) (by decide)
  . exact hold_of isZeroBits (fun w => isZeroRefines (patternOf w)) (by decide)
  . exact hold_of negateBits (fun w => negateRefines (patternOf w)) (by decide)
  . exact hold_of (fun w => lessBits w.1 w.2)
      (fun w => lessRefines (patternOf w.1) (patternOf w.2)) (by decide)
  . exact hold_of nextUpBits (fun w => nextUpRefines (patternOf w)) (by decide)
  . exact hold_of nextDownBits (fun w => nextDownRefines (patternOf w)) (by decide)
  . exact hold_of overflowPair (fun w => overflowRefines (patternOf w)) (by decide)
  . exact hold_of (fun w => residualPair w.1 w.2.1 w.2.2)
      (fun w => residualsRefines (patternOf w.1) (patternOf w.2.1) (patternOf w.2.2)) (by decide)
  . intro P hP hadd hsum
    exact hold_data (fun w => P.directedAdd w.1 w.2)
      (fun w => addRefines P hP hadd hsum (patternOf w.1) (patternOf w.2)) (sums_hold hP)
      (by decide)
  . intro P hP hadd hsum
    exact hold_data (fun w => P.directedSub w.1 w.2)
      (fun w => subRefines P hP hadd hsum (patternOf w.1) (patternOf w.2)) (differences_hold hP)
      (by decide)
  . intro P hP hmul hfma
    exact hold_data (fun w => P.directedMul w.1 w.2)
      (fun w => mulRefines P hP hmul hfma (patternOf w.1) (patternOf w.2)) (products_hold hP)
      (by decide)
  . intro P hP hdiv hfma
    exact hold_data (fun w => P.directedDiv w.1 w.2)
      (fun w => divRefines P hP hdiv hfma (patternOf w.1) (patternOf w.2)) (quotients_hold hP)
      (by decide)
  . intro P hP hsqrt hfma
    exact hold_data P.directedSqrt (fun w => sqrtRefines P hP hsqrt hfma (patternOf w))
      (roots_hold hP) (by decide)

end Kalyx.Proofs.Binary64Directed.Vectors
