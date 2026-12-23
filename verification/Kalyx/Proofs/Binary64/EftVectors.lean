module

public import Kalyx.Statements.Binary64.EftVectors
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.ConcreteRoundings
import Kalyx.Proofs.Binary64.BitsRefinement
import Kalyx.Proofs.Binary64.EftRefinement
import Mathlib.Util.CountHeartbeats

/-!
# Concrete results of the extracted scalar code: proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64.EftVectors`, whose type is exactly that statement.

The refinement theorems replace each function of the code by the function of the
specification with the same meaning. The kernel evaluates the functions on
patterns; the transformations on the data of the operands come from
`Kalyx.Proofs.Binary64.ConcreteRoundings`. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64.EftVectors

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Statements.Binary64.EftCode
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.ConcreteRoundings
open Kalyx.Proofs.Binary64.BitsRefinement
open Kalyx.Proofs.Binary64.EftRefinement

/-- The vectors hold of a run that computes `f` when they hold of `f`. -/
private theorem hold_of {Input Output Expected : Type} {run : Input -> Result Output}
    {read : Output -> Expected} {vectors : List (Prod Input Expected)} (f : Input -> Expected)
    (h : forall w, spec (run w) fun r => read r = f w)
    (hv : forall v, v ∈ vectors -> f v.1 = v.2) : EftVectors.Hold run read vectors :=
  fun v hm => spec_mono (h v.1) fun _ hr => hr.trans (hv v hm)

/-- Two results with the data of two patterns that are not NaN have these patterns. -/
private theorem patterns_of_data {r : Prod Datum Datum} {s e : BitVec 64}
    (h : (datumOf r.1, datumOf r.2) = (ofBits s, ofBits e))
    (hs : isNanBits s = false) (he : isNanBits e = false) : (bitsOf r.1, bitsOf r.2) = (s, e) := by
  have number : forall {w : BitVec 64}, isNanBits w = false -> Ne (ofBits w) .nan := by
    intro w hw hc
    rw [(isNanBits_iff w).2 hc] at hw
    cases hw
  have h1 := ofBits_injective_of_ne_nan (congrArg Prod.fst h) (number hs)
  have h2 := ofBits_injective_of_ne_nan (congrArg Prod.snd h) (number he)
  exact Prod.ext h1 h2

/-- Proves `EftVectorWitnesses`. -/
public theorem eftVectorWitnesses : EftVectorWitnesses := by
  have bit := fun w : BitVec 64 => bitOperationsRefine.2.1 (patternOf w)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  . exact hold_of id (fun w => bitOperationsRefine.1 (UScalar.mk w)) (by decide)
  . exact hold_of id (fun w => (bit w).1) (by decide)
  . exact hold_of classifyBits (fun w => (bit w).2.1) (by decide)
  . exact hold_of signBit (fun w => (bit w).2.2.1) (by decide)
  . exact hold_of isNanBits (fun w => (bit w).2.2.2.1) (by decide)
  . exact hold_of isInfiniteBits (fun w => (bit w).2.2.2.2.1) (by decide)
  . exact hold_of isFiniteBits (fun w => (bit w).2.2.2.2.2.1) (by decide)
  . exact hold_of isZeroBits (fun w => (bit w).2.2.2.2.2.2.1) (by decide)
  . exact hold_of negateBits (fun w => (bit w).2.2.2.2.2.2.2.1) (by decide)
  . exact hold_of absBits (fun w => (bit w).2.2.2.2.2.2.2.2) (by decide)
  . exact hold_of nextUpBits (fun w => (neighboursRefine (patternOf w)).1) (by decide)
  . exact hold_of nextDownBits (fun w => (neighboursRefine (patternOf w)).2) (by decide)
  . exact hold_of (fun w => lessBits w.1 w.2)
      (fun w => (comparisonsRefine (patternOf w.1) (patternOf w.2)).1) (by decide)
  . exact hold_of (fun w => lessOrEqualBits w.1 w.2)
      (fun w => (comparisonsRefine (patternOf w.1) (patternOf w.2)).2.1) (by decide)
  . exact hold_of (fun w => equalBits w.1 w.2)
      (fun w => (comparisonsRefine (patternOf w.1) (patternOf w.2)).2.2) (by decide)
  . exact hold_of (fun w => identicalBits w.1 w.2)
      (fun w => bitOperationsRefine.2.2 (patternOf w.1) (patternOf w.2)) (by decide)
  . intro P hP hadd hsub v hv
    refine spec_mono (twoSumRefines P hP hadd hsub (patternOf v.1.1) (patternOf v.1.2))
      fun r hr => ?_
    have hv : v ∈ EftVectors.twoSum := hv
    simp only [EftVectors.twoSum, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    . have half := pow_reading (w := 0x3ca0000000000000#64) (k := -53) (by decide)
      exact patterns_of_data (hr.trans (twoSum_one half (by positivity) le_rfl)) (by decide)
        (by decide)
    . have small : (2 : Real) ^ (-1074 : Int) <= (2 : Real) ^ (-53 : Int) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact patterns_of_data (hr.trans (twoSum_one least_reading
        (zpow_pos (by norm_num) _) small)) (by decide) (by decide)
    . exact patterns_of_data (hr.trans twoSum_negative_zeros) (by decide) (by decide)
  . intro P hP hmul hfma v hv
    refine spec_mono (twoProductRefines P hP hmul hfma (patternOf v.1.1) (patternOf v.1.2))
      fun r hr => ?_
    have hv : v ∈ EftVectors.twoProduct := hv
    simp only [EftVectors.twoProduct, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    exact patterns_of_data (hr.trans twoProduct_subnormal_error) (by decide) (by decide)

end Kalyx.Proofs.Binary64.EftVectors
