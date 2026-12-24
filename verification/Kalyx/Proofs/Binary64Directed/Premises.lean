module

public import Kalyx.Statements.Binary64Directed.Premises
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.ConcreteRoundings
import Mathlib.Util.CountHeartbeats

/-!
# The premises of directed rounding: proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64Directed.Premises`, whose type is exactly that statement.

The functions that meet the premises return the patterns of a provider that meets
`Primitives.Refines`. A function that misses a premise is refuted at the operands
that the statement names: the value that the premise requires there differs from
the value that the function returns. No lemma here speaks of a function of the
code. Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.Premises

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.ConcreteRoundings

/-! ## Values -/

/-- A small natural number is representable. -/
private theorem nat_mem {n : Nat} (h : n <= 4) : binary64.repr (n : Real) := by
  have := int_mem binary64 n (by rw [abs_of_nonneg (by omega)]; norm_num [binary64]; omega)
  exact_mod_cast this

/-- Data with different values are different. -/
private theorem ne_of_values {a b : Fp binary64} {x y : Real} (ha : a.toReal = some x)
    (hb : b.toReal = some y) (h : Ne x y) : Ne a b := by
  rintro rfl
  exact h (Option.some.inj (ha.symm.trans hb))

private theorem two_reading : (ofBits 0x4000000000000000#64).toReal = some 2 := by
  have h := pow_reading (w := 0x4000000000000000#64) (k := 1) (by decide)
  rwa [zpow_one] at h

private theorem four_reading : (ofBits 0x4010000000000000#64).toReal = some 4 := by
  have h := pow_reading (w := 0x4010000000000000#64) (k := 2) (by decide)
  rwa [show (2 : Real) ^ (2 : Int) = 4 by norm_num] at h

/-- The value of the code with the pattern `w` has the datum of `w`. -/
private theorem datumOf_patternOf (w : BitVec 64) : datumOf (patternOf w) = ofBits w := rfl

/-! ## Functions that meet the premises -/

/-- The sum and the error of `P.twoSum` have the data of `Format.twoSum`. -/
private theorem twoSum_data {P : Primitives} (hP : P.Refines) (v w : BitVec 64) :
    (ofBits (P.twoSum v w).1, ofBits (P.twoSum v w).2) = binary64.twoSum (ofBits v) (ofBits w) :=
  have h := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 v w
  Prod.ext h.1 h.2.1

/-! ## Functions that miss one -/

/-- What the premise on two operands says of the function that returns the first. -/
private theorem first_of_two {g : BitVec 64 -> BitVec 64 -> BitVec 64}
    (h : Delivers2 (fun a _ => ok a) g) (v w : BitVec 64) : ofBits v = ofBits (g v w) := by
  have hr := (spec_ok _).1 (h (patternOf v) (patternOf w))
  exact hr

private theorem first_is_no_sum {P : Primitives} (hP : P.Refines) :
    Not (Delivers2 (fun a _ => ok a) P.add) := fun h => by
  have hs := add_toReal binary64 .nearestEven ofBits_one_toReal ofBits_one_toReal
    (by exact_mod_cast nat_mem (n := 2) (by decide))
  exact ne_of_values ofBits_one_toReal hs (by norm_num) ((first_of_two h _ _).trans (hP.1 _ _))

private theorem first_is_no_product {P : Primitives} (hP : P.Refines) :
    Not (Delivers2 (fun a _ => ok a) P.mul) := fun h => by
  have hs := mul_toReal binary64 .nearestEven two_reading two_reading
    (by exact_mod_cast nat_mem (n := 4) (by decide))
  exact ne_of_values two_reading hs (by norm_num) ((first_of_two h _ _).trans (hP.2.2.1 _ _))

private theorem first_is_no_quotient {P : Primitives} (hP : P.Refines) :
    Not (Delivers2 (fun a _ => ok a) P.div) := fun h => by
  have hs := div_toReal binary64 .nearestEven four_reading two_reading two_ne_zero
    (by rw [show (4 : Real) / 2 = (2 : Nat) by norm_num]; exact nat_mem (by decide))
  exact ne_of_values four_reading hs (by norm_num) ((first_of_two h _ _).trans (hP.2.2.2.1 _ _))

private theorem first_is_no_root {P : Primitives} (hP : P.Refines) :
    Not (Delivers1 (fun a => ok a) P.sqrt) := fun h => by
  have h2 : Real.sqrt 4 = (2 : Nat) := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hs := sqrt_toReal binary64 .nearestEven four_reading (by norm_num)
    (by rw [h2]; exact nat_mem (by decide))
  have hr : forall v : BitVec 64, ofBits v = ofBits (P.sqrt v) := fun v => by
    have hv := (spec_ok _).1 (h (patternOf v))
    exact hv
  exact ne_of_values four_reading hs (by rw [h2]; norm_num) ((hr _).trans (hP.2.2.2.2.1 _))

private theorem first_is_no_fma {P : Primitives} (hP : P.Refines) :
    Not (Delivers3 (fun a _ _ => ok a) P.fma) := fun h => by
  have hs := fma_toReal binary64 .nearestEven ofBits_one_toReal ofBits_one_toReal
    ofBits_one_toReal (by exact_mod_cast nat_mem (n := 2) (by decide))
  have hr : forall u v w : BitVec 64, ofBits u = ofBits (P.fma u v w) := fun u v w => by
    have hu := (spec_ok _).1 (h (patternOf u) (patternOf v) (patternOf w))
    exact hu
  exact ne_of_values ofBits_one_toReal hs (by norm_num)
    ((hr _ _ _).trans (hP.2.2.2.2.2 _ _ _))

/-- What the premise on the fused operation says of a product followed by a sum. -/
private theorem split_data {P : Primitives} (hP : P.Refines)
    {add mul : Datum -> Datum -> Result Datum} (hadd : Delivers2 add P.add)
    (hmul : Delivers2 mul P.mul)
    (h : Delivers3 (fun a b c => mul a b >>= fun p => add p c) P.fma) (v w : BitVec 64) :
    binary64.add .nearestEven (binary64.mul .nearestEven (ofBits v) (ofBits v)) (ofBits w) =
      binary64.fma .nearestEven (ofBits v) (ofBits v) (ofBits w) := by
  have hsplit : spec (mul (patternOf v) (patternOf v) >>= fun p => add p (patternOf w)) fun r =>
      datumOf r = binary64.add .nearestEven
        (binary64.mul .nearestEven (ofBits v) (ofBits v)) (ofBits w) := by
    rw [bind_tc_eq]
    apply spec_bind (hmul (patternOf v) (patternOf v))
    intro p hp
    refine spec_mono (hadd p (patternOf w)) fun r hr => ?_
    have hp : ofBits (bitsOf p) = ofBits (P.mul v v) := hp
    rw [hr, hP.1, hp, hP.2.2.1]
    rfl
  obtain ⟨r, h1, h2⟩ := spec_exists
    (spec_and hsplit (h (patternOf v) (patternOf v) (patternOf w)))
  exact h1.symm.trans (h2.trans (hP.2.2.2.2.2 _ _ _))

private theorem split_is_no_fma {P : Primitives} (hP : P.Refines)
    (add mul : Datum -> Datum -> Result Datum) (hadd : Delivers2 add P.add)
    (hmul : Delivers2 mul P.mul) :
    Not (Delivers3 (fun a b c => mul a b >>= fun p => add p c) P.fma) :=
  fun h => split_fma (split_data hP hadd hmul h _ _)

private theorem zero_is_no_error {P : Primitives} :
    Not (ComputesTwoSum fun a b =>
      ok (patternOf (P.add (bitsOf a) (bitsOf b)), patternOf (zeroBits false))) := fun h => by
  have hr : forall v w : BitVec 64,
      ofBits (zeroBits false) = (binary64.twoSum (ofBits v) (ofBits w)).2 := fun v w => by
    have hv := (spec_ok _).1 (h (patternOf v) (patternOf w))
    simp only [datumOf_patternOf] at hv
    exact congrArg Prod.snd hv
  have half := pow_reading (w := 0x3ca0000000000000#64) (k := -53) (by decide)
  have hne : Ne (0 : Real) ((2 : Real) ^ (-53 : Int)) := (zpow_pos (by norm_num) _).ne
  refine ne_of_values zero_reading half hne
    ((hr 0x3ff0000000000000#64 0x3ca0000000000000#64).trans ?_)
  rw [twoSum_one half (zpow_pos (by norm_num) _) le_rfl]

/-- Proves `DirectedPremisesSatisfiable`. -/
public theorem directedPremisesSatisfiable : DirectedPremisesSatisfiable := by
  constructor
  . obtain ⟨P, hP⟩ := primitiveRefinementBoundary.1
    exact ⟨P, fun a b => ok (patternOf (P.add (bitsOf a) (bitsOf b))),
      fun a b => ok (patternOf (P.mul (bitsOf a) (bitsOf b))),
      fun a b => ok (patternOf (P.div (bitsOf a) (bitsOf b))),
      fun a => ok (patternOf (P.sqrt (bitsOf a))),
      fun a b c => ok (patternOf (P.fma (bitsOf a) (bitsOf b) (bitsOf c))),
      fun a b => ok (patternOf (P.twoSum (bitsOf a) (bitsOf b)).1,
        patternOf (P.twoSum (bitsOf a) (bitsOf b)).2), hP,
      fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl,
      fun _ _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 rfl,
      fun _ _ _ => (spec_ok _).2 rfl,
      fun a b => (spec_ok _).2 (twoSum_data hP (bitsOf a) (bitsOf b))⟩
  . intro P hP
    exact ⟨first_is_no_sum hP, first_is_no_product hP, first_is_no_quotient hP,
      first_is_no_root hP, first_is_no_fma hP, split_is_no_fma hP, zero_is_no_error⟩

end Kalyx.Proofs.Binary64Directed.Premises
