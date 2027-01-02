module

public import Kalyx.Statements.Binary64DoubleDouble.Premises
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.ConcreteRoundings
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.PatternReadings
import Mathlib.Util.CountHeartbeats

/-!
# The premises of double-double numbers: proof

The theorem for the registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Premises`, whose type is exactly that
statement.

The witness returns, for every operand, the results of a provider that meets
`Primitives.Refines`. Each wrong arithmetic function is refuted in a lemma of its own,
at one choice of operands, where the datum that its premise prescribes differs from the
one that it returns. A `text` that panics does not return, so it does not meet its
premise. No function of the code is named here. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Premises

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64DoubleDouble
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.ConcreteRoundings
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.PatternReadings

/-! ## Functions that meet the premises -/

/-- The premises hold together of functions that return the results of a provider. -/
private theorem premises_witness :
    exists (P : Primitives) (add mul : Datum -> Datum -> Result Datum)
      (fma : Datum -> Datum -> Datum -> Result Datum)
      (twoSum twoProduct : Datum -> Datum -> Result (Prod Datum Datum))
      (text : Str -> Result String),
    P.Refines /\ Delivers2 add P.add /\ Delivers2 mul P.mul /\ Delivers3 fma P.fma /\
      ComputesTwoSum twoSum /\ ComputesTwoProduct twoProduct /\ Returns text := by
  obtain ⟨P, hP⟩ := primitiveRefinementBoundary.1
  have hr := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2
  exact ⟨P, fun a b => ok (patternOf (P.add (bitsOf a) (bitsOf b))),
    fun a b => ok (patternOf (P.mul (bitsOf a) (bitsOf b))),
    fun a b c => ok (patternOf (P.fma (bitsOf a) (bitsOf b) (bitsOf c))),
    fun a b => ok (patternOf (P.twoSum (bitsOf a) (bitsOf b)).1,
      patternOf (P.twoSum (bitsOf a) (bitsOf b)).2),
    fun a b => ok (patternOf (P.twoProduct (bitsOf a) (bitsOf b)).1,
      patternOf (P.twoProduct (bitsOf a) (bitsOf b)).2), fun _ => ok "", hP,
    fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl,
    fun _ _ _ => (spec_ok _).2 rfl,
    fun a b => (spec_ok _).2 (Prod.ext (hr (bitsOf a) (bitsOf b)).1
      (hr (bitsOf a) (bitsOf b)).2.1),
    fun a b => (spec_ok _).2 (Prod.ext (hr (bitsOf a) (bitsOf b)).2.2.1
      (hr (bitsOf a) (bitsOf b)).2.2.2), fun _ => (spec_ok _).2 trivial⟩

/-- The value of the code with the pattern `w` has the datum of `w`. -/
private theorem datumOf_patternOf (w : BitVec 64) : datumOf (patternOf w) = ofBits w := rfl

/-! ## The first operand as the result -/

/-- Data with different values are different. -/
private theorem ne_of_values {a b : Fp binary64} {x y : Real} (ha : a.toReal = some x)
    (hb : b.toReal = some y) (h : Ne x y) : Ne a b := by
  rintro rfl
  exact h (Option.some.inj (ha.symm.trans hb))

/-- A small natural number is representable. -/
private theorem nat_mem {n : Nat} (h : n <= 4) : binary64.repr (n : Real) := by
  have := int_mem binary64 n (by rw [abs_of_nonneg (by omega)]; norm_num [binary64]; omega)
  exact_mod_cast this

/-- What the premise on two operands says of the function that returns the first. -/
private theorem first_of_two {g : BitVec 64 -> BitVec 64 -> BitVec 64}
    (h : Delivers2 (fun a _ => ok a) g) (v w : BitVec 64) : ofBits v = ofBits (g v w) := by
  have hr := (spec_ok _).1 (h (patternOf v) (patternOf w))
  exact hr

/-- `1` is not the sum of `1` and `1`. -/
private theorem first_is_no_sum {P : Primitives} (hP : P.Refines) :
    Not (Delivers2 (fun a _ => ok a) P.add) := fun h => by
  have hs := add_toReal binary64 .nearestEven ofBits_one_toReal ofBits_one_toReal
    (by exact_mod_cast nat_mem (n := 2) (by decide))
  exact ne_of_values ofBits_one_toReal hs (by norm_num) ((first_of_two h _ _).trans (hP.1 _ _))

/-- `2` is not the product of `2` and `2`. -/
private theorem first_is_no_product {P : Primitives} (hP : P.Refines) :
    Not (Delivers2 (fun a _ => ok a) P.mul) := fun h => by
  have h2 := pow_reading (w := 0x4000000000000000#64) (k := 1) (by decide)
  rw [zpow_one] at h2
  have hs := mul_toReal binary64 .nearestEven h2 h2
    (by exact_mod_cast nat_mem (n := 4) (by decide))
  exact ne_of_values h2 hs (by norm_num) ((first_of_two h _ _).trans (hP.2.2.1 _ _))

/-- `1` is not `1 * 1 + 1`. -/
private theorem first_is_no_fma {P : Primitives} (hP : P.Refines) :
    Not (Delivers3 (fun a _ _ => ok a) P.fma) := fun h => by
  have hs := fma_toReal binary64 .nearestEven ofBits_one_toReal ofBits_one_toReal
    ofBits_one_toReal (by exact_mod_cast nat_mem (n := 2) (by decide))
  have hr : forall u v w : BitVec 64, ofBits u = ofBits (P.fma u v w) := fun u v w => by
    have hu := (spec_ok _).1 (h (patternOf u) (patternOf v) (patternOf w))
    exact hu
  exact ne_of_values ofBits_one_toReal hs (by norm_num)
    ((hr _ _ _).trans (hP.2.2.2.2.2 _ _ _))

/-! ## Two roundings as the fused operation -/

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
    refine spec_bind (hmul (patternOf v) (patternOf v)) fun p hp => ?_
    refine spec_mono (hadd p (patternOf w)) fun r hr => ?_
    have hp : ofBits (bitsOf p) = ofBits (P.mul v v) := hp
    rw [hr, hP.1, hp, hP.2.2.1]
    rfl
  obtain ⟨r, h1, h2⟩ := spec_exists
    (spec_and hsplit (h (patternOf v) (patternOf v) (patternOf w)))
  exact h1.symm.trans (h2.trans (hP.2.2.2.2.2 _ _ _))

/-- At `1 + 2 ^ (-52)` and `-(1 + 2 ^ (-51))` two roundings give another datum than
one. -/
private theorem split_is_no_fma {P : Primitives} (hP : P.Refines)
    (add mul : Datum -> Datum -> Result Datum) (hadd : Delivers2 add P.add)
    (hmul : Delivers2 mul P.mul) :
    Not (Delivers3 (fun a b c => mul a b >>= fun p => add p c) P.fma) :=
  fun h => split_fma (split_data hP hadd hmul h _ _)

/-! ## Zero as the error -/

/-- `+0` is not the datum of another pattern. -/
private theorem zero_data {w : BitVec 64} (h : ofBits (zeroBits false) = ofBits w) :
    zeroBits false = w :=
  ofBits_injective_of_ne_nan h (by rw [<- h, ofBits_zeroBits]; simp)

/-- The error of the sum of `1` and `2 ^ (-53)` is not zero. -/
private theorem zero_is_no_sum_error {P : Primitives} :
    Not (ComputesTwoSum fun a b =>
      ok (patternOf (P.add (bitsOf a) (bitsOf b)), patternOf (zeroBits false))) := fun h => by
  have hr : forall v w : BitVec 64,
      ofBits (zeroBits false) = (binary64.twoSum (ofBits v) (ofBits w)).2 := fun v w => by
    have hv := (spec_ok _).1 (h (patternOf v) (patternOf w))
    simp only [datumOf_patternOf] at hv
    exact congrArg Prod.snd hv
  have half := pow_reading (w := 0x3ca0000000000000#64) (k := -53) (by decide)
  have he := hr 0x3ff0000000000000#64 0x3ca0000000000000#64
  rw [twoSum_one half (zpow_pos (by norm_num) _) le_rfl] at he
  exact absurd (zero_data (w := 0x3ca0000000000000#64) he) (by decide)

/-- The error of the product of `(1 + 2 ^ (-52)) * 2 ^ (-500)` and
`(1 + 2 ^ (-52)) * 2 ^ (-469)` is not zero. -/
private theorem zero_is_no_product_error {P : Primitives} :
    Not (ComputesTwoProduct fun a b =>
      ok (patternOf (P.mul (bitsOf a) (bitsOf b)), patternOf (zeroBits false))) := fun h => by
  have hr : forall v w : BitVec 64,
      ofBits (zeroBits false) = (binary64.twoProduct (ofBits v) (ofBits w)).2 := fun v w => by
    have hv := (spec_ok _).1 (h (patternOf v) (patternOf w))
    simp only [datumOf_patternOf] at hv
    exact congrArg Prod.snd hv
  have he := hr 0x20b0000000000001#64 0x22a0000000000001#64
  rw [twoProduct_subnormal_error] at he
  exact absurd (zero_data (w := 0x0000000000000002#64) he) (by decide)

/-! ## The statement -/

/-- Proves `DoubleDoublePremisesSatisfiable`. -/
public theorem doubleDoublePremisesSatisfiable : DoubleDoublePremisesSatisfiable :=
  ⟨premises_witness, fun _ hP => ⟨first_is_no_sum hP, first_is_no_product hP,
    first_is_no_fma hP, split_is_no_fma hP, zero_is_no_sum_error, zero_is_no_product_error⟩,
    fun h => (spec_fail _).1 (h (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty _)))⟩

end Kalyx.Proofs.Binary64DoubleDouble.Premises
