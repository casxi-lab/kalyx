module

public import Kalyx.Statements.Binary64Interval.Premises
import Kalyx.Proofs.Binary64.Directed
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.IntervalWitnesses
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.TwoSumExact
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, their premises: proofs

The theorem for the registered statement of
`Kalyx.Statements.Binary64Interval.Premises`, whose type is exactly that statement.

The witness returns, for every operand, the results of a provider that meets
`Primitives.Refines`. Each wrong directed function is refuted at one choice of operands:
the ends of the directed result there, which come from the theorems about the
specification, are not those of the wrong function. A `text` that panics does not
return, so it does not meet its premise. No function of the code is named here. Mathlib
is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Premises

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed.Delivery
open Kalyx.Statements.Binary64Interval
open Kalyx.Proofs.Binary64.Directed
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.IntervalWitnesses
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.TwoSumExact

/-! ## Functions that meet the premises -/

/-- The premises hold together of functions that return the results of a provider. -/
private theorem premises_witness :
    exists (P : Primitives) (add sub mul div : Datum -> Datum -> Result (Prod Datum Datum))
      (sqrt : Datum -> Result (Prod Datum Datum)) (text : Str -> Result String),
    P.Refines /\ DeliversPair2 bitsOf add P.directedAdd /\
      DeliversPair2 bitsOf sub P.directedSub /\ DeliversPair2 bitsOf mul P.directedMul /\
      DeliversPair2 bitsOf div P.directedDiv /\ DeliversPair1 bitsOf sqrt P.directedSqrt /\
      Returns text := by
  obtain ⟨P, hP⟩ := primitiveRefinementBoundary.1
  let pair := fun r : Prod (BitVec 64) (BitVec 64) => (patternOf r.1, patternOf r.2)
  exact ⟨P, fun a b => ok (pair (P.directedAdd (bitsOf a) (bitsOf b))),
    fun a b => ok (pair (P.directedSub (bitsOf a) (bitsOf b))),
    fun a b => ok (pair (P.directedMul (bitsOf a) (bitsOf b))),
    fun a b => ok (pair (P.directedDiv (bitsOf a) (bitsOf b))),
    fun a => ok (pair (P.directedSqrt (bitsOf a))), fun _ => ok "", hP,
    fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl,
    fun _ _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 trivial⟩

/-! ## Rounding to nearest at both ends -/

/-- A function with one result at both ends does not deliver a pair whose ends encode
different data. -/
private theorem equal_ends_rejected {f : BitVec 64 -> BitVec 64 -> BitVec 64}
    {g : BitVec 64 -> BitVec 64 -> Prod (BitVec 64) (BitVec 64)} {v w : BitVec 64}
    (hg : Ne (ofBits (g v w).1) (ofBits (g v w).2)) :
    Not (DeliversPair2 bitsOf (nearestTwice f) g) := by
  intro h
  have hr := (spec_ok _).1 (h (patternOf v) (patternOf w))
  have h1 : ofBits (f v w) = ofBits (g v w).1 := congrArg Prod.fst hr
  have h2 : ofBits (f v w) = ofBits (g v w).2 := congrArg Prod.snd hr
  exact hg (h1.symm.trans h2)

/-- A sum of operands of magnitude at most `1` is outside the one-step corner. -/
private theorem no_corner {P : Primitives} (hP : P.Refines) {a b : BitVec 64} {x y : Real}
    (ha : (ofBits a).toReal = some x) (hb : (ofBits b).toReal = some y) (hx : |x| <= 1)
    (hy : |y| <= 1) : P.sumCorner a b = false := by
  refine (directedPairs P hP).2.2.2.2.2.2 a b x y ha hb ?_
  have h := two_zpow_le_two_zpow (show (1 : Int) <= 1022 by norm_num)
  rw [zpow_one] at h
  exact (add_le_add hx hy).trans (by rwa [one_add_one_eq_two])

/-- The ends of the directed sum of `1` and `2 ^ (-53)` are `1` and
`1 + 2 ^ (-52)`. -/
private theorem sum_ends_differ {P : Primitives} (hP : P.Refines) :
    Ne (ofBits (P.directedAdd 0x3ff0000000000000#64 0x3ca0000000000000#64).1)
      (ofBits (P.directedAdd 0x3ff0000000000000#64 0x3ca0000000000000#64).2) := by
  have h1 := ofBits_one_toReal
  have h2 := pow_reading (w := 0x3ca0000000000000#64) (k := -53) (by decide)
  have hpos : (0 : Real) < (2 : Real) ^ (-53 : Int) := zpow_pos (by norm_num) _
  have hne : Ne (1 + (2 : Real) ^ (-53 : Int)) 0 := (add_pos one_pos hpos).ne'
  have hc := no_corner hP h1 h2 (by rw [abs_one]) (by rw [abs_of_pos hpos]; norm_num)
  have hd := ((directedPairs P hP).2.2.2.1 (twoSum_exact binary64) _ _ hc).1 fun x y hx hy => by
    rw [<- Option.some.inj (h1.symm.trans hx), <- Option.some.inj (h2.symm.trans hy)]
    exact hne
  have hr := intervalWitnesses.1
  rw [hd.1, hd.2, add_eq_round binary64 .down h1 h2 hne, add_eq_round binary64 .up h1 h2 hne]
  intro h
  have h3 := Option.some.inj (hr.1.symm.trans ((congrArg Fp.toReal h).trans hr.2.1))
  have h4 : (0 : Real) < (2 : Real) ^ (-52 : Int) := zpow_pos (by norm_num) _
  linarith

/-- The ends of the directed product of `1 - 2 ^ (-53)` and `2 ^ (-1074)` are `+0` and
`2 ^ (-1074)`. -/
private theorem product_ends_differ {P : Primitives} (hP : P.Refines) :
    Ne (ofBits (P.directedMul 0x3fefffffffffffff#64 0x0000000000000001#64).1)
      (ofBits (P.directedMul 0x3fefffffffffffff#64 0x0000000000000001#64).2) := by
  rw [(intervalWitnesses.2.2.1 P hP).1.2.2]
  intro h
  have h1 := zero_reading.symm.trans ((congrArg Fp.toReal h).trans least_reading)
  have h2 : (0 : Real) < (2 : Real) ^ (-1074 : Int) := zpow_pos (by norm_num) _
  exact h2.ne (Option.some.inj h1)

/-! ## The first operand at both ends -/

/-- The function that returns its first operand twice does not deliver a pair whose
first end has another value. -/
private theorem first_operand_rejected {g : BitVec 64 -> BitVec 64 -> Prod (BitVec 64) (BitVec 64)}
    {v w : BitVec 64} {x y : Real} (hv : (ofBits v).toReal = some x)
    (hg : (ofBits (g v w).1).toReal = some y) (hxy : Ne x y) :
    Not (DeliversPair2 bitsOf (fun a _ => ok (a, a)) g) := by
  intro h
  have hr := (spec_ok _).1 (h (patternOf v) (patternOf w))
  have h1 : ofBits v = ofBits (g v w).1 := congrArg Prod.fst hr
  exact hxy (Option.some.inj (hv.symm.trans ((congrArg Fp.toReal h1).trans hg)))

/-- `first_operand_rejected` for a function of one operand. -/
private theorem operand_rejected {g : BitVec 64 -> Prod (BitVec 64) (BitVec 64)} {v : BitVec 64}
    {x y : Real} (hv : (ofBits v).toReal = some x) (hg : (ofBits (g v).1).toReal = some y)
    (hxy : Ne x y) : Not (DeliversPair1 bitsOf (fun a => ok (a, a)) g) := by
  intro h
  have hr := (spec_ok _).1 (h (patternOf v))
  have h1 : ofBits v = ofBits (g v).1 := congrArg Prod.fst hr
  exact hxy (Option.some.inj (hv.symm.trans ((congrArg Fp.toReal h1).trans hg)))

/-- A small natural number is representable. -/
private theorem nat_mem {n : Nat} (h : n <= 4) : binary64.repr (n : Real) := by
  have := int_mem binary64 n (by rw [abs_of_nonneg (by omega)]; norm_num [binary64]; omega)
  exact_mod_cast this

/-- The patterns of `2` and `4`. -/
private theorem two_four_readings :
    (ofBits 0x4000000000000000#64).toReal = some 2 /\
      (ofBits 0x4010000000000000#64).toReal = some 4 := by
  have h2 := pow_reading (w := 0x4000000000000000#64) (k := 1) (by decide)
  have h4 := pow_reading (w := 0x4010000000000000#64) (k := 2) (by decide)
  rw [zpow_one] at h2
  rw [show (2 : Real) ^ (2 : Int) = 4 by norm_num] at h4
  exact And.intro h2 h4

/-- The directed sum of `1` and `1` is `2`. -/
private theorem one_add_one {P : Primitives} (hP : P.Refines) :
    (ofBits (P.directedAdd 0x3ff0000000000000#64 0x3ff0000000000000#64).1).toReal =
      some (1 + 1) := by
  have h1 := ofBits_one_toReal
  have hc := no_corner hP h1 h1 (by rw [abs_one]) (by rw [abs_one])
  rw [(((directedPairs P hP).2.2.2.1 (twoSum_exact binary64) _ _ hc).1 fun x y hx hy => by
    rw [<- Option.some.inj (h1.symm.trans hx), <- Option.some.inj (h1.symm.trans hy)]
    norm_num).1]
  refine add_toReal binary64 .down h1 h1 ?_
  rw [one_add_one_eq_two]
  exact_mod_cast nat_mem (n := 2) (by decide)

/-- The directed difference of `1` and `1` is `0`. -/
private theorem one_sub_one {P : Primitives} (hP : P.Refines) :
    (ofBits (P.directedSub 0x3ff0000000000000#64 0x3ff0000000000000#64).1).toReal =
      some (1 - 1) := by
  have h1 := ofBits_one_toReal
  have hc := no_corner hP h1 (neg_reading h1 rfl) (by rw [abs_one]) (by rw [abs_neg, abs_one])
  rw [(((directedPairs P hP).2.2.2.2.1 (twoSum_exact binary64) _ _ hc).2 1 1 h1 h1
    (sub_self 1)).1]
  refine sub_toReal binary64 .nearestEven h1 h1 ?_
  rw [sub_self]
  exact zero_mem binary64

/-- The directed product of `2` and `2` is `4`. -/
private theorem two_mul_two {P : Primitives} (hP : P.Refines) :
    (ofBits (P.directedMul 0x4000000000000000#64 0x4000000000000000#64).1).toReal =
      some (2 * 2) := by
  have h2 := two_four_readings.1
  rw [((directedPairs P hP).1 _ _).1]
  refine mul_toReal binary64 .down h2 h2 ?_
  rw [show (2 : Real) * 2 = 4 by norm_num]
  exact_mod_cast nat_mem (n := 4) (by decide)

/-- The directed quotient of `4` by `2` is `2`. -/
private theorem four_div_two {P : Primitives} (hP : P.Refines) :
    (ofBits (P.directedDiv 0x4010000000000000#64 0x4000000000000000#64).1).toReal =
      some (4 / 2) := by
  have h := two_four_readings
  rw [((directedPairs P hP).2.1 _ _ (by decide)).1]
  refine div_toReal binary64 .down h.2 h.1 two_ne_zero ?_
  rw [show (4 : Real) / 2 = 2 by norm_num]
  exact_mod_cast nat_mem (n := 2) (by decide)

/-- The directed square root of `4` is `2`. -/
private theorem sqrt_four {P : Primitives} (hP : P.Refines) :
    (ofBits (P.directedSqrt 0x4010000000000000#64).1).toReal = some 2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [((directedPairs P hP).2.2.1 _ (by decide)).1, <- h]
  refine sqrt_toReal binary64 .down two_four_readings.2 four_pos ?_
  rw [h]
  exact_mod_cast nat_mem (n := 2) (by decide)

/-! ## The statement -/

/-- Proves `IntervalPremisesSatisfiable`. -/
public theorem intervalPremisesSatisfiable : IntervalPremisesSatisfiable := by
  refine ⟨premises_witness, fun P hP => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  . exact equal_ends_rejected (sum_ends_differ hP)
  . exact equal_ends_rejected (product_ends_differ hP)
  . exact first_operand_rejected ofBits_one_toReal (one_add_one hP) (by norm_num)
  . exact first_operand_rejected ofBits_one_toReal (one_sub_one hP) (by norm_num)
  . exact first_operand_rejected two_four_readings.1 (two_mul_two hP) (by norm_num)
  . exact first_operand_rejected two_four_readings.2 (four_div_two hP) (by norm_num)
  . exact operand_rejected two_four_readings.2 (sqrt_four hP) (by norm_num)
  . exact (spec_fail _).1 (h (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty _)))

end Kalyx.Proofs.Binary64Interval.Premises
