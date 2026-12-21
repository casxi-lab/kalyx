module

public import Kalyx.Statements.Binary64.Eft
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: proofs for primitives and error-free transformations

Proves `PrimitiveRefinementBoundary` and `ErrorFreeTransformations` of
`Kalyx.Statements.Binary64.Eft`.
-/

namespace Kalyx.Proofs.Binary64.Eft

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits

/-! ## Concrete pattern readings for primitive fault rejection -/

private theorem ofBits_one_toReal : (ofBits 0x3ff0000000000000#64).toReal = some 1 := by
  rw [ofBits_toReal _ (by decide)]
  have e1 : expField 0x3ff0000000000000#64 = 1023 := by decide
  have e2 : fracField 0x3ff0000000000000#64 = 0 := by decide
  have e3 : signBit 0x3ff0000000000000#64 = false := by decide
  rw [e1, e2, e3]
  norm_num [fieldValue]

private theorem ofBits_two_pow_neg53_toReal :
    (ofBits 0x3ca0000000000000#64).toReal = some ((2 : Real) ^ (-53 : Int)) := by
  rw [ofBits_toReal _ (by decide)]
  have e1 : expField 0x3ca0000000000000#64 = 970 := by decide
  have e2 : fracField 0x3ca0000000000000#64 = 0 := by decide
  have e3 : signBit 0x3ca0000000000000#64 = false := by decide
  rw [e1, e2, e3]
  norm_num [fieldValue]

private theorem ofBits_two_pow_53_toReal :
    (ofBits 0x4340000000000000#64).toReal = some ((2 : Real) ^ 53) := by
  rw [ofBits_toReal _ (by decide)]
  have e1 : expField 0x4340000000000000#64 = 1076 := by decide
  have e2 : fracField 0x4340000000000000#64 = 0 := by decide
  have e3 : signBit 0x4340000000000000#64 = false := by decide
  rw [e1, e2, e3]
  norm_num [fieldValue]

private theorem ofBits_infBits (s : Bool) : ofBits (infBits s) = .inf s := by
  cases s
  . exact (ofBits_inf_iff _ false).2 (by decide)
  . exact (ofBits_inf_iff _ true).2 (by decide)

private theorem ofBits_zeroBits (s : Bool) : ofBits (zeroBits s) = .zero s := by
  cases s
  . exact (ofBits_zero_iff _ false).2 (by decide)
  . exact (ofBits_zero_iff _ true).2 (by decide)

/-! ## Primitive refinement boundary -/

/-- Proves `PrimitiveRefinementBoundary`. -/
public theorem primitiveRefinementBoundary : PrimitiveRefinementBoundary := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . let enc := Function.surjInv ofBits_surjective
    have h := Function.surjInv_eq ofBits_surjective
    exact Exists.intro
      (Primitives.mk
        (fun a b => enc (binary64.add .nearestEven (ofBits a) (ofBits b)))
        (fun a b => enc (binary64.sub .nearestEven (ofBits a) (ofBits b)))
        (fun a b => enc (binary64.mul .nearestEven (ofBits a) (ofBits b)))
        (fun a b => enc (binary64.div .nearestEven (ofBits a) (ofBits b)))
        (fun a => enc (binary64.sqrt .nearestEven (ofBits a)))
        (fun a b c => enc (binary64.fma .nearestEven (ofBits a) (ofBits b) (ofBits c))))
      (And.intro (fun _ _ => h _) (And.intro (fun _ _ => h _) (And.intro (fun _ _ => h _)
        (And.intro (fun _ _ => h _) (And.intro (fun _ => h _) (fun _ _ _ => h _))))))
  . intro h
    have h1 := ofBits_one_toReal
    have h2 : binary64.repr ((1 : Real) + 1) := by
      have := int_mem binary64 2 (by norm_num [binary64])
      rw [one_add_one_eq_two]
      exact_mod_cast this
    have := congrArg Fp.toReal (h.1 0x3ff0000000000000#64 0x3ff0000000000000#64)
    simp only at this
    rw [h1, add_toReal binary64 .nearestEven h1 h1 h2] at this
    norm_num at this
  . intro P hP
    have hadd1 : P.add 0x3ff0000000000000#64 0x3ca0000000000000#64 = 0x3ff0000000000000#64 := by
      have hne_nan : Ne (ofBits 0x3ff0000000000000#64) .nan := by
        rw [Ne, ofBits_nan_iff]; decide
      apply ofBits_injective_of_ne_nan _ hne_nan
      rw [hP.1]
      have hpos : (0 : Real) < 1 + (2 : Real) ^ (-53 : Int) := by positivity
      have h2 : (2 : Real) <= binary64.maxFinite := by
        have := le_maxFinite binary64 (int_mem binary64 2 (by norm_num [binary64]))
        exact_mod_cast this
      have hlt_thr : 1 + (2 : Real) ^ (-53 : Int) < binary64.threshold := by
        have hmt := maxFinite_lt_threshold binary64
        have hs : (2 : Real) ^ (-53 : Int) < 1 := by norm_num
        linarith
      have hgt_mthr : -binary64.threshold < 1 + (2 : Real) ^ (-53 : Int) := by
        have hmp := maxFinite_pos binary64
        have hmt := maxFinite_lt_threshold binary64
        linarith
      rw [add_eq_round binary64 .nearestEven ofBits_one_toReal ofBits_two_pow_neg53_toReal hpos.ne']
      have hrr : (binary64.round .nearestEven (1 + (2 : Real) ^ (-53 : Int))).toReal = some 1 := by
        simp only [Format.round]
        rw [ite_eq_right hpos.ne', ite_eq_right (not_le.2 hlt_thr),
          ite_eq_right (not_le.2 hgt_mthr), nearest_one_add_half_ulp]
        exact ofValue_toReal binary64 (one_mem binary64) _
      exact eq_of_toReal hrr ofBits_one_toReal one_ne_zero
    have hadd2 : P.add 0x4340000000000000#64 0x3ff0000000000000#64 = 0x4340000000000000#64 := by
      have hne_nan : Ne (ofBits 0x4340000000000000#64) .nan := by
        rw [Ne, ofBits_nan_iff]; decide
      apply ofBits_injective_of_ne_nan _ hne_nan
      rw [hP.1]
      have hpos : (0 : Real) < (2 : Real) ^ 53 + 1 := by positivity
      have h53_mem : binary64.repr ((2 : Real) ^ 53) := by
        refine (mem_repr_iff binary64).2 (Exists.intro (2 ^ 52) (Exists.intro 1
          (And.intro (by norm_num [binary64]) (And.intro (by norm_num [Format.qmin, binary64])
            (And.intro (by norm_num [Format.qmax, binary64]) (by norm_num))))))
      have h54_mem : binary64.repr ((2 : Real) ^ 54) := by
        refine (mem_repr_iff binary64).2 (Exists.intro (2 ^ 52) (Exists.intro 2
          (And.intro (by norm_num [binary64]) (And.intro (by norm_num [Format.qmin, binary64])
            (And.intro (by norm_num [Format.qmax, binary64]) (by norm_num))))))
      have h54_le : (2 : Real) ^ 54 <= binary64.maxFinite := le_maxFinite binary64 h54_mem
      have hlt_thr : (2 : Real) ^ 53 + 1 < binary64.threshold := by
        have hmt := maxFinite_lt_threshold binary64
        linarith [show (2 : Real) ^ 53 + 1 < (2 : Real) ^ 54 by norm_num]
      have hgt_mthr : -binary64.threshold < (2 : Real) ^ 53 + 1 := by
        have hmp := maxFinite_pos binary64
        have hmt := maxFinite_lt_threshold binary64
        linarith
      rw [add_eq_round binary64 .nearestEven ofBits_two_pow_53_toReal ofBits_one_toReal hpos.ne']
      have hrr : (binary64.round .nearestEven ((2 : Real) ^ 53 + 1)).toReal =
          some ((2 : Real) ^ 53) := by
        simp only [Format.round]
        rw [ite_eq_right hpos.ne', ite_eq_right (not_le.2 hlt_thr),
          ite_eq_right (not_le.2 hgt_mthr), nearest_two_pow_53_add_one]
        exact ofValue_toReal binary64 h53_mem _
      exact eq_of_toReal hrr ofBits_two_pow_53_toReal (by positivity)
    have hinf_zero : forall s t : Bool,
        ofBits (P.mul (infBits s) (zeroBits t)) = .nan /\
          Ne (ofBits (P.mul (infBits s) (zeroBits t))) (.inf false) /\
          Ne (ofBits (P.mul (infBits s) (zeroBits t))) (.inf true) := by
      intro s t
      have hnan : ofBits (P.mul (infBits s) (zeroBits t)) = .nan := by
        rw [hP.2.2.1, ofBits_infBits, ofBits_zeroBits]
        simp [Format.mul, Exact.mul, Fp.exact, Format.deliver]
      rw [hnan]
      exact And.intro rfl (And.intro (by simp) (by simp))
    have hz_add : P.add (zeroBits false) (zeroBits true) = zeroBits false := by
      have hne_nan : Ne (ofBits (zeroBits false)) .nan := by
        rw [ofBits_zeroBits]; simp
      apply ofBits_injective_of_ne_nan _ hne_nan
      rw [hP.1, ofBits_zeroBits, ofBits_zeroBits]
      simp [Format.add, Exact.add, Exact.zeroSign, Fp.exact, Format.deliver]
    refine And.intro hadd1 (And.intro (by rw [hadd1]; decide)
      (And.intro hadd2 (And.intro (by rw [hadd2]; decide)
      (And.intro hinf_zero
      (And.intro hz_add (And.intro (by rw [hz_add]; decide) ?_))))))
    intro a b
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . unfold Primitives.twoSum Format.twoSum
      exact hP.1 a b
    . unfold Primitives.twoSum Format.twoSum
      simp only [hP.1, hP.2.1]
    . unfold Primitives.twoProduct Format.twoProduct
      exact hP.2.2.1 a b
    . unfold Primitives.twoProduct Format.twoProduct
      simp only [hP.2.2.1, hP.2.2.2.2.2, ofBits_neg]

/-! ## Error-free transformations -/

private theorem twoSum_of_representable (F : Format) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (h : F.repr (x + y)) :
    (F.twoSum a b).1.toReal = some (x + y) /\
      (F.twoSum a b).2.toReal = some 0 /\
      (F.twoSum a b).2 = .zero false := by
  have hx := toReal_mem ha
  have hy := toReal_mem hb
  have hs : (F.add .nearestEven a b).toReal = some (x + y) := add_toReal F _ ha hb h
  have hbb : (F.sub .nearestEven (F.add .nearestEven a b) a).toReal = some y := by
    have := sub_toReal F .nearestEven hs ha (by simpa using hy)
    simpa using this
  have hsb : (F.sub .nearestEven (F.add .nearestEven a b)
      (F.sub .nearestEven (F.add .nearestEven a b) a)).toReal = some x := by
    have := sub_toReal F .nearestEven hs hbb (by simpa using hx)
    simpa using this
  have h1 : (F.sub .nearestEven a (F.sub .nearestEven (F.add .nearestEven a b)
      (F.sub .nearestEven (F.add .nearestEven a b) a))).toReal = some 0 := by
    have := sub_toReal F .nearestEven ha hsb (by simpa using zero_mem F)
    simpa using this
  have h2 : (F.sub .nearestEven b (F.sub .nearestEven (F.add .nearestEven a b) a)).toReal =
      some 0 := by
    have := sub_toReal F .nearestEven hb hbb (by simpa using zero_mem F)
    simpa using this
  have ht := add_toReal F .nearestEven h1 h2 (by simpa using zero_mem F)
  have hA : exists u, F.sub .nearestEven a (F.sub .nearestEven (F.add .nearestEven a b)
      (F.sub .nearestEven (F.add .nearestEven a b) a)) = .zero u /\ (Ne x 0 -> u = false) := by
    by_cases hx0 : x = 0
    . match zero_of_toReal h1 with
      | Exists.intro u hu => exact Exists.intro u (And.intro hu (fun hc => absurd hx0 hc))
    . rw [<- eq_of_toReal ha hsb hx0, sub_self_nearest F a ha]
      exact Exists.intro false (And.intro rfl (fun _ => rfl))
  have hB : exists v, F.sub .nearestEven b (F.sub .nearestEven (F.add .nearestEven a b) a) =
      .zero v /\ (Ne y 0 -> v = false) := by
    by_cases hy0 : y = 0
    . match zero_of_toReal h2 with
      | Exists.intro v hv => exact Exists.intro v (And.intro hv (fun hc => absurd hy0 hc))
    . rw [<- eq_of_toReal hb hbb hy0, sub_self_nearest F b hb]
      exact Exists.intro false (And.intro rfl (fun _ => rfl))
  have hpos : (F.twoSum a b).2 = .zero false := by
    match hA, hB with
    | Exists.intro u (And.intro hu hu0), Exists.intro v (And.intro hv hv0) =>
      by_cases hx0 : x = 0
      . by_cases hy0 : y = 0
        . subst hx0 hy0
          match zero_of_toReal ha, zero_of_toReal hb with
          | Exists.intro s hs0, Exists.intro t ht0 =>
            subst hs0 ht0
            cases s <;> cases t <;>
              simp [Format.twoSum, Format.add, Format.sub, Fp.neg, Fp.exact, Exact.add,
                Exact.zeroSign, Format.deliver]
        . simp only [Format.twoSum]
          rw [hu, hv, hv0 hy0]
          simp [Format.add, Fp.exact, Exact.add, Exact.zeroSign, Format.deliver]
      . simp only [Format.twoSum]
        rw [hu, hv, hu0 hx0]
        simp [Format.add, Fp.exact, Exact.add, Exact.zeroSign, Format.deliver]
  refine And.intro hs (And.intro ?_ hpos)
  simp only [Format.twoSum]
  simpa using ht

private theorem twoProduct_of_representable (F : Format) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (h : F.repr (x * y)) :
    (F.twoProduct a b).1.toReal = some (x * y) /\ (F.twoProduct a b).2.toReal = some 0 := by
  have hp : (F.mul .nearestEven a b).toReal = some (x * y) := mul_toReal F _ ha hb h
  have he : (F.fma .nearestEven a b (F.mul .nearestEven a b).neg).toReal = some 0 := by
    have := fma_toReal F .nearestEven ha hb (toReal_neg hp) (by simpa using zero_mem F)
    simpa using this
  exact And.intro hp he

/-- Proves `ErrorFreeTransformations`. -/
public theorem errorFreeTransformations : ErrorFreeTransformations :=
  And.intro (fun _ _ _ => And.intro rfl rfl)
  (And.intro (fun _ hex a b x y s t ha hb hs ht => by
    have := hex a b x y s t ha hb hs ht
    linarith)
  (And.intro (fun F _ _ _ _ ha hb h => twoSum_of_representable F ha hb h)
    (fun F _ _ _ _ ha hb h => twoProduct_of_representable F ha hb h)))

end Kalyx.Proofs.Binary64.Eft
