module

public import Kalyx.Statements.Binary64.Directed
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.Neighbours
import Kalyx.Proofs.Binary64.DirectedRounding
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: proofs for directed rounding from rounding to nearest

Proves `DirectedRoundingFromNearest` and `DirectedPairs` of
`Kalyx.Statements.Binary64.Directed`. The lemmas for every format are in
`Kalyx.Proofs.Binary64.DirectedRounding`; this module carries them to the five
directed helpers on patterns.
-/

namespace Kalyx.Proofs.Binary64.Directed

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.Neighbours
open Kalyx.Proofs.Binary64.DirectedRounding

/-- Proves `DirectedRoundingFromNearest`. -/
public theorem directedRoundingFromNearest : DirectedRoundingFromNearest := by
  refine And.intro round_nearest_negative (And.intro ?_ (And.intro round_overflow
    (And.intro (fun F _ _ => nearest_steps_enclose F) (And.intro rounding_below_qmin
    (And.intro (fun F _ _ _ _ _ => product_residual_sign F)
    (And.intro (fun F _ _ _ _ _ => quotient_residual_sign F)
    (And.intro (fun F _ _ _ => sqrt_residual_sign F)
    (And.intro (fun F hex _ _ _ _ _ _ => twoSum_error_sign F hex) ?_))))))))
  . intro F x s h0 hs
    have h := round_directed_of_nearest F h0 hs
    constructor
    . split_ifs with hlt
      . exact h.1.1 hlt
      . exact h.1.2 (not_lt.1 hlt)
    . split_ifs with hlt
      . exact h.2.1 hlt
      . exact h.2.2 (not_lt.1 hlt)
  . intro F m m' n b
    have h1 := mode_of_nonfinite F m m' (a := .inf n) (b := b) (Or.inl rfl)
    have h2 := mode_of_nonfinite F m m' (a := b) (b := .inf n) (Or.inr rfl)
    exact And.intro h1.1 (And.intro h2.1 (And.intro h1.2.1 (And.intro h2.2.1
      (And.intro h1.2.2 (And.intro h2.2.2 (sqrt_mode_of_nonfinite F m m' rfl))))))

/-! ## Readings of patterns -/

private theorem isFiniteBits_of_toReal {w : BitVec 64} {x : Real}
    (h : (ofBits w).toReal = some x) : isFiniteBits w = true :=
  (isFiniteBits_iff w).2 (by rw [h]; rfl)

private theorem toReal_of_isFiniteBits {w : BitVec 64} (h : isFiniteBits w = true) :
    exists x : Real, (ofBits w).toReal = some x :=
  Option.isSome_iff_exists.1 ((isFiniteBits_iff w).1 h)

private theorem toReal_none_of_isFiniteBits {w : BitVec 64} (h : isFiniteBits w = false) :
    (ofBits w).toReal = none := by
  cases hr : (ofBits w).toReal with
  | none => rfl
  | some x => rw [isFiniteBits_of_toReal hr] at h; cases h

private theorem isInfiniteBits_of_toReal {w : BitVec 64} {x : Real}
    (h : (ofBits w).toReal = some x) : isInfiniteBits w = false := by
  rw [Bool.eq_false_iff, Ne, isInfiniteBits_iff]
  intro hc
  match hc with
  | Exists.intro n hn =>
    rw [hn] at h
    cases h

private theorem ofBits_zeroBits (n : Bool) : ofBits (zeroBits n) = .zero n := by
  cases n
  . exact (ofBits_zero_iff _ false).2 (by decide)
  . exact (ofBits_zero_iff _ true).2 (by decide)

/-- The sign bit of a pattern that is not NaN is the sign of its datum. -/
private theorem signBit_eq_negative {w : BitVec 64} (h : Ne (ofBits w) .nan) :
    signBit w = (ofBits w).negative := by
  rcases datum_cases (ofBits w) with hd | hd | hd
  . exact absurd hd h
  . match hd with
    | Exists.intro n hn =>
      rw [hn]
      exact ((ofBits_inf_iff w n).1 hn).2.2
  . match hd with
    | Exists.intro x hx =>
      by_cases h0 : x = 0
      . rw [h0] at hx
        match zero_of_toReal hx with
        | Exists.intro n hn =>
          rw [hn]
          exact ((ofBits_zero_iff w n).1 hn).2.2
      . have hz : Ne (magField w) 0 := by
          intro hz
          match (isZeroBits_iff w).1 (by unfold isZeroBits; rw [hz]; rfl) with
          | Exists.intro n hn =>
            rw [hn] at hx
            exact h0 (Option.some.inj hx).symm
        have hlt := ofBits_lt_iff h (w := zeroBits false) (by rw [ofBits_zeroBits]; simp)
        rw [ofBits_zeroBits, lt_iff_toReal hx (y := 0) rfl,
          show signBit (zeroBits false) = false by decide] at hlt
        rw [negative_of_toReal hx h0, Bool.eq_iff_iff, decide_eq_true_eq, hlt,
          show magField (zeroBits false) = 0 by decide]
        simp [hz]

/-! ## A pair from the rounding to nearest -/

/-- The pair of an exact number whose rounding to nearest is finite: an endpoint
moves exactly when its flag is set, which tells the side of the number. -/
private theorem pair_of_nearest {s : BitVec 64} {n : Bool} {v r : Real}
    (hs : ofBits s = binary64.deliver .nearestEven (.num n v))
    (hr : (ofBits s).toReal = some r) {d u : Bool} (hd : d = true <-> v < r)
    (hu : u = true <-> r < v) :
    ofBits (if d then nextDownBits s else s) = binary64.deliver .down (.num n v) /\
      ofBits (if u then nextUpBits s else s) = binary64.deliver .up (.num n v) := by
  by_cases h0 : v = 0
  . have hz : forall m, binary64.deliver m (.num n v) = .zero n := by
      intro m
      simp only [Format.deliver, ite_eq_left h0]
    have hr0 : r = 0 := by
      rw [hs, hz] at hr
      exact (Option.some.inj hr).symm
    rw [h0, hr0] at hd hu
    have hdf : d = false := by simpa using hd
    have huf : u = false := by simpa using hu
    rw [hz] at hs
    rw [hz, hz, hdf, huf]
    exact And.intro hs hs
  . have hv : forall m, binary64.deliver m (.num n v) = binary64.round m v := by
      intro m
      simp only [Format.deliver, ite_eq_right h0]
    rw [hv] at hs
    rw [hv, hv]
    have h := round_directed_of_nearest binary64 h0 (by rw [<- hs]; exact hr)
    rw [<- hs] at h
    constructor
    . cases d with
      | true => exact (ofBits_nextDown s).trans (h.1.1 (hd.1 rfl)).symm
      | false => exact (h.1.2 (not_lt.1 (fun hc => Bool.noConfusion (hd.2 hc)))).symm
    . cases u with
      | true => exact (ofBits_nextUp s).trans (h.2.1 (hu.1 rfl)).symm
      | false => exact (h.2.2 (not_lt.1 (fun hc => Bool.noConfusion (hu.2 hc)))).symm

private theorem pair_of_overflow {s : BitVec 64} {n : Bool} {v : Real}
    (hs : ofBits s = binary64.deliver .nearestEven (.num n v)) (hi : isInfiniteBits s = true) :
    ofBits (overflowPair s).1 = binary64.deliver .down (.num n v) /\
      ofBits (overflowPair s).2 = binary64.deliver .up (.num n v) := by
  match (isInfiniteBits_iff s).1 hi with
  | Exists.intro m hm =>
    have hsign := ((ofBits_inf_iff s m).1 hm).2.2
    have h0 : Ne v 0 := by
      intro h0
      rw [hm] at hs
      simp only [Format.deliver, ite_eq_left h0] at hs
      cases hs
    have hv : forall m, binary64.deliver m (.num n v) = binary64.round m v := by
      intro m
      simp only [Format.deliver, ite_eq_right h0]
    rw [hv, hm] at hs
    rw [hv, hv, overflowPair, hsign]
    have ho := round_overflow binary64 v
    have hM := maxFinite_pos binary64
    cases m with
    | false =>
      have h := ho.1 hs.symm
      refine And.intro ?_ (hm.trans h.2.symm)
      refine (ofBits_nextDown s).trans ?_
      rw [hm]
      exact eq_of_toReal (pred_inf_false binary64) h.1 hM.ne'
    | true =>
      have h := ho.2 hs.symm
      refine And.intro (hm.trans h.1.symm) ?_
      refine (ofBits_nextUp s).trans ?_
      rw [hm]
      exact eq_of_toReal (succ_inf_true binary64) h.2 (neg_ne_zero.2 hM.ne')

/-- The pair that the products and the quotients return for the operands `a` and
`b`, the rounding to nearest `s` and the residuals `d` and `u`. The operation
`op` gives the result in every rounding direction. -/
private theorem directed_pair {a b s d u : BitVec 64} {op : Mode -> Fp binary64}
    (hs : ofBits s = op .nearestEven)
    (hnon : (ofBits a).toReal = none \/ (ofBits b).toReal = none ->
      forall m : Mode, op .nearestEven = op m)
    (hfin : forall x y : Real, (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
      exists (n : Bool) (v : Real), (forall m : Mode, op m = binary64.deliver m (.num n v)) /\
        forall r : Real, (ofBits s).toReal = some r ->
          Ne (ofBits d) .nan /\ Ne (ofBits u) .nan /\
          ((ofBits d).negative = true <-> v < r) /\ ((ofBits u).negative = true <-> r < v)) :
    ofBits (if !isFiniteBits a || !isFiniteBits b then (s, s)
        else if isInfiniteBits s then overflowPair s else residualPair s d u).1 = op .down /\
      ofBits (if !isFiniteBits a || !isFiniteBits b then (s, s)
        else if isInfiniteBits s then overflowPair s else residualPair s d u).2 = op .up := by
  by_cases hab : isFiniteBits a = true /\ isFiniteBits b = true
  . simp only [hab.1, hab.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
    match toReal_of_isFiniteBits hab.1, toReal_of_isFiniteBits hab.2 with
    | Exists.intro x hx, Exists.intro y hy =>
      match hfin x y hx hy with
      | Exists.intro n (Exists.intro v (And.intro hop hside)) =>
        rw [hop] at hs
        rw [hop, hop]
        by_cases hi : isInfiniteBits s = true
        . rw [ite_eq_left hi]
          exact pair_of_overflow hs hi
        . rw [ite_eq_right hi]
          rcases datum_cases (ofBits s) with hd | hd | hd
          . rw [hs] at hd
            exact absurd hd (deliver_num_ne_nan binary64 _ n v)
          . exact absurd ((isInfiniteBits_iff s).2 hd) hi
          . match hd with
            | Exists.intro r hr =>
              have h := hside r hr
              rw [<- signBit_eq_negative h.1, <- signBit_eq_negative h.2.1] at h
              exact pair_of_nearest hs hr h.2.2.1 h.2.2.2
  . have hc : (!isFiniteBits a || !isFiniteBits b) = true := by
      cases ha : isFiniteBits a <;> cases hb : isFiniteBits b <;> simp_all
    have hm := hnon (by
      cases ha : isFiniteBits a with
      | false => exact Or.inl (toReal_none_of_isFiniteBits ha)
      | true =>
        exact Or.inr (toReal_none_of_isFiniteBits (by simpa [ha] using hab)))
    rw [ite_eq_left hc]
    exact And.intro (hs.trans (hm _)) (hs.trans (hm _))

/-! ## Products, quotients and square roots -/

private theorem directedMul_eq {P : Primitives} (hP : P.Refines) (a b : BitVec 64) :
    ofBits (P.directedMul a b).1 = binary64.mul .down (ofBits a) (ofBits b) /\
      ofBits (P.directedMul a b).2 = binary64.mul .up (ofBits a) (ofBits b) := by
  refine directed_pair (op := fun m => binary64.mul m (ofBits a) (ofBits b)) (hP.2.2.1 a b)
    (fun h m => (mode_of_nonfinite binary64 _ m h).2.1) (fun x y hx hy => ?_)
  refine Exists.intro _ (Exists.intro _ (And.intro (fun m => mul_eq_deliver binary64 m hx hy)
    (fun r hr => ?_)))
  rw [hP.2.2.1] at hr
  simp only [hP.2.2.2.2.2, ofBits_neg, hP.2.2.1]
  exact And.intro (fma_ne_nan binary64 _ hx hy (toReal_neg hr))
    (And.intro (fma_ne_nan binary64 _ (toReal_neg hx) hy hr)
      (product_residual_sign binary64 hx hy hr))

private theorem directedDiv_of_pos {P : Primitives} (hP : P.Refines) {n d : BitVec 64}
    (hd : forall y : Real, (ofBits d).toReal = some y -> 0 < y) :
    ofBits (if !isFiniteBits n || !isFiniteBits d then (P.div n d, P.div n d)
        else if isInfiniteBits (P.div n d) then overflowPair (P.div n d)
        else residualPair (P.div n d) (P.fma (negateBits (P.div n d)) d n)
          (P.fma (P.div n d) d (negateBits n))).1 = binary64.div .down (ofBits n) (ofBits d) /\
      ofBits (if !isFiniteBits n || !isFiniteBits d then (P.div n d, P.div n d)
        else if isInfiniteBits (P.div n d) then overflowPair (P.div n d)
        else residualPair (P.div n d) (P.fma (negateBits (P.div n d)) d n)
          (P.fma (P.div n d) d (negateBits n))).2 = binary64.div .up (ofBits n) (ofBits d) := by
  refine directed_pair (op := fun m => binary64.div m (ofBits n) (ofBits d)) (hP.2.2.2.1 n d)
    (fun h m => (mode_of_nonfinite binary64 _ m h).2.2) (fun x y hx hy => ?_)
  have hy0 := hd y hy
  refine Exists.intro _ (Exists.intro _
    (And.intro (fun m => div_eq_deliver binary64 m hx hy hy0.ne') (fun r hr => ?_)))
  rw [hP.2.2.2.1] at hr
  simp only [hP.2.2.2.2.2, ofBits_neg, hP.2.2.2.1]
  exact And.intro (fma_ne_nan binary64 _ (toReal_neg hr) hy hx)
    (And.intro (fma_ne_nan binary64 _ hr hy (toReal_neg hx))
      (quotient_residual_sign binary64 hx hy hy0 hr))

private theorem directedDiv_eq {P : Primitives} (hP : P.Refines) (a b : BitVec 64)
    (hb : isZeroBits b = false) :
    ofBits (P.directedDiv a b).1 = binary64.div .down (ofBits a) (ofBits b) /\
      ofBits (P.directedDiv a b).2 = binary64.div .up (ofBits a) (ofBits b) := by
  have hne : forall y : Real, (ofBits b).toReal = some y ->
      Ne y 0 /\ signBit b = (open Classical in decide (y < 0)) := by
    intro y hy
    have h0 : Ne y 0 := by
      intro h0
      rw [h0] at hy
      rw [(isZeroBits_iff b).2 (zero_of_toReal hy)] at hb
      cases hb
    exact And.intro h0 ((signBit_eq_negative (ne_nan_of_toReal hy)).trans (negative_of_toReal hy h0))
  cases hs : signBit b with
  | false =>
    unfold Primitives.directedDiv
    simp only [hs, Bool.false_eq_true, ite_false]
    refine directedDiv_of_pos hP (fun y hy => ?_)
    have h := hne y hy
    rw [hs] at h
    exact lt_of_le_of_ne (not_lt.1 (of_decide_eq_false h.2.symm)) h.1.symm
  | true =>
    rw [<- div_neg_neg, <- div_neg_neg binary64 .up, <- ofBits_neg, <- ofBits_neg]
    unfold Primitives.directedDiv
    simp only [hs, ite_true]
    refine directedDiv_of_pos hP (fun y hy => ?_)
    rw [ofBits_neg] at hy
    have hy' := toReal_neg hy
    rw [neg_neg] at hy'
    have h := (hne _ hy').2
    rw [hs] at h
    linarith [of_decide_eq_true h.symm]

private theorem directedSqrt_eq {P : Primitives} (hP : P.Refines) (a : BitVec 64)
    (ha : Ne a (zeroBits true)) :
    ofBits (P.directedSqrt a).1 = binary64.sqrt .down (ofBits a) /\
      ofBits (P.directedSqrt a).2 = binary64.sqrt .up (ofBits a) := by
  have hs := hP.2.2.2.2.1 a
  unfold Primitives.directedSqrt
  dsimp only
  cases hf : isFiniteBits a with
  | false =>
    have hm := fun m => sqrt_mode_of_nonfinite binary64 .nearestEven m
      (toReal_none_of_isFiniteBits hf)
    exact And.intro (hs.trans (hm _)) (hs.trans (hm _))
  | true =>
    match toReal_of_isFiniteBits hf with
    | Exists.intro x hx =>
      cases hn : (ofBits a).negative with
      | false =>
        have hx0 := nonneg_of_negative hx hn
        have hM := le_maxFinite binary64 (toReal_mem hx)
        have h1 := le_maxFinite binary64 (one_mem binary64)
        have hr := deliver_nearest_finite binary64 false (v := Real.sqrt x) (by
          rw [abs_of_nonneg (Real.sqrt_nonneg x), Real.sqrt_le_iff]
          exact And.intro (by linarith) (by nlinarith))
        rw [<- sqrt_eq_deliver binary64 _ hx hn] at hr
        have hside := sqrt_residual_sign binary64 hx hn hr
        have hd := hP.2.2.2.2.2 (negateBits (P.sqrt a)) (P.sqrt a) a
        have hu := hP.2.2.2.2.2 (P.sqrt a) (P.sqrt a) (negateBits a)
        rw [ofBits_neg, hs] at hd hu
        rw [<- hd, <- hu, <- signBit_eq_negative
            (by rw [hd]; exact fma_ne_nan binary64 _ (toReal_neg hr) hr hx),
          <- signBit_eq_negative
            (by rw [hu]; exact fma_ne_nan binary64 _ hr hr (toReal_neg hx))] at hside
        rw [sqrt_eq_deliver binary64 _ hx hn, sqrt_eq_deliver binary64 _ hx hn]
        exact pair_of_nearest (hs.trans (sqrt_eq_deliver binary64 _ hx hn))
          (by rw [hs]; exact hr) hside.1 hside.2
      | true =>
        have hx0 : x < 0 := by
          by_cases h0 : x = 0
          . rw [h0] at hx
            match zero_of_toReal hx with
            | Exists.intro m hm =>
              rw [hm] at hn
              have hm' : m = true := hn
              rw [hm', <- ofBits_zeroBits] at hm
              exact absurd (ofBits_injective_of_ne_nan hm (by rw [ofBits_zeroBits]; simp)) ha
          . rw [negative_of_toReal hx h0] at hn
            exact of_decide_eq_true hn
        have hnan : forall m, binary64.sqrt m (ofBits a) = .nan := by
          intro m
          rw [Format.sqrt, exact_of_toReal hx]
          simp only [Exact.sqrt, ite_eq_right hx0.ne, ite_eq_left hx0]
          rfl
        rw [hnan] at hs
        rw [hnan, hnan]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, residualPair]
        constructor
        . split_ifs
          . rw [ofBits_nextDown, hs]
            rfl
          . exact hs
        . split_ifs
          . rw [ofBits_nextUp, hs]
            rfl
          . exact hs

/-! ## Sums and differences -/

private theorem twoSum_decodes {P : Primitives} (hP : P.Refines) (a b : BitVec 64) :
    ofBits (P.twoSum a b).1 = binary64.add .nearestEven (ofBits a) (ofBits b) /\
      ofBits (P.twoSum a b).2 = (binary64.twoSum (ofBits a) (ofBits b)).2 := by
  have h := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 a b
  exact And.intro h.1 h.2.1

/-- Where the exact sum is zero, `TwoSum` returns that zero and the error `+0`,
and neither endpoint moves. -/
private theorem directedAdd_zero {P : Primitives} (hP : P.Refines) {a b : BitVec 64} {x y : Real}
    (hx : (ofBits a).toReal = some x) (hy : (ofBits b).toReal = some y) (h0 : x + y = 0) :
    P.sumCorner a b = false /\ ofBits (P.directedAdd a b).1 =
        binary64.add .nearestEven (ofBits a) (ofBits b) /\
      ofBits (P.directedAdd a b).2 = binary64.add .nearestEven (ofBits a) (ofBits b) := by
  have hr := twoSum_decodes hP a b
  have ht := errorFreeTransformations.2.2.1 binary64 _ _ x y hx hy (by
    rw [h0]
    exact zero_mem binary64)
  have h1 : (ofBits (P.twoSum a b).1).toReal = some (x + y) := by rw [hr.1]; exact ht.1
  have h2 : ofBits (P.twoSum a b).2 = .zero false := hr.2.trans ht.2.2
  have hf2 : isFiniteBits (P.twoSum a b).2 = true := isFiniteBits_of_toReal (x := 0) (by rw [h2]; rfl)
  refine And.intro (by simp [Primitives.sumCorner, hf2]) ?_
  have hz2 : isZeroBits (P.twoSum a b).2 = true := (isZeroBits_iff _).2 (Exists.intro _ h2)
  have hs2 : signBit (P.twoSum a b).2 = false := ((ofBits_zero_iff _ false).1 h2).2.2
  simp only [Primitives.directedAdd, isFiniteBits_of_toReal hx, isFiniteBits_of_toReal hy,
    isInfiniteBits_of_toReal h1, hf2, hz2, hs2, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ite_false, Bool.and_false]
  exact And.intro hr.1 hr.1

private theorem add_eq_deliver {a b : Fp binary64} {x y : Real} (mode : Mode)
    (hx : a.toReal = some x) (hy : b.toReal = some y) (h0 : Ne (x + y) 0) :
    binary64.add mode a b = binary64.deliver mode (.num false (x + y)) := by
  rw [add_eq_round binary64 mode hx hy h0]
  simp only [Format.deliver, ite_eq_right h0]

private theorem directedAdd_nonzero {P : Primitives} (hP : P.Refines) (hex : binary64.TwoSumExact)
    {a b : BitVec 64} {x y : Real} (hx : (ofBits a).toReal = some x)
    (hy : (ofBits b).toReal = some y) (h0 : Ne (x + y) 0) (hc : P.sumCorner a b = false) :
    ofBits (P.directedAdd a b).1 = binary64.add .down (ofBits a) (ofBits b) /\
      ofBits (P.directedAdd a b).2 = binary64.add .up (ofBits a) (ofBits b) := by
  have hr := twoSum_decodes hP a b
  have hs := hr.1.trans (add_eq_deliver .nearestEven hx hy h0)
  rw [add_eq_deliver _ hx hy h0, add_eq_deliver _ hx hy h0]
  simp only [Primitives.directedAdd, isFiniteBits_of_toReal hx, isFiniteBits_of_toReal hy,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  by_cases hi : isInfiniteBits (P.twoSum a b).1 = true
  . rw [ite_eq_left hi]
    exact pair_of_overflow hs hi
  rw [ite_eq_right hi]
  rcases datum_cases (ofBits (P.twoSum a b).1) with hd | hd | hd
  . rw [hs] at hd
    exact absurd hd (deliver_num_ne_nan binary64 _ _ _)
  . exact absurd ((isInfiniteBits_iff _).2 hd) hi
  match hd with
  | Exists.intro s hs1 =>
    have hf2 : isFiniteBits (P.twoSum a b).2 = true := by
      have hf1 : isFiniteBits (P.add a b) = true := isFiniteBits_of_toReal hs1
      simpa [Primitives.sumCorner, hf1] using hc
    match toReal_of_isFiniteBits hf2 with
    | Exists.intro t ht =>
      have hs1' : (binary64.twoSum (ofBits a) (ofBits b)).1.toReal = some s := by
        rw [<- hs1, hr.1]
        rfl
      have ht' : (binary64.twoSum (ofBits a) (ofBits b)).2.toReal = some t := by rw [<- hr.2, ht]
      have hside := twoSum_error_sign binary64 hex hx hy hs1' ht'
      have hsign : (signBit (P.twoSum a b).2 = true <-> t < 0) /\
          ((!signBit (P.twoSum a b).2 && !isZeroBits (P.twoSum a b).2) = true <-> 0 < t) := by
        by_cases ht0 : t = 0
        . have hsum : s = x + y := by linarith [hex _ _ x y s t hx hy hs1' ht']
          have hz := (errorFreeTransformations.2.2.1 binary64 _ _ x y hx hy (by
            rw [<- hsum]
            exact toReal_mem hs1)).2.2
          rw [<- hr.2] at hz
          rw [((ofBits_zero_iff _ false).1 hz).2.2, (isZeroBits_iff _).2 (Exists.intro _ hz), ht0]
          simp
        . have hz : isZeroBits (P.twoSum a b).2 = false := by
            rw [Bool.eq_false_iff, Ne, isZeroBits_iff]
            intro hz
            match hz with
            | Exists.intro n hn =>
              rw [hn] at ht
              exact ht0 (Option.some.inj ht).symm
          rw [signBit_eq_negative (ne_nan_of_toReal ht), negative_of_toReal ht ht0, hz]
          rcases lt_or_gt_of_ne ht0 with h | h
          . simp [h, h.le]
          . simp [h, h.le]
      simp only [hf2, Bool.not_true, Bool.false_eq_true, ite_false]
      exact pair_of_nearest hs hs1 (hsign.1.trans hside.1) (hsign.2.trans hside.2)

private theorem directedAdd_eq {P : Primitives} (hP : P.Refines) (hex : binary64.TwoSumExact)
    (a b : BitVec 64) (hc : P.sumCorner a b = false) :
    ((forall x y : Real, (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
        Ne (x + y) 0) ->
      ofBits (P.directedAdd a b).1 = binary64.add .down (ofBits a) (ofBits b) /\
      ofBits (P.directedAdd a b).2 = binary64.add .up (ofBits a) (ofBits b)) /\
    (forall x y : Real, (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
      x + y = 0 ->
      ofBits (P.directedAdd a b).1 = binary64.add .nearestEven (ofBits a) (ofBits b) /\
      ofBits (P.directedAdd a b).2 = binary64.add .nearestEven (ofBits a) (ofBits b)) := by
  refine And.intro (fun h => ?_) (fun x y hx hy h0 => (directedAdd_zero hP hx hy h0).2)
  by_cases hab : isFiniteBits a = true /\ isFiniteBits b = true
  . match toReal_of_isFiniteBits hab.1, toReal_of_isFiniteBits hab.2 with
    | Exists.intro x hx, Exists.intro y hy =>
      exact directedAdd_nonzero hP hex hx hy (h x y hx hy) hc
  . have hn : (!isFiniteBits a || !isFiniteBits b) = true := by
      cases ha : isFiniteBits a <;> cases hb : isFiniteBits b <;> simp_all
    have hm := fun m => (mode_of_nonfinite binary64 .nearestEven m (a := ofBits a) (b := ofBits b) (by
      cases ha : isFiniteBits a with
      | false => exact Or.inl (toReal_none_of_isFiniteBits ha)
      | true =>
        exact Or.inr (toReal_none_of_isFiniteBits (by simpa [ha] using hab)))).1
    unfold Primitives.directedAdd
    rw [ite_eq_left hn]
    exact And.intro ((hP.1 a b).trans (hm _)) ((hP.1 a b).trans (hm _))

private theorem directedAdd_encloses {P : Primitives} (hP : P.Refines)
    (hex : binary64.TwoSumExact) {a b : BitVec 64} {x y : Real}
    (hx : (ofBits a).toReal = some x) (hy : (ofBits b).toReal = some y) :
    exists u v : EReal,
      (ofBits (P.directedAdd a b).1).toEReal = some u /\
      (ofBits (P.directedAdd a b).2).toEReal = some v /\
      u <= ((x + y : Real) : EReal) /\ ((x + y : Real) : EReal) <= v := by
  suffices h : (exists u : EReal, (ofBits (P.directedAdd a b).1).toEReal = some u /\
        u <= ((x + y : Real) : EReal)) /\
      (exists v : EReal, (ofBits (P.directedAdd a b).2).toEReal = some v /\
        ((x + y : Real) : EReal) <= v) by
    match h.1, h.2 with
    | Exists.intro u hu, Exists.intro v hv =>
      exact Exists.intro u (Exists.intro v
        (And.intro hu.1 (And.intro hv.1 (And.intro hu.2 hv.2))))
  by_cases h0 : x + y = 0
  . have hz := (directedAdd_zero hP hx hy h0).2
    have hr := toEReal_of_toReal (add_toReal binary64 .nearestEven hx hy (by
      rw [h0]
      exact zero_mem binary64))
    rw [hz.1, hz.2]
    exact And.intro (Exists.intro _ (And.intro hr le_rfl)) (Exists.intro _ (And.intro hr le_rfl))
  cases hc : P.sumCorner a b with
  | false =>
    have h := directedAdd_nonzero hP hex hx hy h0 hc
    rw [h.1, h.2, add_eq_round binary64 _ hx hy h0, add_eq_round binary64 _ hx hy h0]
    exact round_encloses binary64 (x + y)
  | true =>
    unfold Primitives.sumCorner at hc
    rw [Bool.and_eq_true] at hc
    match toReal_of_isFiniteBits hc.1 with
    | Exists.intro s hs =>
      have hinf : isInfiniteBits (P.twoSum a b).1 = false := isInfiniteBits_of_toReal hs
      simp only [Primitives.directedAdd, isFiniteBits_of_toReal hx, isFiniteBits_of_toReal hy,
        hinf, hc.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false, ite_true]
      rw [ofBits_nextDown, ofBits_nextUp, (twoSum_decodes hP a b).1,
        add_eq_round binary64 _ hx hy h0]
      apply nearest_steps_enclose binary64 (s := s)
      rw [<- add_eq_round binary64 _ hx hy h0, <- hP.1]
      exact hs

/-! ## The corner needs large operands

The bounds are stated for a unit `M` whose small multiples are representable, so
that the linear arithmetic never evaluates `2 ^ 1022`. -/

private theorem small_multiple_mem (k : Int) (hk : |k| <= 3) :
    binary64.repr ((k : Real) * (2 : Real) ^ (1022 : Int)) := by
  refine (mem_repr_iff binary64).2 (Exists.intro (k * 2 ^ 51) (Exists.intro 971
    (And.intro ?_ (And.intro (by decide) (And.intro (by decide) ?_)))))
  . have := abs_le.1 hk
    have hp : binary64.p = 53 := rfl
    rw [hp, abs_le]
    constructor <;> omega
  . rw [show (1022 : Int) = 51 + 971 by norm_num, two_zpow_add, <- mul_assoc]
    push_cast
    congr 1
    norm_num

private theorem three_mul_le {M : Real}
    (hmem : forall k : Int, |k| <= 3 -> binary64.repr ((k : Real) * M)) :
    3 * M <= binary64.maxFinite := by
  have := le_maxFinite binary64 (hmem 3 (by norm_num))
  push_cast at this
  exact this

/-- Rounding to nearest moves a real of magnitude at most `2 M` by at most half
of `M`. -/
private theorem nearest_error_le {M v : Real} (hpos : 0 < M)
    (hmem : forall k : Int, |k| <= 3 -> binary64.repr ((k : Real) * M))
    (h1 : -(2 * M) <= v) (h2 : v <= 2 * M) : |v - binary64.nearest v| <= M / 2 := by
  have hm := three_mul_le hmem
  have key : forall k : Int, |k| <= 3 -> -(M / 2) <= v - (k : Real) * M ->
      v - (k : Real) * M <= M / 2 -> |v - binary64.nearest v| <= M / 2 := fun k hk l u =>
    (nearest_best binary64 (by linarith) (by linarith) (hmem k hk)).trans
      (abs_le.2 (And.intro l u))
  by_cases c1 : v < -(3 / 2) * M
  . exact key (-2) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases c2 : v < -(1 / 2) * M
  . exact key (-1) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases c3 : v < 1 / 2 * M
  . exact key 0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases c4 : v < 3 / 2 * M
  . exact key 1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  . exact key 2 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

/-- One rounded sum of a chain: it is finite and near the exact sum. -/
private theorem add_step {M : Real} (hpos : 0 < M)
    (hmem : forall k : Int, |k| <= 3 -> binary64.repr ((k : Real) * M))
    {a b : Fp binary64} {x y : Real} (hx : a.toReal = some x) (hy : b.toReal = some y)
    (h1 : -(2 * M) <= x + y) (h2 : x + y <= 2 * M) :
    exists r : Real, (binary64.add .nearestEven a b).toReal = some r /\
      -(M / 2) <= x + y - r /\ x + y - r <= M / 2 := by
  refine Exists.intro (binary64.nearest (x + y))
    (And.intro ?_ (abs_le.1 (nearest_error_le hpos hmem h1 h2)))
  rw [Format.add, exact_of_toReal hx, exact_of_toReal hy]
  have hm := three_mul_le hmem
  exact deliver_nearest_finite binary64 _
    (abs_le.2 (And.intro (by linarith) (by linarith)))

/-- Each of the six rounded operations of `TwoSum` moves its result by at most
half of `M`, so none of them leaves the finite range. -/
private theorem twoSum_error_finite {M : Real} (hpos : 0 < M)
    (hmem : forall k : Int, |k| <= 3 -> binary64.repr ((k : Real) * M))
    {a b : Fp binary64} {x y : Real} (hx : a.toReal = some x) (hy : b.toReal = some y)
    (h : |x| + |y| <= M) : exists t : Real, (binary64.twoSum a b).2.toReal = some t := by
  have hx1 := neg_abs_le x
  have hx2 := le_abs_self x
  have hy1 := neg_abs_le y
  have hy2 := le_abs_self y
  match add_step hpos hmem hx hy (by linarith) (by linarith) with
  | Exists.intro s (And.intro hs (And.intro l1 u1)) =>
  match add_step hpos hmem hs (toReal_neg hx) (by linarith) (by linarith) with
  | Exists.intro c (And.intro hc (And.intro l2 u2)) =>
  match add_step hpos hmem hs (toReal_neg hc) (by linarith) (by linarith) with
  | Exists.intro d (And.intro hd (And.intro l3 u3)) =>
  match add_step hpos hmem hx (toReal_neg hd) (by linarith) (by linarith) with
  | Exists.intro e (And.intro he (And.intro l4 u4)) =>
  match add_step hpos hmem hy (toReal_neg hc) (by linarith) (by linarith) with
  | Exists.intro f (And.intro hf (And.intro l5 u5)) =>
  match add_step hpos hmem he hf (by linarith) (by linarith) with
  | Exists.intro t (And.intro ht _) => exact Exists.intro t ht

private theorem sumCorner_of_small {P : Primitives} (hP : P.Refines) {a b : BitVec 64} {x y : Real}
    (hx : (ofBits a).toReal = some x) (hy : (ofBits b).toReal = some y)
    (h : |x| + |y| <= (2 : Real) ^ (1022 : Int)) : P.sumCorner a b = false := by
  match twoSum_error_finite (zpow_pos (by norm_num) _) small_multiple_mem hx hy h with
  | Exists.intro t ht =>
    have hf : isFiniteBits (P.twoSum a b).2 = true :=
      isFiniteBits_of_toReal (by rw [(twoSum_decodes hP a b).2]; exact ht)
    simp [Primitives.sumCorner, hf]

/-- Proves `DirectedPairs`. -/
public theorem directedPairs : DirectedPairs := by
  intro P hP
  refine And.intro (directedMul_eq hP) (And.intro (directedDiv_eq hP)
    (And.intro (directedSqrt_eq hP) (And.intro (directedAdd_eq hP)
    (And.intro ?_ (And.intro ?_ (fun _ _ _ _ => sumCorner_of_small hP))))))
  . intro hex a b hc
    have h := directedAdd_eq hP hex a (negateBits b) hc
    rw [ofBits_neg] at h
    refine And.intro (fun h0 => h.1 (fun x y hx hy => ?_)) (fun x y hx hy h0 =>
      h.2 x (-y) hx (toReal_neg hy) (by linarith))
    have hy' := toReal_neg hy
    rw [neg_neg] at hy'
    have := h0 x (-y) hx hy'
    rwa [sub_neg_eq_add] at this
  . intro hex a b x y hx hy
    refine And.intro (directedAdd_encloses hP hex hx hy) ?_
    rw [sub_eq_add_neg]
    exact directedAdd_encloses hP hex hx (by rw [ofBits_neg]; exact toReal_neg hy)

end Kalyx.Proofs.Binary64.Directed
