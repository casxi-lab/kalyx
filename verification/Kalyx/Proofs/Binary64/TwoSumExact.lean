module

public import Kalyx.Spec.Binary64.Primitives
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.TwoSumResiduals
import Mathlib.Util.CountHeartbeats

/-!
# Binary formats: TwoSum is exact

Helper module of the proofs about the error-free transformations; it registers
nothing and imports no generated code. When the second result of `twoSum` is
finite, so is every intermediate result, and each is the rounding of the exact
difference or sum of its operands. The last four of these roundings change nothing,
since `TwoSumResiduals` shows the exact results to be representable, so the second
result is the error of the first.
-/

namespace Kalyx.Proofs.Binary64.TwoSumExact

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.TwoSumResiduals

/-! ## Finite results -/

/-- A finite sum has finite operands: an infinite operand gives an infinity or NaN. -/
private theorem operands_of_add {F : Format} {mode : Mode} {a b : Fp F} {z : Real}
    (h : (F.add mode a b).toReal = some z) :
    (exists x, a.toReal = some x) /\ exists y, b.toReal = some y := by
  cases a <;> cases b <;>
    simp [Format.add, Fp.exact, Exact.add, Format.deliver, Fp.toReal] at h ⊢
  split_ifs at h

private theorem operands_of_sub {F : Format} {mode : Mode} {a b : Fp F} {z : Real}
    (h : (F.sub mode a b).toReal = some z) :
    (exists x, a.toReal = some x) /\ exists y, b.toReal = some y := by
  refine And.imp_right ?_ (operands_of_add h)
  cases b <;> simp [Fp.neg, Fp.toReal]

private theorem add_value {F : Format} {a b : Fp F} {x y z : Real} (ha : a.toReal = some x)
    (hb : b.toReal = some y) (h : (F.add .nearestEven a b).toReal = some z) :
    z = F.nearest (x + y) := by
  by_cases h0 : x + y = 0
  . have hm : F.repr (x + y) := by rw [h0]; exact zero_mem F
    rw [nearest_self F hm]
    exact Option.some.inj (h.symm.trans (add_toReal F .nearestEven ha hb hm))
  . rw [add_eq_round F .nearestEven ha hb h0] at h
    exact round_nearest_toReal F h

private theorem sub_value {F : Format} {a b : Fp F} {x y z : Real} (ha : a.toReal = some x)
    (hb : b.toReal = some y) (h : (F.sub .nearestEven a b).toReal = some z) :
    z = F.nearest (x - y) := by
  rw [sub_eq_add_neg]
  exact add_value ha (toReal_neg hb) h

/-! ## The error of the sum -/

/-- The second component of `twoSum` is finite and is the error of the first when
the first is finite and two differences are representable: that of the rounded sum
and the first operand, and the error itself. -/
public theorem twoSum_error (F : Format) {a b : Fp F} {x y s : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y)
    (hs : (F.twoSum a b).1.toReal = some s) (hsx : F.repr (s - x))
    (herr : F.repr (x + y - s)) :
    (F.twoSum a b).2.toReal = some (x + y - s) := by
  have h1 := sub_toReal F .nearestEven hs ha hsx
  have h2 := sub_toReal F .nearestEven hs h1 (by rw [sub_sub_cancel]; exact toReal_mem ha)
  rw [sub_sub_cancel] at h2
  have h3 := sub_toReal F .nearestEven ha h2 (by rw [sub_self]; exact zero_mem F)
  rw [sub_self] at h3
  have he : y - (s - x) = x + y - s := by ring
  have h4 := sub_toReal F .nearestEven hb h1 (by rw [he]; exact herr)
  rw [he] at h4
  have h5 := add_toReal F .nearestEven h3 h4 (by rw [zero_add]; exact herr)
  rw [zero_add] at h5
  exact h5

/-- The obligation `TwoSumExact` of the specification holds in every format. -/
public theorem twoSum_exact (F : Format) : F.TwoSumExact := by
  intro a b x y s t ha hb hs ht
  have hx := toReal_mem ha
  have hy := toReal_mem hb
  -- Every intermediate result is finite, since the last one is.
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ := operands_of_add ht
  obtain ⟨-, ⟨u, hu⟩⟩ := operands_of_sub hd
  obtain ⟨-, ⟨v, hv⟩⟩ := operands_of_sub he
  -- Each is the rounding of the exact result of its operation.
  have hs' : s = F.nearest (x + y) := add_value ha hb hs
  have hv' : v = F.nearest (s - x) := sub_value hs ha hv
  have hu' : u = F.nearest (s - v) := sub_value hs hv hu
  have hd' : d = F.nearest (x - u) := sub_value ha hu hd
  have he' : e = F.nearest (y - v) := sub_value hb hv he
  have ht' : t = F.nearest (d + e) := add_value hd he ht
  -- The last four exact results are representable, so their roundings are exact.
  obtain ⟨h1, h2⟩ := differences_mem F hx hy
  rw [<- hs', <- hv'] at h1 h2
  rw [nearest_self F h1] at hu'
  have h3 : F.repr (x - u) := by
    have h := neg_mem F (residual_mem F (toReal_mem hs) (neg_mem F hx))
    rw [<- sub_eq_add_neg, <- hv'] at h
    rwa [hu', show x - (s - v) = -(s - x - v) by ring]
  rw [nearest_self F h3] at hd'
  rw [nearest_self F h2] at he'
  have h4 : d + e = x + y - s := by
    rw [hd', he', hu']
    ring
  have h5 := residual_mem F hx hy
  rw [<- hs'] at h5
  rw [h4, nearest_self F h5] at ht'
  rw [ht']
  ring

end Kalyx.Proofs.Binary64.TwoSumExact
