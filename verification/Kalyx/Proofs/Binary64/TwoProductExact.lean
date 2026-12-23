module

public import Kalyx.Spec.Binary64.Primitives
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Mathlib.Util.CountHeartbeats

/-!
# Binary formats: TwoProduct is exact

Helper module of the proofs about the error-free transformations; it registers
nothing and imports no generated code. In every format, the product of two finite
data and its rounding are multiples of one power of two, and the lower bound on
the product keeps this power within the format. The rounding error is therefore
representable, and the fused multiply-add returns it.
-/

namespace Kalyx.Proofs.Binary64.TwoProductExact

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.HalfUlpBounds

/-- A product that reaches a positive power of two in magnitude is not zero. -/
private theorem ne_zero_of_floor {z : Real} {k : Int} (h : (2 : Real) ^ k <= |z|) : Ne z 0 :=
  abs_pos.1 ((zpow_pos (by norm_num) k).trans_le h)

/-- The binade of a product is at most one above the sum of the binades of its factors. -/
private theorem log_mul_le {x y : Real} (h0 : Ne (x * y) 0) :
    Int.log 2 |x * y| <= Int.log 2 |x| + Int.log 2 |y| + 1 := by
  have h : |x * y| < (2 : Real) ^ ((Int.log 2 |x| + 1) + (Int.log 2 |y| + 1)) := by
    rw [two_zpow_add, abs_mul]
    exact mul_lt_mul'' (abs_lt_two_zpow_log_succ x) (abs_lt_two_zpow_log_succ y)
      (abs_nonneg _) (abs_nonneg _)
  have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.2 h0)).1 (by exact_mod_cast h)
  omega

/-- The product of two representable values is a multiple of the last of the `2 * p`
places below its leading one, whether or not the factors are subnormal. -/
private theorem product_multiple (F : Format) {x y : Real} (hx : F.repr x) (hy : F.repr y)
    (h0 : Ne (x * y) 0) :
    exists n : Int,
      x * y = (n : Real) * (2 : Real) ^ (Int.log 2 |x * y| - (2 * (F.p : Int) - 1)) := by
  obtain ⟨m, hm⟩ := repr_multiple F hx (two_zpow_log_le (left_ne_zero_of_mul h0))
  obtain ⟨n, hn⟩ := repr_multiple F hy (two_zpow_log_le (right_ne_zero_of_mul h0))
  have hl := log_mul_le h0
  refine multiple_of_le (e := (Int.log 2 |x| - ((F.p : Int) - 1)) +
    (Int.log 2 |y| - ((F.p : Int) - 1))) (by omega) ⟨m * n, ?_⟩
  rw [two_zpow_add]
  conv_lhs => rw [hm, hn]
  push_cast
  ring

/-- The rounding of a real of the normal range is a multiple of the unit in the last
place of its binade: it does not fall below the power of two that opens the binade. -/
private theorem nearest_multiple (F : Format) {z : Real} (h0 : Ne z 0)
    (h1 : F.emin <= Int.log 2 |z|) (h2 : Int.log 2 |z| <= F.emax) :
    exists n : Int,
      F.nearest z = (n : Real) * (2 : Real) ^ (Int.log 2 |z| - ((F.p : Int) - 1)) := by
  have hp := F.p_pos
  have hmem := two_zpow_mem F (k := Int.log 2 |z|) (by unfold Format.qmin; omega) h2
  have hpos : (0 : Real) < (2 : Real) ^ Int.log 2 |z| := zpow_pos (by norm_num) _
  have h := abs_le_abs_nearest F hmem (z := z) (by rw [abs_of_pos hpos]; exact two_zpow_log_le h0)
  rw [abs_of_pos hpos] at h
  exact repr_multiple F (nearest_mem F z) h

/-- The rounding error of a product is representable when the product reaches
`2 ^ (emin + p)` and lies below the overflow threshold. -/
private theorem residual_mem (F : Format) {x y : Real} (hx : F.repr x) (hy : F.repr y)
    (hf : (2 : Real) ^ (F.emin + F.p) <= |x * y|) (ht : |x * y| < F.threshold) :
    F.repr (x * y - F.nearest (x * y)) := by
  have hp := F.p_pos
  have h0 := ne_zero_of_floor hf
  have hk1 : F.emin + F.p <= Int.log 2 |x * y| :=
    (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (abs_pos.2 h0)).1 (by exact_mod_cast hf)
  have hk2 := log_le_emax F h0 (ht.trans (threshold_lt F))
  obtain ⟨m, hm⟩ := product_multiple F hx hy h0
  obtain ⟨n, hn⟩ := multiple_of_le (q := Int.log 2 |x * y| - (2 * (F.p : Int) - 1)) (by omega)
    (nearest_multiple F h0 (by omega) hk2)
  have he := half_ulp F ht
  rw [Format.ulp, quantumExp_of_ne_zero F h0, max_eq_left (by omega)] at he
  generalize Int.log 2 |x * y| = k at hk1 hk2 hm hn he
  refine mem_of_multiple F (q := k - (2 * (F.p : Int) - 1)) (by unfold Format.qmin; omega)
    (by unfold Format.qmax; omega) ⟨m - n, ?_⟩ (he.trans_lt ?_)
  . conv_lhs => rw [hn, hm]
    push_cast
    ring
  . -- Half a unit of the binade is `2 ^ (p - 1)` units of the lower place.
    rw [show k - ((F.p : Int) - 1) = (F.p : Int) + (k - (2 * (F.p : Int) - 1)) by ring,
      two_zpow_add, zpow_natCast]
    exact half_lt_self (mul_pos (by positivity) (zpow_pos (by norm_num) _))

/-- The second component of `twoProduct` is finite and is the error of the first
whenever the first is finite and the product reaches `2 ^ (emin + p)`. -/
public theorem twoProduct_error (F : Format) {a b : Fp F} {x y s : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y)
    (hxy : (2 : Real) ^ (F.emin + F.p) <= |x * y|)
    (hs : (F.twoProduct a b).1.toReal = some s) :
    (F.twoProduct a b).2.toReal = some (x * y - s) := by
  have hr : (F.round .nearestEven (x * y)).toReal = some s := by
    rw [<- mul_eq_round F .nearestEven ha hb (ne_zero_of_floor hxy)]
    exact hs
  have hm := residual_mem F (toReal_mem ha) (toReal_mem hb) hxy (abs_lt_threshold F hr)
  rw [<- round_nearest_toReal F hr, sub_eq_add_neg] at hm
  rw [sub_eq_add_neg]
  exact fma_toReal F .nearestEven ha hb (toReal_neg hs) hm

/-- The obligation `TwoProductExact` of the specification holds in every format. -/
public theorem twoProduct_exact (F : Format) : F.TwoProductExact := by
  intro a b x y s e ha hb hxy hs he
  have h : e = x * y - s := Option.some.inj (he.symm.trans (twoProduct_error F ha hb hxy hs))
  rw [h, add_sub_cancel]

end Kalyx.Proofs.Binary64.TwoProductExact
