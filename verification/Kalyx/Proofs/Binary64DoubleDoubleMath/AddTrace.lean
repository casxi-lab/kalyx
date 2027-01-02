module

public import Kalyx.Spec.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
import Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange
import Mathlib.Util.CountHeartbeats

/-!
# Double-double error bounds: the readings of an addition

Helper module of the proofs that the double-double algorithms meet their error
bounds; it registers nothing and imports no generated code. `Trace` collects the exact
readings of the intermediate results of a successful accurate addition. The error bound
is proved about these reals only, and is invariant under an exchange and under a negation
of the two operands.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.AddTrace

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
open Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange

/-- The readings of the intermediate results of `ddAdd` on operands that read as `x` and
`y`: `s` and `t` store the sums of the high and of the low parts, `c` is the first
correction, `v` stores the sum of `s.hi` and `c`, and `w` is the second correction. The
result stores the sum of `v.hi` and `w`. -/
public structure Trace (x y s t v : DD) (c w : Real) : Prop where
  s_normal : s.Normalized binary64
  s_value : s.value = x.hi + y.hi
  t_normal : t.Normalized binary64
  t_value : t.value = x.lo + y.lo
  c_finite : |s.lo + t.hi| < binary64.threshold
  c_eq : c = binary64.nearest (s.lo + t.hi)
  v_normal : v.Normalized binary64
  v_value : v.value = s.hi + c
  w_finite : |t.lo + v.lo| < binary64.threshold
  w_eq : w = binary64.nearest (t.lo + v.lo)

/-- Every result of the accurate addition has such readings. -/
public theorem ddAdd_trace {P : Primitives} (hP : P.Refines) {a b r : DoubleDoubleBits}
    {x y : DD} (ha : a.Standard x) (hb : b.Standard y) (h : P.ddAdd a b = some r) :
    exists (s t v : DD) (c w : Real) (z : DD),
      Trace x y s t v c w /\ r.Standard z /\ z.value = v.hi + w := by
  simp only [Primitives.ddAdd, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, t, ht, c, hc, v, hv, w, hw, hr⟩ := h
  obtain ⟨zs, hzs, es⟩ := ddNormalize_standard hP ha.1.1 hb.1.1 hs
  obtain ⟨zt, hzt, et⟩ := ddNormalize_standard hP ha.1.2 hb.1.2 ht
  obtain ⟨hcr, hcf⟩ := (add_rounds hP hzs.1.2 hzt.1.1).1 c hc
  obtain ⟨zv, hzv, ev⟩ := ddNormalize_standard hP hzs.1.1 hcr hv
  obtain ⟨hwr, hwf⟩ := (add_rounds hP hzt.1.2 hzv.1.2).1 w hw
  obtain ⟨z, hz, ez⟩ := ddNormalize_standard hP hzv.1.1 hwr hr
  exact ⟨zs, zt, zv, _, _, z,
    ⟨hzs.2.1, es, hzt.2.1, et, hcf, rfl, hzv.2.1, ev, hwf, rfl⟩, hz, ez⟩

variable {x y s t v : DD} {c w : Real}

/-- The operands can be exchanged. -/
public theorem Trace.comm (h : Trace x y s t v c w) : Trace y x s t v c w :=
  { h with
    s_value := by rw [h.s_value, add_comm]
    t_value := by rw [h.t_value, add_comm] }

/-- Both operands can be negated. -/
public theorem Trace.neg (h : Trace x y s t v c w) :
    Trace x.neg y.neg s.neg t.neg v.neg (-c) (-w) where
  s_normal := normalized_neg h.s_normal
  s_value := by rw [neg_value, h.s_value, neg_add]; rfl
  t_normal := normalized_neg h.t_normal
  t_value := by rw [neg_value, h.t_value, neg_add]; rfl
  c_finite := by simpa only [DD.neg, <- neg_add, abs_neg] using h.c_finite
  c_eq := by simp only [DD.neg, <- neg_add, nearest_neg, h.c_eq]
  v_normal := normalized_neg h.v_normal
  v_value := by rw [neg_value, h.v_value, neg_add]; rfl
  w_finite := by simpa only [DD.neg, <- neg_add, abs_neg] using h.w_finite
  w_eq := by simp only [DD.neg, <- neg_add, nearest_neg, h.w_eq]

/-- The first correction is representable. -/
public theorem Trace.c_mem (h : Trace x y s t v c w) : binary64.repr c := by
  rw [h.c_eq]
  exact nearest_mem binary64 _

/-- The stored sums are exact, so the error of an addition is that of the two
corrections. -/
public theorem Trace.error_le (h : Trace x y s t v c w) {e1 e2 : Real}
    (h1 : |binary64.nearest (s.lo + t.hi) - (s.lo + t.hi)| <= e1)
    (h2 : |binary64.nearest (t.lo + v.lo) - (t.lo + v.lo)| <= e2) :
    |v.hi + w - (x.value + y.value)| <= e1 + e2 := by
  rw [<- h.c_eq] at h1
  rw [<- h.w_eq] at h2
  have hs := h.s_value
  have ht := h.t_value
  have hv := h.v_value
  simp only [DD.value] at hs ht hv ⊢
  rw [show v.hi + w - (x.hi + x.lo + (y.hi + y.lo)) =
    (c - (s.lo + t.hi)) + (w - (t.lo + v.lo)) by linarith]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end Kalyx.Proofs.Binary64DoubleDoubleMath.AddTrace
