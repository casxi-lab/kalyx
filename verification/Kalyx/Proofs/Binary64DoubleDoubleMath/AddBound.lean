module

public import Kalyx.Spec.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange
import Kalyx.Proofs.Binary64DoubleDoubleMath.AddTrace
import Kalyx.Proofs.Binary64DoubleDoubleMath.AddCancellation
import Kalyx.Proofs.Binary64DoubleDoubleMath.AddFar
import Kalyx.Proofs.Binary64DoubleDoubleMath.AddNear
import Mathlib.Util.CountHeartbeats

/-!
# Double-double error bounds: addition and subtraction

Proves that the accurate addition and the subtraction of the specification meet
`DDAddBound` and `DDSubBound` with the published constant `3 u^2 + 13 u^3`, for every
provider of the primitive operations that refines them. The proofs speak of the
algorithms on patterns and import no generated code; the module registers nothing.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.AddBound

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.DoubleDouble
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddTrace
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddCancellation
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddFar
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddNear

variable {x y s t v : DD} {c w : Real}

private theorem positive_bound (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (h0 : 0 < x.hi) (ho : |y.hi| <= x.hi) :
    RelErrorBound (v.hi + w) (x.value + y.value) ddAddError := by
  rcases lt_or_ge (x.hi / 2) (x.hi + y.hi) with hf | hf
  . exact far_bound hx hy h h0 ho hf
  . exact near_bound hx hy h h0 ho hf

/-- The error bound with the larger high part first, of either sign. -/
private theorem ordered_bound (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (ho : |y.hi| <= |x.hi|) :
    RelErrorBound (v.hi + w) (x.value + y.value) ddAddError := by
  rcases lt_trichotomy x.hi 0 with h0 | h0 | h0
  . rw [abs_of_neg h0] at ho
    have hn := positive_bound (normalized_neg hx) (normalized_neg hy) h.neg
      (neg_pos.2 h0) (by rwa [DD.neg, DD.neg, abs_neg])
    rw [neg_value, neg_value] at hn
    change |-v.hi + -w - (-x.value + -y.value)| <= ddAddError * |-x.value + -y.value| at hn
    rwa [show -v.hi + -w - (-x.value + -y.value) = -(v.hi + w - (x.value + y.value)) by ring,
      abs_neg, <- neg_add, abs_neg] at hn
  . have hz : x.hi + y.hi = 0 := by
      rw [h0, abs_zero] at ho
      rw [h0, abs_nonpos_iff.1 ho, add_zero]
    exact relErrorBound_of_eq (exact_of_mem h (by rw [hz]; exact zero_mem binary64)
      (by rw [hz, zero_add]; exact h.t_normal.1))
  . exact positive_bound hx hy h h0 (by rwa [abs_of_pos h0] at ho)

/-- The accurate addition meets its obligation with the constant `3 u^2 + 13 u^3`. -/
public theorem ddAdd_bound {P : Primitives} (h : P.Refines) : DDAddBound P.ddAdd ddAddError := by
  intro a b x y ha hb
  refine ⟨fun r hr => ?_, ddAdd_isSome h ha hb⟩
  obtain ⟨s, t, v, c, w, z, ht, hz, he⟩ := ddAdd_trace h ha hb hr
  refine ⟨z, hz, ?_⟩
  rw [he]
  rcases le_total |y.hi| |x.hi| with ho | ho
  . exact ordered_bound ha.2.1 hb.2.1 ht ho
  . rw [add_comm x.value]
    exact ordered_bound hb.2.1 ha.2.1 ht.comm ho

/-- The subtraction, the addition of the negated operand, meets its obligation with the
same constant. -/
public theorem ddSub_bound {P : Primitives} (h : P.Refines) : DDSubBound P.ddSub ddAddError :=
  (doubleDoubleErrorDomains.2.2.1 P.ddAdd ddAddError).1 (ddAdd_bound h)

end Kalyx.Proofs.Binary64DoubleDoubleMath.AddBound
