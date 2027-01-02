module

public import Kalyx.Statements.Binary64DoubleDouble.Vectors
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64.DoubleDoubleWitnesses
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Kalyx.Proofs.Binary64.IntervalWitnesses
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.TwoSumExact
import Kalyx.Proofs.Binary64DoubleDouble.BitFunctions
import Kalyx.Proofs.Binary64DoubleDouble.Construction
import Kalyx.Proofs.Binary64DoubleDouble.Operations
import Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
import Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange
import Mathlib.Util.CountHeartbeats

/-!
# Concrete results of the extracted double-double arithmetic: proof

The theorem for the registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Vectors`, whose type is exactly that
statement.

No function of the code is unfolded here: the refinement theorems replace each by the
function of the specification with the same meaning, and each table of vectors is a
lemma about that function. The kernel computes the tables that need no provider. In the
others a stored number that is not zero is found from its value: a nonzero value has one
stored number, so a normalization gives the expected one as soon as that is normalized,
has the sum of the operands as its value, and the error of TwoSum is finite. Each step
of a product before the last normalization is exact or rounds to the high part of a
normalized pair. The sign of a zero is computed from the signs of the operands, and a
missing result comes from the overflow threshold, from an infinity or from a pair for
which the error of TwoSum is not finite. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Vectors

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64DoubleDouble
open Kalyx.Statements.Binary64Directed.Delivery (Hold)
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.DoubleDouble
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64.DoubleDoubleWitnesses
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.HalfUlpBounds
open Kalyx.Proofs.Binary64.IntervalWitnesses
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.TwoSumExact
open Kalyx.Proofs.Binary64DoubleDouble.BitFunctions
open Kalyx.Proofs.Binary64DoubleDouble.Construction
open Kalyx.Proofs.Binary64DoubleDouble.Operations
open Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
open Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange

/-! ## From the functions of the specification to the vectors -/

/-- The vectors hold of a run that meets the values of `f` when `f` gives the expected
results. -/
private theorem hold_of {Input Output Expected : Type} {run : Input -> Result Output}
    {meets : Output -> Expected -> Prop} {vectors : List (Prod Input Expected)}
    (f : Input -> Expected) (h : forall w, spec (run w) fun r => meets r (f w))
    (hv : forall v, v ∈ vectors -> f v.1 = v.2) : Hold run meets vectors := by
  intro v hm
  rw [<- hv v hm]
  exact h v.1

/-- A table is proved one entry after another. -/
private theorem entry {A : Type} {p : A -> Prop} {a : A} {l : List A} (h : p a)
    (hl : forall v, v ∈ l -> p v) : forall v, v ∈ a :: l -> p v :=
  List.forall_mem_cons.2 ⟨h, hl⟩

/-- The last entry of a table. -/
private theorem last {A : Type} {p : A -> Prop} {a : A} (h : p a) :
    forall v, v ∈ [a] -> p v :=
  List.forall_mem_singleton.2 h

/-! ## The tables that the kernel computes -/

private theorem finites_values : forall v, v ∈ Vectors.finites -> isFiniteBits v.1 = v.2 := by
  decide

private theorem zeros_values : forall v, v ∈ Vectors.zeros -> isZeroBits v.1 = v.2 := by decide

private theorem negations_values : forall v, v ∈ Vectors.negations -> negateBits v.1 = v.2 := by
  decide

private theorem finiteParts_values :
    forall v, v ∈ Vectors.finiteParts -> finiteBits v.1 = v.2 := by decide

private theorem highs_values : forall v, v ∈ Vectors.highs -> v.1.hi = v.2 := by decide

private theorem lows_values : forall v, v ∈ Vectors.lows -> v.1.lo = v.2 := by decide

private theorem opposites_values :
    forall v, v ∈ Vectors.opposites -> ddNegate v.1 = v.2 := by decide

/-- Equality of the answers of a constructor is decided, so that the kernel can compute
its table. -/
private instance decideAnswer {E T : Type} [DecidableEq E] [DecidableEq T] :
    DecidableEq (Except E T)
  | .ok a, .ok b => decidable_of_iff (a = b) ⟨congrArg _, Except.ok.inj⟩
  | .error a, .error b => decidable_of_iff (a = b) ⟨congrArg _, Except.error.inj⟩
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

private theorem conversions_values :
    forall v, v ∈ Vectors.conversions -> ddFromBinary64 v.1 = v.2 := by decide

/-! ## Normalized pairs -/

/-- A low part below half of the distance from the high part to the other
representable values. That distance is at least `2 ^ (k - 52)` above `2 ^ k`. -/
private theorem normalized_of_gap {x y : Real} (k : Int) (hx : binary64.repr x)
    (hy : binary64.repr y) (ht : |x + y| < binary64.threshold)
    (h1 : (2 : Real) ^ k + 2 * |y| <= |x|) (h2 : 2 * |y| < (2 : Real) ^ (k - 52)) :
    (DD.mk x y).Normalized binary64 := by
  refine ⟨hx, hy, ht, ?_⟩
  change binary64.nearest (x + y) = x
  have hf := nearest_mem binary64 (x + y)
  have hb := nearest_best_all binary64 (z := x + y) hx
  rw [add_sub_cancel_left] at hb
  generalize binary64.nearest (x + y) = f at hf hb ⊢
  have hd : |f - x| <= 2 * |y| := by
    have h := abs_sub_le f (x + y) x
    rw [add_sub_cancel_left, abs_sub_comm f (x + y)] at h
    linarith
  have hr := abs_sub_abs_le_abs_sub x f
  rw [abs_sub_comm] at hr
  have hq := two_zpow_pos (k - 52)
  obtain ⟨m, hm⟩ := repr_multiple binary64 hx (k := k) (by linarith [abs_nonneg y])
  obtain ⟨n, hn⟩ := repr_multiple binary64 hf (k := k) (by linarith)
  change x = (m : Real) * (2 : Real) ^ (k - 52) at hm
  change f = (n : Real) * (2 : Real) ^ (k - 52) at hn
  have he : f - x = ((n - m : Int) : Real) * (2 : Real) ^ (k - 52) := by
    rw [Int.cast_sub, sub_mul, <- hn, <- hm]
  rw [he, abs_mul, abs_of_pos hq] at hd
  have h3 : |((n - m : Int) : Real)| < 1 :=
    lt_of_mul_lt_mul_right (hd.trans_lt (h2.trans_eq (one_mul _).symm)) hq.le
  have h4 : n - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [hn, hm, sub_eq_zero.1 h4]

/-- The value halfway between two neighbours of the binade of `2 ^ k` rounds to the one
with the even significand. -/
private theorem nearest_tie {k N : Int} (hk : -1022 <= k) (hk' : k <= 1023) (h1 : 2 ^ 52 <= N)
    (h2 : N + 1 < 2 ^ 53) :
    (Even N -> binary64.nearest (((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52)) =
      (N : Real) * (2 : Real) ^ (k - 52)) /\
    (Not (Even N) -> binary64.nearest (((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52)) =
      ((N : Real) + 1) * (2 : Real) ^ (k - 52)) := by
  have hq : k - ((binary64.p : Int) - 1) = k - 52 := rfl
  have e1 := two_zpow_binade k
  have e2 : (2 : Real) ^ (k + 1) = 2 ^ 53 * (2 : Real) ^ (k - 52) := by
    rw [two_zpow_succ, e1]
    ring
  have hd := grid_mem (m := N) hk hk' (by rw [abs_of_nonneg (by omega)]; omega)
  have hu := grid_mem (m := N + 1) hk hk' (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Int.cast_add, Int.cast_one] at hu
  have h3 : (2 : Real) ^ 52 <= (N : Real) := by exact_mod_cast h1
  have h4 : (N : Real) + 1 < (2 : Real) ^ 53 := by exact_mod_cast h2
  have hp := two_zpow_pos (k - 52)
  have hlog : Int.log 2 |((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52)| = k := by
    rw [abs_of_pos (mul_pos (by linarith) hp)]
    refine log_eq_of_bounds ?_ ?_
    . rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith) hp.le
    . rw [e2]
      exact mul_lt_mul_of_pos_right (by linarith) hp
  have hulp : binary64.ulp (((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52)) =
      (2 : Real) ^ (k - 52) := by
    rw [Format.ulp, quantumExp_of_ne_zero binary64 (mul_pos (by linarith) hp).ne', hlog,
      max_eq_left (show binary64.emin <= k from hk), hq]
  have hfl : Int.floor (((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52) /
      (2 : Real) ^ (k - 52)) = N := by
    rw [mul_div_cancel_right₀ _ hp.ne', Int.floor_eq_iff]
    constructor <;> linarith
  have hb := (nearest_of_between binary64 (x := ((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52))
    (k := k) (N := N) (by rw [hq, e1]; exact mul_le_mul_of_nonneg_right h3 hp.le)
    (by rwa [hq]) (by rwa [hq]) (by rw [hq]; exact mul_lt_mul_of_pos_right (by linarith) hp)
    (by rw [hq]; exact mul_lt_mul_of_pos_right (by linarith) hp)).2.2
  rw [hq, Format.choose, hulp, hfl, ite_eq_right (by linarith), ite_eq_right (by linarith)] at hb
  exact ⟨fun h => hb.trans (ite_eq_left h), fun h => hb.trans (ite_eq_right h)⟩

/-- A stored number with a nonzero high part has a nonzero value. -/
private theorem value_ne {d : DoubleDoubleBits} {z : DD} (hd : d.Standard z)
    (h : isZeroBits d.hi = false) : Ne z.value 0 := by
  intro hc
  have h0 := hd.2.1.2.2.2
  rw [hc, nearest_self binary64 (zero_mem binary64)] at h0
  rw [(isZeroBits_of_reading hd.1.1).2 h0.symm] at h
  cases h

/-! ## One step of an algorithm -/

variable {P : Primitives}

/-- The normalization of two parts gives the stored number of their sum, when its high part
is not zero and the error of TwoSum is finite. -/
private theorem normalize_stored (hP : P.Refines) {v w : BitVec 64} {x y : Real}
    {d : DoubleDoubleBits} {z : DD} (hv : (ofBits v).toReal = some x)
    (hw : (ofBits w).toReal = some y) (hd : d.Standard z) (he : z.value = x + y)
    (h0 : isZeroBits d.hi = false) (hf : isFiniteBits (P.twoSum v w).2 = true) :
    P.ddNormalize v w = some d := by
  have hr := (add_rounds hP hv hw).2 (by rw [<- he]; exact hd.2.1.2.2.1)
  have hn := (ddNormalize_eq_some (h := v) (l := w)).2
    ⟨(finiteBits_eq_some.1 hr.1).1, hf, rfl⟩
  obtain ⟨z', hz, he'⟩ := ddNormalize_standard hP hv hw hn
  have h := he.trans he'.symm
  rw [hn, (doubleDoubleNormalization.2.2.2.1 _ _ _ _ hz hd h.symm).2.2
    (by rw [<- h]; exact value_ne hd h0)]

/-- `normalize_stored` for parts whose magnitudes total at most `2 ^ 1022`. -/
private theorem normalize_safe (hP : P.Refines) {v w : BitVec 64} {x y : Real}
    {d : DoubleDoubleBits} {z : DD} (hv : (ofBits v).toReal = some x)
    (hw : (ofBits w).toReal = some y) (hd : d.Standard z) (he : z.value = x + y)
    (h0 : isZeroBits d.hi = false) (hs : |x| + |y| <= (2 : Real) ^ (1022 : Int)) :
    P.ddNormalize v w = some d := by
  have hp := two_zpow_pos 1022
  obtain ⟨_, _, h, -⟩ := ddNormalize_safe hP hv hw hs (by rw [domain_eq] at hp ⊢; linarith)
  exact normalize_stored hP hv hw hd he h0 (ddNormalize_eq_some.1 h).2.1

/-- `normalize_stored` for parts of any magnitude, when the high part of the result less
the first operand is representable: every difference in TwoSum is then exact. -/
private theorem normalize_near (hP : P.Refines) {v w : BitVec 64} {x y : Real}
    {d : DoubleDoubleBits} {z : DD} (hv : (ofBits v).toReal = some x)
    (hw : (ofBits w).toReal = some y) (hd : d.Standard z) (he : z.value = x + y)
    (h0 : isZeroBits d.hi = false) (hx : binary64.repr (z.hi - x)) :
    P.ddNormalize v w = some d := by
  have hn := hd.2.1
  have hs := add_nearest_finite binary64 hv hw (by rw [<- he]; exact hn.2.2.1)
  rw [<- he, hn.2.2.2] at hs
  have ht := twoSum_error binary64 hv hw hs hx
    (by rw [<- he, DD.value, add_sub_cancel_left]; exact hn.2.1)
  rw [<- ((primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 v w).2.1] at ht
  exact normalize_stored hP hv hw hd he h0 (finite_of_reading ht)

/-- Two parts with the readings of a stored number are normalized to it, when its high part
is not zero. -/
private theorem normalize_reads (hP : P.Refines) {v w : BitVec 64} {d : DoubleDoubleBits} {z : DD}
    (hv : (ofBits v).toReal = some z.hi) (hw : (ofBits w).toReal = some z.lo)
    (hd : d.Standard z) (h0 : isZeroBits d.hi = false) : P.ddNormalize v w = some d :=
  normalize_near hP hv hw hd rfl h0 (by rw [sub_self]; exact zero_mem binary64)

/-- A stored number with a nonzero high part is its own normalization. -/
private theorem normalize_apart (hP : P.Refines) {h l : BitVec 64} {z : DD}
    (hd : (DoubleDoubleBits.mk h l).Standard z) (h0 : isZeroBits h = false) :
    P.ddNormalize h l = some (.mk h l) :=
  normalize_reads hP hd.1.1 hd.1.2 hd h0

/-- Two parts whose sum is the datum `u`. -/
private theorem normalize_exact (hP : P.Refines) {u v w : BitVec 64} {s x y : Real}
    (hv : (ofBits v).toReal = some x) (hw : (ofBits w).toReal = some y)
    (hu : (ofBits u).toReal = some s) (he : s = x + y) (h0 : isZeroBits u = false) :
    P.ddNormalize v w = some (.mk u 0x0000000000000000#64) :=
  normalize_near hP hv hw (standard_single hu) ((add_zero s).trans he) h0
    (by change binary64.repr (s - x); rw [he, add_sub_cancel_left]; exact toReal_mem hw)

/-- Parts whose sum reaches the overflow threshold have no normalization. -/
private theorem normalize_overflow (hP : P.Refines) {v w : BitVec 64} {x y : Real}
    (hv : (ofBits v).toReal = some x) (hw : (ofBits w).toReal = some y)
    (h : binary64.threshold <= x + y) : P.ddNormalize v w = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun d hd => ?_
  have hr := (add_rounds hP hv hw).1 _
    (finiteBits_eq_some.2 ⟨(ddNormalize_eq_some.1 hd).1, rfl⟩)
  exact absurd (hr.2.trans_le h) (le_abs_self _).not_gt

/-- A rounded sum that is the datum `u`. -/
private theorem add_exact (hP : P.Refines) {u v w : BitVec 64} {s x y : Real}
    (hv : (ofBits v).toReal = some x) (hw : (ofBits w).toReal = some y)
    (hu : (ofBits u).toReal = some s) (he : s = x + y) (h0 : isZeroBits u = false) :
    P.add v w = u := by
  have h := add_toReal binary64 .nearestEven hv hw (by rw [<- he]; exact toReal_mem hu)
  rw [<- hP.1, <- he] at h
  refine eq_of_reading h hu fun hc => ?_
  rw [(isZeroBits_of_reading hu).2 hc] at h0
  cases h0

/-! ## Zeros -/

/-- A zero datum has one pattern. -/
private theorem eq_zeroBits {w : BitVec 64} {s : Bool} (h : ofBits w = .zero s) :
    w = zeroBits s :=
  ofBits_injective_of_ne_nan (h.trans (ofBits_zeroBits s).symm) (by rw [ofBits_zeroBits]; simp)

/-- A sum of two zeros is negative when both are. -/
private theorem add_zeros (hP : P.Refines) (s t : Bool) :
    P.add (zeroBits s) (zeroBits t) = zeroBits (s && t) := by
  refine eq_zeroBits ?_
  rw [hP.1, ofBits_zeroBits, ofBits_zeroBits]
  simp [Format.add, Fp.exact, Exact.add, Exact.zeroSign, Format.deliver]

/-- Zero added to a finite datum other than `-0`, in either order. -/
private theorem add_zero_bits (hP : P.Refines) {w : BitVec 64} {y : Real}
    (hw : (ofBits w).toReal = some y) (h : isZeroBits w = true -> w = zeroBits false) :
    P.add (zeroBits false) w = w /\ P.add w (zeroBits false) = w := by
  cases h0 : isZeroBits w with
  | true =>
    rw [h h0]
    exact And.intro (add_zeros hP false false) (add_zeros hP false false)
  | false =>
    exact And.intro (add_exact hP zero_reading hw hw (zero_add y).symm h0)
      (add_exact hP hw zero_reading hw (add_zero y).symm h0)

/-- The normalization of two opposite parts, whose rounded sum has the sign `s`. -/
private theorem normalize_cancel (hP : P.Refines) {v w : BitVec 64} {x : Real} {s : Bool}
    (hv : (ofBits v).toReal = some x) (hw : (ofBits w).toReal = some (-x))
    (h : P.add v w = zeroBits s) :
    P.ddNormalize v w = some (.mk (zeroBits s) (zeroBits false)) := by
  have hr := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 v w
  have ht := (errorFreeTransformations.2.2.1 binary64 _ _ x (-x) hv hw
    (by rw [add_neg_cancel]; exact zero_mem binary64)).2.2
  rw [<- hr.2.1] at ht
  have h1 : (P.twoSum v w).1 = zeroBits s := h
  have h2 : (P.twoSum v w).2 = zeroBits false := eq_zeroBits ht
  have hf : forall t : Bool, isFiniteBits (zeroBits t) = true := by decide
  refine ddNormalize_eq_some.2 ⟨by rw [h1]; exact hf s, by rw [h2]; exact hf false, ?_⟩
  rw [h1, h2, show canonicalLow (zeroBits false) = zeroBits false by decide]

/-- A zero of either sign reads as zero. -/
private theorem zero_bits (s : Bool) : (ofBits (zeroBits s)).toReal = some 0 := by
  rw [ofBits_zeroBits]
  rfl

/-- The normalization of two zeros. -/
private theorem normalize_zeros (hP : P.Refines) (s t : Bool) :
    P.ddNormalize (zeroBits s) (zeroBits t) = some (.mk (zeroBits (s && t)) (zeroBits false)) :=
  normalize_cancel hP (zero_bits s) (by rw [neg_zero]; exact zero_bits t) (add_zeros hP s t)

/-- The normalization of a finite datum and its negation. -/
private theorem normalize_opposite (hP : P.Refines) {v w : BitVec 64} {x : Real}
    (hv : (ofBits v).toReal = some x) (hw : w = negateBits v) :
    P.ddNormalize v w = some (.mk (zeroBits false) (zeroBits false)) := by
  refine normalize_cancel hP hv (neg_reading hv hw) (eq_zeroBits ?_)
  rw [hw, hP.1, ofBits_neg]
  exact sub_self_nearest binary64 _ hv

/-! ## Readings -/

/-- A normal pattern with a clear sign bit is its significand times the unit in its last
place. -/
private theorem grid_bits {w : BitVec 64} (N : Nat) (i : Int)
    (h : signBit w = false /\ Ne (expField w) 0 /\ expField w < 2047 /\
      2 ^ 52 + fracField w = N /\ (expField w : Int) - 1075 = i) :
    (ofBits w).toReal = some ((N : Real) * (2 : Real) ^ i) := by
  obtain ⟨hs, h0, h1, rfl, rfl⟩ := h
  exact normal_reading ⟨hs, rfl, rfl, h0, h1⟩

private theorem one_bits : (ofBits 0x3ff0000000000000#64).toReal = some ((2 : Real) ^ (0 : Int)) :=
  pow_reading (by decide)

private theorem two_bits : (ofBits 0x4000000000000000#64).toReal = some ((2 : Real) ^ (1 : Int)) :=
  pow_reading (by decide)

private theorem small_bits :
    (ofBits 0x3c30000000000000#64).toReal = some ((2 : Real) ^ (-60 : Int)) :=
  pow_reading (by decide)

private theorem twice_small_bits :
    (ofBits 0x3c40000000000000#64).toReal = some ((2 : Real) ^ (-59 : Int)) :=
  pow_reading (by decide)

private theorem half_ulp_bits :
    (ofBits 0x3ca0000000000000#64).toReal = some ((2 : Real) ^ (-53 : Int)) :=
  pow_reading (by decide)

/-- `1 + 2 ^ (-52)`. -/
private theorem next_bits : (ofBits 0x3ff0000000000001#64).toReal =
    some (((2 ^ 52 + 1 : Nat) : Real) * (2 : Real) ^ (-52 : Int)) :=
  grid_bits _ _ (by decide)

/-- `1 + 2 ^ (-51)`. -/
private theorem second_bits : (ofBits 0x3ff0000000000002#64).toReal =
    some (((2 ^ 52 + 2 : Nat) : Real) * (2 : Real) ^ (-52 : Int)) :=
  grid_bits _ _ (by decide)

private theorem max_bits : (ofBits 0x7fefffffffffffff#64).toReal = some binary64.maxFinite := by
  have h : ((2 ^ 53 - 1 : Nat) : Real) = 2 ^ 53 - 1 := by norm_num
  rw [grid_bits (w := 0x7fefffffffffffff#64) (2 ^ 53 - 1) 971 (by decide), h]
  rfl

/-- The largest finite datum and the overflow threshold in units of `2 ^ 970`. -/
private theorem max_units :
    binary64.maxFinite = (2 ^ 54 - 2) * (2 : Real) ^ (970 : Int) /\
      binary64.threshold = binary64.maxFinite + (2 : Real) ^ (970 : Int) := by
  refine And.intro ?_ rfl
  change (2 ^ 53 - 1) * (2 : Real) ^ (970 + 1 : Int) = _
  rw [two_zpow_succ]
  ring

/-- The largest finite datum and half a unit in its last place do not exceed its double. -/
private theorem units_double {t : Real} (ht : 0 < t) :
    (2 ^ 54 - 2) * t + t <= (2 ^ 54 - 2) * t * 2 := by
  linarith

/-- The largest finite datum is above the power of two that opens its binade by at least
twice a low part below half a unit in its last place. -/
private theorem units_gap {t y : Real} (h0 : 0 < y) (h : y < t) :
    2 ^ 53 * t + 2 * y <= (2 ^ 54 - 2) * t := by
  linarith

/-- The largest finite datum times `2 ^ (-53)` is at least half a unit in its last
place. -/
private theorem units_correction {t : Real} (ht : 0 < t) :
    (2 ^ 54 - 2) * t + t <= (2 ^ 54 - 2) * t + (2 ^ 54 - 2) * t * (2 : Real) ^ (-53 : Int) := by
  have h : (1 : Real) <= (2 ^ 54 - 2) * (2 : Real) ^ (-53 : Int) := by norm_num
  have h1 := mul_le_mul_of_nonneg_right h ht.le
  rw [one_mul, mul_right_comm] at h1
  exact add_le_add le_rfl h1

/-! ## Stored numbers with a nonzero low part -/

/-- A power of two with a low part that is a power of two below half an ulp. -/
private theorem pow_pair {v w : BitVec 64} {k i : Int}
    (hv : (ofBits v).toReal = some ((2 : Real) ^ k))
    (hw : (ofBits w).toReal = some ((2 : Real) ^ i))
    (h : -1022 <= k /\ k <= 1023 /\ i + 1 < k - 52) :
    (DoubleDoubleBits.mk v w).Standard (DD.mk ((2 : Real) ^ k) ((2 : Real) ^ i)) := by
  refine standard_of_normalized (normalized_pow_add h.1 h.2.1 (toReal_mem hw) (two_zpow_pos i) ?_)
    hv hw (two_zpow_pos i).ne'
  rw [<- two_zpow_succ]
  exact zpow_lt_zpow_right₀ (by norm_num) h.2.2

/-- `(1, 2 ^ (-60))`. -/
private theorem one_pair :
    (DoubleDoubleBits.mk 0x3ff0000000000000#64 0x3c30000000000000#64).Standard
      (DD.mk ((2 : Real) ^ (0 : Int)) ((2 : Real) ^ (-60 : Int))) :=
  pow_pair one_bits small_bits (by norm_num)

/-- `(2, 2 ^ (-59))`. -/
private theorem two_pair :
    (DoubleDoubleBits.mk 0x4000000000000000#64 0x3c40000000000000#64).Standard
      (DD.mk ((2 : Real) ^ (1 : Int)) ((2 : Real) ^ (-59 : Int))) :=
  pow_pair two_bits twice_small_bits (by norm_num)

/-- `(2 ^ (-60), 2 ^ (-120))`. -/
private theorem small_pair :
    (DoubleDoubleBits.mk 0x3c30000000000000#64 0x3870000000000000#64).Standard
      (DD.mk ((2 : Real) ^ (-60 : Int)) ((2 : Real) ^ (-120 : Int))) :=
  pow_pair small_bits (pow_reading (by decide)) (by norm_num)

/-- A real of magnitude at most `2` is below the overflow threshold. -/
private theorem below_threshold {x : Real} (h : |x| <= 2) : |x| < binary64.threshold := by
  have h2 := le_maxFinite binary64 (toReal_mem two_bits)
  rw [zpow_one] at h2
  exact (h.trans h2).trans_lt (maxFinite_lt_threshold binary64)

/-- `(1, -2 ^ (-60))`. -/
private theorem below_one_pair :
    (DoubleDoubleBits.mk 0x3ff0000000000000#64 0xbc30000000000000#64).Standard
      (DD.mk ((2 : Real) ^ (0 : Int)) (-(2 : Real) ^ (-60 : Int))) := by
  have hl := neg_reading (w := 0xbc30000000000000#64) small_bits (by decide)
  refine standard_of_normalized (normalized_of_gap (-1) (toReal_mem one_bits) (toReal_mem hl)
    (below_threshold ?_) ?_ ?_) one_bits hl (neg_ne_zero.2 (two_zpow_pos _).ne') <;>
    norm_num [abs_le]

/-- `(1 + 2 ^ (-51), 2 ^ (-104))`, the square of `1 + 2 ^ (-52)`. -/
private theorem square_pair :
    (DoubleDoubleBits.mk 0x3ff0000000000002#64 0x3970000000000000#64).Standard
      (DD.mk (((2 ^ 52 + 2 : Nat) : Real) * (2 : Real) ^ (-52 : Int))
        ((2 : Real) ^ (-104 : Int))) := by
  have hl := pow_reading (w := 0x3970000000000000#64) (k := -104) (by decide)
  refine standard_of_normalized (normalized_of_gap 0 (toReal_mem second_bits) (toReal_mem hl)
    (below_threshold ?_) ?_ ?_) second_bits hl (two_zpow_pos _).ne' <;>
    norm_num [abs_le]

/-- `(1 + 2 ^ (-51), -2 ^ (-53))`: the value lies halfway between two data and rounds up,
to the even significand. -/
private theorem tie_up_pair :
    (DoubleDoubleBits.mk 0x3ff0000000000002#64 0xbca0000000000000#64).Standard
      (DD.mk (((2 ^ 52 + 2 : Nat) : Real) * (2 : Real) ^ (-52 : Int))
        (-(2 : Real) ^ (-53 : Int))) := by
  have hl := neg_reading (w := 0xbca0000000000000#64) half_ulp_bits (by decide)
  have hn := (nearest_tie (k := 0) (N := 2 ^ 52 + 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by decide)
  refine standard_of_normalized ⟨toReal_mem second_bits, toReal_mem hl, below_threshold ?_, ?_⟩
    second_bits hl (neg_ne_zero.2 (two_zpow_pos _).ne')
  . norm_num [DD.value, abs_le]
  . convert hn using 1 <;> norm_num [DD.value]

/-- `(2 ^ (-53), 2 ^ (-106))`: the value lies halfway between two data and rounds down,
to the even significand. -/
private theorem tie_down_pair :
    (DoubleDoubleBits.mk 0x3ca0000000000000#64 0x3950000000000000#64).Standard
      (DD.mk ((2 : Real) ^ (-53 : Int)) ((2 : Real) ^ (-106 : Int))) := by
  have hl := pow_reading (w := 0x3950000000000000#64) (k := -106) (by decide)
  have hn := (nearest_tie (k := -53) (N := 2 ^ 52) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 (by decide)
  refine standard_of_normalized ⟨toReal_mem half_ulp_bits, toReal_mem hl, below_threshold ?_, ?_⟩
    half_ulp_bits hl (two_zpow_pos _).ne'
  . norm_num [DD.value, abs_le]
  . convert hn using 1 <;> norm_num [DD.value]

/-- The largest finite datum with a positive low part below half an ulp. -/
private theorem max_pair {w : BitVec 64} {y : Real} (hw : (ofBits w).toReal = some y)
    (h0 : 0 < y) (h : y < (2 : Real) ^ (970 : Int)) :
    (DoubleDoubleBits.mk 0x7fefffffffffffff#64 w).Standard (DD.mk binary64.maxFinite y) := by
  obtain ⟨h1, h2⟩ := max_units
  have hm := maxFinite_pos binary64
  have h3 : (2 : Real) ^ (1023 : Int) = 2 ^ 53 * (2 : Real) ^ (970 : Int) := by
    rw [show (1023 : Int) = ((53 : Nat) : Int) + 970 by norm_num, two_zpow_add, zpow_natCast]
  have h4 : (2 : Real) ^ (1023 - 52 : Int) = 2 * (2 : Real) ^ (970 : Int) := two_zpow_succ 970
  refine standard_of_normalized (normalized_of_gap 1023 (toReal_mem max_bits) (toReal_mem hw)
    ?_ ?_ ?_) max_bits hw h0.ne'
  . rw [abs_of_pos (add_pos hm h0), h2]
    linarith
  . rw [abs_of_pos h0, abs_of_pos hm, h1, h3]
    exact units_gap h0 h
  . rw [abs_of_pos h0, h4]
    linarith

/-! ## Normalizations -/

/-- The corner of TwoSum: the rounded sum is finite and the error is not. -/
private theorem corner_normalization (hP : P.Refines) :
    P.ddNormalize 0xfca8000000000000#64 0x7fefffffffffffff#64 = none := by
  have h := (intervalWitnesses.2.2.1 P hP).2.2.1
  unfold Primitives.sumCorner at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  unfold Primitives.ddNormalize
  simp only [h.2, Bool.and_false, Bool.false_eq_true, ite_false]

/-- The parts of the corner in the other order, whose sum lies halfway between two
data. -/
private theorem turned_corner (hP : P.Refines) :
    exists z : DD, (DoubleDoubleBits.mk 0x7feffffffffffffe#64 0xfc90000000000000#64).Standard z /\
      P.ddNormalize 0x7fefffffffffffff#64 0xfca8000000000000#64 =
        some (.mk 0x7feffffffffffffe#64 0xfc90000000000000#64) := by
  obtain ⟨x, y, hx, hy, he, -⟩ := doubleDoubleWitnesses.2.2.2.1
  have hc := hy.1.1
  have hw := neg_reading (w := 0xfca8000000000000#64) hc (by decide)
  have h0 := lo_eq_of_standard hy zero_reading
  have h1 := hi_eq_of_standard hx (grid_bits (2 ^ 53 - 2) 971 (by decide))
  refine ⟨x, hx, normalize_near hP max_bits hw hx ?_ (by decide) ?_⟩
  . rw [DD.value, DD.value, h0] at he
    rw [DD.value]
    linarith
  . have h2 : binary64.maxFinite = (2 ^ 53 - 1) * (2 : Real) ^ (971 : Int) := rfl
    have h3 : x.hi - binary64.maxFinite = -(2 : Real) ^ (971 : Int) := by
      rw [h1, h2, Nat.cast_sub (by norm_num)]
      push_cast
      ring
    rw [h3]
    exact neg_mem binary64 (two_zpow_mem binary64 (by decide) (by decide))

/-- An infinity and `1` have no normalization. -/
private theorem infinite_normalization (hP : P.Refines) :
    P.ddNormalize 0x7ff0000000000000#64 0x3ff0000000000000#64 = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun d hd => ?_
  obtain ⟨v, hv⟩ := reading_of_finite (ddNormalize_eq_some.1 hd).1
  change (ofBits (P.add (infBits false) _)).toReal = some v at hv
  rw [hP.1, ofBits_infBits, Format.add, exact_of_toReal one_bits] at hv
  simp [Fp.exact, Exact.add, Format.deliver, Fp.toReal] at hv

/-- `2 ^ 1021 + 2 ^ 1021 = 2 ^ 1022`. -/
private theorem large_normalization (hP : P.Refines) :
    P.ddNormalize 0x7fc0000000000000#64 0x7fc0000000000000#64 =
      some (.mk 0x7fd0000000000000#64 0x0000000000000000#64) :=
  have h := pow_reading (w := 0x7fc0000000000000#64) (k := 1021) (by decide)
  normalize_exact hP h h (pow_reading (k := 1022) (by decide))
    ((two_zpow_succ 1021).trans (two_mul _)) (by decide)

private theorem normalizations_values (hP : P.Refines) :
    forall v, v ∈ Vectors.normalizations -> P.ddNormalize v.1.1 v.1.2 = v.2 := by
  have h1 : |(2 : Real) ^ (-60 : Int)| + |(2 : Real) ^ (0 : Int)| <= (2 : Real) ^ (1022 : Int) :=
    le_trans (by norm_num) (two_zpow_le_two_zpow (show (1 : Int) <= 1022 by norm_num))
  obtain ⟨_, -, h4⟩ := turned_corner hP
  exact entry (normalize_safe hP small_bits one_bits one_pair (add_comm _ _) (by decide) h1) <|
    entry (normalize_exact hP one_bits one_bits two_bits (by norm_num) (by decide)) <|
    entry (corner_normalization hP) <| entry h4 <| last (infinite_normalization hP)

/-! ## Constructions -/

/-- `ddFromParts` of finite parts is their normalization. -/
private theorem fromParts_eq {v w : BitVec 64} {o : Option DoubleDoubleBits}
    (h : (isFiniteBits v && isFiniteBits w) = true) (ho : P.ddNormalize v w = o) :
    P.ddFromParts v w = .ok o := by
  rw [Primitives.ddFromParts, ite_eq_left h, ho]

/-- `ddFromParts` of a part that is not finite is a fault. -/
private theorem fromParts_fault {v w : BitVec 64}
    (h : Not ((isFiniteBits v && isFiniteBits w) = true)) :
    P.ddFromParts v w = .error .outsideDomain :=
  ite_eq_right h

private theorem constructions_values (hP : P.Refines) :
    forall v, v ∈ Vectors.constructions -> P.ddFromParts v.1.1 v.1.2 = v.2 := by
  have h2 := neg_reading (w := 0xbcb0000000000000#64)
    (pow_reading (w := 0x3cb0000000000000#64) (k := -52) (by decide)) (by decide)
  have hb := grid_bits (w := 0x3fffffffffffffff#64) (2 ^ 53 - 1) (-52) (by decide)
  have h3 : P.ddNormalize 0x3ff0000000000001#64 0x3ca0000000000000#64 =
      some (.mk 0x3ff0000000000002#64 0xbca0000000000000#64) := by
    refine normalize_near hP next_bits half_ulp_bits tie_up_pair ?_ (by decide) ?_
    . norm_num [DD.value]
    . have h := two_zpow_mem binary64 (k := -52) (by decide) (by decide)
      convert h using 1
      norm_num
  have h7 := pow_reading (w := 0x7c90000000000000#64) (k := 970) (by decide)
  have hl := grid_bits (w := 0x7c8fffffffffffff#64) (2 ^ 53 - 1) 917 (by decide)
  have h8 := two_zpow_pos 917
  have hr : (2 : Real) ^ (970 : Int) = 2 ^ 53 * (2 : Real) ^ (917 : Int) := by
    rw [show (970 : Int) = ((53 : Nat) : Int) + 917 by norm_num, two_zpow_add, zpow_natCast]
  rw [Nat.cast_sub (by norm_num), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hl
  have hm := max_pair hl (mul_pos (by norm_num) h8)
    (by rw [hr]; exact mul_lt_mul_of_pos_right (by norm_num) h8)
  exact entry (fromParts_eq (by decide) (normalize_apart hP one_pair (by decide))) <|
    entry (fromParts_eq (by decide)
      (normalize_exact hP two_bits h2 hb (by norm_num) (by decide))) <|
    entry (fromParts_eq (by decide) h3) <|
    entry (fromParts_eq (by decide) (normalize_zeros hP true true)) <|
    entry (fromParts_eq (by decide)
      (normalize_exact hP one_bits (zero_bits true) one_bits (add_zero _).symm (by decide))) <|
    entry (fromParts_eq (by decide) (large_normalization hP)) <|
    entry (fromParts_eq (by decide) (normalize_overflow hP max_bits h7 max_units.2.le)) <|
    entry (fromParts_eq (by decide) (normalize_apart hP hm (by decide))) <|
    entry (fromParts_eq (by decide) (corner_normalization hP)) <|
    entry (fromParts_fault (by decide)) <| last (fromParts_fault (by decide))

/-! ## Sums and differences -/

/-- A stored low part is not changed by the addition of zero. -/
private theorem low_bits (hP : P.Refines) {h l : BitVec 64} {z : DD}
    (hd : (DoubleDoubleBits.mk h l).Standard z) :
    P.add (zeroBits false) l = l /\ P.add l (zeroBits false) = l :=
  add_zero_bits hP hd.1.2 fun h => hd.2.2 ((isZeroBits_of_reading hd.1.2).1 h)

/-- A sum with one correction, `l`: the high parts sum to `h` with the error `u`, the low
ones to the datum `t`, and `u` and `t` to `l`. -/
private theorem add_apart (hP : P.Refines) {a b : DoubleDoubleBits} {h l t u : BitVec 64}
    {z : DD} (hs : P.ddNormalize a.hi b.hi = some (.mk h u))
    (ht : P.ddNormalize a.lo b.lo = some (.mk t (zeroBits false))) (hc : P.add u t = l)
    (hd : (DoubleDoubleBits.mk h l).Standard z) (h0 : isZeroBits h = false) :
    P.ddAdd a b = some (.mk h l) := by
  have hf : finiteBits l = some l := finiteBits_eq_some.2 ⟨finite_of_reading hd.1.2, rfl⟩
  simp only [Primitives.ddAdd, hs, ht, hc, hf, normalize_apart hP hd h0, (low_bits hP hd).1,
    Option.bind_eq_bind, Option.bind_some]

/-- A sum with two corrections, `t` and `l`, after an exact sum `h` of the high parts. -/
private theorem add_tail (hP : P.Refines) {a b r : DoubleDoubleBits} {h l t v : BitVec 64}
    {z : DD} (hs : P.ddNormalize a.hi b.hi = some (.mk h (zeroBits false)))
    (ht : P.ddNormalize a.lo b.lo = some (.mk t l))
    (hd : (DoubleDoubleBits.mk t l).Standard z) (h0 : isZeroBits t = false)
    (hv : P.ddNormalize h t = some (.mk v (zeroBits false)))
    (hr : P.ddNormalize v l = some r) : P.ddAdd a b = some r := by
  have hf : finiteBits l = some l := finiteBits_eq_some.2 ⟨finite_of_reading hd.1.2, rfl⟩
  have hg : finiteBits t = some t := finiteBits_eq_some.2 ⟨finite_of_reading hd.1.1, rfl⟩
  have hc := (add_zero_bits hP hd.1.1 fun h => absurd h (by rw [h0]; decide)).1
  simp only [Primitives.ddAdd, hs, ht, hc, hg, hv, (low_bits hP hd).2, hf, hr,
    Option.bind_eq_bind, Option.bind_some]

/-- A sum of parts that cancel is `+0`, also when the high parts are two negative
zeros. -/
private theorem add_cancel (hP : P.Refines) {a b : DoubleDoubleBits} {s : Bool}
    (hs : P.ddNormalize a.hi b.hi = some (.mk (zeroBits s) (zeroBits false)))
    (ht : P.ddNormalize a.lo b.lo = some (.mk (zeroBits false) (zeroBits false))) :
    P.ddAdd a b = some (.mk (zeroBits false) (zeroBits false)) := by
  have hf : finiteBits (zeroBits false) = some (zeroBits false) := by decide
  simp only [Primitives.ddAdd, hs, ht, add_zeros hP, normalize_zeros hP, hf, Bool.and_self,
    Bool.and_false, Option.bind_eq_bind, Option.bind_some]

/-- A sum whose high parts have no normalization has no result. -/
private theorem add_none {a b : DoubleDoubleBits} (h : P.ddNormalize a.hi b.hi = none) :
    P.ddAdd a b = none := by
  simp only [Primitives.ddAdd, h, Option.bind_eq_bind, Option.bind_none]

/-- `(1, 2 ^ (-53)) + (-(1 + 2 ^ (-52)), 2 ^ (-106)) = -2 ^ (-53) + 2 ^ (-106)`: the last
normalization changes the high part. -/
private theorem renormalized_sum (hP : P.Refines) :
    P.ddAdd (.mk 0x3ff0000000000000#64 0x3ca0000000000000#64)
        (.mk 0xbff0000000000001#64 0x3950000000000000#64) =
      some (.mk 0xbc9fffffffffffff#64 0x0000000000000000#64) := by
  have h1 := neg_reading (w := 0xbff0000000000001#64) next_bits (by decide)
  have h2 := neg_reading (w := 0xbcb0000000000000#64)
    (pow_reading (w := 0x3cb0000000000000#64) (k := -52) (by decide)) (by decide)
  have h3 := neg_reading (w := 0xbca0000000000000#64) half_ulp_bits (by decide)
  have h4 := neg_reading (w := 0xbc9fffffffffffff#64)
    (grid_bits (w := 0x3c9fffffffffffff#64) (2 ^ 53 - 1) (-106) (by decide)) (by decide)
  exact add_tail hP (normalize_exact hP one_bits h1 h2 (by norm_num) (by decide))
    (normalize_apart hP tie_down_pair (by decide)) tie_down_pair (by decide)
    (normalize_exact hP h2 half_ulp_bits h3 (by norm_num) (by decide))
    (normalize_exact hP h3 tie_down_pair.1.2 h4 (by norm_num) (by decide))

/-- The largest finite datum with the low part `2 ^ 969`, and `2 ^ 969`: the high sum is
finite, and its error and the low part reach the overflow threshold with it. -/
private theorem late_overflow (hP : P.Refines) :
    P.ddAdd (.mk 0x7fefffffffffffff#64 0x7c80000000000000#64)
      (.mk 0x7c80000000000000#64 0x0000000000000000#64) = none := by
  have h1 := pow_reading (w := 0x7c80000000000000#64) (k := 969) (by decide)
  have h2 := pow_reading (w := 0x7c90000000000000#64) (k := 970) (by decide)
  have h3 := max_pair h1 (two_zpow_pos _) (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have hs := normalize_apart hP h3 (by decide)
  have ht := normalize_apart hP (standard_single h1) (by decide)
  have hc : P.add 0x7c80000000000000#64 0x7c80000000000000#64 = 0x7c90000000000000#64 :=
    add_exact hP h1 h1 h2 ((two_zpow_succ 969).trans (two_mul _)) (by decide)
  have hf : finiteBits 0x7c90000000000000#64 = some 0x7c90000000000000#64 := by decide
  have hv := normalize_overflow hP max_bits h2 max_units.2.le
  simp only [Primitives.ddAdd, hs, ht, hc, hf, hv, Option.bind_eq_bind, Option.bind_some,
    Option.bind_none]

/-- `1 - 1` with the low parts `2 ^ (-60)` and `-2 ^ (-60)`. -/
private theorem total_cancellation (hP : P.Refines) :
    P.ddAdd (.mk 0x3ff0000000000000#64 0x3c30000000000000#64)
        (.mk 0xbff0000000000000#64 0xbc30000000000000#64) =
      some (.mk 0x0000000000000000#64 0x0000000000000000#64) :=
  add_cancel hP (normalize_opposite hP one_bits (by decide))
    (normalize_opposite hP small_bits (by decide))

/-- Two negative zeros. -/
private theorem negative_zeros_sum (hP : P.Refines) :
    P.ddAdd (.mk 0x8000000000000000#64 0x0000000000000000#64)
        (.mk 0x8000000000000000#64 0x0000000000000000#64) =
      some (.mk 0x0000000000000000#64 0x0000000000000000#64) :=
  add_cancel (s := true) hP (normalize_zeros hP true true) (normalize_zeros hP false false)

/-- `2 ^ 1021 + 2 ^ 1021 = 2 ^ 1022`. -/
private theorem large_sum (hP : P.Refines) :
    P.ddAdd (.mk 0x7fc0000000000000#64 0x0000000000000000#64)
        (.mk 0x7fc0000000000000#64 0x0000000000000000#64) =
      some (.mk 0x7fd0000000000000#64 0x0000000000000000#64) :=
  have hd := standard_single (pow_reading (w := 0x7fd0000000000000#64) (k := 1022) (by decide))
  add_apart hP (large_normalization hP) (normalize_zeros hP false false) (low_bits hP hd).1 hd
    (by decide)

private theorem sums_values (hP : P.Refines) :
    forall v, v ∈ Vectors.sums -> P.ddAdd v.1.1 v.1.2 = v.2 := by
  have zeros := normalize_zeros hP false false
  have one := normalize_apart hP (standard_single one_bits) (by decide)
  have small := normalize_apart hP (standard_single small_bits) (by decide)
  have zero_one := normalize_exact hP zero_reading one_bits one_bits (zero_add _).symm (by decide)
  have zero_small := normalize_exact hP zero_reading small_bits small_bits (zero_add _).symm
    (by decide)
  have low := low_bits hP one_pair
  have tail := normalize_apart hP small_pair (by decide)
  obtain ⟨_, hz, turned⟩ := turned_corner hP
  obtain ⟨_, _, -, -, -, overflow⟩ := doubleDoubleWitnesses.2.2.2.1
  exact entry (doubleDoubleWitnesses.2.2.1 P hP).1 <|
    entry (add_apart hP one small low.1 one_pair (by decide)) <|
    entry (add_apart hP zero_one zero_small low.1 one_pair (by decide)) <|
    entry (add_apart hP (normalize_apart hP one_pair (by decide)) zeros low.2 one_pair
      (by decide)) <|
    entry (add_tail hP (normalize_opposite hP one_bits (by decide)) tail small_pair (by decide)
      zero_small tail) <|
    entry (renormalized_sum hP) <| entry (total_cancellation hP) <|
    entry (negative_zeros_sum hP) <| entry (large_sum hP) <|
    entry (add_none (corner_normalization hP)) <|
    entry (add_apart hP turned zeros (low_bits hP hz).2 hz (by decide)) <|
    entry (overflow P hP) <| last (late_overflow hP)

/-- A difference is the sum with the negated operand. -/
private theorem sub_eq {a b c : DoubleDoubleBits} {o : Option DoubleDoubleBits}
    (hc : ddNegate b = c) (h : P.ddAdd a c = o) : P.ddSub a b = o := by
  rw [Primitives.ddSub, hc, h]

/-- `(2, 0) + (-1, -2 ^ (-60)) = (1, -2 ^ (-60))`. -/
private theorem low_difference (hP : P.Refines) :
    P.ddAdd (.mk 0x4000000000000000#64 0x0000000000000000#64)
        (.mk 0xbff0000000000000#64 0xbc30000000000000#64) =
      some (.mk 0x3ff0000000000000#64 0xbc30000000000000#64) := by
  have h1 := neg_reading (w := 0xbff0000000000000#64) one_bits (by decide)
  have h2 := neg_reading (w := 0xbc30000000000000#64) small_bits (by decide)
  exact add_apart hP (normalize_exact hP two_bits h1 one_bits (by norm_num) (by decide))
    (normalize_exact hP zero_reading h2 h2 (zero_add _).symm (by decide))
    (low_bits hP below_one_pair).1 below_one_pair (by decide)

/-- The sum whose high parts are the corner of TwoSum. -/
private theorem corner_sum (hP : P.Refines) :
    P.ddAdd (.mk 0xfca8000000000000#64 0x0000000000000000#64)
      (.mk 0x7fefffffffffffff#64 0x0000000000000000#64) = none :=
  add_none (corner_normalization hP)

private theorem differences_values (hP : P.Refines) :
    forall v, v ∈ Vectors.differences -> P.ddSub v.1.1 v.1.2 = v.2 :=
  entry (sub_eq (by decide) (total_cancellation hP)) <|
    entry (sub_eq (by decide) (low_difference hP)) <|
    entry (sub_eq (by decide) (negative_zeros_sum hP)) <|
    entry (sub_eq (by decide) (large_sum hP)) <|
    last (sub_eq (by decide) (corner_sum hP))

/-! ## Products -/

/-- The real `z` lies below the overflow threshold and rounds to `v`. -/
private def RoundsTo (z v : Real) : Prop := |z| < binary64.threshold /\ binary64.nearest z = v

/-- A representable real rounds to itself. -/
private theorem exact_to {z v : Real} (hv : binary64.repr v) (h : z = v) : RoundsTo z v := by
  subst h
  exact And.intro ((abs_le.2 ⟨neg_maxFinite_le binary64 hv, le_maxFinite binary64 hv⟩).trans_lt
    (maxFinite_lt_threshold binary64)) (nearest_self binary64 hv)

private theorem exact_zero {z : Real} (h : z = 0) : RoundsTo z 0 :=
  exact_to (zero_mem binary64) h

/-- What one rounded operation gives: its result passes the check `finite`. -/
private theorem step_reading {w : BitVec 64} {z v : Real} (h : Rounds w z) (hz : RoundsTo z v) :
    finiteBits w = some w /\ (ofBits w).toReal = some v := by
  have hr := h.2 hz.1
  rwa [hz.2] at hr

/-- A product up to its last normalization, by the readings of the six results before
it. -/
private theorem mul_steps (hP : P.Refines) {a b : DoubleDoubleBits} {x y : DD}
    {p e t0 t1 c2 c3 : Real} (ha : a.Reads x) (hb : b.Reads y) (hp : RoundsTo (x.hi * y.hi) p)
    (he : RoundsTo (x.hi * y.hi + -p) e) (h0 : RoundsTo (x.lo * y.lo) t0)
    (h1 : RoundsTo (x.hi * y.lo + t0) t1) (h2 : RoundsTo (x.lo * y.hi + t1) c2)
    (h3 : RoundsTo (e + c2) c3) :
    exists v w : BitVec 64, (ofBits v).toReal = some p /\ (ofBits w).toReal = some c3 /\
      P.ddMul a b = P.ddNormalize v w := by
  have s1 := step_reading (mul_rounds hP ha.1 hb.1) hp
  have s2 := step_reading (fma_rounds hP ha.1 hb.1 (neg_reading s1.2 rfl)) he
  have s3 := step_reading (mul_rounds hP ha.2 hb.2) h0
  have s4 := step_reading (fma_rounds hP ha.1 hb.2 s3.2) h1
  have s5 := step_reading (fma_rounds hP ha.2 hb.1 s4.2) h2
  have s6 := step_reading (add_rounds hP s2.2 s5.2) h3
  refine ⟨_, _, s1.2, s6.2, ?_⟩
  simp only [Primitives.ddMul, Primitives.twoProduct, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1,
    Option.bind_eq_bind, Option.bind_some]

/-- The product of two numbers without low parts is the stored number of the exact
product. -/
private theorem mul_singles (hP : P.Refines) {v w : BitVec 64} {x y : Real}
    {r : DoubleDoubleBits} {z : DD} (hv : (ofBits v).toReal = some x)
    (hw : (ofBits w).toReal = some y) (hr : r.Standard z) (h0 : isZeroBits r.hi = false)
    (h : x * y = z.value) :
    P.ddMul (.mk v 0x0000000000000000#64) (.mk w 0x0000000000000000#64) = some r := by
  have hn := hr.2.1
  have hp : RoundsTo (x * y) z.hi := by
    rw [h]
    exact hn.2.2
  have he : x * y + -z.hi = z.lo := by
    rw [h, DD.value]
    ring
  obtain ⟨_, _, h1, h2, h3⟩ := mul_steps hP (a := .mk v 0x0000000000000000#64)
    (b := .mk w 0x0000000000000000#64) (x := DD.mk x 0) (y := DD.mk y 0)
    ⟨hv, zero_reading⟩ ⟨hw, zero_reading⟩ hp (exact_to hn.2.1 he) (exact_zero (by simp))
    (exact_zero (by simp)) (exact_zero (by simp)) (exact_to hn.2.1 (add_zero _))
  rw [h3]
  exact normalize_reads hP h1 h2 hr h0

/-- `2 * (1 + 2 ^ (-60))`. -/
private theorem right_low_product (hP : P.Refines) :
    P.ddMul (.mk 0x4000000000000000#64 0x0000000000000000#64)
        (.mk 0x3ff0000000000000#64 0x3c30000000000000#64) =
      some (.mk 0x4000000000000000#64 0x3c40000000000000#64) := by
  have hm := toReal_mem twice_small_bits
  obtain ⟨_, _, h1, h2, h3⟩ := mul_steps hP
    (a := .mk 0x4000000000000000#64 0x0000000000000000#64)
    (b := .mk 0x3ff0000000000000#64 0x3c30000000000000#64)
    (x := DD.mk ((2 : Real) ^ (1 : Int)) 0) (y := DD.mk ((2 : Real) ^ (0 : Int)) _)
    ⟨two_bits, zero_reading⟩ one_pair.1 (exact_to (toReal_mem two_bits) (by norm_num))
    (exact_zero (by norm_num)) (exact_zero (by norm_num)) (exact_to hm (by norm_num))
    (exact_to hm (by norm_num)) (exact_to hm (by norm_num))
  rw [h3]
  exact normalize_reads hP h1 h2 two_pair (by decide)

/-- The square of `(1, 2 ^ (-53))`, `1 + 2 ^ (-52)` after the rounding of
`2 ^ (-53) + 2 ^ (-106)` to `2 ^ (-53)`. -/
private theorem rounded_square (hP : P.Refines) :
    P.ddMul (.mk 0x3ff0000000000000#64 0x3ca0000000000000#64)
        (.mk 0x3ff0000000000000#64 0x3ca0000000000000#64) =
      some (.mk 0x3ff0000000000001#64 0x0000000000000000#64) := by
  have hr : (DoubleDoubleBits.mk 0x3ff0000000000000#64 0x3ca0000000000000#64).Reads
      (DD.mk ((2 : Real) ^ (0 : Int)) ((2 : Real) ^ (-53 : Int))) := ⟨one_bits, half_ulp_bits⟩
  have hm := two_zpow_mem binary64 (k := -52) (by decide) (by decide)
  have ht := tie_down_pair.2.1
  have h1 : RoundsTo ((2 : Real) ^ (0 : Int) * (2 : Real) ^ (-53 : Int) +
      (2 : Real) ^ (-106 : Int)) ((2 : Real) ^ (-53 : Int)) := by
    rw [zpow_zero, one_mul]
    exact ht.2.2
  obtain ⟨_, _, h2, h3, h4⟩ := mul_steps hP hr hr
    (exact_to (toReal_mem one_bits) (by norm_num)) (exact_zero (by norm_num))
    (exact_to ht.2.1 (by norm_num)) h1 (exact_to hm (by norm_num)) (exact_to hm (by norm_num))
  rw [h4]
  exact normalize_exact hP h2 h3 next_bits (by norm_num) (by decide)

/-- A product whose high parts overflow has no result. -/
private theorem high_overflow (hP : P.Refines) {a b : DoubleDoubleBits} {x y : Real}
    (ha : (ofBits a.hi).toReal = some x) (hb : (ofBits b.hi).toReal = some y)
    (h : binary64.threshold <= x * y) : P.ddMul a b = none := by
  have hn : finiteBits (P.mul a.hi b.hi) = none :=
    Option.eq_none_iff_forall_ne_some.2 fun c hc =>
      absurd (((mul_rounds hP ha hb).1 c hc).2.trans_le h) (le_abs_self _).not_gt
  simp only [Primitives.ddMul, Primitives.twoProduct, hn, Option.bind_eq_bind, Option.bind_none]

/-- The largest finite datum times `(1, 2 ^ (-53))`: the product of the high parts is
finite, and the correction reaches the overflow threshold with it. -/
private theorem corrected_overflow (hP : P.Refines) :
    P.ddMul (.mk 0x7fefffffffffffff#64 0x0000000000000000#64)
      (.mk 0x3ff0000000000000#64 0x3ca0000000000000#64) = none := by
  have hm : binary64.repr (binary64.maxFinite * (2 : Real) ^ (-53 : Int)) := by
    have h := toReal_mem (grid_bits (w := 0x7c9fffffffffffff#64) (2 ^ 53 - 1) 918 (by decide))
    convert h using 1
    change (2 ^ 53 - 1) * (2 : Real) ^ (918 + 53 : Int) * (2 : Real) ^ (-53 : Int) = _
    rw [mul_assoc, <- two_zpow_add, Int.add_neg_cancel_right]
    congr 1
    norm_num
  obtain ⟨_, _, h1, h2, h3⟩ := mul_steps hP
    (a := .mk 0x7fefffffffffffff#64 0x0000000000000000#64)
    (b := .mk 0x3ff0000000000000#64 0x3ca0000000000000#64) (x := DD.mk binary64.maxFinite 0)
    (y := DD.mk ((2 : Real) ^ (0 : Int)) ((2 : Real) ^ (-53 : Int)))
    ⟨max_bits, zero_reading⟩ ⟨one_bits, half_ulp_bits⟩
    (exact_to (toReal_mem max_bits) (by simp)) (exact_zero (by simp)) (exact_zero (zero_mul _))
    (exact_to hm (add_zero _)) (exact_to hm (by simp)) (exact_to hm (zero_add _))
  rw [h3]
  refine normalize_overflow hP h1 h2 ?_
  obtain ⟨h4, h5⟩ := max_units
  rw [h5, h4]
  exact units_correction (two_zpow_pos 970)

/-- A zero of either sign times `(1, 2 ^ (-60))` is `+0`. -/
private theorem zero_product (hP : P.Refines) (s : Bool) :
    P.ddMul (.mk (zeroBits s) (zeroBits false))
        (.mk 0x3ff0000000000000#64 0x3c30000000000000#64) =
      some (.mk (zeroBits false) (zeroBits false)) := by
  have mul : forall (t : Bool) {w : BitVec 64} {y : Real}, (ofBits w).toReal = some y -> 0 < y ->
      P.mul (zeroBits t) w = zeroBits t := by
    intro t w y hw hy
    have hn : (ofBits w).negative = false := by
      rw [negative_of_toReal hw hy.ne']
      simp [hy.le]
    refine eq_zeroBits ?_
    rw [hP.2.2.1, mul_eq_deliver binary64 _ (zero_bits t) hw, hn, ofBits_zeroBits]
    simp [Format.deliver, Fp.negative]
  have fma : forall (t r : Bool) {w : BitVec 64} {y : Real}, (ofBits w).toReal = some y ->
      0 < y -> P.fma (zeroBits t) w (zeroBits r) = zeroBits (t && r) := by
    intro t r w y hw hy
    have hn : (ofBits w).negative = false := by
      rw [negative_of_toReal hw hy.ne']
      simp [hy.le]
    refine eq_zeroBits ?_
    rw [hP.2.2.2.2.2, fma_eq_deliver binary64 _ (zero_bits t) hw (zero_bits r), hn,
      ofBits_zeroBits, ofBits_zeroBits]
    simp [Format.deliver, Fp.negative, Exact.zeroSign]
  have h1 := two_zpow_pos 0
  have h2 := two_zpow_pos (-60)
  have hn : negateBits (zeroBits s) = zeroBits (!s) := by cases s <;> decide
  have hf : forall t : Bool, finiteBits (zeroBits t) = some (zeroBits t) := by decide
  simp only [Primitives.ddMul, Primitives.twoProduct, mul _ one_bits h1, mul _ small_bits h2, hn,
    fma _ _ one_bits h1, fma _ _ small_bits h2, hf, add_zeros hP, normalize_zeros hP,
    Bool.and_not_self, Bool.and_false, Bool.and_self, Option.bind_eq_bind, Option.bind_some]

private theorem products_values (hP : P.Refines) :
    forall v, v ∈ Vectors.products -> P.ddMul v.1.1 v.1.2 = v.2 := by
  have h7 := pow_reading (w := 0x5fe0000000000000#64) (k := 511) (by decide)
  have h7' := pow_reading (w := 0x7fd0000000000000#64) (k := 1022) (by decide)
  have h8 : binary64.threshold <= binary64.maxFinite * (2 : Real) ^ (1 : Int) := by
    rw [max_units.2, max_units.1, zpow_one]
    exact units_double (two_zpow_pos 970)
  have h10 := pow_reading (w := 0x2350000000000000#64) (k := -458) (by decide)
  have h10' := pow_reading (w := 0x06b0000000000000#64) (k := -916) (by decide)
  exact entry (doubleDoubleWitnesses.2.2.1 P hP).2 <| entry (right_low_product hP) <|
    entry (mul_singles hP next_bits next_bits square_pair (by decide)
      (by norm_num [DD.value])) <|
    entry (rounded_square hP) <| entry (zero_product hP false) <| entry (zero_product hP true) <|
    entry (mul_singles hP h7 h7 (standard_single h7') (by decide)
      ((two_zpow_add 511 511).symm.trans (add_zero _).symm)) <|
    entry (high_overflow hP max_bits two_bits h8) <| entry (corrected_overflow hP) <|
    last (mul_singles hP h10 h10 (standard_single h10') (by decide)
      ((two_zpow_add (-458) (-458)).symm.trans (add_zero _).symm))

/-! ## The statement -/

/-- Proves `DoubleDoubleVectorWitnesses`. -/
public theorem doubleDoubleVectorWitnesses : DoubleDoubleVectorWitnesses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ht => ⟨nonfiniteInputRefines ht, ?_⟩, fun hsum => ?_,
    fun hsum ht => ?_, fun P hP hadd hsum => ⟨?_, ?_⟩,
    fun P hP hadd hmul hfma hsum hprod => ?_⟩
  . exact hold_of isFiniteBits (fun w => isFiniteRefines (patternOf w)) finites_values
  . exact hold_of isZeroBits (fun w => isZeroRefines (patternOf w)) zeros_values
  . exact hold_of negateBits (fun w => negateRefines (patternOf w)) negations_values
  . exact hold_of finiteBits (fun w => finiteRefines (patternOf w)) finiteParts_values
  . exact hold_of DoubleDoubleBits.hi (fun d => highRefines (storedOf d)) highs_values
  . exact hold_of DoubleDoubleBits.lo (fun d => lowRefines (storedOf d)) lows_values
  . exact hold_of ddNegate (fun d => doubleDoubleNegateRefines (storedOf d)) opposites_values
  . exact hold_of ddFromBinary64 (fun w => fromBinary64Refines ht (patternOf w))
      conversions_values
  . obtain ⟨P, hP⟩ := primitiveRefinementBoundary.1
    exact hold_of (fun w => P.ddNormalize w.1 w.2)
      (fun w => normalizeRefines P hP hsum (patternOf w.1) (patternOf w.2))
      (normalizations_values hP)
  . obtain ⟨P, hP⟩ := primitiveRefinementBoundary.1
    exact hold_of (fun w => P.ddFromParts w.1 w.2)
      (fun w => fromPartsRefines P hP hsum ht (patternOf w.1) (patternOf w.2))
      (constructions_values hP)
  . exact hold_of (fun w => P.ddAdd w.1 w.2)
      (fun w => addRefines P hP hadd hsum (storedOf w.1) (storedOf w.2)) (sums_values hP)
  . exact hold_of (fun w => P.ddSub w.1 w.2)
      (fun w => subtractRefines P hP hadd hsum (storedOf w.1) (storedOf w.2))
      (differences_values hP)
  . exact hold_of (fun w => P.ddMul w.1 w.2)
      (fun w => multiplyRefines P hP hadd hmul hfma hsum hprod (storedOf w.1) (storedOf w.2))
      (products_values hP)

end Kalyx.Proofs.Binary64DoubleDouble.Vectors
