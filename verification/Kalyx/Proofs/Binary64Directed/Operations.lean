module

public import Kalyx.Statements.Binary64Directed.Operations
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Neighbours
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64Directed.BitFunctions
import Mathlib.Util.CountHeartbeats

/-!
# The directed helpers: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Directed.Operations`, whose type is exactly that statement.

The premises determine the datum of a result, and the algorithm of the specification
branches on patterns. The first two sections bridge this for the specification
alone: patterns with one datum pass the same tests and have neighbours with one
datum, and they are equal unless the datum is NaN. Next to a rounded value that is
NaN both endpoints are NaN, whatever the sign bits of the residuals are; next to any
other value the residuals are no NaN, so their patterns are determined.

Each theorem then unfolds its function and follows the code branch by branch, with
the theorems of `Kalyx.Proofs.Binary64Directed.BitFunctions` for the integer code
and the premises for the functions without a body. No lemma speaks of a function of
the code. Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.Operations

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Neighbours
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64Directed.BitFunctions

/-! ## Patterns with one datum -/

private theorem isFinite_congr {v w : BitVec 64} (h : ofBits v = ofBits w) :
    isFiniteBits v = isFiniteBits w := by
  rw [Bool.eq_iff_iff, isFiniteBits_iff, isFiniteBits_iff, h]

private theorem isInfinite_congr {v w : BitVec 64} (h : ofBits v = ofBits w) :
    isInfiniteBits v = isInfiniteBits w := by
  rw [Bool.eq_iff_iff, isInfiniteBits_iff, isInfiniteBits_iff, h]

private theorem eq_of_finite {v w : BitVec 64} (h : ofBits v = ofBits w)
    (hw : isFiniteBits w = true) : v = w := by
  obtain ⟨x, hx⟩ := reading_of_finite hw
  exact ofBits_injective_of_ne_nan h (ne_nan_of_toReal hx)

private theorem eq_of_infinite {v w : BitVec 64} (h : ofBits v = ofBits w)
    (hw : isInfiniteBits w = true) : v = w := by
  obtain ⟨s, hs⟩ := (isInfiniteBits_iff w).1 hw
  exact ofBits_injective_of_ne_nan h (by rw [hs]; simp)

private theorem nextUp_data {u v w : BitVec 64} (hu : u = nextUpBits v)
    (h : ofBits v = ofBits w) : ofBits u = ofBits (nextUpBits w) := by
  rw [hu, ofBits_nextUp, ofBits_nextUp, h]

private theorem nextDown_data {u v w : BitVec 64} (hu : u = nextDownBits v)
    (h : ofBits v = ofBits w) : ofBits u = ofBits (nextDownBits w) := by
  rw [hu, ofBits_nextDown, ofBits_nextDown, h]

/-- Equal pairs of patterns have the same data. -/
private theorem pair_data {u v : BitVec 64} {p : Prod (BitVec 64) (BitVec 64)}
    (h : (u, v) = p) : (ofBits u, ofBits v) = (ofBits p.1, ofBits p.2) := by
  rw [<- h]

/-! ## Rounded values and residuals -/

/-- A datum that is neither NaN nor an infinity is a real. -/
private theorem reading_of_not {w : BitVec 64} (hn : Ne (ofBits w) .nan)
    (hi : isInfiniteBits w = false) : exists x : Real, (ofBits w).toReal = some x := by
  rcases datum_cases (ofBits w) with h | h | h
  . exact absurd h hn
  . rw [(isInfiniteBits_iff w).2 h] at hi
    cases hi
  . exact h

/-- The root of a real rounded to nearest does not overflow. -/
private theorem sqrt_reading {a : Fp binary64} {x : Real} (hx : a.toReal = some x)
    (hn : Ne (binary64.sqrt .nearestEven a) .nan) :
    exists z : Real, (binary64.sqrt .nearestEven a).toReal = some z := by
  rw [Format.sqrt, exact_of_toReal hx] at hn ⊢
  by_cases h0 : x = 0
  . simp only [Exact.sqrt, ite_eq_left h0]
    exact ⟨0, deliver_num_toReal binary64 _ (zero_mem binary64) _⟩
  by_cases h1 : x < 0
  . simp only [Exact.sqrt, ite_eq_right h0, ite_eq_left h1] at hn
    exact absurd rfl hn
  . have hM := le_maxFinite binary64 (toReal_mem hx)
    have h2 := le_maxFinite binary64 (one_mem binary64)
    have hb : |Real.sqrt x| <= binary64.maxFinite := by
      rw [abs_of_nonneg (Real.sqrt_nonneg x), Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    simp only [Exact.sqrt, ite_eq_right h0, ite_eq_right h1]
    exact ⟨_, deliver_nearest_finite binary64 false
      (hb.trans_lt (maxFinite_lt_threshold binary64))⟩

/-- The fused operation on reals gives no NaN, so its datum has one pattern. -/
private theorem fma_pattern {P : Primitives} (hP : P.Refines) {r u v w : BitVec 64}
    {x y z : Real} (hu : (ofBits u).toReal = some x) (hv : (ofBits v).toReal = some y)
    (hw : (ofBits w).toReal = some z) (h : ofBits r = ofBits (P.fma u v w)) :
    r = P.fma u v w :=
  ofBits_injective_of_ne_nan h (by
    rw [hP.2.2.2.2.2]
    exact fma_ne_nan binary64 _ hu hv hw)

/-- The endpoints next to a NaN are NaN, whatever the residuals are. -/
private theorem residualPair_nan {s : BitVec 64} (h : ofBits s = .nan) (d u : BitVec 64) :
    (ofBits (residualPair s d u).1, ofBits (residualPair s d u).2) = (.nan, .nan) := by
  have h1 : ofBits (nextDownBits s) = .nan := by rw [ofBits_nextDown, h]; rfl
  have h2 : ofBits (nextUpBits s) = .nan := by rw [ofBits_nextUp, h]; rfl
  unfold residualPair
  cases signBit d <;> cases signBit u <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, h, h1, h2]

/-- The endpoints depend on the datum of the rounded value and, where that is no
NaN, on the patterns of the residuals. -/
private theorem residualPair_data {t s d u d' u' : BitVec 64} (hs : ofBits t = ofBits s)
    (h : Ne (ofBits s) .nan -> t = s -> d' = d /\ u' = u) :
    (ofBits (residualPair t d' u').1, ofBits (residualPair t d' u').2) =
      (ofBits (residualPair s d u).1, ofBits (residualPair s d u).2) := by
  by_cases hn : ofBits s = .nan
  . rw [residualPair_nan (hs.trans hn), residualPair_nan hn]
  . have ht := ofBits_injective_of_ne_nan hs hn
    obtain ⟨hd, hu⟩ := h hn ht
    rw [ht, hd, hu]

/-! ## The two steps -/

/-- Proves `OverflowRefines`. -/
public theorem overflowRefines : OverflowRefines := by
  intro value
  unfold binary64.directed.overflow overflowPair
  apply spec_bind (signBitRefines value)
  rintro _ rfl
  cases signBit (bitsOf value) with
  | true =>
    simp only [ite_true]
    apply spec_bind (nextUpRefines value)
    intro up hup
    exact (spec_ok _).2 (Prod.ext rfl hup)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply spec_bind (nextDownRefines value)
    intro down hdown
    exact (spec_ok _).2 (Prod.ext hdown rfl)

/-- Proves `ResidualsRefines`. -/
public theorem residualsRefines : ResidualsRefines := by
  intro value down up
  unfold binary64.directed.residuals residualPair
  apply spec_bind (signBitRefines down)
  rintro _ rfl
  refine spec_bind (Pₘ := fun r => bitsOf r =
    if signBit (bitsOf down) then nextDownBits (bitsOf value) else bitsOf value) ?_ ?_
  . -- The lower endpoint, from the residual `exact - value`.
    cases signBit (bitsOf down) with
    | true => exact nextDownRefines value
    | false => exact (spec_ok _).2 rfl
  intro lower hlower
  apply spec_bind (signBitRefines up)
  rintro _ rfl
  cases signBit (bitsOf up) with
  | true =>
    simp only [ite_true]
    apply spec_bind (nextUpRefines value)
    intro upper hupper
    exact (spec_ok _).2 (Prod.ext hlower hupper)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact (spec_ok _).2 (Prod.ext hlower rfl)

/-! ## Sums and differences -/

/-- Proves `AddRefines`. -/
public theorem addRefines : AddRefines := by
  intro P hP hadd hsum a b
  unfold binary64.directed.add Primitives.directedAdd
  apply spec_bind (isFiniteRefines a)
  rintro _ rfl
  cases isFiniteBits (bitsOf a) with
  | false =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.true_or]
    apply spec_bind (hadd a b)
    intro value hv
    exact (spec_ok _).2 (Prod.ext hv hv)
  | true =>
  simp only [ite_true, Bool.not_true, Bool.false_or]
  apply spec_bind (isFiniteRefines b)
  rintro _ rfl
  cases isFiniteBits (bitsOf b) with
  | false =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false]
    apply spec_bind (hadd a b)
    intro value hv
    exact (spec_ok _).2 (Prod.ext hv hv)
  | true =>
  simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true]
  apply spec_bind (hsum a b)
  rintro ⟨value, error⟩ h
  rw [uncurry_apply_pair]
  -- The code has the data of the sum and its error, the specification patterns with these data.
  have ht := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 (bitsOf a) (bitsOf b)
  have hv : ofBits (bitsOf value) = ofBits (P.twoSum (bitsOf a) (bitsOf b)).1 :=
    (congrArg Prod.fst h).trans ht.1.symm
  have he : ofBits (bitsOf error) = ofBits (P.twoSum (bitsOf a) (bitsOf b)).2 :=
    (congrArg Prod.snd h).trans ht.2.1.symm
  clear h ht
  generalize P.twoSum (bitsOf a) (bitsOf b) = t at hv he ⊢
  apply spec_bind (isInfiniteRefines value)
  rintro _ rfl
  rw [isInfinite_congr hv]
  cases hi : isInfiniteBits t.1 with
  | true =>
    simp only [ite_true]
    refine spec_mono (overflowRefines value) fun r hr => pair_data ?_
    rw [hr, eq_of_infinite hv hi]
  | false =>
  simp only [Bool.false_eq_true, ite_false]
  apply spec_bind (isFiniteRefines error)
  rintro _ rfl
  rw [isFinite_congr he]
  cases hf : isFiniteBits t.2 with
  | false =>
    -- The corner: both endpoints move.
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false]
    apply spec_bind (nextDownRefines value)
    intro down hd
    apply spec_bind (nextUpRefines value)
    intro up hu
    exact (spec_ok _).2 (Prod.ext (nextDown_data hd hv) (nextUp_data hu hv))
  | true =>
  simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true]
  have hbits := eq_of_finite he hf
  apply spec_bind (signBitRefines error)
  rintro _ rfl
  rw [hbits]
  cases signBit t.2 with
  | true =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.false_and]
    apply spec_bind (nextDownRefines value)
    intro down hd
    exact (spec_ok _).2 (Prod.ext (nextDown_data hd hv) hv)
  | false =>
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, bind_ok]
  apply spec_bind (isZeroRefines error)
  rintro _ rfl
  rw [hbits]
  cases isZeroBits t.2 with
  | true =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true]
    exact (spec_ok _).2 (Prod.ext hv hv)
  | false =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false]
    apply spec_bind (nextUpRefines value)
    intro up hu
    exact (spec_ok _).2 (Prod.ext hv (nextUp_data hu hv))

/-- Proves `SubRefines`. -/
public theorem subRefines : SubRefines := by
  intro P hP hadd hsum a b
  unfold binary64.directed.sub Primitives.directedSub
  apply spec_bind (negateRefines b)
  intro n hn
  rw [<- hn]
  exact addRefines P hP hadd hsum a n

/-! ## Products, quotients and roots -/

/-- Proves `MulRefines`. -/
public theorem mulRefines : MulRefines := by
  intro P hP hmul hfma a b
  unfold binary64.directed.mul Primitives.directedMul
  apply spec_bind (hmul a b)
  intro value hv
  have hv : ofBits (bitsOf value) = ofBits (P.mul (bitsOf a) (bitsOf b)) := hv
  simp only
  generalize P.mul (bitsOf a) (bitsOf b) = s at hv ⊢
  apply spec_bind (isFiniteRefines a)
  rintro _ rfl
  cases ha : isFiniteBits (bitsOf a) with
  | false =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.true_or]
    exact (spec_ok _).2 (Prod.ext hv hv)
  | true =>
  simp only [ite_true, Bool.not_true, Bool.false_or]
  apply spec_bind (isFiniteRefines b)
  rintro _ rfl
  cases hb : isFiniteBits (bitsOf b) with
  | false =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false]
    exact (spec_ok _).2 (Prod.ext hv hv)
  | true =>
  simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true]
  apply spec_bind (isInfiniteRefines value)
  rintro _ rfl
  rw [isInfinite_congr hv]
  cases hi : isInfiniteBits s with
  | true =>
    simp only [ite_true]
    refine spec_mono (overflowRefines value) fun r hr => pair_data ?_
    rw [hr, eq_of_infinite hv hi]
  | false =>
  simp only [Bool.false_eq_true, ite_false]
  apply spec_bind (negateRefines value)
  intro n hn
  apply spec_bind (hfma a b n)
  intro down hd
  apply spec_bind (negateRefines a)
  intro m hm
  apply spec_bind (hfma m b value)
  intro up hu
  refine spec_mono (residualsRefines value down up) fun r hr => ?_
  refine (pair_data hr).trans (residualPair_data hv fun hne he => ?_)
  obtain ⟨x, hx⟩ := reading_of_finite ha
  obtain ⟨y, hy⟩ := reading_of_finite hb
  obtain ⟨z, hz⟩ := reading_of_not hne hi
  rw [hn, he] at hd
  rw [hm, he] at hu
  exact ⟨fma_pattern hP hx hy (neg_reading hz rfl) hd,
    fma_pattern hP (neg_reading hx rfl) hy hz hu⟩

/-- Proves `DivRefines`. -/
public theorem divRefines : DivRefines := by
  intro P hP hdiv hfma a b
  unfold binary64.directed.div Primitives.directedDiv
  apply spec_bind (signBitRefines b)
  rintro _ rfl
  refine spec_bind (Pₘ := fun r =>
    bitsOf r.1 = (if signBit (bitsOf b) then negateBits (bitsOf a) else bitsOf a) /\
      bitsOf r.2 = if signBit (bitsOf b) then negateBits (bitsOf b) else bitsOf b) ?_ ?_
  . -- A negative divisor is negated together with the dividend.
    cases signBit (bitsOf b) with
    | true =>
      simp only [ite_true]
      apply spec_bind (negateRefines a)
      intro n hn
      apply spec_bind (negateRefines b)
      intro d hd
      exact (spec_ok _).2 ⟨hn, hd⟩
    | false => exact (spec_ok _).2 ⟨rfl, rfl⟩
  rintro ⟨n, d⟩ ⟨hn, hd⟩
  simp only [uncurry_apply_pair]
  dsimp only at hn hd
  simp only [<- hn, <- hd]
  clear hn hd
  apply spec_bind (hdiv n d)
  intro value hv
  have hv : ofBits (bitsOf value) = ofBits (P.div (bitsOf n) (bitsOf d)) := hv
  generalize P.div (bitsOf n) (bitsOf d) = s at hv ⊢
  apply spec_bind (isFiniteRefines n)
  rintro _ rfl
  cases hnf : isFiniteBits (bitsOf n) with
  | false =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.true_or]
    exact (spec_ok _).2 (Prod.ext hv hv)
  | true =>
  simp only [ite_true, Bool.not_true, Bool.false_or]
  apply spec_bind (isFiniteRefines d)
  rintro _ rfl
  cases hdf : isFiniteBits (bitsOf d) with
  | false =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false]
    exact (spec_ok _).2 (Prod.ext hv hv)
  | true =>
  simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true]
  apply spec_bind (isInfiniteRefines value)
  rintro _ rfl
  rw [isInfinite_congr hv]
  cases hi : isInfiniteBits s with
  | true =>
    simp only [ite_true]
    refine spec_mono (overflowRefines value) fun r hr => pair_data ?_
    rw [hr, eq_of_infinite hv hi]
  | false =>
  simp only [Bool.false_eq_true, ite_false]
  apply spec_bind (negateRefines value)
  intro m hm
  apply spec_bind (hfma m d n)
  intro down hdown
  apply spec_bind (negateRefines n)
  intro k hk
  apply spec_bind (hfma value d k)
  intro up hup
  refine spec_mono (residualsRefines value down up) fun r hr => ?_
  -- The quotient of two zeros is NaN, and then so are both endpoints.
  refine (pair_data hr).trans (residualPair_data hv fun hne he => ?_)
  obtain ⟨x, hx⟩ := reading_of_finite hnf
  obtain ⟨y, hy⟩ := reading_of_finite hdf
  obtain ⟨z, hz⟩ := reading_of_not hne hi
  rw [hm, he] at hdown
  rw [hk, he] at hup
  exact ⟨fma_pattern hP (neg_reading hz rfl) hy hx hdown,
    fma_pattern hP hz hy (neg_reading hx rfl) hup⟩

/-- Proves `SqrtRefines`. -/
public theorem sqrtRefines : SqrtRefines := by
  intro P hP hsqrt hfma a
  unfold binary64.directed.sqrt Primitives.directedSqrt
  apply spec_bind (hsqrt a)
  intro value hv
  have hs := hP.2.2.2.2.1 (bitsOf a)
  have hv : ofBits (bitsOf value) = ofBits (P.sqrt (bitsOf a)) := hv
  simp only
  generalize P.sqrt (bitsOf a) = s at hs hv ⊢
  apply spec_bind (isFiniteRefines a)
  rintro _ rfl
  cases ha : isFiniteBits (bitsOf a) with
  | false =>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false]
    exact (spec_ok _).2 (Prod.ext hv hv)
  | true =>
  simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true]
  apply spec_bind (negateRefines value)
  intro n hn
  apply spec_bind (hfma n value a)
  intro down hd
  apply spec_bind (negateRefines a)
  intro m hm
  apply spec_bind (hfma value value m)
  intro up hu
  refine spec_mono (residualsRefines value down up) fun r hr => ?_
  -- The root of a negative operand is NaN; every other root of a real is a real.
  refine (pair_data hr).trans (residualPair_data hv fun hne he => ?_)
  obtain ⟨x, hx⟩ := reading_of_finite ha
  rw [hs] at hne
  obtain ⟨z, hz⟩ := sqrt_reading hx hne
  rw [<- hs] at hz
  rw [hn, he] at hd
  rw [hm, he] at hu
  exact ⟨fma_pattern hP (neg_reading hz rfl) hz hx hd,
    fma_pattern hP hz hz (neg_reading hx rfl) hu⟩

end Kalyx.Proofs.Binary64Directed.Operations
