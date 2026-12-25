module

public import Kalyx.Statements.Binary64Interval.Vectors
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Directed
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.EndpointReadings
import Kalyx.Proofs.Binary64.ExtendedIntervals
import Kalyx.Proofs.Binary64.ExtendedReals
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.IntervalWitnesses
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.TwoSumExact
import Kalyx.Proofs.Binary64Interval.Endpoints
import Kalyx.Proofs.Binary64Interval.Operations
import Kalyx.Proofs.Binary64Interval.Outcomes
import Mathlib.Util.CountHeartbeats

/-!
# Concrete results of the extracted intervals: proof

The theorem for the registered statement of
`Kalyx.Statements.Binary64Interval.Vectors`, whose type is exactly that statement.

No function of the code is unfolded here: the refinement theorems replace each by the
function of the specification with the same meaning, and each table of vectors is a
lemma about that function. The kernel computes the tables that need no provider. In
the others the kernel computes which branch an operation takes, and the ends of a
directed result follow from the readings of its operands in the extended reals. Two of
the exact results are no data, the sum of `1` and `2 ^ (-53)` and the one in the
one-step corner; every other one is a datum, which both roundings leave as it is.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Vectors

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed.Delivery
open Kalyx.Statements.Binary64Interval
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Directed
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.EndpointReadings
open Kalyx.Proofs.Binary64.ExtendedIntervals
open Kalyx.Proofs.Binary64.ExtendedReals
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.IntervalWitnesses
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.TwoSumExact
open Kalyx.Proofs.Binary64Interval.Endpoints
open Kalyx.Proofs.Binary64Interval.Operations
open Kalyx.Proofs.Binary64Interval.Outcomes

/-! ## From the operation on patterns to the vectors -/

/-- The vectors hold of a run that meets the values of `f` when `f` gives the expected
results. -/
private theorem hold_of {Input Output Expected : Type} {run : Input -> Result Output}
    {meets : Output -> Expected -> Prop} {vectors : List (Prod Input Expected)}
    (f : Input -> Expected) (h : forall w, spec (run w) fun r => meets r (f w))
    (hv : forall v, v ∈ vectors -> f v.1 = v.2) : Hold run meets vectors := by
  intro v hm
  rw [<- hv v hm]
  exact h v.1

/-- A pattern with the datum of one that is not NaN is that pattern. -/
private theorem pattern_eq {v w : BitVec 64} (h : ofBits v = ofBits w)
    (hw : isNanBits w = false) : v = w :=
  ofBits_injective_of_ne_nan h fun hc => by
    rw [(isNanBits_iff w).2 hc] at hw
    cases hw

/-- Two endpoints with the data of two patterns that are not NaN are these patterns. -/
private theorem pair_eq {r : Prod Datum Datum} {e : Prod (BitVec 64) (BitVec 64)}
    (h : (ofBits (bitsOf r.1), ofBits (bitsOf r.2)) = (ofBits e.1, ofBits e.2))
    (he : (!isNanBits e.1 && !isNanBits e.2) = true) : (bitsOf r.1, bitsOf r.2) = e := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (pattern_eq h1 he.1) (pattern_eq h2 he.2)

/-- Whether the value of an outcome, where it has one, is a valid interval. -/
private def validValue : IntervalOutcome IntervalBits -> Bool
  | .value L => L.isValid
  | .undecided => true
  | .fault _ => true

/-- An outcome of the code settles one of the specification to the bit when it does so
in its data and the expected value is valid. -/
private theorem settles_eq {r : core.result.Result Outcome Failure}
    {o : IntervalOutcome IntervalBits} (h : Settles SameData r o) (ho : validValue o = true) :
    Settles (fun K L => intervalOf K = L) r o := by
  cases r with
  | Err e =>
    cases o with
    | fault k => exact h
    | _ => exact absurd h id
  | Ok v =>
    cases v with
    | Value K =>
      cases o with
      | value L => exact stored_eq h ho
      | _ => exact absurd h id
    | Undecided =>
      cases o with
      | undecided => exact trivial
      | _ => exact absurd h id

/-- `hold_of` for results that are known by their data: `data` is what the run gives,
and it decides the result where `number` holds of the expected one. -/
private theorem hold_data {Input Output Expected : Type} {run : Input -> Result Output}
    {data meets : Output -> Expected -> Prop} {vectors : List (Prod Input Expected)}
    (number : Expected -> Bool) (hd : forall r e, data r e -> number e = true -> meets r e)
    (f : Input -> Expected) (h : forall w, spec (run w) fun r => data r (f w))
    (hv : forall v, v ∈ vectors -> f v.1 = v.2)
    (hn : forall v, v ∈ vectors -> number v.2 = true) : Hold run meets vectors :=
  fun v hm => spec_mono (hold_of f h hv v hm) fun r hr => hd r v.2 hr (hn v hm)

/-! ## The tables that the kernel computes -/

private theorem positiveZeros_values :
    forall v, v ∈ Vectors.positiveZeros -> positiveZeroBits v.1 = v.2 := by decide

private theorem minima_values :
    forall v, v ∈ Vectors.minima -> minimumBits v.1.1 v.1.2 = v.2 := by decide

private theorem maxima_values :
    forall v, v ∈ Vectors.maxima -> maximumBits v.1.1 v.1.2 = v.2 := by decide

private theorem endpoints_values :
    forall v, v ∈ Vectors.endpoints -> intervalEndpoints v.1.1 v.1.2 = v.2 := by decide

private theorem lowers_values : forall v, v ∈ Vectors.lowers -> v.1.lower = v.2 := by decide

private theorem uppers_values : forall v, v ∈ Vectors.uppers -> v.1.upper = v.2 := by decide

private theorem zeroTests_values :
    forall v, v ∈ Vectors.zeroTests -> intervalIsZero v.1 = v.2 := by decide

private theorem negations_values :
    forall v, v ∈ Vectors.negations -> intervalNegate v.1 = v.2 := by decide

/-- Equality of the results of the constructor is decided, so that the kernel can
compute its table. -/
private instance decideResult {E T : Type} [DecidableEq E] [DecidableEq T] :
    DecidableEq (Except E T)
  | .ok a, .ok b => decidable_of_iff (a = b) ⟨congrArg _, Except.ok.inj⟩
  | .error a, .error b => decidable_of_iff (a = b) ⟨congrArg _, Except.error.inj⟩
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

private theorem constructions_values :
    forall v, v ∈ Vectors.constructions -> newInterval v.1.1 v.1.2 = v.2 := by decide

/-! ## Directed results at the endpoints -/

private theorem plus_zero_reading : (ofBits 0x0000000000000000#64).toEReal = some 0 :=
  zeroBits_reading false

private theorem plus_infinity_reading :
    (ofBits 0x7ff0000000000000#64).toEReal = some Top.top :=
  congrArg Fp.toEReal (ofBits_infBits false)

private theorem minus_infinity_reading :
    (ofBits 0xfff0000000000000#64).toEReal = some Bot.bot :=
  congrArg Fp.toEReal (ofBits_infBits true)

/-- A pattern with the reading of `w` is stored as `w`, unless `w` is `-0`. -/
private theorem stored_pattern {v w : BitVec 64} {u : EReal} (hv : (ofBits v).toEReal = some u)
    (hw : (ofBits w).toEReal = some u) (h : Ne w (zeroBits true)) : positiveZeroBits v = w := by
  have h1 := (equalBits_iff v w).2 ⟨u, hv, hw⟩
  simp only [equalBits, (not_nan_iff v).2 ⟨u, hv⟩, (not_nan_iff w).2 ⟨u, hw⟩, Bool.or_self,
    Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | h1
  . have h2 : positiveZeroBits v = zeroBits false := ite_eq_left h1.1
    have h3 : positiveZeroBits w = zeroBits false := ite_eq_left h1.2
    rw [h2, <- h3, positiveZeroBits_self h]
  . rw [eq_of_beq h1, positiveZeroBits_self h]

/-- The outward roundings of a reading are this reading. -/
private theorem rounding_self {w : BitVec 64} {u : EReal} (hw : (ofBits w).toEReal = some u) :
    XInterval.rd binary64 (Format.directed binary64) u = u /\
      XInterval.ru binary64 (Format.directed binary64) u = u := by
  have hreal : forall x : Real, binary64.repr x ->
      XInterval.rd binary64 (Format.directed binary64) (x : EReal) = x /\
        XInterval.ru binary64 (Format.directed binary64) (x : EReal) = x := by
    intro x hx
    rw [rd_coe (neg_maxFinite_le binary64 hx), ru_coe (le_maxFinite binary64 hx)]
    exact And.intro (congrArg _ (down_self binary64 hx)) (congrArg _ (up_self binary64 hx))
  cases h : ofBits w with
  | nan => simp [h, Fp.toEReal] at hw
  | zero s =>
    rw [h] at hw
    have h0 := hreal 0 (zero_mem binary64)
    rw [EReal.coe_zero] at h0
    exact Option.some.inj hw ▸ h0
  | finite x hx _ =>
    rw [h] at hw
    exact Option.some.inj hw ▸ hreal x hx
  | inf s =>
    rw [h] at hw
    rw [<- Option.some.inj hw]
    cases s <;> simp [XInterval.rd, XInterval.ru]

/-- Where the exact result is the reading of `w`, both ends are stored as `w`. -/
private theorem exact_ends {r : Prod (BitVec 64) (BitVec 64)} {u v : EReal} {w : BitVec 64}
    (h : Encloses r u) (hu : u = v) (hw : (ofBits w).toEReal = some v)
    (h0 : Ne w (zeroBits true)) : positiveZeroBits r.1 = w /\ positiveZeroBits r.2 = w := by
  subst hu
  have h1 := rounding_self hw
  exact And.intro (stored_pattern (h.1.trans (congrArg some h1.1)) hw h0)
    (stored_pattern (h.2.trans (congrArg some h1.2)) hw h0)

/-- The interval built from two endpoints that are stored as `l` and `u`. -/
private theorem endpoints_eq {a b l u : BitVec 64} (ha : positiveZeroBits a = l)
    (hb : positiveZeroBits b = u) : intervalEndpoints a b = IntervalBits.mk l u := by
  unfold intervalEndpoints
  rw [ha, hb]

variable {P : Primitives}

/-! ## Endpoint products -/

/-- The product of a zero and an infinity is `+0` at both ends. -/
private theorem zero_product (P : Primitives) {a b : BitVec 64}
    (h : (isZeroBits a && isInfiniteBits b || isInfiniteBits a && isZeroBits b) = true) :
    P.endpointProduct a b = (zeroBits false, zeroBits false) := by
  unfold Primitives.endpointProduct
  exact ite_eq_left h

/-- The product of `2` and `+inf` is `+inf` at both ends. -/
private theorem two_mul_infinity (hP : P.Refines) :
    P.endpointProduct 0x4000000000000000#64 0x7ff0000000000000#64 =
      (0x7ff0000000000000#64, 0x7ff0000000000000#64) := by
  have h2 := pow_reading (w := 0x4000000000000000#64) (k := 1) (by decide)
  have h := endpointProduct_encloses hP (toEReal_of_toReal h2) plus_infinity_reading
  rw [EReal.coe_mul_top_of_pos (zpow_pos two_pos _)] at h
  have h1 := rounding_self plus_infinity_reading
  exact Prod.ext ((eq_infBits_iff h.1 false).2 h1.1) ((eq_infBits_iff h.2 false).2 h1.2)

private theorem endpointProducts_values (hP : P.Refines) :
    forall v, v ∈ Vectors.endpointProducts -> P.endpointProduct v.1.1 v.1.2 = v.2 :=
  List.forall_mem_cons.2 ⟨zero_product P (by decide),
    List.forall_mem_cons.2 ⟨zero_product P (by decide),
      List.forall_mem_singleton.2 (two_mul_infinity hP)⟩⟩

/-! ## Sums and differences -/

/-- The sum of the points `1` and `2 ^ (-53)`, whose endpoints are the two data around
the exact sum. -/
private theorem rounded_sum (hP : P.Refines) :
    P.intervalAdd (.mk 0x3ff0000000000000#64 0x3ff0000000000000#64)
        (.mk 0x3ca0000000000000#64 0x3ca0000000000000#64) =
      .mk 0x3ff0000000000000#64 0x3ff0000000000001#64 := by
  have h1 := ofBits_one_toReal
  have h2 := pow_reading (w := 0x3ca0000000000000#64) (k := -53) (by decide)
  have hpos : (0 : Real) < (2 : Real) ^ (-53 : Int) := zpow_pos (by norm_num) _
  have hne : Ne (1 + (2 : Real) ^ (-53 : Int)) 0 := (add_pos one_pos hpos).ne'
  have hc := (directedPairs P hP).2.2.2.2.2.2 _ _ _ _ h1 h2 (by
    have h := two_zpow_le_two_zpow (show (1 : Int) <= 1022 by norm_num)
    have hle : (2 : Real) ^ (-53 : Int) <= 1 := by norm_num
    rw [zpow_one] at h
    rw [abs_one, abs_of_pos hpos]
    exact (add_le_add le_rfl hle).trans (by rwa [one_add_one_eq_two]))
  have hd := ((directedPairs P hP).2.2.2.1 (twoSum_exact binary64) _ _ hc).1 fun x y hx hy => by
    rw [<- Option.some.inj (h1.symm.trans hx), <- Option.some.inj (h2.symm.trans hy)]
    exact hne
  rw [add_eq_round binary64 .down h1 h2 hne, add_eq_round binary64 .up h1 h2 hne] at hd
  have hr := intervalWitnesses.1
  have hl := toEReal_of_toReal ((congrArg Fp.toReal hd.1).trans hr.1)
  have hu := toEReal_of_toReal ((congrArg Fp.toReal hd.2).trans hr.2.1)
  exact endpoints_eq (stored_pattern hl (toEReal_of_toReal h1) (by decide))
    (stored_pattern hu (toEReal_of_toReal intervalWitnesses.2.1.2.1) (by decide))

/-- A sum whose exact lower endpoint is `-inf` and whose exact upper one is `+inf` is the
whole line. -/
private theorem whole_line_sum (hP : P.Refines) {I J : IntervalBits} {a b c d : EReal}
    (ha : (ofBits I.lower).toEReal = some a) (hb : (ofBits I.upper).toEReal = some b)
    (hc : (ofBits J.lower).toEReal = some c) (hd : (ofBits J.upper).toEReal = some d)
    (hac : a + c = Bot.bot /\ Ne a Top.top /\ Ne c Top.top)
    (hbd : b + d = Top.top /\ Ne b Bot.bot /\ Ne d Bot.bot) :
    P.intervalAdd I J = .mk 0xfff0000000000000#64 0x7ff0000000000000#64 := by
  have hT := twoSum_exact binary64
  obtain ⟨s, _, hs, _, hle, _⟩ := (directedAdd_reading hP hT ha hc (Or.inl hac.2)).2
  obtain ⟨_, t, _, ht, _, hge⟩ := (directedAdd_reading hP hT hb hd (Or.inr hbd.2)).2
  rw [hac.1, le_bot_iff] at hle
  rw [hbd.1, top_le_iff] at hge
  rw [hle] at hs
  rw [hge] at ht
  exact endpoints_eq (stored_pattern hs minus_infinity_reading (by decide))
    (stored_pattern ht plus_infinity_reading (by decide))

/-- `1` is neither infinity. -/
private theorem one_finite : Ne (1 : EReal) Top.top /\ Ne (1 : EReal) Bot.bot :=
  And.intro (EReal.coe_ne_top 1) (EReal.coe_ne_bot 1)

/-- The sum of the points `-3 * 2 ^ 970` and the largest finite datum, which is in the
one-step corner. -/
private theorem corner_sum (hP : P.Refines) :
    P.intervalAdd (.mk 0xfca8000000000000#64 0xfca8000000000000#64)
        (.mk 0x7fefffffffffffff#64 0x7fefffffffffffff#64) =
      .mk 0x7feffffffffffffd#64 0x7fefffffffffffff#64 := by
  have h := (intervalWitnesses.2.2.1 P hP).2.2.2.1
  unfold Primitives.intervalAdd
  rw [h]
  decide

private theorem sums_values (hP : P.Refines) :
    forall v, v ∈ Vectors.sums -> P.intervalAdd v.1.1 v.1.2 = v.2 :=
  List.forall_mem_cons.2 ⟨rounded_sum hP,
    List.forall_mem_cons.2 ⟨whole_line_sum hP minus_infinity_reading one_reading one_reading
        plus_infinity_reading ⟨EReal.bot_add 1, bot_ne_top, one_finite.1⟩
        ⟨EReal.add_top_of_ne_bot one_finite.2, one_finite.2, top_ne_bot⟩,
      List.forall_mem_singleton.2 (corner_sum hP)⟩⟩

private theorem differences_values (hP : P.Refines) :
    forall v, v ∈ Vectors.differences -> P.intervalSub v.1.1 v.1.2 = v.2 := by
  have h : forall I J : IntervalBits, P.intervalSub I J =
      P.intervalAdd I (.mk (negateBits J.upper) (negateBits J.lower)) := fun _ _ => rfl
  exact List.forall_mem_singleton.2 ((h _ _).trans (whole_line_sum hP plus_zero_reading
    plus_infinity_reading (negateBits_reading plus_infinity_reading)
    (negateBits_reading plus_zero_reading) (by simp) (by simp)))

/-! ## Products -/

/-- The products that are formed for a first operand without a negative lower
endpoint, where the second one has none either and where it crosses zero. -/
private theorem selected_products (P : Primitives) {I J : IntervalBits}
    (h : lessBits I.lower (zeroBits false) = false) :
    (lessBits J.lower (zeroBits false) = false -> P.intervalMul I J =
      intervalEndpoints (P.endpointProduct I.lower J.lower).1
        (P.endpointProduct I.upper J.upper).2) /\
    (lessBits J.lower (zeroBits false) = true -> lessBits (zeroBits false) J.upper = true ->
      P.intervalMul I J = intervalEndpoints (P.endpointProduct I.upper J.lower).1
        (P.endpointProduct I.upper J.upper).2) := by
  unfold Primitives.intervalMul
  constructor
  . intro h1
    simp only [h, h1, Bool.not_false, ite_true]
  . intro h1 h2
    simp only [h, h1, h2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]

private theorem products_values (hP : P.Refines) :
    forall v, v ∈ Vectors.products -> P.intervalMul v.1.1 v.1.2 = v.2 := by
  have h1 := endpointProduct_encloses hP plus_zero_reading minus_infinity_reading
  have h2 := endpointProduct_encloses hP plus_zero_reading plus_infinity_reading
  have h3 := endpointProduct_encloses hP plus_zero_reading one_reading
  have h4 := endpointProduct_encloses hP one_reading plus_infinity_reading
  exact List.forall_mem_cons.2
    ⟨((selected_products P (by decide)).2 (by decide) (by decide)).trans (endpoints_eq
      (exact_ends h1 (zero_mul _) plus_zero_reading (by decide)).1
      (exact_ends h2 (zero_mul _) plus_zero_reading (by decide)).2),
    List.forall_mem_singleton.2 (((selected_products P (by decide)).1 (by decide)).trans
      (endpoints_eq (exact_ends h3 (zero_mul _) plus_zero_reading (by decide)).1
        (exact_ends h4 (one_mul _) plus_infinity_reading (by decide)).2))⟩

/-! ## Reciprocals and quotients -/

/-- The outcomes without a value of the two operations that divide. -/
private theorem no_quotient (P : Primitives) (I : IntervalBits) {J : IntervalBits} :
    (intervalIsZero J = .zero -> P.intervalRecip J = .fault .divisionByZero /\
      P.intervalDiv I J = .fault .divisionByZero) /\
    (intervalIsZero J = .undecided () -> P.intervalRecip J = .undecided /\
      P.intervalDiv I J = .undecided) := by
  unfold Primitives.intervalRecip Primitives.intervalDiv
  constructor
  . intro h
    rw [h]
    exact And.intro rfl rfl
  . intro h
    rw [h]
    exact And.intro rfl rfl

/-- The quotients that are formed for a divisor above zero, of `1` and of an interval
from a nonnegative to a positive endpoint. -/
private theorem selected_quotients (P : Primitives) (I : IntervalBits) {J : IntervalBits}
    (h : intervalIsZero J = .nonzero) :
    P.intervalRecip J = .value (intervalEndpoints (P.directedDiv 0x3ff0000000000000#64 J.upper).1
      (P.directedDiv 0x3ff0000000000000#64 J.lower).2) /\
    (lessBits J.upper (zeroBits false) = false -> lessBits I.lower (zeroBits false) = false ->
      lessBits (zeroBits false) I.upper = true -> P.intervalDiv I J =
        .value (intervalEndpoints (P.directedDiv I.lower J.upper).1
          (P.directedDiv I.upper J.lower).2)) := by
  unfold Primitives.intervalRecip Primitives.intervalDiv
  constructor
  . simp only [h]
  . intro h1 h2 h3
    simp only [h, h1, h2, h3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
      ite_false]

/-- The directed quotients of `1` by `+inf`, of `1` by `1` and of `+inf` by `1`. -/
private theorem unbounded_quotients (hP : P.Refines) :
    positiveZeroBits (P.directedDiv 0x3ff0000000000000#64 0x7ff0000000000000#64).1 =
        0x0000000000000000#64 /\
      positiveZeroBits (P.directedDiv 0x3ff0000000000000#64 0x3ff0000000000000#64).2 =
        0x3ff0000000000000#64 /\
      positiveZeroBits (P.directedDiv 0x7ff0000000000000#64 0x3ff0000000000000#64).2 =
        0x7ff0000000000000#64 := by
  have h1 := one_finite
  have ha := directedDiv_encloses hP one_reading plus_infinity_reading (by simp) (Or.inl h1)
  have hb := directedDiv_encloses hP one_reading one_reading one_ne_zero (Or.inl h1)
  have hc := directedDiv_encloses hP plus_infinity_reading one_reading one_ne_zero (Or.inr h1)
  exact ⟨(exact_ends ha EReal.div_top plus_zero_reading (by decide)).1,
    (exact_ends hb (div_one _) one_reading (by decide)).2,
    (exact_ends hc (div_one _) plus_infinity_reading (by decide)).2⟩

private theorem reciprocals_values (hP : P.Refines) :
    forall v, v ∈ Vectors.reciprocals -> P.intervalRecip v.1 = v.2 := by
  have h := unbounded_quotients hP
  let I := IntervalBits.mk 0x0000000000000000#64 0x0000000000000000#64
  exact List.forall_mem_cons.2 ⟨(selected_quotients P I (by decide)).1.trans
      (congrArg IntervalOutcome.value (endpoints_eq h.1 h.2.1)),
    List.forall_mem_cons.2 ⟨((no_quotient P I).1 (by decide)).1,
      List.forall_mem_cons.2 ⟨((no_quotient P I).2 (by decide)).1,
        List.forall_mem_singleton.2 ((no_quotient P I).2 (by decide)).1⟩⟩⟩

private theorem quotients_values (hP : P.Refines) :
    forall v, v ∈ Vectors.quotients -> P.intervalDiv v.1.1 v.1.2 = v.2 := by
  have h := unbounded_quotients hP
  exact List.forall_mem_cons.2 ⟨((selected_quotients P _ (by decide)).2 (by decide) (by decide)
      (by decide)).trans (congrArg IntervalOutcome.value (endpoints_eq h.1 h.2.2)),
    List.forall_mem_cons.2 ⟨((no_quotient P _).1 (by decide)).2,
      List.forall_mem_cons.2 ⟨((no_quotient P _).2 (by decide)).2,
        List.forall_mem_singleton.2 ((no_quotient P _).2 (by decide)).2⟩⟩⟩

/-! ## Square roots -/

/-- The three outcomes of a square root, by the signs of the endpoints. -/
private theorem root_outcomes (P : Primitives) {I : IntervalBits} :
    (lessBits I.upper (zeroBits false) = true -> P.intervalSqrt I = .fault .outsideDomain) /\
    (lessBits I.upper (zeroBits false) = false -> lessBits I.lower (zeroBits false) = true ->
      P.intervalSqrt I = .undecided) /\
    (lessBits I.upper (zeroBits false) = false -> lessBits I.lower (zeroBits false) = false ->
      P.intervalSqrt I = .value (intervalEndpoints (P.directedSqrt I.lower).1
        (P.directedSqrt I.upper).2)) := by
  unfold Primitives.intervalSqrt
  refine ⟨fun h => ?_, fun h h1 => ?_, fun h h1 => ?_⟩
  . simp only [h, ite_true]
  . simp only [h, h1, Bool.false_eq_true, ite_true, ite_false]
  . simp only [h, h1, Bool.false_eq_true, ite_false]

/-- The directed square roots of `+0` and of `+inf`. -/
private theorem exact_roots (hP : P.Refines) :
    positiveZeroBits (P.directedSqrt 0x0000000000000000#64).1 = 0x0000000000000000#64 /\
      positiveZeroBits (P.directedSqrt 0x0000000000000000#64).2 = 0x0000000000000000#64 /\
      positiveZeroBits (P.directedSqrt 0x7ff0000000000000#64).2 = 0x7ff0000000000000#64 := by
  have h0 : XInterval.sqrtEndpoint 0 = 0 := by
    rw [<- EReal.coe_zero, sqrtEndpoint_coe, Real.sqrt_zero]
  have ha := exact_ends (directedSqrt_encloses hP plus_zero_reading le_rfl (by decide)) h0
    plus_zero_reading (by decide)
  have hb := exact_ends (directedSqrt_encloses hP plus_infinity_reading le_top (by decide))
    sqrtEndpoint_top plus_infinity_reading (by decide)
  exact ⟨ha.1, ha.2, hb.2⟩

private theorem roots_values (hP : P.Refines) :
    forall v, v ∈ Vectors.roots -> P.intervalSqrt v.1 = v.2 := by
  have h := exact_roots hP
  exact List.forall_mem_cons.2 ⟨((root_outcomes P).2.2 (by decide) (by decide)).trans
      (congrArg IntervalOutcome.value (endpoints_eq h.1 h.2.1)),
    List.forall_mem_cons.2 ⟨((root_outcomes P).2.2 (by decide) (by decide)).trans
        (congrArg IntervalOutcome.value (endpoints_eq h.1 h.2.2)),
      List.forall_mem_cons.2 ⟨(root_outcomes P).2.1 (by decide) (by decide),
        List.forall_mem_cons.2 ⟨(root_outcomes P).2.1 (by decide) (by decide),
          List.forall_mem_cons.2 ⟨(root_outcomes P).1 (by decide),
            List.forall_mem_singleton.2 ((root_outcomes P).1 (by decide))⟩⟩⟩⟩⟩

/-! ## The statement -/

/-- Proves `IntervalVectorWitnesses`. -/
public theorem intervalVectorWitnesses : IntervalVectorWitnesses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ht => ?_, fun P hP hmul => ?_, fun P hP hadd => ?_,
    fun P hP hsub => ?_, fun P hP hmul => ?_, fun P hP hdiv ht => ?_, fun P hP hdiv ht => ?_,
    fun P hP hsqrt ht => ?_⟩
  . exact hold_of positiveZeroBits (fun w => positiveZeroRefines (patternOf w))
      positiveZeros_values
  . exact hold_of (fun w => minimumBits w.1 w.2)
      (fun w => minimumRefines (patternOf w.1) (patternOf w.2)) minima_values
  . exact hold_of (fun w => maximumBits w.1 w.2)
      (fun w => maximumRefines (patternOf w.1) (patternOf w.2)) maxima_values
  . exact hold_of (fun w => intervalEndpoints w.1 w.2)
      (fun w => endpointsRefines (patternOf w.1) (patternOf w.2)) endpoints_values
  . exact hold_of IntervalBits.lower (fun w => lowerRefines (storedOf w)) lowers_values
  . exact hold_of IntervalBits.upper (fun w => upperRefines (storedOf w)) uppers_values
  . exact hold_of intervalIsZero (fun w => intervalIsZeroRefines (storedOf w)) zeroTests_values
  . exact hold_of intervalNegate (fun w => intervalNegateRefines (storedOf w)) negations_values
  . exact hold_of (fun w => newInterval w.1 w.2)
      (fun w => newRefines ht (patternOf w.1) (patternOf w.2)) constructions_values
  . exact hold_data (fun e => !isNanBits e.1 && !isNanBits e.2) (fun _ _ => pair_eq)
      (fun w => P.endpointProduct w.1 w.2)
      (fun w => productRefines P hmul (patternOf w.1) (patternOf w.2))
      (endpointProducts_values hP) (by decide)
  . exact hold_data IntervalBits.isValid (fun _ _ => stored_eq) (fun w => P.intervalAdd w.1 w.2)
      (fun w => intervalAddRefines P hadd (storedOf w.1) (storedOf w.2)) (sums_values hP)
      (by decide)
  . exact hold_data IntervalBits.isValid (fun _ _ => stored_eq) (fun w => P.intervalSub w.1 w.2)
      (fun w => intervalSubtractRefines P hsub (storedOf w.1) (storedOf w.2))
      (differences_values hP) (by decide)
  . exact hold_data IntervalBits.isValid (fun _ _ => stored_eq) (fun w => P.intervalMul w.1 w.2)
      (fun w => intervalMultiplyRefines P hmul (storedOf w.1) (storedOf w.2))
      (products_values hP) (by decide)
  . exact hold_data validValue (fun _ _ => settles_eq) P.intervalRecip
      (fun w => intervalReciprocalRefines P hdiv ht (storedOf w)) (reciprocals_values hP)
      (by decide)
  . exact hold_data validValue (fun _ _ => settles_eq) (fun w => P.intervalDiv w.1 w.2)
      (fun w => intervalDivideRefines P hdiv ht (storedOf w.1) (storedOf w.2))
      (quotients_values hP) (by decide)
  . exact hold_data validValue (fun _ _ => settles_eq) P.intervalSqrt
      (fun w => intervalSqrtRefines P hsqrt ht (storedOf w)) (roots_values hP) (by decide)

end Kalyx.Proofs.Binary64Interval.Vectors
