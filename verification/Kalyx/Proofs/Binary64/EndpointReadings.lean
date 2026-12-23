module

public import Kalyx.Statements.Binary64.Interval
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Directed
import Kalyx.Proofs.Binary64.ExtendedIntervals
import Kalyx.Proofs.Binary64.ExtendedReals
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: endpoints on patterns, read in the extended reals

Helper module of the proofs for stored intervals; it registers nothing. A
pattern that is not NaN reads as an extended real, `(ofBits w).toEReal`. In
these readings the comparisons on patterns are those of the extended reals, and
the directed helpers deliver the outward roundings `XInterval.rd` and
`XInterval.ru` of the exact result. For the products, quotients and square roots
that the interval operations form this follows from `DirectedPairs`; a sum has
the rounding of its exact result outside the one-step corner and encloses it in
the corner.
-/

namespace Kalyx.Proofs.Binary64.EndpointReadings

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.ExtendedIntervals
open Kalyx.Proofs.Binary64.ExtendedReals
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations

/-! ## Operations on data -/

section Data

variable {F : Format}

private theorem rd_special (F : Format) (R : RoundingPair) :
    XInterval.rd F R Top.top = Top.top /\ XInterval.rd F R Bot.bot = Bot.bot /\
      XInterval.ru F R Top.top = Top.top /\ XInterval.ru F R Bot.bot = Bot.bot := by
  simp [XInterval.rd, XInterval.ru]

private theorem rd_zero (F : Format) :
    XInterval.rd F F.directed 0 = 0 /\ XInterval.ru F F.directed 0 = 0 := by
  have h := round_toEReal F 0
  simp only [Format.round, ite_true, Fp.toEReal, Option.some.injEq, EReal.coe_zero] at h
  exact And.intro h.1.symm h.2.symm

public theorem rd_mono (F : Format) : Monotone (XInterval.rd F F.directed) := by
  intro u v h
  by_cases h1 : v = Top.top
  . rw [h1, (rd_special F F.directed).1]
    exact le_top
  induction u using EReal.rec with
  | bot => rw [(rd_special F F.directed).2.1]; exact bot_le
  | top => exact absurd (top_le_iff.1 h) h1
  | coe x =>
    induction v using EReal.rec with
    | bot => simp at h
    | top => exact absurd rfl h1
    | coe y =>
      by_cases h2 : x < -F.maxFinite
      . simp [XInterval.rd, h2]
      . have h3 := EReal.coe_le_coe_iff.1 h
        rw [rd_coe (not_lt.1 h2), rd_coe ((not_lt.1 h2).trans h3)]
        exact EReal.coe_le_coe_iff.2 (down_mono F (not_lt.1 h2) h3)

public theorem ru_mono (F : Format) : Monotone (XInterval.ru F F.directed) := by
  intro u v h
  by_cases h1 : u = Bot.bot
  . rw [h1, (rd_special F F.directed).2.2.2]
    exact bot_le
  induction v using EReal.rec with
  | top => rw [(rd_special F F.directed).2.2.1]; exact le_top
  | bot => exact absurd (le_bot_iff.1 h) h1
  | coe y =>
    induction u using EReal.rec with
    | top => simp at h
    | bot => exact absurd rfl h1
    | coe x =>
      by_cases h2 : F.maxFinite < y
      . simp [XInterval.ru, h2]
      . have h3 := EReal.coe_le_coe_iff.1 h
        rw [ru_coe (h3.trans (not_lt.1 h2)), ru_coe (not_lt.1 h2)]
        exact EReal.coe_le_coe_iff.2 (up_mono F (not_lt.1 h2) h3)

/-- An exact result in the extended reals, delivered with a directed rounding,
reads as its outward rounding. -/
private def Delivers (F : Format) (op : Mode -> Fp F) (u : EReal) : Prop :=
  (op .down).toEReal = some (XInterval.rd F F.directed u) /\
    (op .up).toEReal = some (XInterval.ru F F.directed u)

private theorem delivers_num (F : Format) (n : Mode -> Bool) (x : Real) {u : EReal}
    (hu : u = (x : EReal)) : Delivers F (fun mode => F.deliver mode (.num (n mode) x)) u := by
  subst hu
  unfold Delivers
  by_cases h : x = 0
  . have h1 := rd_zero F
    simp [Format.deliver, h, Fp.toEReal, h1.1, h1.2]
  . simp only [Format.deliver, h, ite_false]
    exact round_toEReal F x

private theorem delivers_inf (F : Format) (n : Bool) {u : EReal}
    (hu : u = if n then (Bot.bot : EReal) else Top.top) :
    Delivers F (fun mode => F.deliver mode (.inf n)) u := by
  subst hu
  have h := rd_special F F.directed
  cases n <;> simp [Delivers, Format.deliver, Fp.toEReal, h]

private theorem inf_mul_real (n : Bool) {x : Real} (hx : Ne x 0) :
    (if n then (Bot.bot : EReal) else Top.top) * (x : EReal) =
      (if xor n (open Classical in decide (x < 0)) then (Bot.bot : EReal) else Top.top) := by
  rcases lt_or_gt_of_ne hx with h | h
  . have h1 := EReal.coe_neg'.2 h
    cases n <;> simp [h, EReal.top_mul_of_neg h1, EReal.bot_mul_of_neg h1]
  . have h1 := EReal.coe_pos.2 h
    cases n <;> simp [h.le, EReal.top_mul_of_pos h1, EReal.bot_mul_of_pos h1]

private theorem mul_delivers {a b : Fp F} {u v : EReal} (ha : a.toEReal = some u)
    (hb : b.toEReal = some v) (h1 : u = 0 -> Ne v Top.top /\ Ne v Bot.bot)
    (h2 : v = 0 -> Ne u Top.top /\ Ne u Bot.bot) :
    Delivers F (fun mode => F.mul mode a b) (u * v) := by
  unfold Format.mul
  cases a with
  | nan => simp [Fp.toEReal] at ha
  | zero s =>
    cases Option.some.inj ha
    cases b with
    | nan => simp [Fp.toEReal] at hb
    | inf t => cases t <;> simp_all [Fp.toEReal]
    | zero t => cases Option.some.inj hb; exact delivers_num F _ _ (by simp)
    | finite y _ _ => cases Option.some.inj hb; exact delivers_num F _ _ (by simp)
  | finite x _ hx =>
    cases Option.some.inj ha
    cases b with
    | nan => simp [Fp.toEReal] at hb
    | inf t =>
      cases Option.some.inj hb
      simp only [Fp.exact, Exact.mul, hx, ite_false]
      exact delivers_inf F _ (by rw [mul_comm, inf_mul_real t hx, Bool.xor_comm])
    | zero t => cases Option.some.inj hb; exact delivers_num F _ _ (by simp)
    | finite y _ _ => cases Option.some.inj hb; exact delivers_num F _ _ (EReal.coe_mul x y).symm
  | inf s =>
    cases Option.some.inj ha
    cases b with
    | nan => simp [Fp.toEReal] at hb
    | inf t =>
      cases Option.some.inj hb
      exact delivers_inf F _ (by cases s <;> cases t <;> simp)
    | zero t => cases s <;> simp_all [Fp.toEReal]
    | finite y _ hy =>
      cases Option.some.inj hb
      simp only [Fp.exact, Exact.mul, hy, ite_false]
      exact delivers_inf F _ (inf_mul_real s hy)

private theorem add_delivers {a b : Fp F} {u v : EReal} (ha : a.toEReal = some u)
    (hb : b.toEReal = some v)
    (h : (Ne u Top.top /\ Ne v Top.top) \/ (Ne u Bot.bot /\ Ne v Bot.bot)) :
    Delivers F (fun mode => F.add mode a b) (u + v) := by
  unfold Format.add
  cases a with
  | nan => simp [Fp.toEReal] at ha
  | inf s =>
    cases b with
    | nan => simp [Fp.toEReal] at hb
    | _ =>
      cases Option.some.inj ha
      cases Option.some.inj hb
      cases s <;> simp_all [Fp.exact, Exact.add]
      all_goals exact delivers_inf F _ rfl
  | _ =>
    cases Option.some.inj ha
    cases b with
    | nan => simp [Fp.toEReal] at hb
    | inf t =>
      cases Option.some.inj hb
      exact delivers_inf F t (by cases t <;> simp)
    | _ => cases Option.some.inj hb; exact delivers_num F _ _ (by simp)

/-- A quotient by a divisor that is not zero, where not both are infinite. -/
private theorem div_delivers {a b : Fp F} {u v : EReal} (ha : a.toEReal = some u)
    (hb : b.toEReal = some v) (h : Ne v 0)
    (h1 : (Ne u Top.top /\ Ne u Bot.bot) \/ (Ne v Top.top /\ Ne v Bot.bot)) :
    Delivers F (fun mode => F.div mode a b) (u / v) := by
  unfold Format.div
  cases b with
  | nan => simp [Fp.toEReal] at hb
  | zero t => simp_all [Fp.toEReal]
  | inf t =>
    cases Option.some.inj hb
    have h2 : u / (if t then (Bot.bot : EReal) else Top.top) = 0 := by cases t <;> simp
    rw [h2]
    cases a with
    | nan => simp [Fp.toEReal] at ha
    | inf s => cases s <;> cases t <;> simp_all [Fp.toEReal]
    | _ => exact delivers_num F _ _ (by simp)
  | finite y _ hy =>
    cases Option.some.inj hb
    cases a with
    | nan => simp [Fp.toEReal] at ha
    | inf s =>
      cases Option.some.inj ha
      refine delivers_inf F _ ?_
      rw [div_eq_mul_inv, <- EReal.coe_inv, inf_mul_real s (inv_ne_zero hy)]
      simp
    | _ =>
      cases Option.some.inj ha
      simp only [Fp.exact, Exact.div, hy, ite_false]
      exact delivers_num F _ _ (by simp [EReal.coe_div])

private theorem sqrt_delivers {a : Fp F} {u : EReal} (ha : a.toEReal = some u) (h : 0 <= u) :
    Delivers F (fun mode => F.sqrt mode a) (XInterval.sqrtEndpoint u) := by
  unfold Format.sqrt
  cases a with
  | nan => simp [Fp.toEReal] at ha
  | inf s =>
    cases s with
    | true => cases Option.some.inj ha; simp at h
    | false => cases Option.some.inj ha; exact delivers_inf F _ (by simp [sqrtEndpoint_top])
  | zero s =>
    cases Option.some.inj ha
    simp only [Fp.exact, Exact.sqrt, ite_true]
    refine delivers_num F _ _ ?_
    rw [<- EReal.coe_zero, sqrtEndpoint_coe, Real.sqrt_zero]
  | finite x _ hx =>
    cases Option.some.inj ha
    simp only [Fp.exact, Exact.sqrt, hx, ite_false, not_lt.2 (EReal.coe_nonneg.1 h)]
    exact delivers_num F _ _ (sqrtEndpoint_coe x)

end Data

/-! ## Patterns -/

section Patterns

variable {a b : BitVec 64} {u v : EReal}

public theorem not_nan_iff (a : BitVec 64) :
    isNanBits a = false <-> exists u : EReal, (ofBits a).toEReal = some u := by
  rw [<- Bool.not_eq_true, isNanBits_iff, <- Option.isSome_iff_exists]
  refine Iff.intro toEReal_isSome fun h hc => ?_
  rw [hc] at h
  simp [Fp.toEReal] at h

public theorem lessBits_eq (ha : (ofBits a).toEReal = some u) (hb : (ofBits b).toEReal = some v) :
    lessBits a b = (open Classical in decide (u < v)) := by
  rw [Bool.eq_iff_iff, lessBits_iff, decide_eq_true_iff]
  unfold Fp.lt
  rw [ha, hb]
  simp

private theorem isZeroBits_eq (ha : (ofBits a).toEReal = some u) :
    isZeroBits a = (open Classical in decide (u = 0)) := by
  rw [Bool.eq_iff_iff, isZeroBits_iff, decide_eq_true_iff]
  cases h : ofBits a with
  | nan => simp [h, Fp.toEReal] at ha
  | zero s => simp_all [Fp.toEReal]
  | finite x _ hx => rw [h] at ha; cases Option.some.inj ha; simp [hx]
  | inf s => rw [h] at ha; cases Option.some.inj ha; cases s <;> simp

public theorem isInfiniteBits_eq (ha : (ofBits a).toEReal = some u) :
    isInfiniteBits a = (open Classical in decide (u = Top.top \/ u = Bot.bot)) := by
  rw [Bool.eq_iff_iff, isInfiniteBits_iff, decide_eq_true_iff]
  cases h : ofBits a with
  | nan => simp [h, Fp.toEReal] at ha
  | zero s => rw [h] at ha; cases Option.some.inj ha; simp
  | finite x _ hx => rw [h] at ha; cases Option.some.inj ha; simp
  | inf s => rw [h] at ha; cases Option.some.inj ha; cases s <;> simp

public theorem zeroBits_reading (s : Bool) : (ofBits (zeroBits s)).toEReal = some 0 := by
  rw [(ofBits_zero_iff (zeroBits s) s).2 (by cases s <;> decide)]
  rfl

private theorem infBits_reading (s : Bool) :
    (ofBits (infBits s)).toEReal = some (if s then (Bot.bot : EReal) else Top.top) := by
  rw [(ofBits_inf_iff (infBits s) s).2 (by cases s <;> decide)]
  rfl

public theorem one_reading : (ofBits 0x3ff0000000000000#64).toEReal = some 1 := by
  refine toEReal_of_toReal (x := 1) ?_
  rw [ofBits_toReal _ (by decide), show expField 0x3ff0000000000000#64 = 1023 by decide,
    show fracField 0x3ff0000000000000#64 = 0 by decide,
    show signBit 0x3ff0000000000000#64 = false by decide]
  norm_num [fieldValue]

/-- An endpoint is an infinity exactly when its pattern is the one of it. -/
public theorem eq_infBits_iff (ha : (ofBits a).toEReal = some u) (s : Bool) :
    a = infBits s <-> u = if s then (Bot.bot : EReal) else Top.top := by
  constructor
  . intro h
    rw [h, infBits_reading] at ha
    exact (Option.some.inj ha).symm
  . intro h
    have h1 : ofBits (infBits s) = .inf s := (ofBits_inf_iff _ s).2 (by cases s <;> decide)
    refine ofBits_injective_of_ne_nan ?_ (by simp [h1])
    rw [h1]
    cases h2 : ofBits a with
    | nan => simp [h2, Fp.toEReal] at ha
    | zero t => rw [h2] at ha; cases Option.some.inj ha; cases s <;> simp at h
    | finite x _ hx => rw [h2] at ha; cases Option.some.inj ha; cases s <;> simp at h
    | inf t => rw [h2] at ha; cases Option.some.inj ha; cases s <;> cases t <;> simp at h <;> rfl

public theorem negateBits_reading (ha : (ofBits a).toEReal = some u) :
    (ofBits (negateBits a)).toEReal = some (-u) := by
  rw [ofBits_neg, toEReal_neg, ha]
  rfl

public theorem positiveZeroBits_reading (a : BitVec 64) :
    (ofBits (positiveZeroBits a)).toEReal = (ofBits a).toEReal := by
  unfold positiveZeroBits
  split_ifs with h
  . match (isZeroBits_iff a).1 h with
    | Exists.intro s hs => rw [zeroBits_reading, hs]; rfl
  . rfl

public theorem positiveZeroBits_ne (a : BitVec 64) : Ne (positiveZeroBits a) (zeroBits true) := by
  unfold positiveZeroBits
  split_ifs with h
  . decide
  . intro hc
    rw [hc] at h
    exact h (by decide)

public theorem positiveZeroBits_self (h : Ne a (zeroBits true)) : positiveZeroBits a = a := by
  unfold positiveZeroBits
  split_ifs with h1
  . match (isZeroBits_iff a).1 h1 with
    | Exists.intro s hs =>
      have h2 : forall s : Bool, ofBits a = .zero s -> a = zeroBits s := by
        intro s hs
        have h3 : ofBits (zeroBits s) = .zero s := (ofBits_zero_iff _ s).2 (by cases s <;> decide)
        exact ofBits_injective_of_ne_nan (hs.trans h3.symm) (by simp [h3])
      cases s with
      | false => exact (h2 false hs).symm
      | true => exact absurd (h2 true hs) h
  . rfl

/-- The outward pair of an exact result `u` on patterns. -/
@[expose] public def Encloses (r : Prod (BitVec 64) (BitVec 64)) (u : EReal) : Prop :=
  (ofBits r.1).toEReal = some (XInterval.rd binary64 binary64.directed u) /\
    (ofBits r.2).toEReal = some (XInterval.ru binary64 binary64.directed u)

variable {P : Primitives}

/-- The product of two endpoints, where `0 * inf` contributes `0`. -/
public theorem endpointProduct_encloses (hP : P.Refines) (ha : (ofBits a).toEReal = some u)
    (hb : (ofBits b).toEReal = some v) : Encloses (P.endpointProduct a b) (u * v) := by
  unfold Primitives.endpointProduct
  rw [isZeroBits_eq ha, isZeroBits_eq hb, isInfiniteBits_eq ha, isInfiniteBits_eq hb]
  split_ifs with h
  . have h1 : u * v = 0 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      . rw [h.1, zero_mul]
      . rw [h.2, mul_zero]
    have h2 := rd_zero binary64
    rw [h1]
    exact And.intro (by rw [h2.1]; exact zeroBits_reading false)
      (by rw [h2.2]; exact zeroBits_reading false)
  . have h1 := (Directed.directedPairs P hP).1 a b
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 := mul_delivers ha hb
      (fun h3 => And.intro (fun hc => h (Or.inl (And.intro h3 (Or.inl hc))))
        (fun hc => h (Or.inl (And.intro h3 (Or.inr hc)))))
      (fun h3 => And.intro (fun hc => h (Or.inr (And.intro (Or.inl hc) h3)))
        (fun hc => h (Or.inr (And.intro (Or.inr hc) h3))))
    unfold Encloses
    rw [h1.1, h1.2]
    exact h2

/-- The quotient of two endpoints that are not both infinite. -/
public theorem directedDiv_encloses (hP : P.Refines) (ha : (ofBits a).toEReal = some u)
    (hb : (ofBits b).toEReal = some v) (h : Ne v 0)
    (h1 : (Ne u Top.top /\ Ne u Bot.bot) \/ (Ne v Top.top /\ Ne v Bot.bot)) :
    Encloses (P.directedDiv a b) (u / v) := by
  have h2 := (Directed.directedPairs P hP).2.1 a b (by rw [isZeroBits_eq hb]; simp [h])
  unfold Encloses
  rw [h2.1, h2.2]
  exact div_delivers ha hb h h1

/-- The square root of an endpoint that is not below zero and not `-0`. -/
public theorem directedSqrt_encloses (hP : P.Refines) (ha : (ofBits a).toEReal = some u)
    (h : 0 <= u) (h1 : Ne a (zeroBits true)) :
    Encloses (P.directedSqrt a) (XInterval.sqrtEndpoint u) := by
  have h2 := (Directed.directedPairs P hP).2.2.1 a h1
  unfold Encloses
  rw [h2.1, h2.2]
  exact sqrt_delivers ha h

/-- A sum that is finite has finite operands. -/
private theorem add_finite {a b : Fp binary64} {m : Mode}
    (h : (binary64.add m a b).toReal.isSome = true) :
    a.toReal.isSome = true /\ b.toReal.isSome = true := by
  unfold Format.add at h
  cases a <;> cases b <;> simp_all [Fp.toReal, Fp.exact, Exact.add, Format.deliver]
  split_ifs at h <;> simp at h

/-- The directed sum of two endpoints that are not opposite infinities: outside
the one-step corner it is the outward pair of the exact sum, and in the corner it
encloses the sum. -/
public theorem directedAdd_reading (hP : P.Refines) (hT : binary64.TwoSumExact)
    (ha : (ofBits a).toEReal = some u) (hb : (ofBits b).toEReal = some v)
    (h : (Ne u Top.top /\ Ne v Top.top) \/ (Ne u Bot.bot /\ Ne v Bot.bot)) :
    (P.sumCorner a b = false -> Encloses (P.directedAdd a b) (u + v)) /\
      exists s t : EReal, (ofBits (P.directedAdd a b).1).toEReal = some s /\
        (ofBits (P.directedAdd a b).2).toEReal = some t /\ s <= u + v /\ u + v <= t := by
  have h1 : P.sumCorner a b = false -> Encloses (P.directedAdd a b) (u + v) := by
    intro hc
    have h2 := (Directed.directedPairs P hP).2.2.2.1 hT a b hc
    unfold Encloses
    by_cases h3 : exists x y : Real, (ofBits a).toReal = some x /\ (ofBits b).toReal = some y /\
        x + y = 0
    . match h3 with
      | Exists.intro x (Exists.intro y (And.intro hx (And.intro hy hxy))) =>
        have h4 := h2.2 x y hx hy hxy
        have h5 : u + v = 0 := by
          rw [toEReal_of_toReal hx] at ha
          rw [toEReal_of_toReal hy] at hb
          rw [<- Option.some.inj ha, <- Option.some.inj hb, <- EReal.coe_add, hxy, EReal.coe_zero]
        have h6 : (binary64.add .nearestEven (ofBits a) (ofBits b)).toEReal = some 0 := by
          have h7 := add_toReal binary64 .nearestEven hx hy (by rw [hxy]; exact zero_mem binary64)
          rw [toEReal_of_toReal h7, hxy, EReal.coe_zero]
        have h7 := rd_zero binary64
        rw [h4.1, h4.2, h5, h6, h7.1, h7.2]
        exact And.intro rfl rfl
    . have h4 := h2.1 fun x y hx hy hxy => h3 (Exists.intro x (Exists.intro y
        (And.intro hx (And.intro hy hxy))))
      rw [h4.1, h4.2]
      exact add_delivers ha hb h
  refine And.intro h1 ?_
  cases hc : P.sumCorner a b with
  | false =>
    have h2 := h1 hc
    exact Exists.intro _ (Exists.intro _ (And.intro h2.1 (And.intro h2.2 (And.intro
      (rd_le (directed_outward binary64) _) (le_ru (directed_outward binary64) _)))))
  | true =>
    unfold Primitives.sumCorner at hc
    rw [Bool.and_eq_true, isFiniteBits_iff, hP.1] at hc
    have h2 := add_finite hc.1
    match Option.isSome_iff_exists.1 h2.1, Option.isSome_iff_exists.1 h2.2 with
    | Exists.intro x hx, Exists.intro y hy =>
      have h3 := ((Directed.directedPairs P hP).2.2.2.2.2.1 hT a b x y hx hy).1
      rw [toEReal_of_toReal hx] at ha
      rw [toEReal_of_toReal hy] at hb
      rw [<- Option.some.inj ha, <- Option.some.inj hb, <- EReal.coe_add]
      exact h3

end Patterns

end Kalyx.Proofs.Binary64.EndpointReadings
