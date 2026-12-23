module

public import Kalyx.Statements.Binary64.Directed
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: proofs for neighbours

Proves `NeighbourSteps` of `Kalyx.Statements.Binary64.Directed`, and exports the
lemmas about neighbours that the proofs of directed rounding use. The steps on
patterns follow from the order of the data: `stepKey` numbers the patterns that
are not NaN by sign and magnitude, a step moves it by one, and a datum has no
other datum between itself and its successor.
-/

namespace Kalyx.Proofs.Binary64.Neighbours

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits

/-! ## Neighbours on the reals -/

private theorem succVal_spec (F : Format) {x : Real} (h : x < F.maxFinite) :
    F.repr (F.succVal x) /\ x < F.succVal x :=
  Set.Nonempty.csInf_mem (s := {f : Real | F.repr f /\ x < f})
    (Exists.intro F.maxFinite (And.intro (maxFinite_mem F) h))
    ((repr_finite F).subset fun _ hf => hf.1)

private theorem predVal_spec (F : Format) {x : Real} (h : -F.maxFinite < x) :
    F.repr (F.predVal x) /\ F.predVal x < x :=
  Set.Nonempty.csSup_mem (s := {f : Real | F.repr f /\ f < x})
    (Exists.intro (-F.maxFinite) (And.intro (neg_mem F (maxFinite_mem F)) h))
    ((repr_finite F).subset fun _ hf => hf.1)

public theorem succVal_mem (F : Format) {x : Real} (h : x < F.maxFinite) : F.repr (F.succVal x) :=
  (succVal_spec F h).1

public theorem lt_succVal (F : Format) {x : Real} (h : x < F.maxFinite) : x < F.succVal x :=
  (succVal_spec F h).2

public theorem succVal_le (F : Format) {x f : Real} (hf : F.repr f) (hxf : x < f) :
    F.succVal x <= f :=
  csInf_le ((repr_finite F).subset fun _ h => h.1).bddBelow (And.intro hf hxf)

public theorem predVal_mem (F : Format) {x : Real} (h : -F.maxFinite < x) : F.repr (F.predVal x) :=
  (predVal_spec F h).1

public theorem predVal_lt (F : Format) {x : Real} (h : -F.maxFinite < x) : F.predVal x < x :=
  (predVal_spec F h).2

public theorem le_predVal (F : Format) {x f : Real} (hf : F.repr f) (hfx : f < x) :
    f <= F.predVal x :=
  le_csSup ((repr_finite F).subset fun _ h => h.1).bddAbove (And.intro hf hfx)

public theorem succVal_neg (F : Format) {x : Real} (h : -F.maxFinite < x) :
    F.succVal (-x) = -F.predVal x := by
  have h' : -x < F.maxFinite := by linarith
  apply le_antisymm
  . exact succVal_le F (neg_mem F (predVal_mem F h)) (by linarith [predVal_lt F h])
  . have := le_predVal F (x := x) (neg_mem F (succVal_mem F h')) (by linarith [lt_succVal F h'])
    linarith

public theorem predVal_succVal (F : Format) {x : Real} (hx : F.repr x) (h : x < F.maxFinite) :
    F.predVal (F.succVal x) = x := by
  have hs := lt_succVal F h
  have hm : -F.maxFinite < F.succVal x := by linarith [neg_maxFinite_le F hx]
  apply le_antisymm
  . by_contra hc
    have := succVal_le F (predVal_mem F hm) (not_le.1 hc)
    linarith [predVal_lt F hm]
  . exact le_predVal F hx hs

public theorem succVal_predVal (F : Format) {x : Real} (hx : F.repr x) (h : -F.maxFinite < x) :
    F.succVal (F.predVal x) = x := by
  have hs := succVal_neg F h
  have hp := predVal_succVal F (neg_mem F hx) (by linarith)
  have hm : -F.maxFinite < -F.predVal x := by
    linarith [predVal_lt F h, le_maxFinite F hx]
  rw [hs] at hp
  have := succVal_neg F hm
  rw [neg_neg, hp, neg_neg] at this
  exact this

private theorem two_zpow_qmin_pos (F : Format) : (0 : Real) < (2 : Real) ^ F.qmin :=
  zpow_pos (by norm_num) _

public theorem two_zpow_qmin_mem (F : Format) : F.repr ((2 : Real) ^ F.qmin) :=
  (mem_repr_iff F).2 (Exists.intro 1 (Exists.intro F.qmin
    (And.intro (by simpa using one_le_two_pow_p F) (And.intro le_rfl
      (And.intro (qmin_le_qmax F) (by simp))))))

public theorem succVal_zero (F : Format) : F.succVal 0 = (2 : Real) ^ F.qmin := by
  apply le_antisymm (succVal_le F (two_zpow_qmin_mem F) (two_zpow_qmin_pos F))
  have hlt := lt_succVal F (maxFinite_pos F)
  have := two_zpow_qmin_le_abs F (succVal_mem F (maxFinite_pos F)) hlt.ne'
  rwa [abs_of_pos hlt] at this

public theorem predVal_zero (F : Format) : F.predVal 0 = -(2 : Real) ^ F.qmin := by
  have := succVal_neg F (x := 0) (by linarith [maxFinite_pos F])
  rw [neg_zero, succVal_zero F] at this
  linarith

/-! ## One ulp above a representable value -/

/-- A nonzero representable value is a multiple of its quantum by a significand
of at most `p` bits, and the quantum exponent lies in the range of the format. -/
private theorem quantum_significand (F : Format) {f : Real} (hf : F.repr f) (h0 : Ne f 0) :
    F.qmin <= F.quantumExp f /\ F.quantumExp f <= F.qmax /\
      exists n : Int, |n| <= 2 ^ F.p - 1 /\ f = (n : Real) * (2 : Real) ^ F.quantumExp f := by
  have hq := quantumExp_of_ne_zero F h0
  set q := F.quantumExp f with hqdef
  have hpos : (0 : Real) < (2 : Real) ^ q := zpow_pos (by norm_num) q
  have hlog : Int.log 2 |f| <= F.emax := by
    have hlt : |f| < (2 : Real) ^ (F.emax + 1) :=
      (abs_le.2 (And.intro (neg_maxFinite_le F hf) (le_maxFinite F hf))).trans_lt (maxFinite_lt F)
    have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.2 h0)
      (x := F.emax + 1)).1 (by simpa using hlt)
    omega
  have hqmin : F.qmin <= q := by
    rw [hq]
    unfold Format.qmin
    have := le_max_right (Int.log 2 |f|) F.emin
    omega
  have hqmax : q <= F.qmax := by
    rw [hq]
    unfold Format.qmax
    have := max_le hlog (F.emin_nonpos.trans (emax_nonneg F))
    omega
  have hmul : exists n : Int, f = (n : Real) * (2 : Real) ^ q := by
    by_cases hk : F.emin <= Int.log 2 |f|
    . match repr_multiple F hf (two_zpow_log_le h0) with
      | Exists.intro n hn =>
        refine Exists.intro n ?_
        rw [hq, max_eq_left hk]
        exact hn
    . match (mem_repr_iff F).1 hf with
      | Exists.intro m (Exists.intro e (And.intro _ (And.intro he1 (And.intro _ hme)))) =>
        have hqe : q = F.qmin := by
          rw [hq, max_eq_right (not_le.1 hk).le]
          rfl
        refine Exists.intro (m * 2 ^ (e - q).toNat) ?_
        push_cast
        rw [<- zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, <- two_zpow_add, hme]
        congr 2
        omega
  match hmul with
  | Exists.intro n hn =>
    refine And.intro hqmin (And.intro hqmax (Exists.intro n (And.intro ?_ hn)))
    have hbin : |f| < (2 : Real) ^ (max (Int.log 2 |f|) F.emin + 1) :=
      (abs_lt_two_zpow_log_succ f).trans_le
        (two_zpow_le_two_zpow (by have := le_max_left (Int.log 2 |f|) F.emin; omega))
    have hsplit : (2 : Real) ^ (max (Int.log 2 |f|) F.emin + 1) = 2 ^ F.p * (2 : Real) ^ q := by
      rw [<- zpow_natCast, <- two_zpow_add]
      congr 1
      omega
    have habs : |f| = |(n : Real)| * (2 : Real) ^ q := by
      conv_lhs => rw [hn]
      rw [abs_mul, abs_of_pos hpos]
    rw [hsplit, habs] at hbin
    have hlt : |(n : Real)| < 2 ^ F.p := lt_of_mul_lt_mul_right hbin hpos.le
    have hlt' : |n| < 2 ^ F.p := by exact_mod_cast hlt
    omega

private theorem two_pow_p_split (F : Format) : 2 ^ F.p = 2 * 2 ^ (F.p - 1) := by
  have := F.p_pos
  rw [<- pow_succ']
  congr 1
  omega

public theorem add_ulp_mem (F : Format) {f : Real} (hf : F.repr f) (hM : Ne f F.maxFinite) :
    F.repr (f + F.ulp f) := by
  by_cases h0 : f = 0
  . rw [h0, ulp_zero, zero_add]
    exact two_zpow_qmin_mem F
  match quantum_significand F hf h0 with
  | And.intro hqmin (And.intro hqmax (Exists.intro n (And.intro hn1 hn))) =>
    unfold Format.ulp
    set q := F.quantumExp f
    have hsum : f + (2 : Real) ^ q = ((n + 1 : Int) : Real) * (2 : Real) ^ q := by
      rw [hn]
      push_cast
      ring
    rw [hsum]
    by_cases hb : |n + 1| <= 2 ^ F.p - 1
    . exact (mem_repr_iff F).2 (Exists.intro (n + 1) (Exists.intro q
        (And.intro hb (And.intro hqmin (And.intro hqmax rfl)))))
    -- the significand carries into the next binade
    have hn2 : n + 1 = 2 ^ F.p := by
      have := abs_le.1 hn1
      rcases le_or_gt 0 (n + 1) with h | h
      . rw [abs_of_nonneg h] at hb
        omega
      . rw [abs_of_neg h] at hb
        omega
    have hpp : (2 : Int) ^ F.p = 2 * 2 ^ (F.p - 1) := by exact_mod_cast two_pow_p_split F
    have hp1 : (0 : Int) < 2 ^ (F.p - 1) := by positivity
    have hq' : Ne q F.qmax := by
      intro hqe
      apply hM
      have hnv : n = 2 ^ F.p - 1 := by omega
      rw [hn, Format.maxFinite, hqe, hnv]
      push_cast
      ring
    refine (mem_repr_iff F).2 (Exists.intro (2 ^ (F.p - 1)) (Exists.intro (q + 1)
      (And.intro ?_ (And.intro (by omega) (And.intro (by omega) ?_)))))
    . rw [abs_of_pos hp1]
      omega
    . rw [hn2, hpp, two_zpow_add, zpow_one]
      push_cast
      ring

public theorem sub_ulp_mem (F : Format) {f : Real} (hf : F.repr f) (hM : Ne f (-F.maxFinite)) :
    F.repr (f - F.ulp f) := by
  have h := neg_mem F (add_ulp_mem F (neg_mem F hf) (by intro h; apply hM; linarith))
  rwa [ulp_neg, show -(-f + F.ulp f) = f - F.ulp f by ring] at h

public theorem ulp_maxFinite (F : Format) : F.ulp F.maxFinite = (2 : Real) ^ F.qmax := by
  have hM := maxFinite_pos F
  have hp := F.p_pos
  have hpp : (2 : Real) ^ F.p = 2 * 2 ^ (F.p - 1) := by exact_mod_cast two_pow_p_split F
  have h1 : (1 : Real) <= 2 ^ (F.p - 1) := by exact_mod_cast Nat.one_le_two_pow (n := F.p - 1)
  have hlow : (2 : Real) ^ F.emax <= F.maxFinite := by
    have hsplit : (2 : Real) ^ F.emax = 2 ^ (F.p - 1) * (2 : Real) ^ F.qmax := by
      rw [<- zpow_natCast, <- two_zpow_add]
      congr 1
      unfold Format.qmax
      omega
    rw [hsplit, Format.maxFinite]
    exact mul_le_mul_of_nonneg_right (by linarith) (zpow_pos (by norm_num) _).le
  have hlog : Int.log 2 |F.maxFinite| = F.emax := by
    rw [abs_of_pos hM]
    exact log_eq_of_bounds hlow (maxFinite_lt F)
  rw [Format.ulp, quantumExp_of_ne_zero F hM.ne', hlog,
    max_eq_left (F.emin_nonpos.trans (emax_nonneg F))]
  rfl

/-! ## Delivery of a representable value -/

public theorem ofValue_finite (F : Format) {v : Real} (hv : F.repr v) (h0 : Ne v 0) (n : Bool) :
    F.ofValue n v = .finite v hv h0 := by
  unfold Format.ofValue
  rw [dite_eq_left hv, dite_eq_right h0]

public theorem ofValue_zero (F : Format) (n : Bool) : F.ofValue n 0 = .zero n := by
  unfold Format.ofValue
  rw [dite_eq_left (zero_mem F), dite_eq_left rfl]

public theorem ofValue_neg (F : Format) (n : Bool) (v : Real) :
    F.ofValue n (-v) = (F.ofValue (!n) v).neg := by
  by_cases hv : F.repr v
  . by_cases h0 : v = 0
    . subst h0
      rw [neg_zero, ofValue_zero, ofValue_zero]
      simp [Fp.neg]
    . rw [ofValue_finite F hv h0, ofValue_finite F (neg_mem F hv) (neg_ne_zero.2 h0)]
      rfl
  . have hv' : Not (F.repr (-v)) := fun h => hv (by simpa using neg_mem F h)
    unfold Format.ofValue
    rw [dite_eq_right hv, dite_eq_right hv']
    rfl

/-! ## Neighbours of a datum -/

public theorem neg_neg {F : Format} (a : Fp F) : a.neg.neg = a := by
  cases a <;> simp [Fp.neg]

public theorem succ_toReal {F : Format} {a : Fp F} {x : Real} (ha : a.toReal = some x)
    (h : x < F.maxFinite) : a.succ.toReal = some (F.succVal x) := by
  cases a with
  | zero _ =>
    rw [<- Option.some.inj ha, succVal_zero]
    exact ofValue_toReal F (two_zpow_qmin_mem F) _
  | finite _ _ _ =>
    rw [<- Option.some.inj ha] at h
    rw [<- Option.some.inj ha]
    simp only [Fp.succ, ite_eq_left h]
    exact ofValue_toReal F (succVal_mem F h) _
  | inf _ => simp [Fp.toReal] at ha
  | nan => simp [Fp.toReal] at ha

public theorem succ_top {F : Format} {a : Fp F} {x : Real} (ha : a.toReal = some x)
    (h : F.maxFinite <= x) : a.succ = .inf false := by
  cases a with
  | zero _ =>
    rw [<- Option.some.inj ha] at h
    linarith [maxFinite_pos F]
  | finite _ _ _ =>
    rw [<- Option.some.inj ha] at h
    simp only [Fp.succ, ite_eq_right (not_lt.2 h)]
  | inf _ => simp [Fp.toReal] at ha
  | nan => simp [Fp.toReal] at ha

public theorem succ_neg {F : Format} (a : Fp F) : a.neg.succ = a.pred.neg := by
  cases a with
  | zero n =>
    change F.ofValue false ((2 : Real) ^ F.qmin) = (F.ofValue true (-(2 : Real) ^ F.qmin)).neg
    rw [ofValue_neg, neg_neg]
    rfl
  | finite x hx h0 =>
    simp only [Fp.neg, Fp.succ, Fp.pred]
    by_cases hm : -F.maxFinite < x
    . have hm' : -x < F.maxFinite := by linarith
      rw [ite_eq_left hm', ite_eq_left hm, succVal_neg F hm, ofValue_neg]
      congr 2
      rcases lt_or_gt_of_ne h0 with h | h
      . simp [h, h.le]
      . simp [h, h.le]
    . have hm' : Not (-x < F.maxFinite) := by linarith
      rw [ite_eq_right hm', ite_eq_right hm]
      rfl
  | inf n =>
    cases n
    . change F.ofValue true (-F.maxFinite) = (F.ofValue false F.maxFinite).neg
      rw [ofValue_neg]
      rfl
    . rfl
  | nan => rfl

public theorem pred_neg {F : Format} (a : Fp F) : a.neg.pred = a.succ.neg := by
  have := succ_neg a.neg
  rw [neg_neg] at this
  rw [this, neg_neg]

public theorem pred_toReal {F : Format} {a : Fp F} {x : Real} (ha : a.toReal = some x)
    (h : -F.maxFinite < x) : a.pred.toReal = some (F.predVal x) := by
  have hs := toReal_neg (succ_toReal (toReal_neg ha) (by linarith))
  rwa [succ_neg, neg_neg, succVal_neg F h, _root_.neg_neg] at hs

public theorem pred_bot {F : Format} {a : Fp F} {x : Real} (ha : a.toReal = some x)
    (h : x <= -F.maxFinite) : a.pred = .inf true := by
  have hs := succ_top (toReal_neg ha) (by linarith)
  rw [succ_neg] at hs
  have := congrArg Fp.neg hs
  rwa [neg_neg] at this

public theorem succ_inf_true (F : Format) :
    (Fp.inf true : Fp F).succ.toReal = some (-F.maxFinite) :=
  ofValue_toReal F (neg_mem F (maxFinite_mem F)) _

public theorem pred_inf_false (F : Format) :
    (Fp.inf false : Fp F).pred.toReal = some F.maxFinite :=
  ofValue_toReal F (maxFinite_mem F) _

/-- A step up from a negative value that reaches zero gives `-0`. -/
private theorem succ_neg_zero {F : Format} {a : Fp F} {x : Real} (ha : a.toReal = some x)
    (hneg : x < 0) (hs : F.succVal x = 0) : a.succ = .zero true := by
  cases a with
  | zero _ =>
    have : (0 : Real) = x := Option.some.inj ha
    linarith
  | finite y _ _ =>
    have hy : y = x := Option.some.inj ha
    subst hy
    simp only [Fp.succ, ite_eq_left (hneg.trans (maxFinite_pos F)), hs, decide_eq_true hneg]
    exact ofValue_zero F true
  | inf _ => simp [Fp.toReal] at ha
  | nan => simp [Fp.toReal] at ha

private theorem pred_pos_zero {F : Format} {a : Fp F} {x : Real} (ha : a.toReal = some x)
    (hpos : 0 < x) (hp : F.predVal x = 0) : a.pred = .zero false := by
  have hs := succ_neg_zero (toReal_neg ha) (by linarith)
    (by rw [succVal_neg F (by linarith [maxFinite_pos F]), hp, neg_zero])
  rw [succ_neg] at hs
  have := congrArg Fp.neg hs
  rwa [neg_neg] at this

/-- A datum is NaN, an infinity, or has a real value. -/
public theorem datum_cases {F : Format} (a : Fp F) :
    a = .nan \/ (exists n : Bool, a = .inf n) \/ exists x : Real, a.toReal = some x := by
  cases a with
  | zero _ => exact Or.inr (Or.inr (Exists.intro 0 rfl))
  | finite x _ _ => exact Or.inr (Or.inr (Exists.intro x rfl))
  | inf n => exact Or.inr (Or.inl (Exists.intro n rfl))
  | nan => exact Or.inl rfl

private theorem le_neg_iff {F : Format} {a b : Fp F} : a.neg.le b.neg <-> b.le a := by
  have key : forall c d : Fp F, d.le c -> c.neg.le d.neg := by
    intro c d h
    match h with
    | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
      exact Exists.intro (-v) (Exists.intro (-u) (And.intro (by rw [toEReal_neg, hv]; rfl)
        (And.intro (by rw [toEReal_neg, hu]; rfl) (EReal.neg_le_neg_iff.2 huv))))
  refine Iff.intro (fun h => ?_) (key a b)
  have := key _ _ h
  rwa [neg_neg, neg_neg] at this

public theorem lt_succ {F : Format} {a : Fp F} (h1 : Ne a .nan) (h2 : Ne a (.inf false)) :
    a.lt a.succ := by
  rcases datum_cases a with h | h | h
  . exact absurd h h1
  . match h with
    | Exists.intro false hn => exact absurd hn h2
    | Exists.intro true hn =>
      subst hn
      exact Exists.intro _ (Exists.intro _ (And.intro rfl
        (And.intro (toEReal_of_toReal (succ_inf_true F)) (EReal.bot_lt_coe _))))
  . match h with
    | Exists.intro x hx =>
      by_cases hm : x < F.maxFinite
      . exact (lt_iff_toReal hx (succ_toReal hx hm)).2 (lt_succVal F hm)
      . rw [succ_top hx (not_lt.1 hm)]
        exact Exists.intro _ (Exists.intro _ (And.intro (toEReal_of_toReal hx)
          (And.intro rfl (EReal.coe_lt_top x))))

public theorem pred_lt {F : Format} {a : Fp F} (h1 : Ne a .nan) (h2 : Ne a (.inf true)) :
    a.pred.lt a := by
  have h := lt_succ (a := a.neg)
    (fun h => h1 (by have := congrArg Fp.neg h; rwa [neg_neg] at this))
    (fun h => h2 (by have := congrArg Fp.neg h; rwa [neg_neg] at this))
  rw [succ_neg] at h
  exact neg_lt_neg_iff.1 h

/-- No datum lies strictly between a datum and its successor. -/
public theorem succ_le_of_lt {F : Format} {a b : Fp F} (h : a.lt b) : a.succ.le b := by
  match h with
  | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
    rcases datum_cases b with hb | hb | hb
    . rw [hb] at hv
      simp [Fp.toEReal] at hv
    . match hb with
      | Exists.intro true hn =>
        rw [hn] at hv
        simp only [Fp.toEReal, ite_true, Option.some.injEq] at hv
        rw [<- hv] at huv
        exact absurd huv not_lt_bot
      | Exists.intro false hn =>
        have hne : Ne a.succ .nan := by
          intro hc
          rcases datum_cases a with ha | ha | ha
          . rw [ha] at hu
            simp [Fp.toEReal] at hu
          . match ha with
            | Exists.intro false ha' => rw [ha'] at hc; cases hc
            | Exists.intro true ha' =>
              have := succ_inf_true F
              rw [<- ha', hc] at this
              cases this
          . match ha with
            | Exists.intro x hx =>
              by_cases hm : x < F.maxFinite
              . have := succ_toReal hx hm
                rw [hc] at this
                cases this
              . rw [succ_top hx (not_lt.1 hm)] at hc
                cases hc
        match Option.isSome_iff_exists.1 (toEReal_isSome hne) with
        | Exists.intro w hw =>
          exact Exists.intro w (Exists.intro _ (And.intro hw (And.intro (by rw [hn]; rfl) le_top)))
    . match hb with
      | Exists.intro y hy =>
        have hyM := le_maxFinite F (toReal_mem hy)
        rw [toEReal_of_toReal hy] at hv
        rw [<- Option.some.inj hv] at huv
        rcases datum_cases a with ha | ha | ha
        . rw [ha] at hu
          simp [Fp.toEReal] at hu
        . match ha with
          | Exists.intro false ha' =>
            rw [ha'] at hu
            simp only [Fp.toEReal, Bool.false_eq_true, ite_false, Option.some.injEq] at hu
            rw [<- hu] at huv
            exact absurd huv not_top_lt
          | Exists.intro true ha' =>
            rw [ha']
            exact (le_iff_toReal (succ_inf_true F) hy).2 (neg_maxFinite_le F (toReal_mem hy))
        . match ha with
          | Exists.intro x hx =>
            have hxy := (lt_iff_toReal hx hy).1 h
            exact (le_iff_toReal (succ_toReal hx (hxy.trans_le hyM)) hy).2
              (succVal_le F (toReal_mem hy) hxy)

public theorem le_pred_of_lt {F : Format} {a b : Fp F} (h : a.lt b) : a.le b.pred := by
  have := succ_le_of_lt (neg_lt_neg_iff.2 h)
  rw [succ_neg] at this
  exact le_neg_iff.1 this

public theorem pred_succ {F : Format} {a : Fp F} (h1 : Ne a (.zero true))
    (h2 : Ne a (.inf false)) : a.succ.pred = a := by
  rcases datum_cases a with h | h | h
  . rw [h]
    rfl
  . match h with
    | Exists.intro false hn => exact absurd hn h2
    | Exists.intro true hn =>
      rw [hn]
      exact pred_bot (succ_inf_true F) le_rfl
  . match h with
    | Exists.intro x hx =>
      have hxr := toReal_mem hx
      by_cases hm : x < F.maxFinite
      . have hs := succ_toReal hx hm
        have hlt : -F.maxFinite < F.succVal x :=
          (neg_maxFinite_le F hxr).trans_lt (lt_succVal F hm)
        have hps := predVal_succVal F hxr hm
        have hp := pred_toReal hs hlt
        rw [hps] at hp
        by_cases h0 : x = 0
        . subst h0
          match zero_of_toReal hx with
          | Exists.intro true hz => exact absurd hz h1
          | Exists.intro false hz =>
            rw [hz] at hs
            rw [hz]
            exact pred_pos_zero hs (lt_succVal F hm) hps
        . exact eq_of_toReal hp hx h0
      . have hxM : x = F.maxFinite := le_antisymm (le_maxFinite F hxr) (not_lt.1 hm)
        rw [succ_top hx (not_lt.1 hm)]
        refine eq_of_toReal (pred_inf_false F) ?_ (maxFinite_pos F).ne'
        rw [hx, hxM]

public theorem succ_pred {F : Format} {a : Fp F} (h1 : Ne a (.zero false))
    (h2 : Ne a (.inf true)) : a.pred.succ = a := by
  have h := pred_succ (a := a.neg)
    (fun h => h1 (by have := congrArg Fp.neg h; rwa [neg_neg] at this))
    (fun h => h2 (by have := congrArg Fp.neg h; rwa [neg_neg] at this))
  rw [succ_neg, pred_neg] at h
  have := congrArg Fp.neg h
  rwa [neg_neg, neg_neg] at this

/-! ## Steps on patterns -/

private theorem signBit_eq (w : BitVec 64) : signBit w = decide (2 ^ 63 <= w.toNat) := by
  unfold signBit
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
  have := w.isLt
  omega

private theorem negateBits_toNat (w : BitVec 64) :
    (negateBits w).toNat = if 2 ^ 63 <= w.toNat then w.toNat - 2 ^ 63 else w.toNat + 2 ^ 63 := by
  have ht : (negateBits w).toNat = w.toNat ^^^ 2 ^ 63 := by
    unfold negateBits
    rw [BitVec.toNat_xor]
    rfl
  have hm : (w.toNat ^^^ 2 ^ 63) % 2 ^ 63 = w.toNat % 2 ^ 63 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have hd : (w.toNat ^^^ 2 ^ 63) / 2 ^ 63 = w.toNat / 2 ^ 63 ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (by norm_num)]
  have hw := w.isLt
  rw [ht]
  split_ifs with h
  . rw [show w.toNat / 2 ^ 63 = 1 by omega, Nat.xor_self] at hd
    omega
  . rw [show w.toNat / 2 ^ 63 = 0 by omega, Nat.zero_xor] at hd
    omega

/-- The position of a pattern that is not NaN in the numerical order. -/
private def stepKey (w : BitVec 64) : Int :=
  if 2 ^ 63 <= w.toNat then 2 ^ 63 - (w.toNat : Int) else w.toNat

private theorem lessBits_iff_key (v w : BitVec 64) :
    lessBits v w = true <-> magField v <= infMag /\ magField w <= infMag /\
      stepKey v < stepKey w := by
  have hv := v.isLt
  have hw := w.isLt
  unfold lessBits isNanBits stepKey magField infMag
  simp only [signBit_eq]
  by_cases h1 : 2 ^ 63 <= v.toNat <;> by_cases h2 : 2 ^ 63 <= w.toNat <;>
    simp only [h1, h2, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.and_false, Bool.and_self, ite_true, ite_false, Bool.false_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] <;>
    split_ifs <;> simp only [decide_eq_true_eq, false_iff, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne] <;> omega

private theorem lessOrEqualBits_iff_key (v w : BitVec 64) :
    lessOrEqualBits v w = true <-> magField v <= infMag /\ magField w <= infMag /\
      stepKey v <= stepKey w := by
  have hv := v.isLt
  have hw := w.isLt
  unfold lessOrEqualBits isNanBits stepKey magField infMag
  simp only [signBit_eq]
  by_cases h1 : 2 ^ 63 <= v.toNat <;> by_cases h2 : 2 ^ 63 <= w.toNat <;>
    simp only [h1, h2, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.and_false, Bool.and_self, ite_true, ite_false, Bool.false_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] <;>
    split_ifs <;> simp only [decide_eq_true_eq, false_iff, true_iff, Bool.and_eq_true,
      beq_iff_eq] <;> omega

/-- The pattern whose position follows that of `w`, unless it is a zero, decodes
to the successor. -/
private theorem ofBits_of_key_succ {w c : BitVec 64} (hw : magField w <= infMag)
    (hc : magField c <= infMag) (hk : stepKey c = stepKey w + 1) (h0 : Ne (stepKey c) 0) :
    ofBits c = (ofBits w).succ := by
  match ofBits_surjective (ofBits w).succ with
  | Exists.intro v hv =>
    have hwc : (ofBits w).lt (ofBits c) :=
      (lessBits_iff w c).1 ((lessBits_iff_key w c).2 (And.intro hw (And.intro hc (by omega))))
    have hvc := succ_le_of_lt hwc
    rw [<- hv, <- lessOrEqualBits_iff, lessOrEqualBits_iff_key] at hvc
    have hne1 : Ne (ofBits w) .nan := by
      intro h
      rw [h] at hwc
      exact (nan_unordered (ofBits c)).2.1 hwc
    have hne2 : Ne (ofBits w) (.inf false) := by
      intro h
      rw [h] at hwc
      match hwc with
      | Exists.intro u (Exists.intro v (And.intro hu (And.intro _ huv))) =>
        simp only [Fp.toEReal, Bool.false_eq_true, ite_false, Option.some.injEq] at hu
        rw [<- hu] at huv
        exact absurd huv not_top_lt
    have hwv := lt_succ hne1 hne2
    rw [<- hv, <- lessBits_iff, lessBits_iff_key] at hwv
    have hkey : stepKey c = stepKey v := by omega
    have : c = v := by
      apply BitVec.eq_of_toNat_eq
      have := c.isLt
      have := v.isLt
      unfold stepKey at hkey h0
      split_ifs at hkey h0 <;> omega
    rw [this, hv]

private theorem ofBits_zeroBits (s : Bool) : ofBits (zeroBits s) = .zero s := by
  cases s
  . exact (ofBits_zero_iff _ false).2 (by decide)
  . exact (ofBits_zero_iff _ true).2 (by decide)

/-- The largest negative pattern steps to `-0`. -/
private theorem ofBits_succ_largest_negative :
    ofBits 0x8000000000000000#64 = (ofBits 0x8000000000000001#64).succ := by
  have h1 : ofBits 0x0000000000000001#64 = (ofBits (zeroBits false)).succ :=
    ofBits_of_key_succ (by decide) (by decide) (by decide) (by decide)
  have h2 : ofBits 0x8000000000000001#64 = (ofBits 0x0000000000000001#64).neg := by
    rw [<- ofBits_neg]
    rfl
  have h3 : ofBits 0x8000000000000000#64 = .zero true := ofBits_zeroBits true
  rw [h3, h2, h1, ofBits_zeroBits, <- pred_neg]
  exact (succ_pred (a := (Fp.zero false : Fp binary64).neg) (by simp [Fp.neg])
    (by simp [Fp.neg])).symm

public theorem ofBits_nextUp (w : BitVec 64) : ofBits (nextUpBits w) = (ofBits w).succ := by
  by_cases hn : isNanBits w = true
  . rw [show nextUpBits w = w by simp [nextUpBits, hn], (isNanBits_iff w).1 hn]
    rfl
  by_cases hi : w = infBits false
  . subst hi
    rw [show nextUpBits (infBits false) = infBits false by decide,
      (ofBits_inf_iff (infBits false) false).2 (by decide)]
    rfl
  by_cases hz : w = 0x8000000000000001#64
  . subst hz
    exact ofBits_succ_largest_negative
  have hw := w.isLt
  have hi' : Ne w.toNat 0x7ff0000000000000 := fun h => hi (BitVec.eq_of_toNat_eq h)
  have hz' : Ne w.toNat 0x8000000000000001 := fun h => hz (BitVec.eq_of_toNat_eq h)
  have hmag : magField w <= infMag := by
    unfold isNanBits at hn
    simpa using hn
  have hstep : (nextUpBits w).toNat = (if magField w = 0 then 1
      else if 2 ^ 63 <= w.toNat then w.toNat - 1 else w.toNat + 1) := by
    unfold nextUpBits isZeroBits
    rw [signBit_eq]
    simp only [hn, hi, beq_iff_eq, decide_eq_true_eq, Bool.false_or, ite_false]
    split_ifs with h1 h2
    . rfl
    . rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    . rw [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      unfold infMag magField at *
      omega
  apply ofBits_of_key_succ hmag <;> unfold stepKey magField infMag at * <;> rw [hstep] <;>
    split_ifs <;> omega

private theorem negateBits_negateBits (w : BitVec 64) : negateBits (negateBits w) = w := by
  unfold negateBits
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

public theorem ofBits_nextDown (w : BitVec 64) : ofBits (nextDownBits w) = (ofBits w).pred := by
  unfold nextDownBits
  rw [ofBits_neg, ofBits_nextUp, ofBits_neg, succ_neg, neg_neg]

private theorem magField_negateBits (w : BitVec 64) : magField (negateBits w) = magField w := by
  unfold magField
  rw [negateBits_toNat]
  have := w.isLt
  split_ifs <;> omega

private theorem next_finite {w : BitVec 64} (hf : isFiniteBits w = true)
    (hz : isZeroBits w = false) :
    nextUpBits w = (if signBit w then w - 1#64 else w + 1#64) /\
      nextDownBits w = (if signBit w then w + 1#64 else w - 1#64) := by
  have hup : forall v : BitVec 64, isFiniteBits v = true -> isZeroBits v = false ->
      nextUpBits v = (if signBit v then v - 1#64 else v + 1#64) := by
    intro v hf hz
    have hn : isNanBits v = false := by
      unfold isFiniteBits at hf
      unfold isNanBits
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
      omega
    have hi : Not (v = infBits false) := by
      intro h
      rw [h] at hf
      revert hf
      decide
    simp [nextUpBits, hn, hi, hz]
  refine And.intro (hup w hf hz) ?_
  unfold nextDownBits
  rw [hup _ (by unfold isFiniteBits at *; rwa [magField_negateBits])
    (by unfold isZeroBits at *; rwa [magField_negateBits])]
  have hw := w.isLt
  have hneg := negateBits_toNat w
  unfold isFiniteBits isZeroBits magField infMag at *
  simp only [decide_eq_true_eq, beq_eq_false_iff_ne] at hf hz
  apply BitVec.eq_of_toNat_eq
  rw [negateBits_toNat, signBit_eq, signBit_eq]
  by_cases hs : 2 ^ 63 <= w.toNat
  . rw [ite_eq_left hs] at hneg
    have h1 : Not (2 ^ 63 <= (negateBits w).toNat) := by omega
    simp only [hs, h1, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    split_ifs <;> omega
  . rw [ite_eq_right hs] at hneg
    have h1 : 2 ^ 63 <= (negateBits w).toNat := by omega
    simp only [hs, h1, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    split_ifs <;> omega

private theorem next_nan {w : BitVec 64} (h : isNanBits w = true) :
    nextUpBits w = w /\ nextDownBits w = w := by
  have h' : isNanBits (negateBits w) = true := by
    unfold isNanBits at *
    rwa [magField_negateBits]
  unfold nextDownBits
  refine And.intro (by simp [nextUpBits, h]) ?_
  rw [show nextUpBits (negateBits w) = negateBits w by simp [nextUpBits, h'],
    negateBits_negateBits]

private theorem next_zero {w : BitVec 64} (h : isZeroBits w = true) :
    nextUpBits w = 0x0000000000000001#64 /\ nextDownBits w = 0x8000000000000001#64 := by
  have hw : w = 0x0000000000000000#64 \/ w = 0x8000000000000000#64 := by
    unfold isZeroBits magField at h
    rw [beq_iff_eq] at h
    have := w.isLt
    by_cases hs : 2 ^ 63 <= w.toNat
    . exact Or.inr (BitVec.eq_of_toNat_eq (by change w.toNat = 2 ^ 63; omega))
    . exact Or.inl (BitVec.eq_of_toNat_eq (by change w.toNat = 0; omega))
  rcases hw with h | h <;> subst h <;> decide

/-- Proves `NeighbourSteps`. -/
public theorem neighbourSteps : NeighbourSteps :=
  And.intro (fun F _ =>
    And.intro (fun h => And.intro (succVal_mem F h) (And.intro (lt_succVal F h)
      (fun _ hf hxf => succVal_le F hf hxf)))
    (And.intro (fun h => And.intro (predVal_mem F h) (And.intro (predVal_lt F h)
      (fun _ hf hfx => le_predVal F hf hfx)))
    (And.intro (succVal_neg F) (And.intro (predVal_succVal F) (succVal_predVal F)))))
  (And.intro (fun F => And.intro (succVal_zero F) (predVal_zero F))
  (And.intro (fun F _ hf => And.intro (add_ulp_mem F hf)
    (And.intro (sub_ulp_mem F hf) (ulp_maxFinite F)))
  (And.intro (fun _ _ h => And.intro (lt_succ h) (pred_lt h))
  (And.intro (fun _ _ _ h => And.intro (succ_le_of_lt h) (le_pred_of_lt h))
  (And.intro (fun _ _ _ h => And.intro (succ_toReal h) (And.intro (succ_top h)
    (And.intro (pred_toReal h) (And.intro (pred_bot h)
    (And.intro (succ_neg_zero h) (pred_pos_zero h))))))
  (And.intro (fun F => And.intro rfl (And.intro rfl (And.intro (succ_inf_true F)
    (And.intro (pred_inf_false F) (And.intro rfl rfl)))))
  (And.intro (fun _ a => And.intro pred_succ (And.intro succ_pred
    (And.intro (neg_neg a) (And.intro (succ_neg a) (pred_neg a)))))
  (fun w => And.intro (ofBits_nextUp w) (And.intro (ofBits_nextDown w)
    (And.intro next_nan (And.intro next_zero next_finite)))))))))))

end Kalyx.Proofs.Binary64.Neighbours
