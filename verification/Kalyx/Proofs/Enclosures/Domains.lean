module

public import Kalyx.Statements.Enclosures.Domains
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: proofs for kernel domains and endpoint evaluation order

Proves `DomainClassificationAndRoot` and `ExpAndDomainOutcomes` of
`Kalyx.Statements.Enclosures.Domains`.
-/

namespace Kalyx.Proofs.Enclosures.Domains

open Kalyx.Spec.Context (LimitField LimitAmount amountOf fieldExceeded)
open Kalyx.Spec.Enclosures
open Kalyx.Statements.Enclosures

/-! ## Domain placement helpers -/

private theorem ball_lo_mem (b : Ball) : b.Mem (b.lo : Real) :=
  And.intro le_rfl (by exact_mod_cast b.le)

private theorem ball_hi_mem (b : Ball) : b.Mem (b.hi : Real) :=
  And.intro (by exact_mod_cast b.le) le_rfl

private theorem ball_not_inside_and_outside (b : Ball) (S : Set Real) :
    Not (b.Inside S /\ b.Outside S) :=
  fun h => h.2 _ (ball_lo_mem b) (h.1 _ (ball_lo_mem b))

private theorem ball_placement_trichotomy (b : Ball) (S : Set Real) :
    (b.Inside S /\ Not (b.Outside S)) \/
    (b.Outside S /\ Not (b.Inside S)) \/
    (Not (b.Inside S) /\ Not (b.Outside S)) := by
  have h := ball_not_inside_and_outside b S
  tauto

private theorem placement_inside_iff (ic oc : Prop) [Decidable ic] [Decidable oc] :
    placement ic oc = .inside <-> ic := by
  unfold placement
  split_ifs <;> simp_all

private theorem placement_outside_iff (ic oc : Prop) [Decidable ic] [Decidable oc]
    (h : Not (ic /\ oc)) : placement ic oc = .outside <-> oc := by
  unfold placement
  split_ifs <;> simp_all

private theorem placement_straddling_iff (ic oc : Prop) [Decidable ic] [Decidable oc] :
    placement ic oc = .straddling <-> Not ic /\ Not oc := by
  unfold placement
  split_ifs <;> simp_all

private theorem ball_inside_Ici_iff (b : Ball) (c : Rat) :
    b.Inside (Set.Ici (c : Real)) <-> c <= b.lo := by
  constructor
  . intro h
    exact_mod_cast Set.mem_Ici.mp (h _ (ball_lo_mem b))
  . intro h x hx
    exact Set.mem_Ici.mpr (le_trans (by exact_mod_cast h) hx.1)

private theorem ball_outside_Ici_iff (b : Ball) (c : Rat) :
    b.Outside (Set.Ici (c : Real)) <-> b.hi < c := by
  constructor
  . intro h
    by_contra hc
    exact h _ (ball_hi_mem b) (Set.mem_Ici.mpr (by exact_mod_cast not_lt.mp hc))
  . intro h x hx hc
    exact absurd (Set.mem_Ici.mp hc) (not_le.mpr (hx.2.trans_lt (by exact_mod_cast h)))

private theorem ball_inside_Ioi_iff (b : Ball) (c : Rat) :
    b.Inside (Set.Ioi (c : Real)) <-> c < b.lo := by
  constructor
  . intro h
    exact_mod_cast Set.mem_Ioi.mp (h _ (ball_lo_mem b))
  . intro h x hx
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le (by exact_mod_cast h) hx.1)

private theorem ball_outside_Ioi_iff (b : Ball) (c : Rat) :
    b.Outside (Set.Ioi (c : Real)) <-> b.hi <= c := by
  constructor
  . intro h
    by_contra hc
    exact h _ (ball_hi_mem b) (Set.mem_Ioi.mpr (by exact_mod_cast not_le.mp hc))
  . intro h x hx hc
    exact absurd (Set.mem_Ioi.mp hc) (not_lt.mpr (hx.2.trans (by exact_mod_cast h)))

private theorem ball_inside_Icc_iff (b : Ball) (c d : Rat) :
    b.Inside (Set.Icc (c : Real) (d : Real)) <-> c <= b.lo /\ b.hi <= d := by
  constructor
  . intro h
    exact And.intro
      (by exact_mod_cast (Set.mem_Icc.mp (h _ (ball_lo_mem b))).1)
      (by exact_mod_cast (Set.mem_Icc.mp (h _ (ball_hi_mem b))).2)
  . intro h x hx
    exact Set.mem_Icc.mpr (And.intro
      (le_trans (by exact_mod_cast h.1) hx.1)
      (hx.2.trans (by exact_mod_cast h.2)))

private theorem ball_outside_Icc_iff (b : Ball) (c d : Rat) (hcd : c <= d) :
    b.Outside (Set.Icc (c : Real) (d : Real)) <-> b.hi < c \/ d < b.lo := by
  constructor
  . intro h
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have h1 : (c : Real) <= b.hi := by exact_mod_cast hc.1
    have h2 : (b.lo : Real) <= d := by exact_mod_cast hc.2
    have h3 : (c : Real) <= d := by exact_mod_cast hcd
    have h4 : (b.lo : Real) <= b.hi := by exact_mod_cast b.le
    exact h (max (b.lo : Real) c) (And.intro (le_max_left _ _) (max_le h4 h1))
      (Set.mem_Icc.mpr (And.intro (le_max_right _ _) (max_le h2 h3)))
  . intro h x hx hc
    rcases h with h | h
    . exact absurd (Set.mem_Icc.mp hc).1 (not_le.mpr (hx.2.trans_lt (by exact_mod_cast h)))
    . exact absurd (Set.mem_Icc.mp hc).2
        (not_le.mpr (lt_of_lt_of_le (by exact_mod_cast h) hx.1))

private theorem rootPlacement_spec (b : Ball) :
    (rootPlacement b = .inside <-> b.Inside (Set.Ici 0)) /\
    (rootPlacement b = .outside <-> b.Outside (Set.Ici 0)) /\
    (rootPlacement b = .straddling <->
      Not (b.Inside (Set.Ici 0)) /\ Not (b.Outside (Set.Ici 0))) := by
  have hi := ball_inside_Ici_iff b 0
  have ho := ball_outside_Ici_iff b 0
  simp only [Rat.cast_zero] at hi ho
  have hx : Not (0 <= b.lo /\ b.hi < 0) := fun h => by linarith [b.le, h.1, h.2]
  rw [hi, ho]
  exact And.intro (placement_inside_iff _ _)
    (And.intro (placement_outside_iff _ _ hx) (placement_straddling_iff _ _))

private theorem logPlacement_spec (b : Ball) :
    (logPlacement b = .inside <-> b.Inside (Set.Ioi 0)) /\
    (logPlacement b = .outside <-> b.Outside (Set.Ioi 0)) /\
    (logPlacement b = .straddling <->
      Not (b.Inside (Set.Ioi 0)) /\ Not (b.Outside (Set.Ioi 0))) := by
  have hi := ball_inside_Ioi_iff b 0
  have ho := ball_outside_Ioi_iff b 0
  simp only [Rat.cast_zero] at hi ho
  have hx : Not (0 < b.lo /\ b.hi <= 0) := fun h => by linarith [b.le, h.1, h.2]
  rw [hi, ho]
  exact And.intro (placement_inside_iff _ _)
    (And.intro (placement_outside_iff _ _ hx) (placement_straddling_iff _ _))

private theorem asinPlacement_spec (b : Ball) :
    (asinPlacement b = .inside <-> b.Inside (Set.Icc (-1) 1)) /\
    (asinPlacement b = .outside <-> b.Outside (Set.Icc (-1) 1)) /\
    (asinPlacement b = .straddling <->
      Not (b.Inside (Set.Icc (-1) 1)) /\ Not (b.Outside (Set.Icc (-1) 1))) := by
  have hi := ball_inside_Icc_iff b (-1) 1
  have ho := ball_outside_Icc_iff b (-1) 1 (by norm_num)
  simp only [Rat.cast_neg, Rat.cast_one] at hi ho
  have hx : Not ((-1 <= b.lo /\ b.hi <= 1) /\ (b.hi < -1 \/ 1 < b.lo)) := by
    intro h
    rcases h.2 with h3 | h3 <;> linarith [b.le, h.1.1, h.1.2]
  rw [hi, ho]
  exact And.intro (placement_inside_iff _ _)
    (And.intro (placement_outside_iff _ _ hx) (placement_straddling_iff _ _))

/-- Proves `DomainClassificationAndRoot`. -/
public theorem domainClassificationAndRoot : DomainClassificationAndRoot := by
  refine And.intro ball_not_inside_and_outside
    (And.intro ball_placement_trichotomy
    (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro rootPlacement_spec
    (And.intro logPlacement_spec
    (And.intro asinPlacement_spec
    (And.intro ?_ (And.intro ?_ ?_)))))))))
  . intro ic oc _ _
    exact And.intro (placement_inside_iff ic oc)
      (And.intro (placement_outside_iff ic oc) (placement_straddling_iff ic oc))
  . intro b c
    exact And.intro (ball_inside_Ici_iff b c)
      (And.intro (ball_outside_Ici_iff b c)
      (And.intro (ball_inside_Ioi_iff b c) (ball_outside_Ioi_iff b c)))
  . intro b c d
    exact And.intro (ball_inside_Icc_iff b c d) (ball_outside_Icc_iff b c d)
  . intro maxDegree b eval
    simp [rootOutcome]
  . intro n maxDegree b eval h0 hlt
    simp [rootOutcome, h0, hlt]
  . intro n maxDegree b eval h0 hle
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro hb
      simp only [rootOutcome, h0, not_lt.mpr hle, ite_false, (rootPlacement_spec b).2.1.mpr hb]
      rfl
    . intro h1 h2
      simp only [rootOutcome, h0, not_lt.mpr hle, ite_false,
        (rootPlacement_spec b).2.2.mpr (And.intro h1 h2)]
      rfl
    . intro hb
      simp only [rootOutcome, h0, not_lt.mpr hle, ite_false, (rootPlacement_spec b).1.mpr hb]
      rfl

/-! ## Exponential endpoint order and domain outcomes -/

private theorem expPoint_ok (maxBits : Nat) (q : Rat) (eval : Outcome Ball)
    (h : |q| <= (maxBits : Rat)) : expPoint maxBits q eval = eval := by
  simp [expPoint, not_lt.mpr h]

private theorem expOutcome_lo_limit (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball)
    (h : (maxBits : Rat) < |b.lo|) :
    expOutcome maxBits b evalLo evalHi =
      .err (.resource (fieldExceeded .integerBits maxBits (amountOf (Int.ceil |b.lo|).toNat))) := by
  simp [expOutcome, expPoint, h]

private theorem expOutcome_hi_limit (maxBits : Nat) (b : Ball) (evalLo evalHi : Outcome Ball)
    (lo : Ball) (hlo_le : |b.lo| <= (maxBits : Rat)) (hlo : evalLo = .ok lo)
    (hhi : (maxBits : Rat) < |b.hi|) :
    expOutcome maxBits b evalLo evalHi =
      .err (.resource (fieldExceeded .integerBits maxBits (amountOf (Int.ceil |b.hi|).toNat))) := by
  simp [expOutcome, expPoint, not_lt.mpr hlo_le, hlo, hhi]

private theorem rect_mem_zero_iff (r : Rect) :
    r.Mem 0 <-> (r.re.lo <= 0 /\ 0 <= r.re.hi) /\ (r.im.lo <= 0 /\ 0 <= r.im.hi) := by
  simp only [Rect.Mem, Ball.Mem, Complex.zero_re, Complex.zero_im]
  constructor
  . intro h
    exact And.intro
      (And.intro (by exact_mod_cast h.1.1) (by exact_mod_cast h.1.2))
      (And.intro (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2))
  . intro h
    exact And.intro
      (And.intro (by exact_mod_cast h.1.1) (by exact_mod_cast h.1.2))
      (And.intro (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2))

/-- Proves `ExpAndDomainOutcomes`. -/
public theorem expAndDomainOutcomes : ExpAndDomainOutcomes := by
  refine And.intro expPoint_ok (And.intro expOutcome_lo_limit (And.intro expOutcome_hi_limit
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_))))))))
  . intro maxBits b evalLo evalHi h hlo
    unfold expOutcome
    rw [expPoint_ok maxBits b.lo evalLo h]
    cases evalLo with
    | ok lo => exact absurd rfl (hlo lo)
    | err e => rfl
    | state s => rfl
  . intro maxBits b evalLo evalHi lo h1 h2 hlo hhi
    unfold expOutcome
    rw [expPoint_ok maxBits b.lo evalLo h1, expPoint_ok maxBits b.hi evalHi h2, hlo]
    cases evalHi with
    | ok hi => exact absurd rfl (hhi hi)
    | err e => rfl
    | state s => rfl
  . intro maxBits b evalLo evalHi lo hi h1 h2 hlo hhi
    unfold expOutcome
    rw [expPoint_ok maxBits b.lo evalLo h1, expPoint_ok maxBits b.hi evalHi h2, hlo, hhi]
  . intro maxBits b evalLo evalHi lo hi r hlo hhi hl hh hr x hx
    have h1 : |b.lo| <= (maxBits : Rat) := by
      by_contra hc
      rw [expOutcome_lo_limit maxBits b evalLo evalHi (not_le.mp hc)] at hr
      cases hr
    have h2 : |b.hi| <= (maxBits : Rat) := by
      by_contra hc
      rw [expOutcome_hi_limit maxBits b evalLo evalHi lo h1 hlo (not_le.mp hc)] at hr
      cases hr
    unfold expOutcome at hr
    rw [expPoint_ok maxBits b.lo evalLo h1, expPoint_ok maxBits b.hi evalHi h2, hlo, hhi] at hr
    simp only [Ball.ofBounds] at hr
    by_cases hle : lo.lo <= hi.hi
    . simp only [hle, dite_true] at hr
      cases hr
      exact And.intro
        (hl.1.trans (Real.exp_monotone hx.1))
        ((Real.exp_monotone hx.2).trans hh.2)
    . simp only [hle, dite_false] at hr
      cases hr
  . intro b eval
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro hb; rw [logOutcome, (logPlacement_spec b).2.1.mpr hb]; rfl
    . intro h1 h2; rw [logOutcome, (logPlacement_spec b).2.2.mpr (And.intro h1 h2)]; rfl
    . intro hb; rw [logOutcome, (logPlacement_spec b).1.mpr hb]; rfl
  . intro b eval
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro hb; rw [asinOutcome, (asinPlacement_spec b).2.1.mpr hb]; rfl
    . intro h1 h2; rw [asinOutcome, (asinPlacement_spec b).2.2.mpr (And.intro h1 h2)]; rfl
    . intro hb; rw [asinOutcome, (asinPlacement_spec b).1.mpr hb]; rfl
  . intro A r eval
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro hr
      subst hr
      simp [complexLogOutcome, complexLogPlacement, placement, dispatch, Rect.point, Ball.point]
    . intro h0 hne
      have hz := (rect_mem_zero_iff r).mp h0
      have hnp : Not (r.re.lo = 0 /\ r.re.hi = 0 /\ r.im.lo = 0 /\ r.im.hi = 0) := by
        intro hp
        exact hne (Rect.ext (Ball.ext hp.1 hp.2.1) (Ball.ext hp.2.2.1 hp.2.2.2))
      simp [complexLogOutcome, complexLogPlacement, placement, dispatch, hz, hnp]
    . intro h0
      have hz : Not ((r.re.lo <= 0 /\ 0 <= r.re.hi) /\ (r.im.lo <= 0 /\ 0 <= r.im.hi)) := by
        rwa [<- rect_mem_zero_iff]
      simp [complexLogOutcome, complexLogPlacement, placement, dispatch, hz]

end Kalyx.Proofs.Enclosures.Domains
