module

public import Kalyx.Statements.Terms.Constructors
public import Kalyx.Proofs.Terms.OpenPoles
public import Kalyx.Proofs.Terms.Order

/-!
# The witnesses of the maximal open poles

What the proofs about the constructors use of the witnesses. The key of a
keeper gives the keeper back, so keepers sorted by key are read back from what
they cover, as they are when sorted in the order of terms
(`sortFactors_maxPoles`). The zero witness, the core of a witness monomial, the
ones and the power 0 have the open poles of their keepers, and so the
cancellation of monomials and the power 0 lose no open pole and add none. The
core of a witness monomial is read back as its keepers, and the power 0 of a
keeper and of its one is the one.
-/

namespace Kalyx.Proofs.Terms

open Kalyx.Spec.Terms hiding unnested cancelMonomials zeroWitness witnessCore powerZero Term.oneOf
open Kalyx.Spec.Terms.OpenPoles

variable {o : Orders}

/-! ## Keepers sorted by key -/

/-- Keepers with one key are equal: the key of `b⁻¹` is `b` with a negative exponent, and that of
a scoped call is the call with a nonnegative one. -/
public theorem isKeeper_key {v w : Term} (hv : Term.isKeeper v = true)
    (hw : Term.isKeeper w = true) (h : v.key = w.key) : v = w := by
  rcases isKeeper_iff.1 hv with ⟨b, hb, rfl⟩ | ⟨g, as, -, rfl⟩ <;>
    rcases isKeeper_iff.1 hw with ⟨c, hc, rfl⟩ | ⟨g', bs, -, rfl⟩ <;>
    simp_all [Term.key, Key.of, Term.reciprocal, Term.isConstant]

/-- Sorting factors by key keeps them. -/
public theorem mem_sortFactors {fs : List Term} {f : Term} : f ∈ sortFactors o fs ↔ f ∈ fs :=
  (perm_sortBy _ _).mem_iff

/-- The maximal elements sorted by key have strictly increasing keys. -/
public theorem sortFactors_maxPoles_strictlyIncreasing (ho : o.Total) {ws : List Term}
    (hk : ∀ w ∈ ws, Term.isKeeper w = true) :
    strictlyIncreasing (Key.cmp o) ((sortFactors o (maxPoles o ws)).map Term.key) = true := by
  have hT := termCmp_total o ho; have := hT.1
  have hk' := fun w (hw : w ∈ maxPoles o ws) => hk w (mem_maxPoles.1 hw).1
  exact strictlyIncreasing_sortBy_map (keyCmp_total o ho) Term.key
    ((nodup_of_pairwise_lt (strictlyIncreasing_iff_pairwise.1 (maxPoles_strictlyIncreasing hT ws))).map_on
      fun v hv w hw => isKeeper_key (hk' v hv) (hk' w hw))

/-- Unnested keepers with strictly increasing keys are the maximal elements, sorted by key, of a
list that they cover. -/
public theorem sortFactors_maxPoles (ho : o.Total) {fs L : List Term}
    (hs : strictlyIncreasing (Key.cmp o) (fs.map Term.key) = true)
    (hk : ∀ w ∈ fs, Term.isKeeper w = true) (hu : unnested fs = true) (hw : ∀ w ∈ fs, w ∈ L)
    (hL : ∀ x ∈ L, x ∈ Term.polesList fs) : sortFactors o (maxPoles o L) = fs := by
  have := (keyCmp_total o ho).1
  refine eq_of_strictlyIncreasing_map Term.key (sortFactors_maxPoles_strictlyIncreasing ho
    fun x hx => polesList_isKeeper (hL x hx)) hs fun x => ?_
  rw [mem_sortFactors, mem_maxPoles_covered hk hu hw hL]

/-! ## Open poles of the witnesses -/

/-- The core of the monomial of a product has the open poles of its factors. -/
public theorem poles_productCore (fs : List Term) :
    Term.poles (productCore fs) = Term.polesList fs := by
  unfold productCore; split <;> simp [Term.poles, Term.polesList]

/-- The core of a witness monomial is that of a product of its keepers, sorted by key. -/
public theorem witnessCore_eq (o : Orders) (ws : List Term) :
    witnessCore o ws = productCore (sortFactors o ws) := by
  match ws with
  | [] | [_] => rfl
  | a :: b :: ws =>
    have hl : (sortFactors o (a :: b :: ws)).length = ws.length + 2 := (perm_sortBy _ _).length_eq
    change Term.product 1 _ = _; generalize sortFactors o (a :: b :: ws) = l at hl ⊢
    match l, hl with
    | _ :: _ :: _, _ => rfl

/-- The zero witness has the open poles of its keepers. -/
public theorem poles_zeroWitness {ws : List Term} {x : Term} :
    x ∈ Term.poles (zeroWitness o ws) ↔ x ∈ Term.polesList ws := by
  unfold zeroWitness; split
  · simp_all [Term.poles, Term.polesList]
  · simp only [Term.poles, mem_polesList, mem_sortFactors]
/-- The core of a witness monomial has the open poles of its keepers. -/
public theorem poles_witnessCore {ws : List Term} {x : Term} :
    x ∈ Term.poles (witnessCore o ws) ↔ x ∈ Term.polesList ws := by
  simp only [witnessCore_eq, poles_productCore, mem_polesList, mem_sortFactors]
/-- Ones have the open poles of their keepers. -/
public theorem polesList_ones (ws : List Term) :
    Term.polesList (ws.map Term.oneOf) = Term.polesList ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [Term.polesList, Term.oneOf, poles_power_nonneg, ih]

/-- The power 0 of a term has the open poles of the term. -/
public theorem poles_powerZero (o : Orders) {t x : Term} :
    x ∈ Term.poles (powerZero o t) ↔ x ∈ Term.poles t := by
  have e : x ∈ Term.poles (powerZero o t) ↔ x ∈ Term.polesList (maxPoles o (Term.poles t)) := by
    unfold powerZero; split <;> rename_i heq <;>
      simp [heq, Term.poles, Term.polesList, polesList_ones, Term.oneOf]
  rw [e, polesList_maxPoles o fun _ => poles_isKeeper, polesList_poles]

/-- Beside a list `B`, the maximal elements of the open poles of `t` that `B` does not hold have
all the open poles of `t`, and no others. -/
public theorem polesList_uncovered (o : Orders) {t x : Term} {B : List Term} :
    x ∈ B ∨ x ∈ Term.polesList (maxPoles o (uncovered (Term.poles t) B)) ↔
      x ∈ B ∨ x ∈ Term.poles t := by
  rw [polesList_maxPoles o fun w hw => poles_isKeeper (mem_uncovered.1 hw).1, mem_polesList]
  refine ⟨Or.imp_right fun ⟨c, hc, h⟩ => poles_trans (mem_uncovered.1 hc).1 h, fun h => ?_⟩
  by_cases hB : x ∈ B; · exact .inl hB
  have h := h.resolve_left hB
  exact .inr ⟨x, mem_uncovered.2 ⟨h, hB⟩, isKeeper_self (poles_isKeeper h)⟩

/-- Cancellation loses no open pole of the monomials and adds none. -/
public theorem polesPairs_cancelMonomials (o : Orders) (ms : List (ℚ × Term)) {x : Term} :
    x ∈ Term.polesPairs (cancelMonomials o ms) ↔ x ∈ Term.polesPairs ms := by
  unfold cancelMonomials; dsimp only
  have hms : x ∈ Term.polesPairs ms ↔
      x ∈ Term.polesPairs (ms.filter fun m => decide (m.1 ≠ 0)) ∨
        x ∈ Term.polesPairs (ms.filter fun m => decide (m.1 = 0)) := by
    simp only [mem_polesPairs, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun ⟨m, hm, hx⟩ => ?_, fun h => h.elim (fun ⟨m, hm, hx⟩ => ⟨m, hm.1, hx⟩)
      fun ⟨m, hm, hx⟩ => ⟨m, hm.1, hx⟩⟩
    by_cases h0 : m.1 = 0; exacts [.inr ⟨m, ⟨hm, h0⟩, hx⟩, .inl ⟨m, ⟨hm, h0⟩, hx⟩]
  rw [hms]
  generalize ms.filter (fun m => decide (m.1 ≠ 0)) = R
  refine Iff.trans ?_ (polesList_uncovered o (t := .sum 0 (ms.filter fun m => decide (m.1 = 0))))
  rw [Term.poles]
  split <;> rename_i heq
  · simp [heq, Term.polesList]
  · rw [← poles_witnessCore (o := o)]
    simp [mem_polesPairs, (perm_insertBy (monomialCmp o) (0, witnessCore o _) R).mem_iff, or_comm]

/-! ## Reading witnesses back -/

/-- The core of a witness monomial is a core, and its factors are its keepers sorted by key. -/
public theorem witnessCore_read {ws : List Term} (hk : ∀ w ∈ ws, Term.isKeeper w = true) :
    (witnessCore o ws).coreOk = true ∧ (witnessCore o ws).coreFactors = sortFactors o ws ∧
      witnessKeepers? (witnessCore o ws) = some (sortFactors o ws) := by
  have hall : (sortFactors o ws).all Term.isKeeper = true :=
    List.all_eq_true.2 fun f hf => hk f (mem_sortFactors.1 hf)
  rw [witnessCore_eq]; generalize sortFactors o ws = l at hall ⊢
  match l, hall with
  | [w], hall =>
    have hw : Term.isKeeper w = true := by simpa using hall
    rcases isKeeper_iff.1 hw with ⟨b, -, rfl⟩ | ⟨h, args, -, rfl⟩ <;>
      exact ⟨rfl, rfl, by simpa [productCore, witnessKeepers?, Term.reciprocal] using hw⟩
  | [], _ => exact ⟨by simp [productCore, Term.coreOk], rfl, by simp [productCore, witnessKeepers?]⟩
  | a :: b :: l, hall => exact ⟨by simp [productCore, Term.coreOk], rfl, by
      show (if (1 : ℚ) = 1 ∧ (a :: b :: l).all Term.isKeeper = true then _ else _) = _
      exact ite_eq_left ⟨rfl, hall⟩⟩

/-- What `witnessKeepers?` reads: the factors of the core, all of them keepers. -/
public theorem witnessKeepers_eq {t : Term} {ws : List Term} (h : witnessKeepers? t = some ws) :
    t.coreFactors = ws ∧ ∀ w ∈ ws, Term.isKeeper w = true := by
  unfold witnessKeepers? at h; split at h
  · split_ifs at h with ha; cases h; exact ⟨rfl, List.all_eq_true.1 ha.2⟩
  · split_ifs at h with ht; cases h
    refine ⟨?_, by simpa using ht⟩
    cases t <;> first | rfl | simp_all

/-- The zero witness is the product of 0 and the factors of the core of the witness monomial. -/
public theorem zeroWitness_eq {ws : List Term} (hk : ∀ w ∈ ws, Term.isKeeper w = true)
    (hne : ws ≠ []) : zeroWitness o ws = .product 0 (witnessCore o ws).coreFactors := by
  rw [(witnessCore_read hk).2.1, zeroWitness, ite_eq_right (by simpa using hne)]

/-- A keeper is the only maximal element of its open poles. -/
public theorem maxPoles_poles (hT : TotalCmp (Term.cmp o)) {w : Term}
    (hw : Term.isKeeper w = true) : maxPoles o (Term.poles w) = [w] :=
  maxPoles_covered hT rfl (by simpa) (by simp [unnested]) (by simpa using isKeeper_self hw)
    (by simp [Term.polesList])
/-- The power 0 of a keeper, and of its one, is the one. -/
public theorem powerZero_keeper (hT : TotalCmp (Term.cmp o)) {w : Term}
    (hw : Term.isKeeper w = true) :
    powerZero o w = .power w 0 ∧ powerZero o (.power w 0) = .power w 0 := by
  constructor <;> simp [powerZero, poles_power_nonneg, maxPoles_poles hT hw, Term.oneOf]

end Kalyx.Proofs.Terms
