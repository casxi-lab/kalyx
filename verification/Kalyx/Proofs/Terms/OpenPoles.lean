module

public import Kalyx.Statements.Terms.Constructors
public import Kalyx.Proofs.Terms.Basics
public import Kalyx.Proofs.Terms.Sorting

/-!
# The open poles of a term

What the proofs about the constructors use of the open poles `P(t)`
(`Term.poles`) and of their maximal elements (`maxPoles`): the scoped calls,
as the walk of the tree finds them and as `KeptWhole` spells them out; the
members of `P`, each of them a keeper that comes from a node; `P` is
transitive, and a keeper inside another one is smaller; the maximal elements
cover the others, depend only on the elements, and are read back from a list
that they cover; `P` and the bases of negative powers `N`, where `N(t)` is the
union of `N(w)` over the open poles `w` of `t`, so that keeping `P` keeps `N`;
and `P` of roots, of powers with one key and of scaled sums.
-/

namespace Kalyx.Proofs.Terms

open Kalyx.Spec.Terms hiding unnested
open Kalyx.Spec.Terms.OpenPoles
open Kalyx.Statements.Terms.OpenPoles

variable {o : Orders}

/-! ## Scoped calls -/

/-- `scopesNegative` spelled out, as in `KeptWhole`. -/
private theorem scopesNegative_iff {h : Head} {args : List Term} : scopesNegative h args = true ↔
    h = Head.piecewise ∧ Term.negBasesList args ≠ [] ∨
      h = Head.substitute ∧ Term.negBasesList (args.take 1) ≠ [] := by
  simp [scopesNegative]

/-- A list holds a scoped call exactly when one of its terms does. -/
private theorem holdsScopedList_iff :
    ∀ {ts : List Term}, Term.holdsScopedList ts = true ↔ ∃ t ∈ ts, Term.holdsScoped t = true
  | [] => by simp [Term.holdsScopedList]
  | t :: ts => by simp [Term.holdsScopedList, holdsScopedList_iff]

/-- Monomials hold a scoped call exactly when one of their cores does. -/
private theorem holdsScopedPairs_iff : ∀ {ms : List (ℚ × Term)},
    Term.holdsScopedPairs ms = true ↔ ∃ m ∈ ms, Term.holdsScoped m.2 = true
  | [] => by simp [Term.holdsScopedPairs]
  | (_, t) :: ms => by simp [Term.holdsScopedPairs, holdsScopedPairs_iff]

/-- A term holds a scoped call exactly when one of its nodes is a `piecewise` or a `substitute`
that `scopesNegative` finds. -/
private theorem holdsScoped_iff {t : Term} : Term.holdsScoped t = true ↔
    ∃ g bs, Term.call g bs ∈ t.nodes ∧ scopesNegative g bs = true := by
  induction t using term_induct with
  | number | constant | symbol => simp [Term.holdsScoped, Term.nodes]
  | power b k ih => simp [Term.holdsScoped, Term.nodes, ih]
  | call h args ih =>
    simp only [Term.holdsScoped, Bool.or_eq_true, holdsScopedList_iff, Term.nodes, List.mem_cons,
      mem_nodesList, Term.call.injEq]
    constructor
    · rintro (hs | ⟨a, ha, hs⟩)
      · exact ⟨h, args, .inl ⟨rfl, rfl⟩, hs⟩
      · obtain ⟨g, bs, hn, hs⟩ := (ih a ha).1 hs; exact ⟨g, bs, .inr ⟨a, ha, hn⟩, hs⟩
    · rintro ⟨g, bs, ⟨rfl, rfl⟩ | ⟨a, ha, hn⟩, hs⟩
      exacts [.inl hs, .inr ⟨a, ha, (ih a ha).2 ⟨g, bs, hn, hs⟩⟩]
  | product _ args ih | condition _ args ih =>
    simp only [Term.holdsScoped, holdsScopedList_iff, Term.nodes, List.mem_cons, reduceCtorEq,
      false_or, mem_nodesList]
    exact ⟨fun ⟨a, ha, hs⟩ => let ⟨g, bs, hn, hs⟩ := (ih a ha).1 hs; ⟨g, bs, ⟨a, ha, hn⟩, hs⟩,
      fun ⟨g, bs, ⟨a, ha, hn⟩, hs⟩ => ⟨a, ha, (ih a ha).2 ⟨g, bs, hn, hs⟩⟩⟩
  | sum _ ms ih =>
    simp only [Term.holdsScoped, holdsScopedPairs_iff, Term.nodes, List.mem_cons, reduceCtorEq,
      false_or, mem_nodesPairs]
    exact ⟨fun ⟨m, hm, hs⟩ => let ⟨g, bs, hn, hs⟩ := (ih m hm).1 hs; ⟨g, bs, ⟨m, hm, hn⟩, hs⟩,
      fun ⟨g, bs, ⟨m, hm, hn⟩, hs⟩ => ⟨m, hm, (ih m hm).2 ⟨g, bs, hn, hs⟩⟩⟩

/-- The scoped calls are the calls that `KeptWhole` spells out. -/
public theorem scopedCall_iff {h : Head} {args : List Term} :
    scopedCall h args = true ↔ KeptWhole h args := by
  simp only [scopedCall, KeptWhole, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    ← scopesNegative_iff, holdsScopedList_iff, holdsScoped_iff, mem_nodesList]
  refine or_congr_right (and_congr_right fun _ => ?_)
  exact ⟨fun ⟨t, ht, g, bs, hn, hs⟩ => ⟨g, bs, ⟨t, ht, hn⟩, hs⟩,
    fun ⟨g, bs, ⟨t, ht, hn⟩, hs⟩ => ⟨t, ht, g, bs, hn, hs⟩⟩

/-- A scoped call holds a negative power in its arguments. -/
public theorem scopedCall_negBases {h : Head} {args : List Term} (hs : scopedCall h args = true) :
    ∃ b, b ∈ Term.negBasesList args := by
  have neg : ∀ {g : Head} {bs : List Term}, scopesNegative g bs = true →
      ∃ b, b ∈ Term.negBasesList bs := fun {g bs} hg => by
    rcases scopesNegative_iff.1 hg with ⟨-, h⟩ | ⟨-, h⟩ <;>
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
    · exact ⟨b, hb⟩
    · obtain ⟨t, ht, hb⟩ := mem_negBasesList.1 hb
      exact ⟨b, mem_negBasesList.2 ⟨t, List.mem_of_mem_take ht, hb⟩⟩
  simp only [scopedCall, Bool.or_eq_true, Bool.and_eq_true, holdsScopedList_iff,
    holdsScoped_iff] at hs
  rcases hs with hs | ⟨-, t, ht, g, bs, hn, hs⟩
  · exact neg hs
  · obtain ⟨b, hb⟩ := neg hs
    obtain ⟨k, hk, hc, hb⟩ := mem_negBases.1 (show b ∈ (Term.call g bs).negBases from hb)
    exact ⟨b, mem_negBasesList.2 ⟨t, List.mem_of_mem_take ht,
      mem_negBases.2 ⟨k, hk, hc, nodes_trans hn hb⟩⟩⟩

/-- A call of a registered function is no scoped call. -/
public theorem scopedCall_registered {h : Head} {args : List Term}
    (hc : h.callClass = .registered) : scopedCall h args = false := by
  have ne : ∀ g : Head, g.callClass = .formal → (h == g) = false := fun g hg =>
    beq_eq_false_iff_ne.2 fun e => by rw [e, hg] at hc; cases hc
  simp [scopedCall, scopesNegative, ne Head.piecewise rfl, ne Head.substitute rfl,
    ne Head.derivative rfl]

/-- A root is a call of a registered function, its radicand first and numbers after it. -/
public theorem root_registered {b u : Term} {n : ℕ} (h : rootOf b = some (u, n)) :
    ∃ hd rest, b = .call hd (u :: rest) ∧ hd.callClass = .registered ∧
      ∀ a ∈ rest, ∃ q, a = .number q := by
  obtain ⟨-, hd, rest, rfl, hr⟩ := rootOf_some h
  refine ⟨hd, rest, rfl, ?_, hr⟩
  unfold rootOf at h; split at h <;> (try split at h) <;> simp_all

/-! ## The members of `P` -/

/-- The open poles of a list are those of its terms. -/
public theorem mem_polesList {w : Term} :
    ∀ {ts : List Term}, w ∈ Term.polesList ts ↔ ∃ t ∈ ts, w ∈ Term.poles t
  | [] => by simp [Term.polesList]
  | t :: ts => by simp [Term.polesList, mem_polesList]
/-- The open poles of monomials are those of their cores. -/
public theorem mem_polesPairs {w : Term} :
    ∀ {ms : List (ℚ × Term)}, w ∈ Term.polesPairs ms ↔ ∃ m ∈ ms, w ∈ Term.poles m.2
  | [] => by simp [Term.polesPairs]
  | (_, t) :: ms => by simp [Term.polesPairs, mem_polesPairs]

/-- A scoped call is its own only open pole. -/
public theorem poles_scoped {h : Head} {args : List Term} (hs : scopedCall h args = true) :
    Term.poles (.call h args) = [.call h args] := by rw [Term.poles, ite_eq_left hs]
/-- Any other call has the open poles of its arguments. -/
public theorem poles_unscoped {h : Head} {args : List Term} (hs : scopedCall h args = false) :
    Term.poles (.call h args) = Term.polesList args := by
  rw [Term.poles, ite_eq_right (by simp [hs])]
/-- The open poles of a power: the reciprocal of its base for a negative exponent over a base
that is not a constant, and those of its base. -/
public theorem mem_poles_power {b w : Term} {k : ℤ} : w ∈ Term.poles (.power b k) ↔
    (k < 0 ∧ b.isConstant = false ∧ w = b.reciprocal) ∨ w ∈ Term.poles b := by
  simp [Term.poles, and_assoc]
/-- A power with an exponent of at least 0 has the open poles of its base. -/
public theorem poles_power_nonneg {b : Term} {k : ℤ} (hk : 0 ≤ k) :
    Term.poles (.power b k) = Term.poles b := by simp [Term.poles, not_lt.2 hk]

/-- The keepers: the reciprocals of bases that are no constants, and the scoped calls. -/
public theorem isKeeper_iff {w : Term} : Term.isKeeper w = true ↔
    (∃ b : Term, b.isConstant = false ∧ w = b.reciprocal) ∨
      ∃ h args, scopedCall h args = true ∧ w = .call h args := by
  constructor
  · intro h; unfold Term.isKeeper at h; split at h
    exacts [.inl ⟨_, by simpa using h, rfl⟩, .inr ⟨_, _, h, rfl⟩, by cases h]
  · rintro (⟨b, hb, rfl⟩ | ⟨h, args, hs, rfl⟩) <;> simp [Term.isKeeper, Term.reciprocal, *]

/-- An open pole comes from a node: a scoped call is one, and a reciprocal is that of the base of
a negative power. -/
public theorem poles_node {t w : Term} (hw : w ∈ Term.poles t) : ∃ s ∈ t.nodes,
    (∃ h args, scopedCall h args = true ∧ s = .call h args ∧ w = s) ∨
      ∃ b k, k < 0 ∧ b.isConstant = false ∧ s = .power b k ∧ w = b.reciprocal := by
  induction t using term_induct with
  | number | constant | symbol => simp [Term.poles] at hw
  | call h args ih =>
    cases hs : scopedCall h args
    · obtain ⟨a, ha, hw⟩ := mem_polesList.1 (poles_unscoped hs ▸ hw)
      obtain ⟨s, hs, h⟩ := ih a ha hw
      exact ⟨s, by rw [Term.nodes]; exact .tail _ (mem_nodesList.2 ⟨a, ha, hs⟩), h⟩
    · rw [poles_scoped hs, List.mem_singleton] at hw
      exact ⟨_, mem_nodes_self _, .inl ⟨h, args, hs, rfl, hw⟩⟩
  | power b k ih =>
    rcases mem_poles_power.1 hw with ⟨hk, hc, hw⟩ | hw
    · exact ⟨_, mem_nodes_self _, .inr ⟨b, k, hk, hc, rfl, hw⟩⟩
    · obtain ⟨s, hs, h⟩ := ih hw; exact ⟨s, by rw [Term.nodes]; exact .tail _ hs, h⟩
  | product _ args ih | condition _ args ih =>
    rw [Term.poles] at hw; obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw
    obtain ⟨s, hs, h⟩ := ih a ha hw
    exact ⟨s, by rw [Term.nodes]; exact .tail _ (mem_nodesList.2 ⟨a, ha, hs⟩), h⟩
  | sum _ ms ih =>
    rw [Term.poles] at hw; obtain ⟨m, hm, hw⟩ := mem_polesPairs.1 hw
    obtain ⟨s, hs, h⟩ := ih m hm hw
    exact ⟨s, by rw [Term.nodes]; exact .tail _ (mem_nodesPairs.2 ⟨m, hm, hs⟩), h⟩

/-- An open pole is a keeper. -/
public theorem poles_isKeeper {t w : Term} (hw : w ∈ Term.poles t) : Term.isKeeper w = true := by
  obtain ⟨s, -, ⟨h, args, hs, rfl, rfl⟩ | ⟨b, k, -, hc, -, rfl⟩⟩ := poles_node hw
  exacts [isKeeper_iff.2 (.inr ⟨h, args, hs, rfl⟩), isKeeper_iff.2 (.inl ⟨b, hc, rfl⟩)]
/-- An open pole of a list is a keeper. -/
public theorem polesList_isKeeper {ts : List Term} {w : Term} (hw : w ∈ Term.polesList ts) :
    Term.isKeeper w = true := let ⟨_, _, hw⟩ := mem_polesList.1 hw; poles_isKeeper hw

/-- A keeper is an open pole of itself. -/
public theorem isKeeper_self {w : Term} (hw : Term.isKeeper w = true) : w ∈ Term.poles w := by
  rcases isKeeper_iff.1 hw with ⟨b, hb, rfl⟩ | ⟨h, args, hs, rfl⟩
  exacts [mem_poles_power.2 (.inl ⟨by norm_num, hb, rfl⟩), by simp [poles_scoped hs]]

/-- `P` is transitive. -/
public theorem poles_trans {t w v : Term} (hw : w ∈ Term.poles t) (hv : v ∈ Term.poles w) :
    v ∈ Term.poles t := by
  induction t using term_induct with
  | number | constant | symbol => simp [Term.poles] at hw
  | call h args ih =>
    cases hs : scopedCall h args
    · rw [poles_unscoped hs] at hw ⊢; obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw
      exact mem_polesList.2 ⟨a, ha, ih a ha hw⟩
    · rw [poles_scoped hs, List.mem_singleton] at hw; rwa [hw] at hv
  | power b k ih =>
    rw [mem_poles_power] at hw ⊢
    rcases hw with ⟨hk, hc, rfl⟩ | hw
    · exact (mem_poles_power.1 hv).imp_left fun h => ⟨hk, h.2⟩
    · exact .inr (ih hw)
  | product _ args ih | condition _ args ih =>
    rw [Term.poles] at hw ⊢; obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw
    exact mem_polesList.2 ⟨a, ha, ih a ha hw⟩
  | sum _ ms ih =>
    rw [Term.poles] at hw ⊢; obtain ⟨m, hm, hw⟩ := mem_polesPairs.1 hw
    exact mem_polesPairs.2 ⟨m, hm, ih m hm hw⟩
/-- The open poles of an open pole of a list are open poles of the list. -/
public theorem polesList_trans {ts : List Term} {w v : Term} (hw : w ∈ Term.polesList ts)
    (hv : v ∈ Term.poles w) : v ∈ Term.polesList ts :=
  let ⟨t, ht, hw⟩ := mem_polesList.1 hw; mem_polesList.2 ⟨t, ht, poles_trans hw hv⟩

/-- What the open poles of a term hold as open poles are the open poles of the term. -/
public theorem polesList_poles {t x : Term} :
    x ∈ Term.polesList (Term.poles t) ↔ x ∈ Term.poles t :=
  mem_polesList.trans ⟨fun ⟨_, hw, hx⟩ => poles_trans hw hx,
    fun hx => ⟨x, hx, isKeeper_self (poles_isKeeper hx)⟩⟩

/-- An open pole is no larger than the term. -/
public theorem poles_size_le {t w : Term} (hw : w ∈ Term.poles t) : w.size ≤ t.size := by
  obtain ⟨s, hs, ⟨h, args, -, rfl, rfl⟩ | ⟨b, k, -, -, rfl, rfl⟩⟩ := poles_node hw
  exacts [size_le hs, by simpa [Term.reciprocal, Term.size] using size_le hs]
/-- An open pole of a keeper other than itself is smaller. -/
public theorem isKeeper_size {c w : Term} (hc : Term.isKeeper c = true) (hw : w ∈ Term.poles c)
    (hne : c ≠ w) : w.size < c.size := by
  rcases isKeeper_iff.1 hc with ⟨b, -, rfl⟩ | ⟨h, args, hs, rfl⟩
  · rcases mem_poles_power.1 hw with ⟨-, -, rfl⟩ | hw
    · exact absurd rfl hne
    · have := poles_size_le hw; simp only [Term.reciprocal, Term.size]; omega
  · rw [poles_scoped hs, List.mem_singleton] at hw; exact absurd hw.symm hne

/-! ## The maximal elements -/

/-- The maximal elements: the elements that are an open pole of no other element. -/
public theorem mem_maxPoles {ws : List Term} {w : Term} :
    w ∈ maxPoles o ws ↔ w ∈ ws ∧ ∀ c ∈ ws, c ≠ w → w ∉ Term.poles c := by
  simp [maxPoles, mem_sortedTerms']

/-- Every element of a list of keepers is an open pole of a maximal one. -/
public theorem maxPoles_cover (o : Orders) {ws : List Term}
    (hk : ∀ w ∈ ws, Term.isKeeper w = true) {w : Term} (hw : w ∈ ws) :
    ∃ m ∈ maxPoles o ws, w ∈ Term.poles m := by
  induction hn : (ws.map Term.size).sum - w.size using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hmax : ∀ c ∈ ws, c ≠ w → w ∉ Term.poles c
    · exact ⟨w, mem_maxPoles.2 ⟨hw, hmax⟩, isKeeper_self (hk w hw)⟩
    push Not at hmax
    obtain ⟨c, hc, hne, hwc⟩ := hmax
    have := isKeeper_size (hk c hc) hwc hne
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Term.size) hc)
    obtain ⟨m, hm, hcm⟩ := ih _ (by omega) hc rfl
    exact ⟨m, hm, poles_trans hcm hwc⟩

/-- The maximal elements of a list of keepers have the open poles of the list. -/
public theorem polesList_maxPoles (o : Orders) {ws : List Term}
    (hk : ∀ w ∈ ws, Term.isKeeper w = true) {x : Term} :
    x ∈ Term.polesList (maxPoles o ws) ↔ x ∈ Term.polesList ws := by
  simp only [mem_polesList]
  refine ⟨fun ⟨m, hm, hx⟩ => ⟨m, (mem_maxPoles.1 hm).1, hx⟩, fun ⟨w, hw, hx⟩ => ?_⟩
  obtain ⟨m, hm, h⟩ := maxPoles_cover o hk hw; exact ⟨m, hm, poles_trans h hx⟩

/-- No keepers are maximal only for no keepers. -/
public theorem maxPoles_eq_nil {ws : List Term} (hk : ∀ w ∈ ws, Term.isKeeper w = true) :
    maxPoles o ws = [] ↔ ws = [] := by
  refine ⟨fun h => List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_, fun h => by subst h; rfl⟩
  obtain ⟨m, hm, -⟩ := maxPoles_cover o hk hw; simp [h] at hm

/-- `unnested` by membership. -/
public theorem unnested_iff {ws : List Term} : unnested ws = true ↔
    ∀ w ∈ ws, ∀ c ∈ ws, c ≠ w → w ∉ Term.poles c := by
  simp [unnested, List.all_eq_true]

/-- The maximal elements are unnested. -/
public theorem unnested_maxPoles (o : Orders) (ws : List Term) :
    unnested (maxPoles o ws) = true :=
  unnested_iff.2 fun _ hw c hc => (mem_maxPoles.1 hw).2 c (mem_maxPoles.1 hc).1

/-- The maximal elements increase strictly in the order of terms. -/
public theorem maxPoles_strictlyIncreasing (hT : TotalCmp (Term.cmp o)) (ws : List Term) :
    strictlyIncreasing (Term.cmp o) (maxPoles o ws) = true := sortedTerms_strictlyIncreasing hT _

/-- The maximal elements depend only on the elements. -/
public theorem maxPoles_congr (hT : TotalCmp (Term.cmp o)) {ws ws' : List Term}
    (h : ∀ w, w ∈ ws ↔ w ∈ ws') : maxPoles o ws = maxPoles o ws' :=
  eq_of_strictlyIncreasing hT (maxPoles_strictlyIncreasing hT ws)
    (maxPoles_strictlyIncreasing hT ws') fun w => by simp only [mem_maxPoles, h]

/-- Unnested keepers are the maximal elements of a list that holds them and that they cover. -/
public theorem mem_maxPoles_covered {ws L : List Term} (hk : ∀ w ∈ ws, Term.isKeeper w = true)
    (hu : unnested ws = true) (hw : ∀ w ∈ ws, w ∈ L) (hL : ∀ x ∈ L, x ∈ Term.polesList ws)
    {x : Term} : x ∈ maxPoles o L ↔ x ∈ ws := by
  rw [mem_maxPoles]
  refine ⟨fun ⟨hx, hn⟩ => ?_, fun hx => ⟨hw x hx, fun c hc hne hxc => ?_⟩⟩
  · obtain ⟨c, hc, hxc⟩ := mem_polesList.1 (hL x hx)
    by_contra h; exact hn c (hw c hc) (fun e => h (e ▸ hc)) hxc
  · obtain ⟨d, hd, hcd⟩ := mem_polesList.1 (hL c hc)
    by_cases hdx : d = x
    · subst hdx
      have := isKeeper_size (hk d hd) hcd (Ne.symm hne); have := poles_size_le hxc; omega
    · exact unnested_iff.1 hu x hx d hd hdx (poles_trans hcd hxc)

/-- Sorted unnested keepers are the maximal elements of a list that they cover. -/
public theorem maxPoles_covered (hT : TotalCmp (Term.cmp o)) {ws L : List Term}
    (hs : strictlyIncreasing (Term.cmp o) ws = true) (hk : ∀ w ∈ ws, Term.isKeeper w = true)
    (hu : unnested ws = true) (hw : ∀ w ∈ ws, w ∈ L) (hL : ∀ x ∈ L, x ∈ Term.polesList ws) :
    maxPoles o L = ws :=
  eq_of_strictlyIncreasing hT (maxPoles_strictlyIncreasing hT L) hs fun _ =>
    mem_maxPoles_covered hk hu hw hL

/-- Taking the maximal elements of what the maximal elements cover changes nothing. -/
public theorem maxPoles_idem (hT : TotalCmp (Term.cmp o)) {ws : List Term}
    (hk : ∀ w ∈ ws, Term.isKeeper w = true) :
    maxPoles o (Term.polesList (maxPoles o ws)) = maxPoles o ws :=
  have hk' := fun w (hw : w ∈ maxPoles o ws) => hk w (mem_maxPoles.1 hw).1
  maxPoles_covered hT (maxPoles_strictlyIncreasing hT ws) hk' (unnested_maxPoles o ws)
    (fun w hw => mem_polesList.2 ⟨w, hw, isKeeper_self (hk' w hw)⟩) fun _ h => h

/-! ## Open poles and the bases of negative powers -/

/-- `N(t)` is the union of `N(w)` over the open poles `w` of `t`. -/
public theorem mem_negBases_poles {t b : Term} :
    b ∈ t.negBases ↔ ∃ w ∈ Term.poles t, b ∈ w.negBases := by
  have list : ∀ {ts : List Term},
      (∀ t ∈ ts, b ∈ t.negBases ↔ ∃ w ∈ Term.poles t, b ∈ w.negBases) →
      (b ∈ Term.negBasesList ts ↔ ∃ w ∈ Term.polesList ts, b ∈ w.negBases) := fun {ts} h => by
    simp only [mem_negBasesList, mem_polesList]
    exact ⟨fun ⟨t, ht, hb⟩ => let ⟨w, hw, hb⟩ := (h t ht).1 hb; ⟨w, ⟨t, ht, hw⟩, hb⟩,
      fun ⟨w, ⟨t, ht, hw⟩, hb⟩ => ⟨t, ht, (h t ht).2 ⟨w, hw, hb⟩⟩⟩
  induction t using term_induct with
  | number | constant | symbol => simp [Term.poles, Term.negBases]
  | call h args ih =>
    cases hs : scopedCall h args
    · rw [poles_unscoped hs, Term.negBases]; exact list ih
    · simp [poles_scoped hs]
  | power c k ih =>
    simp only [mem_poles_power, or_and_right, exists_or, ← ih]
    cases hc : c.isConstant <;> simp [Term.negBases, Term.reciprocal, hc]; tauto
  | product _ args ih | condition _ args ih => rw [Term.poles, Term.negBases]; exact list ih
  | sum _ ms ih =>
    simp only [Term.poles, Term.negBases, mem_negBasesPairs, mem_polesPairs]
    exact ⟨fun ⟨m, hm, hb⟩ => let ⟨w, hw, hb⟩ := (ih m hm).1 hb; ⟨w, ⟨m, hm, hw⟩, hb⟩,
      fun ⟨w, ⟨m, hm, hw⟩, hb⟩ => ⟨m, hm, (ih m hm).2 ⟨w, hw, hb⟩⟩⟩

/-- A term that has the open poles of terms has all of their `N`. -/
public theorem basesKept_of_poles {ts : List Term} {u : Term}
    (h : ∀ w ∈ Term.polesList ts, w ∈ Term.poles u) : BasesKept ts u := fun b hb => by
  obtain ⟨t, ht, hb⟩ := mem_negBasesList.1 hb
  obtain ⟨w, hw, hb⟩ := mem_negBases_poles.1 hb
  exact mem_negBases_poles.2 ⟨w, h w (mem_polesList.2 ⟨t, ht, hw⟩), hb⟩
/-- The base of a reciprocal among the open poles of a term is in its `N`. -/
public theorem negBases_of_reciprocal {t b : Term} (h : b.reciprocal ∈ Term.poles t) :
    b ∈ t.negBases := by
  have hc : b.isConstant = false := by
    simpa [Term.isKeeper, Term.reciprocal] using poles_isKeeper h
  exact mem_negBases_poles.2 ⟨_, h, by simp [Term.reciprocal, Term.negBases, hc]⟩

/-- A term has an open pole exactly when it holds a negative power. -/
public theorem poles_eq_nil {t : Term} : Term.poles t = [] ↔ t.negBases = [] := by
  simp only [List.eq_nil_iff_forall_not_mem]
  refine ⟨fun h b hb => let ⟨w, hw, _⟩ := mem_negBases_poles.1 hb; h w hw, fun h w hw => ?_⟩
  rcases isKeeper_iff.1 (poles_isKeeper hw) with ⟨b, -, rfl⟩ | ⟨g, args, hs, rfl⟩
  · exact h b (negBases_of_reciprocal hw)
  · obtain ⟨b, hb⟩ := scopedCall_negBases hs; exact h b (mem_negBases_poles.2 ⟨_, hw, hb⟩)
/-- A list has an open pole exactly when it holds a negative power. -/
public theorem polesList_eq_nil {ts : List Term} :
    Term.polesList ts = [] ↔ Term.negBasesList ts = [] :=
  poles_eq_nil (t := .product 1 ts)

/-- A call is its own only open pole exactly when it is kept whole. -/
public theorem poles_call_iff {h : Head} {args : List Term} :
    Term.poles (.call h args) = [.call h args] ↔ KeptWhole h args := by
  rw [← scopedCall_iff]
  refine ⟨fun e => ?_, poles_scoped⟩
  cases hs : scopedCall h args; swap; · rfl
  have hw : Term.call h args ∈ Term.polesList args := by rw [← poles_unscoped hs, e]; simp
  obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw
  obtain ⟨s, hs', ⟨g, bs, hs'', rfl, e⟩ | ⟨b, k, -, -, -, e⟩⟩ := poles_node hw
  · cases e; rw [hs] at hs''; cases hs''
  · cases e

/-! ## Open poles of roots, keys and scaled sums -/

/-- A root has the open poles of its radicand. -/
public theorem poles_root {b u : Term} {n : ℕ} (h : rootOf b = some (u, n)) {w : Term} :
    w ∈ Term.poles b ↔ w ∈ Term.poles u := by
  obtain ⟨hd, rest, rfl, hc, hr⟩ := root_registered h
  rw [poles_unscoped (scopedCall_registered hc), Term.polesList, List.mem_append]
  refine or_iff_left fun hw => ?_
  obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw; obtain ⟨q, rfl⟩ := hr a ha; simp [Term.poles] at hw

/-- The open poles of a power depend only on the key of its item. -/
public theorem poles_power_key {b c : Term} {j k : ℤ} (h : Key.of b j = Key.of c k) :
    Term.poles (.power b j) = Term.poles (.power c k) := by
  simp only [Key.of, Key.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases hb : b.isConstant <;> simp_all [Term.poles]

/-- Scaled monomials have the same open poles. -/
public theorem polesPairs_map (a : ℚ) : ∀ ms : List (ℚ × Term),
    Term.polesPairs (ms.map fun m => (a * m.1, m.2)) = Term.polesPairs ms
  | [] => rfl
  | (_, t) :: ms => by simp only [List.map_cons, Term.polesPairs, polesPairs_map a ms]

end Kalyx.Proofs.Terms
