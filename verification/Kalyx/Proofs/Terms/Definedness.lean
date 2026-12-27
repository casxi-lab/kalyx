module

public import Kalyx.Statements.Terms.Constructors
public import Kalyx.Proofs.Terms.OpenPoles

/-!
# Where a term has a value

A list, a power and a call other than `piecewise` and `substitute` have a
value only where their parts do. So a term has no value where one of its open
poles has none (`denote_none_of_pole`). The converse (`exists_pole_none`) holds
for a value whose conditions stand only where a condition or a `piecewise`
takes them (`Valued`), as in a canonical value, at an assignment where the
`piecewise` without a negative power that it reads are defined
(`PlainDefinedAt`), when its constants are valid and no valid constant has the
value 0: there, the open poles alone say where the term is undefined.
`PlainDefinedAt` holds wherever the term has a value and for every term without
a `piecewise`. Together with `Valued` it passes to the open poles; alone it
does not, since it asks nothing of a condition. At the end, `SpecialFormsRead`:
how `piecewise` and `substitute` read their arguments.
-/

namespace Kalyx.Proofs.Terms

open Kalyx.Spec.Terms hiding canonicalPower canonicalProduct canonicalSum Term.nodeOk Term.shapeOk
  Term.Canonical Term.denote Term.holds Term.denoteList Term.meanings Term.denotePairs
open Kalyx.Spec.Terms.OpenPoles
open Kalyx.Statements.Terms.OpenPoles

variable {o : Orders} {me : ℕ} {R : RegistryRules} {I : Interp} {ρ : Assignment}

/-! ## Lists, monomials, powers and calls -/

/-- A list has no value exactly where one of its terms has none. -/
public theorem denoteList_none {ts : List Term} :
    Term.denoteList I ρ ts = none ↔ ∃ t ∈ ts, Term.denote I ρ t = none := by
  induction ts with
  | nil => simp [Term.denoteList]
  | cons t ts ih => cases ht : Term.denote I ρ t <;> simp [Term.denoteList, ht, ih]
/-- Monomials have no value exactly where one of their cores has none. -/
public theorem denotePairs_none {ms : List (ℚ × Term)} :
    Term.denotePairs I ρ ms = none ↔ ∃ m ∈ ms, Term.denote I ρ m.2 = none := by
  induction ms with
  | nil => simp [Term.denotePairs]
  | cons m ms ih =>
    obtain ⟨a, t⟩ := m; cases ht : Term.denote I ρ t <;> simp [Term.denotePairs, ht, ih]
/-- A power has no value where its base has none, and a negative one where its base is 0. -/
public theorem denote_power_none {b : Term} {k : ℤ} : Term.denote I ρ (.power b k) = none ↔
    Term.denote I ρ b = none ∨ Term.denote I ρ b = some 0 ∧ k < 0 := by
  cases hb : Term.denote I ρ b with
  | none => simp [Term.denote, hb]
  | some x => by_cases h0 : x = 0 <;> by_cases hk : k < 0 <;> simp [Term.denote, hb, zpowMeaning, h0, hk]

/-- `PlainDefinedList` holds for each term of the list. -/
public theorem plainDefinedList_iff {ts : List Term} :
    PlainDefinedList I ρ ts ↔ ∀ t ∈ ts, PlainDefinedAt I ρ t := by
  induction ts <;> simp_all [PlainDefinedList]
/-- `PlainDefinedPairs` holds for each core of the monomials. -/
public theorem plainDefinedPairs_iff {ms : List (ℚ × Term)} :
    PlainDefinedPairs I ρ ms ↔ ∀ m ∈ ms, PlainDefinedAt I ρ m.2 := by
  induction ms <;> simp_all [PlainDefinedPairs]

/-- The meaning of `substitute`: its target at the updated assignment. -/
public theorem denote_substitute (u : Term) (bs : List Term) :
    Term.denote I ρ (.call Head.substitute (u :: bs)) =
      (Term.denoteList I ρ bs).bind fun vs => Term.denote I (updated ρ bs vs) u := by
  simp only [Term.denote, Head.substitute]
/-- A `substitute` that is no scoped call has a target without open poles, and `PlainDefinedAt`
reads it as its meaning does. -/
private theorem plain_substitute {u : Term} {bs : List Term}
    (hs : scopedCall Head.substitute (u :: bs) = false) : Term.poles u = [] ∧
      ∀ ρ, PlainDefinedAt I ρ (.call Head.substitute (u :: bs)) ↔ (∀ b ∈ bs, PlainDefinedAt I ρ b) ∧
        ∀ vs, Term.denoteList I ρ bs = some vs → PlainDefinedAt I (updated ρ bs vs) u := by
  refine ⟨poles_eq_nil.2 ?_, fun ρ => ?_⟩
  · simpa [scopedCall, scopesNegative, Term.negBasesList, Head.substitute, Head.piecewise,
      Head.derivative] using hs
  · simp only [Head.substitute] at hs ⊢
    rw [PlainDefinedAt, ite_eq_right (by simp [hs]), ite_eq_right (by decide),
      ← plainDefinedList_iff]

/-- How the meaning and `PlainDefinedAt` read a call: a scoped call is not entered; another
`piecewise` has no open pole and has to have a value; another `substitute` with a target has the
open poles of the terms after its target; and any other call is a function of the values of its
arguments. -/
private theorem call_cases (I : Interp) (h : Head) (args : List Term) :
    (scopedCall h args = true ∧ ∀ ρ, PlainDefinedAt I ρ (.call h args)) ∨
    (h = Head.piecewise ∧ Term.poles (.call h args) = [] ∧
      ∀ ρ, PlainDefinedAt I ρ (.call h args) ↔ Term.denote I ρ (.call h args) ≠ none) ∨
    (∃ u bs, h = Head.substitute ∧ args = u :: bs ∧ scopedCall h args = false) ∨
    h ≠ Head.piecewise ∧ Term.poles (.call h args) = Term.polesList args ∧ ∀ ρ,
      Term.denote I ρ (.call h args) = (Term.denoteList I ρ args).map (I.call h) ∧
        (PlainDefinedAt I ρ (.call h args) ↔ ∀ a ∈ args, PlainDefinedAt I ρ a) := by
  cases hs : scopedCall h args; swap
  · exact .inl ⟨rfl, fun ρ => by rw [PlainDefinedAt.eq_def]; simp [hs]⟩
  have hs' : ¬scopedCall h args = true := by simp [hs]
  by_cases hp : h = Head.piecewise
  · refine .inr (.inl ⟨hp, ?_, fun ρ => ?_⟩); swap
    · rw [PlainDefinedAt, ite_eq_right hs', ite_eq_left hp]
      exact fun _ _ e _ => absurd (hp.symm.trans e) (by decide)
    subst hp; rw [poles_unscoped hs, polesList_eq_nil]
    simpa [scopedCall, scopesNegative, Head.substitute, Head.piecewise, Head.derivative] using hs
  by_cases hu : ∃ u bs, h = Head.substitute ∧ args = u :: bs
  · obtain ⟨u, bs, h1, h2⟩ := hu; exact .inr (.inr (.inl ⟨u, bs, h1, h2, rfl⟩))
  refine .inr (.inr (.inr ⟨hp, poles_unscoped hs, fun ρ => ⟨?_, ?_⟩⟩))
  · rw [Term.denote]
    exacts [fun _ _ _ e _ => hp e, fun u bs e1 e2 => hu ⟨u, bs, e1, e2⟩]
  · rw [PlainDefinedAt, ite_eq_right hs', ite_eq_right hp, ← plainDefinedList_iff]
    exact fun u bs e1 e2 => hu ⟨u, bs, e1, e2⟩

/-- `PlainDefinedAt` reads a call of a registered function through its arguments. -/
public theorem plainDefinedAt_registered {h : Head} {args : List Term}
    (hc : h.callClass = .registered) :
    PlainDefinedAt I ρ (.call h args) ↔ ∀ a ∈ args, PlainDefinedAt I ρ a := by
  rcases call_cases I h args with ⟨hs, -⟩ | ⟨rfl, -⟩ | ⟨u, bs, rfl, -⟩ | ⟨-, -, hr⟩
  · rw [scopedCall_registered hc] at hs; cases hs
  · cases hc
  · cases hc
  · exact (hr ρ).2

/-! ## Open poles without a value -/

/-- A term has no value where one of its open poles has none. -/
public theorem denote_none_of_pole {t w : Term} (hw : w ∈ Term.poles t)
    (h : Term.denote I ρ w = none) : Term.denote I ρ t = none := by
  induction t using term_induct with
  | number | constant | symbol => simp [Term.poles] at hw
  | call g args ih =>
    rcases call_cases I g args with ⟨hs, -⟩ | ⟨-, hp, -⟩ | ⟨u, bs, rfl, rfl, hs⟩ | ⟨-, hp, hr⟩
    · rw [poles_scoped hs, List.mem_singleton] at hw; rwa [← hw]
    · rw [hp] at hw; cases hw
    · rw [poles_unscoped hs, Term.polesList, (plain_substitute (I := I) hs).1, List.nil_append] at hw
      obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw
      rw [denote_substitute, denoteList_none.2 ⟨a, ha, ih a (.tail _ ha) hw⟩]; rfl
    · obtain ⟨a, ha, hw⟩ := mem_polesList.1 (hp ▸ hw)
      rw [(hr ρ).1, denoteList_none.2 ⟨a, ha, ih a ha hw⟩]; rfl
  | power b k ih =>
    rw [denote_power_none]
    rcases mem_poles_power.1 hw with ⟨hk, -, rfl⟩ | hw
    exacts [(denote_power_none.1 h).imp_right fun h => ⟨h.1, hk⟩, .inl (ih hw)]
  | product c fs ih =>
    obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw
    simp [Term.denote, denoteList_none.2 ⟨a, ha, ih a ha hw⟩]
  | sum c ms ih =>
    obtain ⟨m, hm, hw⟩ := mem_polesPairs.1 hw
    simp [Term.denote, denotePairs_none.2 ⟨m, hm, ih m hm hw⟩]
  | condition => simp [Term.denote]

/-! ## Values in their places -/

/-- The children of a power, a product, a sum and a call other than `piecewise` are values. -/
private def ValuesAt : Term → Prop
  | .call h args => h ≠ Head.piecewise → ∀ a ∈ args, a.isCondition = false
  | .power b _ => b.isCondition = false
  | .product _ fs => ∀ f ∈ fs, f.isCondition = false
  | .sum _ ms => ∀ m ∈ ms, m.2.isCondition = false
  | _ => True

/-- A value in which conditions are only operands of conditions and arguments of `piecewise`. -/
public def Valued (t : Term) : Prop := t.isCondition = false ∧ ∀ s ∈ t.nodes, ValuesAt s

/-- A canonical value has its values in their places. -/
public theorem valued_of_canonical {t : Term} (ht : Term.Canonical o me R t)
    (hv : t.isCondition = false) : Valued t := by
  refine ⟨hv, fun s hs => ?_⟩
  have hok : Term.nodeOk o me R s = true := List.all_eq_true.1 ht.1 s hs
  cases s <;> simp only [ValuesAt, Term.nodeOk, canonicalCall, canonicalPower, canonicalProduct,
    canonicalSum, Bool.and_eq_true, List.all_eq_true] at hok ⊢
  exacts [fun hp => argsOkFrom_values hp hok.1.1, factorOk_value hok.1.1.1.1.1,
    fun f hf => factorOk_value (hok.1.1.1 f hf), fun m hm => coreOk_value (hok.1.1.2 m hm)]

/-- A number has its values in their places. -/
public theorem valued_number (q : ℚ) : Valued (.number q) := by
  simp [Valued, Term.nodes, ValuesAt, Term.isCondition]
/-- A power has its values in their places when its base has. -/
public theorem valued_power {b : Term} {k : ℤ} : Valued (.power b k) ↔ Valued b := by
  simp [Valued, Term.nodes, ValuesAt, Term.isCondition]
/-- A product has its values in their places when its factors have. -/
public theorem valued_product {c : ℚ} {fs : List Term} :
    Valued (.product c fs) ↔ ∀ f ∈ fs, Valued f := by
  simp only [Valued, Term.nodes, List.forall_mem_cons, mem_nodesList, ValuesAt]
  exact ⟨fun ⟨_, h1, h2⟩ f hf => ⟨h1 f hf, fun s hs => h2 s ⟨f, hf, hs⟩⟩,
    fun h => ⟨rfl, fun f hf => (h f hf).1, fun s ⟨f, hf, hs⟩ => (h f hf).2 s hs⟩⟩
/-- A sum has its values in their places when its cores have. -/
public theorem valued_sum {c : ℚ} {ms : List (ℚ × Term)} :
    Valued (.sum c ms) ↔ ∀ m ∈ ms, Valued m.2 := by
  simp only [Valued, Term.nodes, List.forall_mem_cons, mem_nodesPairs, ValuesAt]
  exact ⟨fun ⟨_, h1, h2⟩ m hm => ⟨h1 m hm, fun s hs => h2 s ⟨m, hm, hs⟩⟩,
    fun h => ⟨rfl, fun m hm => (h m hm).1, fun s ⟨m, hm, hs⟩ => (h m hm).2 s hs⟩⟩
/-- A call other than `piecewise` has its values in their places when its arguments have. -/
public theorem valued_call {h : Head} {args : List Term} (hp : h ≠ Head.piecewise) :
    Valued (.call h args) ↔ ∀ a ∈ args, Valued a := by
  simp only [Valued, Term.nodes, List.forall_mem_cons, mem_nodesList, ValuesAt]
  exact ⟨fun ⟨_, h1, h2⟩ a ha => ⟨h1 hp a ha, fun s hs => h2 s ⟨a, ha, hs⟩⟩,
    fun h => ⟨rfl, fun _ a ha => (h a ha).1, fun s ⟨a, ha, hs⟩ => (h a ha).2 s hs⟩⟩

/-- A term that is no condition and has no value at an assignment where the `piecewise` without a
negative power that it reads are defined has an open pole without a value there. Its conditions
stand in their places, its constants are valid, and no valid constant has the value 0. -/
public theorem exists_pole_none (hI : I.ConstantsNonzero) {t : Term} (hv : Valued t)
    (hc : t.ConstantsValid) (hp : PlainDefinedAt I ρ t) (hn : Term.denote I ρ t = none) :
    ∃ w ∈ Term.poles t, Term.denote I ρ w = none := by
  induction t using term_induct generalizing ρ with
  | number | constant | symbol => simp [Term.denote] at hn
  | call h args ih =>
    have hc' : ∀ a ∈ args, a.ConstantsValid := fun a ha c hn => hc c (by
      rw [Term.nodes]; exact .tail _ (mem_nodesList.2 ⟨a, ha, hn⟩))
    rcases call_cases I h args with ⟨hs, -⟩ | ⟨-, -, hd⟩ | ⟨u, bs, rfl, rfl, hs⟩ | ⟨hpw, he, hr⟩
    · exact ⟨_, by rw [poles_scoped hs]; exact List.mem_singleton_self _, hn⟩
    · exact absurd hn ((hd ρ).1 hp)
    · have hv := (valued_call (by decide)).1 hv
      obtain ⟨hu, hP⟩ := plain_substitute (I := I) hs
      obtain ⟨h1, h2⟩ := (hP ρ).1 hp
      rw [denote_substitute] at hn
      cases hb : Term.denoteList I ρ bs with
      | some vs =>
        obtain ⟨w, hw, -⟩ := ih u (.head _) (hv u (.head _)) (hc' u (.head _)) (h2 vs hb)
          (by simpa [hb] using hn)
        rw [hu] at hw; cases hw
      | none =>
        obtain ⟨a, ha, han⟩ := denoteList_none.1 hb
        obtain ⟨w, hw, h⟩ := ih a (.tail _ ha) (hv a (.tail _ ha)) (hc' a (.tail _ ha)) (h1 a ha) han
        exact ⟨w, by rw [poles_unscoped hs]; exact mem_polesList.2 ⟨a, .tail _ ha, hw⟩, h⟩
    · rw [(hr ρ).1, Option.map_eq_none_iff] at hn
      obtain ⟨a, ha, han⟩ := denoteList_none.1 hn
      obtain ⟨w, hw, h⟩ := ih a ha ((valued_call hpw).1 hv a ha) (hc' a ha) ((hr ρ).2.1 hp a ha) han
      exact ⟨w, he ▸ mem_polesList.2 ⟨a, ha, hw⟩, h⟩
  | power b k ih =>
    rcases denote_power_none.1 hn with hb | ⟨hb, hk⟩
    · obtain ⟨w, hw, h⟩ := ih (valued_power.1 hv) (fun c hn => hc c (by simp [Term.nodes, hn]))
        (by simpa [PlainDefinedAt] using hp) hb
      exact ⟨w, mem_poles_power.2 (.inr hw), h⟩
    · refine ⟨b.reciprocal, mem_poles_power.2 (.inl ⟨hk, ?_, rfl⟩),
        denote_power_none.2 (.inr ⟨hb, by norm_num⟩)⟩
      cases b with
      | constant c =>
        simp only [Term.denote, Option.some.injEq] at hb
        exact absurd hb (hI c (hc c (by simp [Term.nodes])))
      | _ => rfl
  | product c fs ih =>
    rw [Term.denote, Option.map_eq_none_iff] at hn
    obtain ⟨a, ha, han⟩ := denoteList_none.1 hn
    rw [PlainDefinedAt, plainDefinedList_iff] at hp
    obtain ⟨w, hw, h⟩ := ih a ha (valued_product.1 hv a ha)
      (fun c hn => hc c (nodes_trans (mem_nodes_factor ha) hn)) (hp a ha) han
    exact ⟨w, by rw [Term.poles]; exact mem_polesList.2 ⟨a, ha, hw⟩, h⟩
  | sum c ms ih =>
    rw [Term.denote, Option.map_eq_none_iff] at hn
    obtain ⟨m, hm, hmn⟩ := denotePairs_none.1 hn
    rw [PlainDefinedAt, plainDefinedPairs_iff] at hp
    obtain ⟨w, hw, h⟩ := ih m hm (valued_sum.1 hv m hm) (fun c hn => hc c (by
      rw [Term.nodes]; exact .tail _ (mem_nodesPairs.2 ⟨m, hm, hn⟩))) (hp m hm) hmn
    exact ⟨w, by rw [Term.poles]; exact mem_polesPairs.2 ⟨m, hm, hw⟩, h⟩
  | condition => cases hv.1

/-! ## Where the hypothesis holds -/

/-- The `piecewise` without a negative power that a term reads are defined where it has a
value. -/
public theorem plainDefinedAt_of_value {t : Term} (h : Term.denote I ρ t ≠ none) :
    PlainDefinedAt I ρ t := by
  induction t using term_induct generalizing ρ with
  | number | constant | symbol | condition => simp [PlainDefinedAt]
  | call g args ih =>
    rcases call_cases I g args with ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨u, bs, rfl, rfl, hs⟩ | ⟨-, -, hr⟩
    · exact hd ρ
    · exact (hd ρ).2 h
    · rw [denote_substitute] at h
      refine ((plain_substitute hs).2 ρ).2 ⟨fun b hb => ih b (.tail _ hb) fun e => h ?_,
        fun vs hvs => ih u (.head _) (by simpa [hvs] using h)⟩
      rw [denoteList_none.2 ⟨b, hb, e⟩]; rfl
    · refine (hr ρ).2.2 fun a ha => ih a ha fun e => h ?_
      rw [(hr ρ).1, denoteList_none.2 ⟨a, ha, e⟩]; rfl
  | power b k ih =>
    rw [PlainDefinedAt]; exact ih fun e => h (denote_power_none.2 (.inl e))
  | product c fs ih =>
    rw [PlainDefinedAt, plainDefinedList_iff]
    exact fun a ha => ih a ha fun e => h (by simp [Term.denote, denoteList_none.2 ⟨a, ha, e⟩])
  | sum c ms ih =>
    rw [PlainDefinedAt, plainDefinedPairs_iff]
    exact fun m hm => ih m hm fun e => h (by simp [Term.denote, denotePairs_none.2 ⟨m, hm, e⟩])

/-- The hypothesis holds at every assignment for a term without a `piecewise`. -/
public theorem plainDefinedAt_of_noPiecewise {t : Term}
    (h : ∀ args, Term.call Head.piecewise args ∉ t.nodes) : PlainDefinedAt I ρ t := by
  induction t using term_induct generalizing ρ with
  | number | constant | symbol | condition => simp [PlainDefinedAt]
  | call g args ih =>
    have ih' : ∀ a ∈ args, ∀ ρ, PlainDefinedAt I ρ a := fun a ha ρ => ih a ha fun bs hbs =>
      h bs (by rw [Term.nodes]; exact .tail _ (mem_nodesList.2 ⟨a, ha, hbs⟩))
    rcases call_cases I g args with ⟨-, hd⟩ | ⟨rfl, -⟩ | ⟨u, bs, rfl, rfl, hs⟩ | ⟨-, -, hr⟩
    · exact hd ρ
    · exact absurd (mem_nodes_self _) (h args)
    · exact ((plain_substitute hs).2 ρ).2 ⟨fun b hb => ih' b (.tail _ hb) ρ,
        fun vs _ => ih' u (.head _) _⟩
    · exact (hr ρ).2.2 fun a ha => ih' a ha ρ
  | power b k ih => rw [PlainDefinedAt]; exact ih fun args ha => h args (by simp [Term.nodes, ha])
  | product c fs ih =>
    rw [PlainDefinedAt, plainDefinedList_iff]
    exact fun a ha => ih a ha fun args hn => h args (nodes_trans (mem_nodes_factor ha) hn)
  | sum c ms ih =>
    rw [PlainDefinedAt, plainDefinedPairs_iff]
    exact fun m hm => ih m hm fun args hn => h args (by
      rw [Term.nodes]; exact .tail _ (mem_nodesPairs.2 ⟨m, hm, hn⟩))

/-- `Valued` and the hypothesis pass together to the open poles, at the same assignment. -/
public theorem plainDefinedAt_pole {t w : Term} (hw : w ∈ Term.poles t) (hv : Valued t)
    (h : PlainDefinedAt I ρ t) : Valued w ∧ PlainDefinedAt I ρ w := by
  induction t using term_induct with
  | number | constant | symbol => simp [Term.poles] at hw
  | call g args ih =>
    rcases call_cases I g args with ⟨hs, -⟩ | ⟨-, hp, -⟩ | ⟨u, bs, rfl, rfl, hs⟩ | ⟨hpw, hp, hr⟩
    · rw [poles_scoped hs, List.mem_singleton] at hw; rw [hw]; exact ⟨hv, h⟩
    · rw [hp] at hw; cases hw
    · obtain ⟨hu, hd⟩ := plain_substitute (I := I) hs
      rw [poles_unscoped hs, Term.polesList, hu, List.nil_append] at hw
      obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw
      exact ih a (.tail _ ha) hw ((valued_call (by decide)).1 hv a (.tail _ ha)) (((hd ρ).1 h).1 a ha)
    · obtain ⟨a, ha, hw⟩ := mem_polesList.1 (hp ▸ hw)
      exact ih a ha hw ((valued_call hpw).1 hv a ha) ((hr ρ).2.1 h a ha)
  | power b k ih =>
    rw [PlainDefinedAt] at h
    rcases mem_poles_power.1 hw with ⟨-, -, rfl⟩ | hw
    · exact ⟨valued_power.2 (valued_power.1 hv), by rwa [Term.reciprocal, PlainDefinedAt]⟩
    · exact ih hw (valued_power.1 hv) h
  | product c fs ih =>
    rw [PlainDefinedAt, plainDefinedList_iff] at h
    obtain ⟨a, ha, hw⟩ := mem_polesList.1 hw; exact ih a ha hw (valued_product.1 hv a ha) (h a ha)
  | sum c ms ih =>
    rw [PlainDefinedAt, plainDefinedPairs_iff] at h
    obtain ⟨m, hm, hw⟩ := mem_polesPairs.1 hw; exact ih m hm hw (valued_sum.1 hv m hm) (h m hm)
  | condition => cases hv.1

/-! ## How the special forms read their arguments -/

/-- The names that the tail of a `substitute` with distinct symbols in its places binds. -/
private theorem boundNames_eq : ∀ (bs : List (String × Term)) (seen : List String),
    (bs.map Prod.fst).Nodup → (∀ b ∈ bs, b.1 ∉ seen) →
    substituteBoundNamesAux seen (bs.flatMap fun b => [.symbol b.1, b.2]) = some (bs.map Prod.fst)
  | [], _, _, _ => rfl
  | (x, t) :: bs, seen, hn, hs => by
    rw [List.map_cons, List.nodup_cons] at hn
    have ih := boundNames_eq bs (x :: seen) hn.2 fun b hb => by
      rw [List.mem_cons, not_or]
      exact ⟨fun e => hn.1 (List.mem_map.2 ⟨b, hb, e⟩), hs b (.tail _ hb)⟩
    simp [substituteBoundNamesAux, show x ∉ seen from hs (x, t) (.head _), ih]

/-- The assignment that binds names to the values that `σ` gives them. -/
private theorem bindNames_eq (ρ σ : Assignment) : ∀ (bs : List (String × Term)) (y : String),
    bindNames ρ (bs.map Prod.fst) (bs.flatMap fun b => [ρ b.1, σ b.1]) y =
      if y ∈ bs.map Prod.fst then σ y else ρ y
  | [], _ => by simp [bindNames]
  | (x, t) :: bs, y => by
    simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, bindNames,
      Function.update_apply, bindNames_eq ρ σ bs y, List.mem_cons]
    by_cases h : y = x
    · simp [h]
    · rw [ite_eq_right h]; exact if_congr (by simp [h]) rfl rfl

/-- Proves `SpecialFormsRead`: how `piecewise` and `substitute` read their arguments. -/
public theorem specialFormsRead (I : Interp) : SpecialFormsRead I := by
  refine ⟨fun ρ c a b => ?_, fun ρ σ u bs hn hv hr => ?_, fun ρ u bs h => ?_, fun ρ u bs h hv => ?_⟩
  · simp only [Term.denote, Head.piecewise]
    cases Term.holds I ρ c with
    | none => rfl
    | some v => cases v <;> rfl
  · have hl : Term.denoteList I ρ (bs.flatMap fun b => [.symbol b.1, b.2]) =
        some (bs.flatMap fun b => [ρ b.1, σ b.1]) := by
      clear hn hr
      induction bs with
      | nil => simp [Term.denoteList]
      | cons b bs ih =>
        simp [Term.denoteList, Term.denote, hv b (.head _), ih fun b hb => hv b (.tail _ hb)]
    rw [denote_substitute, hl, Option.bind_some]
    congr 1; funext y
    rcases bs with _ | ⟨b, bs⟩
    · exact (hr y (by simp)).symm
    · have hb := boundNames_eq (b :: bs) [] hn (by simp)
      have e : updated ρ ((b :: bs).flatMap fun b => [.symbol b.1, b.2]) =
          bindNames ρ ((b :: bs).map Prod.fst) := by
        funext vs; unfold updated substituteBoundNames?
        simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hb ⊢; rw [hb]
      rw [e, bindNames_eq]; split
      exacts [rfl, (hr y ‹_›).symm]
  · rw [denote_substitute, denoteList_none.2 h]; rfl
  · cases hl : Term.denoteList I ρ bs with
    | none => obtain ⟨t, ht, e⟩ := denoteList_none.1 hl; exact absurd e (hv t ht)
    | some vs => simp [denote_substitute, hl, updated, h]

end Kalyx.Proofs.Terms
