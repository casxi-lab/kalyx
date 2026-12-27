module

public import Kalyx.Statements.Terms.Constructors
public import Kalyx.Proofs.Terms.Basics
public import Kalyx.Proofs.Terms.Order
public import Kalyx.Proofs.Terms.Sums
public import Kalyx.Proofs.Terms.OpenFrom

/-!
# The bases of negative powers, and calls as atoms

Proves `CallsAreAtoms`, and `ConstructorsKeepNegativeBases` given `NegationReadsOpposite`. Every
stage of a sum, a product and a power keeps the open poles exactly and builds only numbers,
powers, products and sums over nodes of its operands (`OpenFrom`); a power of a canonical base
merges at most once. So each constructor returns exactly the open poles of its operands and the
reciprocals of the bases that a negative power introduces, and only calls of its operands. The
parts of the operands of a product and its rounds keep the open poles (`productParts_poles`,
`settleItems_poles`); the merging of products uses that, and the cases of a power
(`mkPower_cases`) are shared.
-/

namespace Kalyx.Proofs.Terms.Bases

open Kalyx.Spec.Terms Kalyx.Statements.Terms Kalyx.Proofs.Terms

/-! ## Open poles and `N` -/

/-- A term whose open poles are those of `ts` has their `N`. -/
private theorem negBases_of_poles {ts : List Term} {u : Term}
    (h : ∀ w, w ∈ Term.poles u ↔ w ∈ Term.polesList ts) (b : Term) :
    b ∈ u.negBases ↔ b ∈ Term.negBasesList ts := by
  rw [mem_negBases_poles, show b ∈ Term.negBasesList ts ↔ b ∈ (Term.product 1 ts).negBases from
    Iff.rfl, mem_negBases_poles]
  simp only [h, Term.poles]

/-- The core of a product of factors that come from `ts` comes from `ts`. -/
private theorem openFrom_productCore {ts fs : List Term} (h : ∀ f ∈ fs, OpenFrom ts f) :
    OpenFrom ts (productCore fs) := by
  unfold productCore; split
  exacts [h _ (by simp), (kept_openFrom ts).product.2 h]
/-- The witnesses of keepers that come from `ts` come from `ts`. -/
private theorem openFrom_witnesses {o : Orders} {ts ws : List Term} (h : ∀ w ∈ ws, OpenFrom ts w) :
    OpenFrom ts (zeroWitness o ws) ∧ OpenFrom ts (witnessCore o ws) := by
  have h' : ∀ f ∈ sortFactors o ws, OpenFrom ts f := fun f hf => h f (mem_sortFactors.1 hf)
  refine ⟨?_, witnessCore_eq o ws ▸ openFrom_productCore h'⟩
  unfold zeroWitness; split; exacts [(kept_openFrom ts).number 0, (kept_openFrom ts).product.2 h']
/-- The power 0 of a term comes from it. -/
private theorem openFrom_powerZero (o : Orders) (t : Term) : OpenFrom [t] (powerZero o t) := by
  have K := kept_openFrom [t]
  have h : ∀ w ∈ maxPoles o (Term.poles t), OpenFrom [t] (.power w 0) := fun w hw =>
    K.power.2 (K.pole (mem_maxPoles.1 hw).1 (.self (List.mem_singleton_self t)))
  unfold powerZero; split <;> rename_i heq
  · exact K.number 1
  · exact h _ (by simp [heq])
  · exact K.product.2 fun f hf => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hf; exact h w hw

/-- A scaled sum has the open poles of the sum, and comes from it. -/
private theorem scaleSum_poles (a c : ℚ) (ms : List (ℚ × Term)) :
    Term.poles (scaleSum a c ms) = Term.poles (.sum c ms) ∧ OpenFrom [.sum c ms] (scaleSum a c ms) := by
  have K := kept_openFrom [.sum c ms]
  refine ⟨by simp only [scaleSum, Term.poles, polesPairs_map], K.sum.2 fun m hm => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm; exact K.sum.1 (.self (List.mem_singleton_self _)) n hn

/-- The open poles of two lists of terms together. -/
@[simp] private theorem polesList_append (ts ts' : List Term) :
    Term.polesList (ts ++ ts') = Term.polesList ts ++ Term.polesList ts' := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.polesList, ih]

/-! ## Sums -/

/-- The monomials that a sum reads from its operands have their open poles, and come from them. -/
private theorem sumParts_poles : ∀ ts : List Term,
    (∀ b, b ∈ Term.polesPairs (sumParts ts).2 ↔ b ∈ Term.polesList ts) ∧
      ∀ m ∈ (sumParts ts).2, OpenFrom ts m.2
  | [] => by simp [sumParts, Term.polesPairs, Term.polesList]
  | t :: ts => by
    have h : (∀ b, b ∈ Term.polesPairs (sumParts [t]).2 ↔ b ∈ Term.poles t) ∧
        ∀ m ∈ (sumParts [t]).2, OpenFrom [t] m.2 := by
      have hs : OpenFrom [t] t := .self (List.mem_singleton_self t)
      cases t with
      | number q => simp [sumParts, Term.polesPairs, Term.poles]
      | sum c ms =>
        simp only [sumParts, List.append_nil]
        exact ⟨fun b => by simp [Term.poles], (kept_openFrom _).sum.1 hs⟩
      | product c fs =>
        simp only [sumParts, List.mem_singleton, forall_eq]
        exact ⟨fun b => by simp [Term.polesPairs, poles_productCore, Term.poles],
          openFrom_productCore ((kept_openFrom _).product.1 hs)⟩
      | _ => simp [sumParts, Term.polesPairs, hs]
    obtain ⟨ih1, ih2⟩ := sumParts_poles ts; rw [Sums.sumParts_cons]
    refine ⟨fun b => ?_, fun m hm => (List.mem_append.1 hm).elim (fun hm => (h.2 m hm).mono
      (by simp)) fun hm => (ih2 m hm).mono fun _ => List.mem_cons_of_mem _⟩
    rw [Term.polesList, List.mem_append, ← h.1, ← ih1]
    simp only [mem_polesPairs, List.mem_append, or_and_right, exists_or]

/-- Merging monomials keeps their cores, so their open poles. -/
private theorem mergeMonomials_poles (o : Orders) (ms : List (ℚ × Term)) :
    (∀ b, b ∈ Term.polesPairs (mergeMonomials o ms) ↔ b ∈ Term.polesPairs ms) ∧
      ∀ m ∈ mergeMonomials o ms, ∃ a ∈ ms, a.2 = m.2 := by
  have hj : ∀ x y z : ℚ × Term, (if x.2 = y.2 then some (x.1 + y.1, x.2) else none) = some z →
      x.2 = z.2 ∧ y.2 = z.2 := fun x y z h => by split at h <;> cases h; simp_all
  have hp := perm_sortBy (monomialCmp o) ms
  have hf : ∀ m ∈ mergeMonomials o ms, ∃ a ∈ ms, a.2 = m.2 := fun m hm =>
    let ⟨a, ha, e⟩ := mergeAdjacent_from _ Prod.snd hj _ m hm; ⟨a, hp.mem_iff.1 ha, e⟩
  refine ⟨fun b => ⟨fun hb => ?_, fun hb => ?_⟩, hf⟩ <;> obtain ⟨m, hm, hb⟩ := mem_polesPairs.1 hb
  · obtain ⟨a, ha, e⟩ := hf m hm; exact mem_polesPairs.2 ⟨a, ha, e ▸ hb⟩
  · obtain ⟨a, ha, e⟩ := mergeAdjacent_cover _ Prod.snd hj _ m (hp.mem_iff.2 hm)
    exact mem_polesPairs.2 ⟨a, ha, e ▸ hb⟩

/-- Cancellation builds its cores from those of the monomials. -/
private theorem cancelMonomials_openFrom {o : Orders} {ts : List Term} {ms : List (ℚ × Term)}
    (h : ∀ m ∈ ms, OpenFrom ts m.2) : ∀ m ∈ cancelMonomials o ms, OpenFrom ts m.2 := fun m hm => by
  rcases Sums.mem_cancelMonomials.1 hm with ⟨hm, -⟩ | ⟨-, rfl⟩
  · exact h m hm
  · refine (openFrom_witnesses fun w hw => ?_).2
    obtain ⟨n, hn, hw⟩ := mem_polesPairs.1 (mem_uncovered.1 (mem_maxPoles.1 hw).1).1
    exact (kept_openFrom ts).pole hw (h n (List.mem_filter.1 hn).1)

/-- The assembly of a sum keeps the open poles of its monomials, and comes from their cores. -/
private theorem assembleSum_poles (c : ℚ) (ms : List (ℚ × Term)) :
    (∀ b, b ∈ Term.poles (assembleSum c ms) ↔ b ∈ Term.polesPairs ms) ∧
      ∀ {ts : List Term}, (∀ m ∈ ms, OpenFrom ts m.2) → OpenFrom ts (assembleSum c ms) := by
  match ms with
  | [] => exact ⟨by simp [assembleSum, Term.poles, Term.polesPairs], fun {ts} _ => (kept_openFrom ts).number c⟩
  | [(a, t)] =>
    by_cases hc : c = 0 <;> by_cases ha : a = 1 <;>
      simp only [assembleSum, hc, ha, ite_true, ite_false, List.mem_singleton, forall_eq]
    · simp [Term.polesPairs]
    · refine ⟨fun b => ?_, fun {ts} h => (kept_openFrom ts).product.2 ?_⟩
      · cases t <;> simp [Term.coreFactors, Term.poles, Term.polesList, Term.polesPairs]
      · cases t with
        | product b fs => exact (kept_openFrom ts).product.1 h
        | _ => simpa [Term.coreFactors] using h
    all_goals exact ⟨by simp [Term.poles], fun {ts} h => (kept_openFrom ts).sum.2 (by simpa using h)⟩
  | _ :: _ :: _ =>
    exact ⟨fun b => by simp [assembleSum, Term.poles], fun {ts} h => (kept_openFrom ts).sum.2 h⟩

/-- A sum: the open poles of the result are those of the operands, and it comes from them. -/
public theorem mkSum_poles {o : Orders} {ts : List Term} {u : Term} (h : mkSum o ts = .value u) :
    (∀ b, b ∈ Term.poles u ↔ b ∈ Term.polesList ts) ∧ OpenFrom ts u := by
  unfold mkSum at h; split at h <;> cases h
  obtain ⟨hp1, hp2⟩ := sumParts_poles ts
  obtain ⟨hm1, hm2⟩ := mergeMonomials_poles o (sumParts ts).2
  obtain ⟨ha1, ha2⟩ := assembleSum_poles (sumParts ts).1 (cancelMonomials o (mergeMonomials o _))
  exact ⟨fun b => (ha1 b).trans ((polesPairs_cancelMonomials o _).trans ((hm1 b).trans (hp1 b))),
    ha2 (cancelMonomials_openFrom fun m hm => let ⟨a, ha, e⟩ := hm2 m hm; e ▸ hp2 a ha)⟩
/-- A sum: `N` of the result is `N` of the operands, and its nodes are built or of an operand. -/
public theorem mkSum_bases {o : Orders} {ts : List Term} {u : Term} (h : mkSum o ts = .value u) :
    (∀ b, b ∈ u.negBases ↔ b ∈ Term.negBasesList ts) ∧ NodesFrom ts u :=
  ⟨negBases_of_poles (mkSum_poles h).1, (mkSum_poles h).2.nodesFrom⟩

/-! ## Products -/

/-- Parts `p` stand for `ts`: the same open poles, exponents other than 0, terms built from `ts`. -/
private def PartsOf (ts : List Term) (p : ProductParts) : Prop :=
  (∀ b, b ∈ Term.polesList (partsTerms p) ↔ b ∈ Term.polesList ts) ∧
    (∀ x ∈ p.items, x.2 ≠ 0) ∧ ∀ s ∈ partsTerms p, OpenFrom ts s

/-- Parts of `ts` stand for `ts'` when `ts` has the open poles of `ts'` and is built from it. -/
private theorem partsOf_trans {ts ts' : List Term} {p : ProductParts} (h : PartsOf ts p)
    (hN : ∀ b, b ∈ Term.polesList ts ↔ b ∈ Term.polesList ts')
    (hn : ∀ t ∈ ts, OpenFrom ts' t) : PartsOf ts' p :=
  ⟨fun b => (h.1 b).trans (hN b), h.2.1, fun s hs => (h.2.2 s hs).trans hn⟩

/-- One item `(X, q)` stands for `t` when its power has the poles of `t` and `X` comes from `t`. -/
private theorem partsOf_item {t X : Term} {q : ℤ} (c : ℚ) (hq : q ≠ 0)
    (hN : ∀ x, x ∈ Term.poles (.power X q) ↔ x ∈ Term.poles t) (hn : OpenFrom [t] X) :
    PartsOf [t] ⟨c, [(X, q)], []⟩ :=
  ⟨fun x => by simpa [partsTerms, Term.polesList] using hN x, by simpa,
    by simpa [partsTerms] using (kept_openFrom _).power.2 hn⟩

/-- Parts made of `base` and of parts `view r` for `g x` (`f x = r`) stand for `base`, `g x`. -/
private theorem partsOf_union {γ δ : Type} {f : γ → Result δ} {g : γ → Term}
    {view : δ → ProductParts} {xs : List γ} {rs : List δ} (hm : xs.mapM f = .value rs)
    (hf : ∀ x ∈ xs, ∀ r, f x = .value r → PartsOf [g x] (view r)) {base : List Term}
    {p : ProductParts} (hs : ∀ s, s ∈ partsTerms p ↔ s ∈ base ∨ ∃ r ∈ rs, s ∈ partsTerms (view r))
    (hi : ∀ y ∈ p.items, ∃ r ∈ rs, y ∈ (view r).items) : PartsOf (base ++ xs.map g) p := by
  obtain ⟨hl, hr⟩ := mapM_mem hm
  have hv : ∀ r ∈ rs, ∃ x ∈ xs, PartsOf [g x] (view r) := fun r hr' =>
    let ⟨x, hx, h⟩ := hr r hr'; ⟨x, hx, hf x hx r h⟩
  refine ⟨fun b => ?_, fun y hy => ?_, fun s hs' => ?_⟩
  · simp only [mem_polesList, hs, List.mem_append, List.mem_map, or_and_right, exists_or]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨s, ⟨r, hr', hs⟩, hb⟩
      obtain ⟨x, hx, hP⟩ := hv r hr'
      obtain ⟨t, ht, hb⟩ := mem_polesList.1 ((hP.1 b).1 (mem_polesList.2 ⟨s, hs, hb⟩))
      exact ⟨t, ⟨x, hx, (List.mem_singleton.1 ht).symm⟩, hb⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hb⟩
      obtain ⟨r, hr', hfx⟩ := hl x hx
      obtain ⟨s, hs, hb⟩ := mem_polesList.1
        (((hf x hx r hfx).1 b).2 (mem_polesList.2 ⟨_, List.mem_singleton_self _, hb⟩))
      exact ⟨s, ⟨r, hr', hs⟩, hb⟩
  · obtain ⟨r, hr', hy⟩ := hi y hy
    exact (hv r hr').choose_spec.2.2.1 y hy
  · rcases (hs s).1 hs' with hs' | ⟨r, hr', hs'⟩
    · exact .self (List.mem_append_left _ hs')
    · obtain ⟨x, hx, hP⟩ := hv r hr'
      exact (hP.2.2 s hs').mono fun t ht =>
        List.mem_append_right _ (List.mem_map.2 ⟨x, hx, (List.mem_singleton.1 ht).symm⟩)

/-- The parts of a power `t ^ q`, `q ≥ 1`, of an item stand for `t`. -/
private theorem itemParts_partsOf {me : ℕ} {q : ℤ} (hq : 1 ≤ q) {t : Term} {p : ProductParts}
    (h : itemParts me q t = .value p) : PartsOf [t] p := by
  have hs : OpenFrom [t] t := .self (List.mem_singleton_self t)
  have hpos : ∀ b : Term, Term.poles (.power b q) = Term.poles b := fun b =>
    poles_power_nonneg (by omega)
  cases t with
  | sum c ms =>
    simp only [itemParts, Result.value.injEq] at h; subst h
    exact partsOf_item _ (by omega) (fun x => by simp [hpos, primitivePart, (scaleSum_poles _ c ms).1])
      (scaleSum_poles _ c ms).2
  | power b j =>
    simp only [itemParts] at h; split at h
    · simp only [Result.value.injEq] at h; subst h
      exact ⟨by simp [partsTerms, Term.polesList], by simp, by simp [partsTerms, hs]⟩
    · unfold checkExponent at h; split at h; · cases h
      simp only [Result.value.injEq] at h; subst h
      refine partsOf_item _ (by simp_all; omega) (fun x => ?_) ((kept_openFrom _).power.1 hs)
      simp only [Term.poles, show j * q < 0 ↔ j < 0 from ⟨fun h => by nlinarith, fun h => by nlinarith⟩]
  | _ =>
    simp only [itemParts, Result.value.injEq] at h; subst h
    exact partsOf_item _ (by omega) (fun x => by rw [hpos]) hs

/-- The parts of a power `t ^ q`, `q ≥ 1`, of a term stand for `t`. -/
private theorem factorParts_partsOf {me : ℕ} {q : ℤ} (hq : 1 ≤ q) {t : Term} {p : ProductParts}
    (h : factorParts me q t = .value p) : PartsOf [t] p := by
  cases t with
  | number r =>
    simp only [factorParts, Result.value.injEq] at h; subst h
    exact ⟨by simp [partsTerms, Term.polesList, Term.poles], by simp, by simp [partsTerms]⟩
  | product c fs =>
    obtain ⟨ps, hps, h⟩ := bind_eq_value.1 h; simp only [pure_value, Result.value.injEq] at h; subst h
    have := partsOf_union (base := []) (g := id) (view := id)
      (p := ps.foldl ProductParts.append ⟨c ^ q, [], []⟩) hps (fun x _ r h => itemParts_partsOf hq h)
      (fun s => by rw [mem_partsTerms_foldl]; simp [partsTerms])
      (fun y hy => by simpa using (mem_items_foldl ps _).1 hy)
    exact partsOf_trans (by simpa using this) (fun b => by simp [Term.polesList, Term.poles])
      ((kept_openFrom _).product.1 (.self (List.mem_singleton_self _)))
  | _ => exact itemParts_partsOf hq (by simpa [factorParts] using h)

/-- The parts of the operands of a product stand for them. -/
private theorem productParts_partsOf {me : ℕ} {ts : List Term} {p : ProductParts}
    (h : productParts me ts = .value p) : PartsOf ts p := by
  obtain ⟨ps, hps, h⟩ := bind_eq_value.1 h; simp only [pure_value, Result.value.injEq] at h; subst h
  simpa using partsOf_union (base := []) (g := id) (view := id)
    (p := ps.foldl ProductParts.append ProductParts.unit) hps
    (fun x _ r h => factorParts_partsOf le_rfl h)
    (fun s => by rw [mem_partsTerms_foldl]; simp [partsTerms, ProductParts.unit])
    (fun y hy => by simpa [ProductParts.unit] using (mem_items_foldl ps _).1 hy)

/-- The parts of the operands of a product: exponents other than 0, and their open poles. -/
public theorem productParts_poles {me : ℕ} {ts : List Term} {p : ProductParts}
    (h : productParts me ts = .value p) : (∀ x ∈ p.items, x.2 ≠ 0) ∧
      ∀ b, b ∈ Term.polesList (partsTerms p) ↔ b ∈ Term.polesList ts :=
  ⟨(productParts_partsOf h).2.1, (productParts_partsOf h).1⟩

/-- Merging keeps the open poles of the powers, and the bases; exponents 0 only over constants. -/
private theorem mergeItems_poles (o : Orders) (items : List (Term × ℤ))
    (hn : ∀ x ∈ items, x.2 ≠ 0) :
    (∀ b, b ∈ Term.polesList ((mergeItems o items).map fun y => Term.power y.1 y.2) ↔
      b ∈ Term.polesList (items.map fun y => Term.power y.1 y.2)) ∧
    ∀ y ∈ mergeItems o items, (y.2 ≠ 0 ∨ y.1.isConstant = true) ∧ ∃ x ∈ items, x.1 = y.1 := by
  have hj : ∀ x y z : Term × ℤ,
      (if Key.of x.1 x.2 = Key.of y.1 y.2 then some (x.1, x.2 + y.2) else none) = some z →
        Key.of x.1 x.2 = Key.of z.1 z.2 ∧ Key.of y.1 y.2 = Key.of z.1 z.2 := fun x y z h => by
    split at h <;> cases h; rename_i e; exact ⟨(key_add e).symm, e.symm.trans (key_add e).symm⟩
  have hp := perm_sortBy (fun x y : Term × ℤ => Key.cmp o (Key.of x.1 x.2) (Key.of y.1 y.2)) items
  have hf := mergeAdjacent_from _ (fun x : Term × ℤ => Key.of x.1 x.2) hj
  have hc := mergeAdjacent_cover _ (fun x : Term × ℤ => Key.of x.1 x.2) hj
  unfold mergeItems
  refine ⟨fun b => ?_, fun y hy => ⟨mergeAdjacent_forall _
    (fun y : Term × ℤ => y.2 ≠ 0 ∨ y.1.isConstant = true) ?_ _
    (fun a ha => .inl (hn a (hp.mem_iff.1 ha))) y hy,
    let ⟨x, hx, e⟩ := hf _ y hy; ⟨x, hp.mem_iff.1 hx, congrArg Key.base e⟩⟩⟩
  · simp only [mem_polesList, List.mem_map]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hb⟩
      obtain ⟨x, hx, e⟩ := hf _ y hy
      exact ⟨_, ⟨x, hp.mem_iff.1 hx, rfl⟩, poles_power_key e ▸ hb⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hb⟩
      obtain ⟨y, hy, e⟩ := hc _ x (hp.mem_iff.2 hx)
      exact ⟨_, ⟨y, hy, rfl⟩, poles_power_key e ▸ hb⟩
  · intro x y z hz hx hy
    split at hz <;> cases hz
    rename_i e
    simp only [Key.of, Key.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    cases hb : x.1.isConstant
    · rw [e1] at hb; simp_all; omega
    · exact .inr rfl

/-- The parts that the reduction of an item returns, all together, stand for its power. -/
private theorem reduceItem_partsOf {me : ℕ} {x : Term × ℤ} {r : ProductParts × List (Term × ℤ)}
    (hx : x.2 ≠ 0 ∨ x.1.isConstant = true) (h : reduceItem me x = .value r) :
    PartsOf [Term.power x.1 x.2] ⟨r.1.coefficient, r.1.items ++ r.2, r.1.ones⟩ := by
  obtain ⟨b, k⟩ := x
  have hb : OpenFrom [Term.power b k] b :=
    (kept_openFrom _).power.1 (.self (List.mem_singleton_self _))
  have one : k ≠ 0 → PartsOf [Term.power b k] ⟨1, [(b, k)] ++ [], []⟩ := fun hk => by
    simpa using partsOf_item 1 hk (fun x => Iff.rfl) hb
  simp only [reduceItem, checkExponent] at h; split at h; · cases h
  split at h
  · cases h; rename_i hk
    have hc : b.isConstant = true := hx.resolve_left (by simpa using hk)
    refine ⟨fun _ => ?_, by simp [ProductParts.unit], by simp [partsTerms, ProductParts.unit]⟩
    cases b <;> simp_all [partsTerms, ProductParts.unit, Term.polesList, Term.poles,
      Term.isConstant]
  rename_i hk; split at h
  · cases h; rename_i hi; subst hi
    refine ⟨fun x => ?_, fun y hy => ?_, fun s hs' => ?_⟩
    · split_ifs <;> simp [partsTerms, Term.polesList, Term.poles, Term.imaginaryUnit,
        Term.isConstant]
    · split_ifs at hy <;> simp_all
    · split_ifs at hs' <;> simp_all [partsTerms] <;> exact (kept_openFrom _).power.2 hb
  cases hr : rootOf b with
  | none => simp only [hr, Result.value.injEq] at h; subst h; exact one hk
  | some un =>
    obtain ⟨u, n⟩ := un
    have hn := (rootOf_some hr).1
    have hu := (kept_openFrom _).radicand hr hb
    have hN : ∀ x, x ∈ Term.poles b ↔ x ∈ Term.poles u := fun x => poles_root hr
    simp only [hr] at h
    split at h
    · rename_i hnk
      obtain ⟨p, hp, h⟩ := bind_eq_value.1 h
      simp only [pure_value, Result.value.injEq] at h; subst h
      obtain ⟨hP1, hP2, hP3⟩ := factorParts_partsOf (Int.le_ediv_of_mul_le (by omega)
        (by simpa using hnk)) hp
      have hkn : 0 ≤ k % n := Int.emod_nonneg _ (by omega)
      have gen : ∀ L : List (Term × ℤ), (∀ y ∈ L, y.1 = b ∧ 0 < y.2) →
          PartsOf [Term.power b k] ⟨p.coefficient, L ++ p.items, p.ones⟩ := fun L hL => by
        have e : partsTerms ⟨p.coefficient, L ++ p.items, p.ones⟩ =
            L.map (fun y => Term.power y.1 y.2) ++ partsTerms p := by simp [partsTerms]
        refine ⟨fun x => ?_, fun y hy => ?_, fun s hs' => ?_⟩
        · rw [e, polesList_append, List.mem_append, hP1]
          simp only [Term.polesList, List.append_nil, poles_power_nonneg (show 0 ≤ k by omega),
            ← hN]
          refine ⟨fun h => h.elim (fun h => ?_) id, .inr⟩
          obtain ⟨t, ht, hx⟩ := mem_polesList.1 h
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
          rwa [(hL y hy).1, poles_power_nonneg (hL y hy).2.le] at hx
        · exact (List.mem_append.1 hy).elim (fun hy => (hL y hy).2.ne') (hP2 y)
        · rw [e] at hs'
          rcases List.mem_append.1 hs' with hs' | hs'
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs'; rw [(hL y hy).1]; exact (kept_openFrom _).power.2 hb
          · exact (hP3 s hs').trans (by simpa using hu)
      split_ifs
      · exact gen [] (by simp)
      · exact gen [(b, k % n)] (by simp; omega)
    · simp only [Result.value.injEq] at h; subst h; exact one hk

/-- A round of merging and reduction: its next state stands for the parts before it. -/
private theorem round_partsOf {o : Orders} {me : ℕ} {p : ProductParts}
    {rs : List (ProductParts × List (Term × ℤ))} (hn : ∀ x ∈ p.items, x.2 ≠ 0)
    (hrs : (mergeItems o p.items).mapM (reduceItem me) = .value rs) :
    PartsOf (partsTerms p) ⟨p.coefficient * (rs.map fun r => r.1.coefficient).prod,
      (rs.map fun r => r.1.items).flatten ++ (rs.map Prod.snd).flatten,
      p.ones ++ (rs.map fun r => r.1.ones).flatten⟩ := by
  obtain ⟨hm1, hm2⟩ := mergeItems_poles o p.items hn
  refine partsOf_trans (partsOf_union (g := fun x : Term × ℤ => Term.power x.1 x.2)
    (base := p.ones) (view := fun r : ProductParts × List (Term × ℤ) =>
      ⟨r.1.coefficient, r.1.items ++ r.2, r.1.ones⟩)
    hrs (fun x hx r h => reduceItem_partsOf (hm2 x hx).1 h) (fun s => ?_) (fun y hy => ?_))
    (fun b => ?_) (fun t ht => ?_)
  · simp only [partsTerms, List.mem_append, List.mem_map, List.mem_flatten]; aesop
  · simp only [List.mem_append, List.mem_flatten, List.mem_map] at hy; aesop
  · simp only [partsTerms, polesList_append, List.mem_append, hm1, or_comm]
  · rcases List.mem_append.1 ht with ht | ht
    · exact .self (List.mem_append_right _ ht)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      obtain ⟨x, hx, e⟩ := (hm2 y hy).2
      have K := kept_openFrom (p.items.map (fun x => Term.power x.1 x.2) ++ p.ones)
      exact K.power.2 (e ▸ K.power.1 (.self (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩))))

/-- The rounds of merging and reduction keep the open poles of the parts, and come from them. -/
private theorem settleItems_partsOf {o : Orders} {me : ℕ} : ∀ (fuel : ℕ) (p p' : ProductParts),
    settleItems o me fuel p = .value p' → (∀ x ∈ p.items, x.2 ≠ 0) → PartsOf (partsTerms p) p'
  | 0, _, _, h, _ => by simp [settleItems] at h
  | fuel + 1, p, p', h, hn => by
    rw [settleItems] at h; obtain ⟨rs, hrs, h⟩ := bind_eq_value.1 h
    have hR := round_partsOf hn hrs
    have hfold := foldl_append (rs.map Prod.fst) ⟨p.coefficient, [], p.ones⟩; rw [List.foldl_map] at hfold
    simp only [hfold, List.nil_append, List.map_map, Function.comp_def] at h
    split at h
    · simp only [pure_value, Result.value.injEq] at h; subst h
      simpa [List.isEmpty_iff.1 ‹_›] using hR
    · exact partsOf_trans (settleItems_partsOf fuel _ _ h hR.2.1) hR.1 hR.2.2

/-- The rounds keep the open poles of the terms of parts whose exponents are not 0. -/
public theorem settleItems_poles {o : Orders} {me fuel : ℕ} {p p' : ProductParts}
    (h : settleItems o me fuel p = .value p') (hn : ∀ x ∈ p.items, x.2 ≠ 0) (b : Term) :
    b ∈ Term.polesList (partsTerms p') ↔ b ∈ Term.polesList (partsTerms p) :=
  (settleItems_partsOf fuel p p' h hn).1 b

/-- The assembly of a product keeps the open poles of its factors, and comes from them. -/
private theorem assembleProduct_poles (c : ℚ) (fs : List Term) :
    (∀ b, b ∈ Term.poles (assembleProduct c fs) ↔ b ∈ Term.polesList fs) ∧
      ∀ {ts : List Term}, (∀ f ∈ fs, OpenFrom ts f) → OpenFrom ts (assembleProduct c fs) := by
  match fs with
  | [] => exact ⟨by simp [assembleProduct, Term.poles, Term.polesList], fun {ts} _ => (kept_openFrom ts).number c⟩
  | [f] =>
    by_cases h1 : c = 1
    · simp only [assembleProduct, h1, ite_true]
      exact ⟨by simp [Term.polesList], fun h => h f (by simp)⟩
    cases f with
    | sum a ms =>
      simp only [assembleProduct, h1, ite_false]
      exact ⟨by simp [Term.polesList, (scaleSum_poles _ _ _).1],
        fun h => (scaleSum_poles c a ms).2.trans h⟩
    | _ => simp only [assembleProduct, h1, ite_false]
           exact ⟨by simp [Term.poles], fun {ts} h => (kept_openFrom ts).product.2 h⟩
  | _ :: _ :: _ =>
    exact ⟨fun b => by simp [assembleProduct, Term.poles], fun {ts} h => (kept_openFrom ts).product.2 h⟩

/-- The product of parts whose exponents are not 0 has their open poles, and comes from their terms. -/
public theorem buildProduct_poles {o : Orders} {me : ℕ} {p : ProductParts} {u : Term}
    (hp : ∀ x ∈ p.items, x.2 ≠ 0) (h : buildProduct o me p = .value u) :
    (∀ b, b ∈ Term.poles u ↔ b ∈ Term.polesList (partsTerms p)) ∧ OpenFrom (partsTerms p) u := by
  unfold buildProduct at h; obtain ⟨p', hs, h⟩ := bind_eq_value.1 h
  obtain ⟨hN, -, hn⟩ := settleItems_partsOf _ p p' hs hp
  generalize hF : p'.items.map itemFactor = F at h
  have hFn : ∀ f ∈ F ++ p'.ones, OpenFrom (partsTerms p') f := fun f hf => by
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hF ▸ hf)
      have hx' : OpenFrom (partsTerms p') (.power x.1 x.2) :=
        .self (List.mem_append_left _ (List.mem_map_of_mem hx))
      unfold itemFactor; split; exacts [(kept_openFrom _).power.1 hx', hx']
    · exact .self (List.mem_append_right _ hf)
  suffices H : (∀ b, b ∈ Term.poles u ↔ b ∈ Term.polesList (F ++ p'.ones)) ∧
      OpenFrom (F ++ p'.ones) u by
    refine ⟨fun b => ((H.1 b).trans ?_).trans (hN b), (H.2.trans hFn).trans hn⟩
    have e : ∀ x : Term × ℤ, Term.poles (itemFactor x) = Term.poles (.power x.1 x.2) := fun x => by
      unfold itemFactor; split <;> simp_all [poles_power_nonneg zero_le_one]
    subst hF; simp [partsTerms, mem_polesList, e]
  have hBn : ∀ b ∈ Term.polesList (F ++ p'.ones), OpenFrom (F ++ p'.ones) b := fun b hb => by
    obtain ⟨f, hf, hb⟩ := mem_polesList.1 hb; exact (kept_openFrom _).pole hb (.self hf)
  split at h <;> simp only [pure_value, Result.value.injEq] at h <;> subst h
  · refine ⟨fun x => ?_, (openFrom_witnesses fun b hb => hBn b (mem_maxPoles.1 hb).1).1⟩
    rw [poles_zeroWitness, polesList_maxPoles o fun _ => polesList_isKeeper]
    exact polesList_poles (t := .product 1 (F ++ p'.ones))
  · have hp := perm_sortBy (fun f g => Key.cmp o f.key g.key)
      (F ++ (maxPoles o (uncovered (Term.polesList p'.ones) (Term.polesList F))).map Term.oneOf)
    refine ⟨fun x => ?_, (assembleProduct_poles _ _).2 fun f hf => ?_⟩
    · rw [(assembleProduct_poles _ _).1]; simp only [mem_polesList, mem_sortFactors]
      rw [← mem_polesList, ← mem_polesList, polesList_append, polesList_append, List.mem_append,
        List.mem_append, polesList_ones]
      exact polesList_uncovered o (t := .product 1 p'.ones)
    · rcases List.mem_append.1 (hp.mem_iff.1 hf) with hf | hf
      · exact .self (List.mem_append_left _ hf)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact (kept_openFrom _).power.2 (hBn b (by simpa using .inr (mem_uncovered.1 (mem_maxPoles.1 hb).1).1))

/-- A product: the open poles of the result are those of the operands, and it comes from them. -/
public theorem mkProduct_poles {o : Orders} {me : ℕ} {ts : List Term} {u : Term}
    (h : mkProduct o me ts = .value u) :
    (∀ b, b ∈ Term.poles u ↔ b ∈ Term.polesList ts) ∧ OpenFrom ts u := by
  unfold mkProduct at h; split at h; · cases h
  obtain ⟨p, hp, h⟩ := bind_eq_value.1 h
  obtain ⟨hN, hi, hn⟩ := productParts_partsOf hp
  obtain ⟨h1, h2⟩ := buildProduct_poles hi h
  exact ⟨fun b => (h1 b).trans (hN b), h2.trans hn⟩
/-- A product: `N` of the result is `N` of the operands; its nodes are built or of an operand. -/
public theorem mkProduct_bases {o : Orders} {me : ℕ} {ts : List Term} {u : Term}
    (h : mkProduct o me ts = .value u) :
    (∀ b, b ∈ u.negBases ↔ b ∈ Term.negBasesList ts) ∧ NodesFrom ts u :=
  ⟨negBases_of_poles (mkProduct_poles h).1, (mkProduct_poles h).2.nodesFrom⟩

/-! ## Powers -/

/-- `f ^ k` merges at most once: it has the open poles of `f` and the reciprocals of the bases
that it introduces, and comes from `f`. -/
public theorem mergedPower_poles {o : Orders} {me : ℕ} {f u : Term} {k : ℤ}
    (hf : f.factorOk = true) (hc : ∀ c i, f = .power c i → canonicalPower c i = true)
    (h : mergedPower o me f k = .value u) :
    (∀ x, x ∈ Term.poles u ↔ x ∈ Term.poles f ∨
      (k < 0 ∧ ∃ c ∈ f.introducedBase, x = c.reciprocal)) ∧ OpenFrom [f] u := by
  obtain ⟨⟨c, j⟩, hm, h⟩ := bind_eq_value.1 h
  have hs : (∀ x, x ∈ Term.poles u ↔ x ∈ Term.poles (.power c j)) ∧ OpenFrom [c] u := by
    dsimp only at h
    split at h
    · cases h; subst j; exact ⟨fun x => by rw [poles_power_nonneg zero_le_one], .self (by simp)⟩
    split at h
    · cases h; subst j; exact ⟨fun x => by rw [poles_power_nonneg le_rfl, poles_powerZero],
        openFrom_powerZero o c⟩
    · obtain ⟨hN, hn⟩ := buildProduct_poles (by simpa using ‹¬j = 0›) h
      exact ⟨fun x => by simpa [partsTerms, Term.polesList] using hN x,
        hn.trans (by simpa [partsTerms] using (kept_openFrom [c]).power.2 (.self (List.mem_singleton_self c)))⟩
  have hmc : (c = f ∧ j = k ∧ ∀ c' i, f = .power c' i → i < 0 ∧ k ≤ 0) ∨
      ∃ i, f = .power c i ∧ (0 ≤ i ∨ 0 < k) ∧ j = i * k := by
    cases f with
    | power c' i =>
      rw [mergePowers] at hm
      split at hm
      · rename_i hmi
        rw [mergeCondition_iff] at hmi
        unfold checkExponent at hm; split at hm; · cases hm
        suffices e : c = c' ∧ j = i * k from .inr ⟨i, e.1 ▸ rfl, hmi, e.2⟩
        cases c' with
        | power d l =>
          have hl := hc _ _ rfl
          simp only [canonicalPower, Bool.and_eq_true, Bool.not_eq_true'] at hl
          have hl := hl.1.2
          rw [← Bool.not_eq_true, mergeCondition_iff] at hl
          have : i * k ≤ 0 := by
            rcases (show i = 0 ∨ i < 0 ∧ 0 < k by omega) with h | ⟨h1, h2⟩
            exacts [by simp [h], by nlinarith]
          rw [mergePowers, show mergeCondition l (i * k) = false by
            rw [← Bool.not_eq_true, mergeCondition_iff]; omega] at hm
          simpa [eq_comm] using hm
        | _ =>
          simp only [mergePowers, Result.value.injEq, Prod.mk.injEq] at hm; exact ⟨hm.1.symm, hm.2.symm⟩
      · simp only [Result.value.injEq, Prod.mk.injEq] at hm
        refine .inl ⟨hm.1.symm, hm.2.symm, fun _ _ he => ?_⟩
        cases he; have := ‹¬mergeCondition i k = true›; rw [mergeCondition_iff] at this; omega
    | _ =>
      simp only [mergePowers, Result.value.injEq, Prod.mk.injEq] at hm
      exact .inl ⟨hm.1.symm, hm.2.symm, fun _ _ he => by cases he⟩
  rcases hmc with ⟨rfl, rfl, hn⟩ | ⟨i, rfl, hmc, rfl⟩
  · refine ⟨fun x => (hs.1 x).trans ?_, hs.2⟩
    rw [mem_poles_power]
    cases c with
    | sum c ms =>
      have : primitivePart c ms = .sum c ms := by
        simp [Term.factorOk] at hf; simp [primitivePart, scaleSum, hf]
      simp [Term.introducedBase, this, Term.isConstant, or_comm]
    | power d i => simp [Term.introducedBase, (hn d i rfl).1, Term.isConstant, or_comm]
    | _ => simp_all [Term.introducedBase, Term.factorOk, Term.isConstant, or_comm]
  · refine ⟨fun x => (hs.1 x).trans ?_, hs.2.trans fun t ht => by
      rw [List.mem_singleton.1 ht]
      exact (kept_openFrom _).power.1 (.self (List.mem_singleton_self _))⟩
    rw [mem_poles_power, mem_poles_power]
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hik : i * k < 0 := mul_neg_of_neg_of_pos hi (by omega)
      have hk : ¬k < 0 := by omega
      simp [Term.introducedBase, hi, hik, hk]
    · simp [Term.introducedBase]
    · have hik : i * k < 0 ↔ k < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      simp [Term.introducedBase, hik, hi.ne', not_lt.2 hi.le]
      tauto

/-- A power that is a value: an exponent within the bound, a base that is a value, and a power
of a number, the exponent 1, the exponent 0, or else distributed. -/
public theorem mkPower_cases {o : Orders} {me : ℕ} {b u : Term} {k : ℤ}
    (h : mkPower o me b k = .value u) :
    ¬exponentBound me < k.natAbs ∧ b.isCondition = false ∧
      ((∃ r q, b = .number r ∧ u = .number q ∧
          Result.ofOutcome (Kalyx.Spec.Fields.ratPowOp r k) = .value q) ∨
        (k = 1 ∧ u = b) ∨ (k = 0 ∧ u = powerZero o b) ∨
        k ≠ 1 ∧ k ≠ 0 ∧ (∀ r, b ≠ .number r) ∧ distributedPower o me b k = .value u) := by
  unfold mkPower checkExponent at h
  split at h; · cases h
  split at h; · cases h
  rename_i hk hc
  refine ⟨hk, by simpa using hc, ?_⟩
  cases b with
  | number r => obtain ⟨q, hq, rfl⟩ := map_eq_value.1 h; exact .inl ⟨r, q, rfl, rfl, hq⟩
  | _ =>
    simp only at h
    split at h; · cases h; exact .inr (.inl ⟨by assumption, rfl⟩)
    split at h; · cases h; exact .inr (.inr (.inl ⟨by assumption, rfl⟩))
    exact .inr (.inr (.inr ⟨by assumption, by assumption, nofun, h⟩))

/-- A power of a canonical base: the open poles of the base and, for a negative exponent, the
reciprocals of the bases that the power introduces, are those of the result; it comes from the base. -/
public theorem mkPower_poles {o : Orders} {me : ℕ} {R : RegistryRules} {b u : Term} {k : ℤ}
    (hb : Term.Canonical o me R b) (h : mkPower o me b k = .value u) :
    (∀ x, x ∈ Term.poles u ↔ x ∈ Term.poles b ∨
      (k < 0 ∧ ∃ c ∈ b.introducedBases, x = c.reciprocal)) ∧ OpenFrom [b] u := by
  have hnode : ∀ x ∈ b.nodes, x.nodeOk o me R = true := List.all_eq_true.1 hb.1
  have hpw : ∀ c i, b = .power c i → canonicalPower c i = true := fun c i he => by
    subst he; simpa [Term.nodeOk] using hnode _ (mem_nodes_self _)
  rcases mkPower_cases h with ⟨-, hc, ⟨r, q, rfl, rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h0, hq, h⟩⟩
  · exact ⟨fun x => by simp [Term.poles, Term.introducedBases, Term.introducedBase],
      (kept_openFrom _).number q⟩
  · exact ⟨fun x => by simp, .self (List.mem_singleton_self _)⟩
  · exact ⟨fun x => by simp [poles_powerZero], openFrom_powerZero o b⟩
  have hself : OpenFrom [b] b := .self (List.mem_singleton_self _)
  cases b with
  | product c fs =>
    simp only [distributedPower] at h
    obtain ⟨ck, -, h⟩ := bind_eq_value.1 h
    obtain ⟨rs, hrs, h⟩ := bind_eq_value.1 h
    obtain ⟨hN, hn⟩ := mkProduct_poles h
    obtain ⟨hl, hr⟩ := mapM_mem hrs
    have hcp : canonicalProduct o c fs = true := by simpa [Term.nodeOk] using hnode _ (mem_nodes_self _)
    simp only [canonicalProduct, Bool.and_eq_true, List.all_eq_true] at hcp
    have hfr := fun f hf r => mergedPower_poles (o := o) (me := me) (u := r) (k := k)
      (hcp.1.1.1 f hf) fun c i he => by
        subst he
        simpa [Term.nodeOk] using hnode _ (nodes_trans (mem_nodes_factor hf) (mem_nodes_self _))
    refine ⟨fun x => ?_, hn.trans fun t ht => ?_⟩
    · simp only [hN, Term.polesList, Term.poles, List.nil_append, Term.introducedBases,
        List.mem_flatMap, mem_polesList]
      constructor
      · rintro ⟨r, hr', hx⟩
        obtain ⟨f, hf, hfr'⟩ := hr r hr'
        rcases ((hfr f hf r hfr').1 x).1 hx with hx | ⟨hk, c, hc, hx⟩
        exacts [.inl ⟨f, hf, hx⟩, .inr ⟨hk, c, ⟨f, hf, hc⟩, hx⟩]
      · rintro (⟨f, hf, hx⟩ | ⟨hk, c, ⟨f, hf, hc⟩, hx⟩) <;> obtain ⟨r, hr', hfr'⟩ := hl f hf
        exacts [⟨r, hr', ((hfr f hf r hfr').1 x).2 (.inl hx)⟩,
          ⟨r, hr', ((hfr f hf r hfr').1 x).2 (.inr ⟨hk, c, hc, hx⟩)⟩]
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact (kept_openFrom _).number _
      obtain ⟨f, hf, hfr'⟩ := hr t ht
      exact (hfr f hf t hfr').2.trans (by simpa using (kept_openFrom _).product.1 hself f hf)
  | sum c ms =>
    simp only [distributedPower] at h
    obtain ⟨ck, -, h⟩ := bind_eq_value.1 h
    obtain ⟨hN, hn⟩ := buildProduct_poles (by simpa using h0) h
    refine ⟨fun x => ?_, hn.trans (by
      simpa [partsTerms, primitivePart] using (kept_openFrom _).power.2 (scaleSum_poles _ c ms).2)⟩
    have hpc : (scaleSum (sumContent c ms)⁻¹ c ms).isConstant = false := rfl
    simp [hN, partsTerms, Term.polesList, mem_poles_power, primitivePart, hpc,
      (scaleSum_poles _ c ms).1, Term.introducedBases, Term.introducedBase, or_comm]
  | number r => exact absurd rfl (hq r)
  | condition => simp [Term.isCondition] at hc
  | _ =>
    simp only [distributedPower] at h
    simpa [Term.introducedBases] using mergedPower_poles (by simp [Term.factorOk]) hpw h
/-- A power with an exponent of at least 0: `N` of the result is `N` of the base, and its nodes are
built or of the base. -/
public theorem mkPower_bases {o : Orders} {me : ℕ} {R : RegistryRules} {b u : Term} {k : ℤ}
    (hb : Term.Canonical o me R b) (hk : 0 ≤ k) (h : mkPower o me b k = .value u) :
    (∀ x, x ∈ u.negBases ↔ x ∈ b.negBases) ∧ NodesFrom [b] u := by
  obtain ⟨h1, h2⟩ := mkPower_poles hb h
  exact ⟨fun x => by rw [mem_negBases_poles, mem_negBases_poles]; simp [h1, not_lt.2 hk], h2.nodesFrom⟩

/-! ## Negations, differences and quotients -/

/-- A negation: the open poles of the result are those of the operand, and it comes from it. -/
public theorem mkNegate_poles {o : Orders} {me : ℕ} {t u : Term}
    (h : mkNegate o me t = .value u) :
    (∀ b, b ∈ Term.poles u ↔ b ∈ Term.poles t) ∧ OpenFrom [t] u := by
  obtain ⟨h1, h2⟩ := mkProduct_poles h
  exact ⟨fun b => by simpa [Term.polesList, Term.poles] using h1 b,
    h2.trans (by simp [(kept_openFrom [t]).number, OpenFrom.self])⟩

/-- A difference: the open poles of the result are those of the operands; it comes from them. -/
public theorem mkSubtract_poles {o : Orders} {me : ℕ} {a b u : Term}
    (h : mkSubtract o me a b = .value u) :
    (∀ x, x ∈ Term.poles u ↔ x ∈ Term.polesList [a, b]) ∧ OpenFrom [a, b] u := by
  obtain ⟨nb, hn, h⟩ := bind_eq_value.1 h
  obtain ⟨h1, h2⟩ := mkSum_poles h
  obtain ⟨hn1, hn2⟩ := mkNegate_poles hn
  exact ⟨fun x => by simpa [Term.polesList, hn1] using h1 x,
    h2.trans (by simpa using ⟨.self (by simp), hn2.mono (by simp)⟩)⟩

/-- A quotient by a canonical divisor: the open poles of the operands and the reciprocals of the
bases that the power `-1` of the divisor introduces are those of the result; it comes from them. -/
public theorem mkDivide_poles {o : Orders} {me : ℕ} {R : RegistryRules} {a b u : Term}
    (hb : Term.Canonical o me R b) (h : mkDivide o me a b = .value u) :
    (∀ x, x ∈ Term.poles u ↔ x ∈ Term.polesList [a, b] ∨ ∃ c ∈ b.introducedBases, x = c.reciprocal) ∧
      OpenFrom [a, b] u := by
  obtain ⟨r, hr, h⟩ := bind_eq_value.1 h
  obtain ⟨h1, h2⟩ := mkProduct_poles h
  obtain ⟨hr1, hr2⟩ := mkPower_poles hb hr
  exact ⟨fun x => by simp [h1, Term.polesList, hr1, or_assoc],
    h2.trans (by simpa using ⟨.self (by simp), hr2.mono (by simp)⟩)⟩

/-! ## Calls -/

/-- The item of a call with the exponent 1 is settled as it is. -/
private theorem reduceItem_call_one {me : ℕ} (h1 : 1 ≤ me) (hd : Head) (args : List Term) :
    reduceItem me (.call hd args, 1) = .value (⟨1, [(.call hd args, 1)], []⟩, []) := by
  have hb : ¬exponentBound me < 1 := by unfold exponentBound; omega
  simp only [reduceItem, checkExponent, Int.natAbs_one, hb, ite_false, Term.imaginaryUnit,
    one_ne_zero, reduceCtorEq]
  cases hr : rootOf (.call hd args) with
  | none => rfl
  | some p => simp only [show ¬((p.2 : ℤ) ≤ 1) by have := (rootOf_some hr).1; omega, ite_false]

/-- Two different calls multiply into the product of both, sorted, and add into their sum. -/
private theorem two_calls (o : Orders) (me : ℕ) (hT : TotalCmp (Term.cmp o)) (h1 : 1 ≤ me)
    (h g : Head) (args brgs : List Term) (hne : Term.call h args ≠ .call g brgs) :
    mkProduct o me [.call h args, .call g brgs] =
      .value (.product 1 (sortBy (Term.cmp o) [.call h args, .call g brgs])) ∧
    mkSum o [.call h args, .call g brgs] =
      .value (.sum 0 (sortBy (monomialCmp o) [(1, .call h args), (1, .call g brgs)])) := by
  have := hT.1; have := hT.2
  have hr := reduceItem_call_one h1
  have hne' := Ne.symm hne
  have hsw : Term.cmp o (.call g brgs) (.call h args) =
      (Term.cmp o (.call h args) (.call g brgs)).swap := Std.OrientedCmp.eq_swap
  rcases hcmp : Term.cmp o (.call h args) (.call g brgs) <;> rw [hcmp] at hsw <;>
    first
    | exact absurd (Std.LawfulEqCmp.eq_of_compare hcmp) hne
    | exact ⟨by simp [mkProduct, Term.isCondition, productParts, factorParts, itemParts,
        ProductParts.append, ProductParts.unit, buildProduct, settleItems, mergeItems, sortBy,
        insertBy, mergeAdjacent, Key.cmp, Key.of, Term.isConstant, hcmp, hr, hne, hne', itemFactor,
        Term.key, maxPoles, sortedTerms, uncovered, Term.polesList, Term.poles, sortFactors,
        assembleProduct, hsw], by simp [mkSum, Term.isCondition, sumParts, mergeMonomials,
        cancelMonomials, sortBy, insertBy, mergeAdjacent, monomialCmp, hcmp, hne, hne', maxPoles,
        sortedTerms, uncovered, Term.polesPairs, assembleSum]⟩

/-- A call multiplied by itself is its square, and added to itself is twice the call. -/
private theorem call_twice (o : Orders) (me : ℕ) (h : Head) (args : List Term) :
    mkProduct o me [.call h args, .call h args] = mkPower o me (.call h args) 2 ∧
      mkSum o [.call h args, .call h args] = .value (.product 2 [.call h args]) := by
  refine ⟨?_, by simp [mkSum, Term.isCondition, sumParts, mergeMonomials, cancelMonomials, sortBy,
    insertBy, mergeAdjacent, maxPoles, sortedTerms, uncovered, Term.polesPairs, assembleSum,
    Term.coreFactors]; norm_num⟩
  have hq : mkProduct o me [.call h args, .call h args] =
      buildProduct o me ⟨1, [(.call h args, 2)], []⟩ := by
    simp only [mkProduct, Term.isCondition, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_eq_true, ite_false]
    simp [productParts, factorParts, itemParts, ProductParts.append, ProductParts.unit,
      buildProduct, Term.depthList, settleItems, mergeItems, sortBy, insertBy, mergeAdjacent]
  rw [hq, show mkPower o me (.call h args) 2 =
      checkExponent me 2 (fun _ => buildProduct o me ⟨1, [(.call h args, 2)], []⟩) by
    simp [mkPower, checkExponent, Term.isCondition, distributedPower, mergedPower, mergePowers],
    checkExponent]
  split
  · have hlt : exponentBound me ≤ 1 := by simp at *; omega
    simp [buildProduct, settleItems, mergeItems, sortBy, insertBy, mergeAdjacent, reduceItem,
      checkExponent, hlt]
  · rfl

/-- Proves `CallsAreAtoms`: results build their nodes from their operands; calls are atoms. -/
public theorem callsAreAtoms_holds : CallsAreAtoms := fun o me _ ho _ =>
  ⟨fun _ _ _ h => callsWithin_of_nodesFrom (mkSum_poles h).2.nodesFrom,
    fun _ _ _ h => callsWithin_of_nodesFrom (mkProduct_poles h).2.nodesFrom,
    fun _ _ _ hb h => callsWithin_of_nodesFrom (mkPower_poles hb h).2.nodesFrom,
    fun h args _ => call_twice o me h args,
    fun h args g brgs _ _ hne h1 => two_calls o me (termCmp_total o ho) h1 h g args brgs hne⟩

/-! ## The bases of negative powers -/

/-- A call that the rule of `piecewise` does not select keeps `N` of its canonical arguments. -/
private theorem mkCall_bases {o : Orders} {me : ℕ} {R : RegistryRules}
    (hR : R.Closed (fun me => Term.Canonical o me R) Term.negBases) {h : Head} {args : List Term}
    {u : Term} (ha : ∀ a ∈ args, Term.Canonical o me R a)
    (hp : h = Head.piecewise → piecewiseBranch args = none) (hu : mkCall me R h args = .value u) :
    BasesKept args u := by
  unfold mkCall at hu
  rw [show (if h = Head.piecewise then piecewiseBranch args else none) = none by
    split <;> simp_all] at hu
  split at hu; · cases hu
  intro b hb
  cases hr : R.apply me h args <;> simp only [hr, Result.value.injEq, reduceCtorEq] at hu <;>
    subst hu
  exacts [hb, (hR me h args _ ha hr).2.2 b hb]

/-- A negation of a canonical term reads in a sum as its opposite, constant and coefficients. -/
@[expose] public def NegationReadsOpposite : Prop :=
  ∀ (o : Orders) (me : ℕ) (R : RegistryRules), o.Total → ∀ t nb, Term.Canonical o me R t →
    mkNegate o me t = .value nb → (sumParts [nb]).1 = -(sumParts [t]).1 ∧
      ∀ s, coefficientOf s (sumParts [nb]).2 = -coefficientOf s (sumParts [t]).2

/-- `t - t` is the zero witness of `P(t)` when negations read as opposites: no coefficient left. -/
private theorem subtract_self (hneg : NegationReadsOpposite) {o : Orders} {me : ℕ}
    {R : RegistryRules} (ho : o.Total) {t u : Term} (ht : Term.Canonical o me R t)
    (h : mkSubtract o me t t = .value u) : u = zeroWitness o (maxPoles o (Term.poles t)) := by
  have hT := termCmp_total o ho
  obtain ⟨nb, hn, h⟩ := bind_eq_value.1 h
  obtain ⟨hc, hm⟩ := hneg o me R ho t nb ht hn
  unfold mkSum at h; split at h; · cases h
  cases h
  have hP : ∀ x, x ∈ Term.polesPairs (mergeMonomials o (sumParts [t, nb]).2) ↔ x ∈ Term.poles t :=
    fun x => by
      rw [(mergeMonomials_poles o _).1, (sumParts_poles _).1]
      simp [Term.polesList, (mkNegate_poles hn).1]
  have hz : ∀ m ∈ mergeMonomials o (sumParts [t, nb]).2, m.1 = 0 := fun m hm' => by
    rw [mem_mergeMonomials hT] at hm'
    rw [hm'.2, Sums.sumParts_cons, Sums.coefficientOf_append, hm, add_neg_cancel]
  rw [show (sumParts [t, nb]).1 = 0 by rw [Sums.sumParts_cons, hc, add_neg_cancel],
    Sums.cancelMonomials_eq, Sums.cancelPoles, List.filter_eq_self.2 (by simpa using hz),
    List.filter_eq_nil_iff.2 (by simpa using hz), maxPoles_congr hT (ws' := Term.poles t) fun x => by
      simp [mem_uncovered, Term.polesPairs, hP]]
  split
  · rename_i e; simp [e, assembleSum, zeroWitness]
  · rename_i e
    rw [zeroWitness_eq (fun w hw => poles_isKeeper (mem_maxPoles.1 hw).1) e]
    simp [insertBy, assembleSum]

/-- Proves `ConstructorsKeepNegativeBases`, given that negations read as opposites. -/
public theorem constructorsKeepNegativeBases_of (hneg : NegationReadsOpposite) :
    ConstructorsKeepNegativeBases := by
  intro o me R ho hR
  have kept : ∀ {ts bs u}, PolesKept ts bs u → BasesKept ts u ∧ PolesKept ts bs u :=
    fun h => ⟨basesKept_of_poles fun w hw => (h w).2 (.inl hw), h⟩
  have pow : ∀ {b k u}, Term.Canonical o me R b → mkPower o me b k = .value u →
      PolesKept [b] (if k < 0 then b.introducedBases else []) u := fun {b k u} hb h w => by
    rw [(mkPower_poles hb h).1]; split <;> simp_all [Term.polesList]
  have div : ∀ {a b u}, Term.Canonical o me R b → mkDivide o me a b = .value u →
      PolesKept [a, b] b.introducedBases u := fun hb h => (mkDivide_poles hb h).1
  refine ⟨fun _ _ _ h => kept fun w => by simp [(mkSum_poles h).1],
    fun _ _ _ h => kept fun w => by simp [(mkProduct_poles h).1], fun _ _ _ hb h => kept (pow hb h),
    fun _ _ _ h => kept fun w => by simp [(mkNegate_poles h).1, Term.polesList],
    fun _ _ _ _ _ h => kept fun w => by simp [(mkSubtract_poles h).1],
    fun _ _ _ _ hb h => kept (div hb h), fun _ _ _ ha hp hu => mkCall_bases hR ha hp hu,
    fun b k u hb hk h c hc => negBases_of_reciprocal ((pow hb h _).2 (.inr ⟨c, by simpa [hk], rfl⟩)),
    fun a b u _ hb h c hc => negBases_of_reciprocal ((div hb h _).2 (.inr ⟨c, hc, rfl⟩)),
    fun t => by simp [Term.hasNegativePower], fun _ _ ht h => subtract_self hneg ho ht h,
    fun t hc hn => by cases t <;> simp_all [mkPower, checkExponent], fun _ => poles_eq_nil,
    fun _ _ => poles_call_iff⟩

end Kalyx.Proofs.Terms.Bases
