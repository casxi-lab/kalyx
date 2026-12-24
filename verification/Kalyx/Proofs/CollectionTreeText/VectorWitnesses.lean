module

public import Kalyx.Statements.CollectionTreeText.VectorWitnesses
import Kalyx.Proofs.CollectionTreeText.TextRefinement
import Kalyx.Proofs.CollectionTreeText.TreeRefinement
import Mathlib.Util.CountHeartbeats

/-!
# Frozen vectors of the collection tree and text core: proof

The theorem of the registered statement of
`Kalyx.Statements.CollectionTreeText.VectorWitnesses`, whose type is exactly that statement.

For each table one lemma computes the results with the functions of the
specification, and one carries them to the extracted function by its refinement
theorem. Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Fields (LimitField)
open Kalyx.Spec.Value
open Kalyx.Statements.CollectionTreeText
open Kalyx.Statements.CollectionTreeText.Vectors
open Kalyx.Proofs.CollectionTreeText.TextRefinement
open Kalyx.Proofs.CollectionTreeText.TreeRefinement

namespace Kalyx.Proofs.CollectionTreeText.VectorWitnesses

/-! ## Vectors 1 to 22: no premise -/

private theorem starts_values :
    forall v, v ∈ starts -> startsCharacter (byteOf v.1) = v.2 := by
  decide +kernel

private theorem minima_values :
    forall v, v ∈ minima -> smaller v.1.1.val v.1.2.val = v.2 := by
  decide +kernel

private theorem ranges_values :
    forall v, v ∈ ranges -> sliceBounds v.1.1.val v.1.2.1.val v.1.2.2.val = v.2 := by
  decide +kernel

private theorem finished_values (z : number.Integer -> Int) :
    forall v, v ∈ finished -> finish (shapeOf z v.1) (treesOf z (vec [num 1]).val) = v.2 := by
  intro v hv
  simp only [finished, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> rfl

private theorem starts_hold (v : Prod Std.U8 Bool) (hv : List.Mem v starts) :
    value.collection.text.starts_character v.1 = ok v.2 :=
  (startsCharacterRefines v.1).trans (congrArg ok (starts_values v hv))

private theorem minima_hold (v : Prod (Prod Std.U64 Std.U64) Nat) (hv : List.Mem v minima) :
    ReturnsAs (fun n => n.val) (value.collection.tree.smaller v.1.1 v.1.2) v.2 := by
  obtain ⟨r, hr, he⟩ := smallerRefines v.1.1 v.1.2
  exact ⟨r, hr, he.trans (minima_values v hv)⟩

private theorem ranges_hold
    (v : Prod (Prod Std.Usize (Prod Std.Usize Std.Usize)) Spec.Value.SliceBounds)
    (hv : List.Mem v ranges) :
    ReturnsAs boundsOf (value.collection.tree.slice_bounds v.1.1 v.1.2.1 v.1.2.2) v.2 := by
  obtain ⟨r, hr, he⟩ := sliceBoundsRefines v.1.1 v.1.2.1 v.1.2.2
  exact ⟨r, hr, he.trans (ranges_values v hv)⟩

private theorem finished_hold (z : number.Integer -> Int) (v : Prod CodeShape (SpecTree Sample))
    (hv : List.Mem v finished) :
    ReturnsAs (treeOf z) (value.collection.tree.finish v.1 (vec [num 1])) v.2 := by
  obtain ⟨r, hr, he⟩ := (finishRefines Sample (vec [num 1])).2.2.2.2 z v.1
  exact ⟨r, hr, he.trans (finished_values z v hv)⟩

/-! ## Vectors 23 to 36: texts and keys -/

/-- Equality of results is decided, so that the kernel can compute the tables. -/
private instance decideResult {E T : Type} [DecidableEq E] [DecidableEq T] :
    DecidableEq (Except E T)
  | .ok a, .ok b => decidable_of_iff (a = b) ⟨congrArg _, Except.ok.inj⟩
  | .error a, .error b => decidable_of_iff (a = b) ⟨congrArg _, Except.error.inj⟩
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

private theorem counts_values : forall v, v ∈ counts ->
    charCount workChargeModel v.input { used := 0, limit := v.limit } = v.result := by
  decide +kernel

private theorem offsets_values : forall v, v ∈ offsets ->
    charOffset workChargeModel v.input.1 v.input.2.val { used := 0, limit := v.limit } =
      v.result := by
  decide +kernel

private theorem comparisons_values : forall v, v ∈ comparisons ->
    compareKeys workChargeModel stringKeyLen compareString v.input.1 v.input.2
      { used := 0, limit := v.limit } = v.result := by
  decide +kernel

private theorem comparisons_short : forall v, v ∈ comparisons ->
    v.input.1.utf8ByteSize <= 4 /\ v.input.2.utf8ByteSize <= 4 := by
  decide +kernel

private theorem usize_large : 4294967295 <= Usize.max := by
  rcases Usize.bounds_eq with h | h
  · rw [h, U32.max_eq]
  · rw [h, U64.max_eq]
    omega

private theorem short_fits {s : String} (h : s.utf8ByteSize <= 4) : StringFits s := by
  have h1 := usize_large
  rw [StringFits]
  omega

section
variable (sees : Ctx -> WorkCtx -> Prop)
  (hM : ChargeRefines chargeFn workChargeModel (Reading.limited sees))
include hM

private theorem counts_hold (v : Case (List UInt8) Nat) (hv : List.Mem v counts) (text : Str)
    (bytes : Slice Std.U8) (hb : BytesOf asBytesFn text bytes)
    (hi : bytes.val.map byteOf = v.input) :
    v.Holds sees (fun n => n.val) (value.collection.text.char_count text) := by
  intro c hc
  have h := charCountRefines _ _ _ _ hM text bytes hb c _ hc
  rw [hi, counts_values v hv] at h
  exact h

private theorem offsets_hold (v : Case (Prod (List UInt8) Std.Usize) Nat)
    (hv : List.Mem v offsets) (text : Str) (bytes : Slice Std.U8)
    (hb : BytesOf asBytesFn text bytes) (hi : bytes.val.map byteOf = v.input.1) :
    v.Holds sees (fun n => n.val) (value.collection.text.char_offset text v.input.2) := by
  intro c hc
  have h := charOffsetRefines _ _ _ _ hM text bytes hb v.input.2 c _ hc
  rw [hi, offsets_values v hv] at h
  exact h

private theorem comparisons_hold (hlen : StringLen lenFn) (hcmp : StringCmp cmpFn)
    (v : Case (Prod String String) Ordering) (hv : List.Mem v comparisons) :
    v.Holds sees (fun o => o) (value.collection.tree.compare_keys
      alloc.string.String.Insts.KalyxValueCollectionKeyKey v.input.1 v.input.2) := by
  intro c hc
  have hs := comparisons_short v hv
  have hk := compareKeysRefines.2.2 hlen hcmp [v.input.1, v.input.2] (by
    intro k hk
    cases hk with
    | head => exact short_fits hs.1
    | tail _ hk =>
      cases hk with
      | head => exact short_fits hs.2
      | tail _ hk => cases hk)
  have h := compareKeysRefines.2.1 _ _ _ _ hM _ _ _ _ _ _ hk c _ hc
  rw [comparisons_values v hv] at h
  exact h
end

/-! ## Vectors 37 to 51: trees -/

/-- The `same` of the atoms, in the form of the specification. -/
private def sameSamples (p q : Sample) (s : WorkCtx) : Except LimitField (Prod Truth WorkCtx) :=
  .ok (p.same q, s)

private theorem sampleAtom_compares (sees : Ctx -> WorkCtx -> Prop) :
    AtomCompares (Reading.limited sees) sampleAtom sameSamples := by
  intro p q c s hs
  refine ⟨_, rfl, ?_, hs⟩
  cases p.same q <;> rfl

private theorem few_steps {n : Nat} (h : n <= 8) : n <= Usize.max := by
  have h1 := usize_large
  omega

private theorem copies_steps (z : number.Integer -> Int) :
    forall v, v ∈ copies -> itemsSteps (treesOf z v.input.val) <= 8 := by
  intro v hv
  simp only [copies, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl

private theorem copies_values (z : number.Integer -> Int) : forall v, v ∈ copies ->
    copyItems workChargeModel (fun a => a) (treesOf z v.input.val)
      { used := 0, limit := v.limit } = v.result := by
  intro v hv
  simp only [copies, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> rfl

private theorem equalities_steps (z : number.Integer -> Int) :
    forall v, v ∈ equalities -> itemsSteps (treesOf z v.input.1.val) <= 8 := by
  intro v hv
  simp only [equalities, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.le_of_ble_eq_true rfl

private theorem one_fits {key : String} (h : key.utf8ByteSize <= 4) :
    forall s, List.Mem s [key] -> StringFits s := by
  intro s hs
  cases hs with
  | head => exact short_fits h
  | tail _ hs => cases hs

private theorem equalities_fit (z : number.Integer -> Int) : forall v, v ∈ equalities ->
    StringsFit (treesOf z v.input.1.val) /\ StringsFit (treesOf z v.input.2.val) := by
  intro v hv
  have ab : StringFits "ab" := short_fits (by decide +kernel)
  have abc : StringFits "abc" := short_fits (by decide +kernel)
  have a := one_fits (key := "a") (by decide +kernel)
  have b := one_fits (key := "b") (by decide +kernel)
  simp only [equalities, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    repeat' apply And.intro
  all_goals first
    | exact trivial
    | exact ab
    | exact abc
    | exact a
    | exact b

private theorem equalities_values (z : number.Integer -> Int) (mapKeyLen : MapKey -> Nat) :
    forall v, v ∈ equalities ->
      equalItems workChargeModel sameSamples mapKeyLen (treesOf z v.input.1.val)
        (treesOf z v.input.2.val) { used := 0, limit := v.limit } = v.result := by
  intro v hv
  simp only [equalities, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem walks_facts (z : number.Integer -> Int) : forall v, v ∈ walks ->
    SameLength v.input.1 v.input.2 /\ itemsSteps (treesOf z v.input.1.val) <= 8 /\
      StringsFit (treesOf z v.input.1.val) /\ StringsFit (treesOf z v.input.2.val) := by
  intro v hv
  simp only [walks, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;>
    refine ⟨rfl, Nat.le_of_ble_eq_true rfl, ?_⟩ <;>
    repeat' apply And.intro
  all_goals exact trivial

private theorem walks_values (z : number.Integer -> Int) (mapKeyLen : MapKey -> Nat) :
    forall v, v ∈ walks ->
      equalWalk workChargeModel sameSamples mapKeyLen (treesOf z v.input.1.val)
        (treesOf z v.input.2.val) .true { used := 0, limit := v.limit } = v.result := by
  intro v hv
  simp only [walks, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> rfl

section
variable (sees : Ctx -> WorkCtx -> Prop)
  (hM : ChargeRefines chargeFn workChargeModel (Reading.limited sees)) (hpop : PopsLast popFn)
include hM hpop

private theorem copies_hold (hclone : StringClone cloneFn) (hkey : MapKeyCopies keyCopyFn)
    (z : number.Integer -> Int) (v : Case (Slice Node) (List (SpecTree Sample)))
    (hv : List.Mem v copies) :
    v.Holds sees (fun r => treesOf z r.val)
      (value.collection.tree.copy_items sampleAtom v.input) := by
  intro c hc
  have h := (copyItemsRefines.2 hpop).2.2 hclone hkey _ _ _ _ hM Sample sampleAtom (fun a => a)
    (fun _ => rfl) z v.input (few_steps (copies_steps z v hv)) c _ hc
  rw [copies_values z v hv] at h
  exact h

variable (hlen : StringLen lenFn) (heq : StringEq eqFn) (hcmp : StringCmp cmpFn)
  (z : number.Integer -> Int) (mapKeyLen : MapKey -> Nat)
  (hkeys : MapKeyCompares keyBytesFn keyOrderFn z mapKeyLen)
  (v : Case (Prod (Slice Node) (Slice Node)) Truth)
include hlen heq hcmp hkeys

private theorem equalities_hold (hv : List.Mem v equalities) :
    v.Holds sees truthOf
      (value.collection.tree.equal_items sampleAtom v.input.1 v.input.2) := by
  intro c hc
  have hf := equalities_fit z v hv
  have h := equalItemsRefines.2 hpop hlen heq hcmp _ _ _ _ hM z mapKeyLen hkeys Sample sampleAtom
    sameSamples (sampleAtom_compares sees) v.input.1 v.input.2
    (few_steps (equalities_steps z v hv)) hf.1 hf.2 c _ hc
  rw [equalities_values z mapKeyLen v hv] at h
  exact h

private theorem walks_hold (hv : List.Mem v walks) :
    v.Holds sees truthOf
      (value.collection.tree.equal_walk sampleAtom v.input.1 v.input.2) := by
  intro c hc
  obtain ⟨hl, hs, hf, hg⟩ := walks_facts z v hv
  have h := (equalWalkRefines hpop).2.2.2 hlen heq hcmp _ _ _ _ hM z mapKeyLen hkeys Sample
    sampleAtom sameSamples (sampleAtom_compares sees) v.input.1 v.input.2 hl (few_steps hs) hf hg
    c _ hc
  rw [walks_values z mapKeyLen v hv] at h
  exact h
end

/-- Proves `CollectionVectorWitnesses`. -/
public theorem collectionVectorWitnesses : CollectionVectorWitnesses :=
  ⟨starts_hold, minima_hold, ranges_hold, finished_hold, fun sees hM =>
    ⟨counts_hold sees hM, offsets_hold sees hM, comparisons_hold sees hM, copies_hold sees hM,
      fun hpop hlen heq hcmp z mapKeyLen hkeys =>
        ⟨equalities_hold sees hM hpop hlen heq hcmp z mapKeyLen hkeys,
          walks_hold sees hM hpop hlen heq hcmp z mapKeyLen hkeys⟩⟩⟩

end Kalyx.Proofs.CollectionTreeText.VectorWitnesses
