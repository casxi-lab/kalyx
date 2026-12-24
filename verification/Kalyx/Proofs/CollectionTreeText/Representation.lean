module

public import Kalyx.Statements.CollectionTreeText.Representation
import Mathlib.Util.CountHeartbeats

/-!
# Values and premises of the extracted collection core: proofs

One theorem for each registered statement of
`Kalyx.Statements.CollectionTreeText.Representation`, whose type is exactly that statement.

`premisesSatisfiable` names one function for each premise, `charge` with the limit
on the work among them, and one function or input that each premise rejects.
`treeAbstractionFaithful` compares two values layer by layer; its last clause goes
through the whole tree. Nothing here speaks of what an extracted function does.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Value
open Kalyx.Statements.CollectionTreeText

namespace Kalyx.Proofs.CollectionTreeText.Representation

/-! ## Machine words -/

/-- The word of a number, or the largest word when the number is too large. -/
private def word (ty : UScalarTy) (n : Nat) : UScalar ty :=
  UScalar.ofNatCore (min n (2 ^ ty.numBits - 1))
    (Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
      (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos))

private theorem word_val {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    (word ty n).val = n :=
  (UScalar.ofNatCore_val_eq _).trans (Nat.min_eq_left (Nat.le_sub_one_of_lt h))

private theorem usize_max_bounds :
    4294967295 <= Usize.max /\ Usize.max <= 18446744073709551615 := by
  rcases Usize.bounds_eq with h | h
  · rw [h, U32.max_eq]; omega
  · rw [h, U64.max_eq]; omega

private theorem fits_usize {s : String} (h : StringFits s) :
    s.utf8ByteSize < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : s.utf8ByteSize <= Usize.max := Nat.le_trans h (Nat.div_le_self _ _)
  scalar_tac

private theorem fits_u64 {s : String} (h : StringFits s) :
    s.utf8ByteSize < 18446744073709551615 := by
  have h1 : s.utf8ByteSize <= Usize.max / 2 := h
  have h2 := usize_max_bounds
  omega

private theorem one_u64 : (1#u64).val = 1 := by simp

/-! ## Functions that meet the premises -/

private def lastAndRest (T : Type) (v : alloc.vec.Vec T) :
    Result (Prod (Option T) (alloc.vec.Vec T)) :=
  ok (v.val.getLast?, alloc.vec.Vec.from v.val.dropLast (by
    have := v.property
    rw [List.length_dropLast]
    omega))

private theorem lastAndRest_pops : PopsLast lastAndRest :=
  fun _ _ => ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩

private def bytesOfKey : CodeMapKey -> Result Std.U64
  | .Text s => ok (word .U64 s.utf8ByteSize)
  | _ => ok 1#u64

private def lengthOfKey : MapKey -> Nat
  | .text s => s.utf8ByteSize
  | _ => 1

private theorem bytesOfKey_implements (z : number.Integer -> Int) :
    MapKeyImplements bytesOfKey
      (fun k l => ok (MapKey.cmp (mapKeyOf z k) (mapKeyOf z l))) ok z lengthOfKey := by
  refine ⟨⟨?_, fun _ _ => rfl⟩, fun _ => rfl⟩
  intro k hk
  have h1 : (1#u64).val < U64.max := by rw [U64.max_eq, one_u64]; omega
  cases k with
  | Bool b => exact ⟨_, rfl, one_u64, h1⟩
  | Integer n => exact ⟨_, rfl, one_u64, h1⟩
  | Text s =>
    have h2 := fits_u64 hk
    have h3 : (word .U64 s.utf8ByteSize).val = s.utf8ByteSize :=
      word_val (Nat.lt_trans h2 (by decide))
    refine ⟨_, rfl, h3, ?_⟩
    rw [h3, U64.max_eq]
    exact h2

private def workError : Err where
  cause := .ResourceLimit
    { id := .Field .Work, scope := none, allowed := 0#u64, amount := .Used 0#u64 }
  span := none
  message := ""
  frames := Slice.new _

private def withWork (c : Ctx) (n : Nat) : Ctx := { c with work := word .U64 n }

/-- A charge with the limit `max_work` and no deadline. -/
private def limitedCharge (c : Ctx) (units : Std.U64) : Result (CodeOutcome Unit) :=
  if c.work.val + units.val <= c.limits.max_work.val then
    ok (.Ok (), withWork c (c.work.val + units.val))
  else ok (.Err workError, c)

/-- The same charge as a model on the contexts of the code. -/
private def limitedModel : ChargeModel Ctx (Prod Err Ctx) where
  charge n c :=
    if c.work.val + n <= c.limits.max_work.val then .ok (withWork c (c.work.val + n))
    else .error (workError, c)

private theorem limitedCharge_exact : ChargeRefines limitedCharge limitedModel Reading.exact := by
  intro c s units hs
  have hs : c = s := hs
  subst hs
  by_cases h : c.work.val + units.val <= c.limits.max_work.val
  · have h1 : limitedModel.charge units.val c = .ok (withWork c (c.work.val + units.val)) :=
      ite_eq_left h
    rw [h1]
    exact ⟨_, ite_eq_left h, rfl, rfl⟩
  · have h1 : limitedModel.charge units.val c = .error (workError, c) := ite_eq_right h
    rw [h1]
    exact ⟨_, ite_eq_right h, rfl⟩

private theorem limitedCharge_metered :
    ChargeRefines limitedCharge workChargeModel Reading.metered := by
  intro c s units hs
  have hs : workOf c = s := hs
  subst hs
  by_cases h : c.work.val + units.val <= c.limits.max_work.val
  · have h1 : workChargeModel.charge units.val (workOf c) =
        .ok { workOf c with used := (workOf c).used + units.val } := ite_eq_left h
    have h2 : (word .U64 (c.work.val + units.val)).val = c.work.val + units.val :=
      word_val (Nat.lt_of_le_of_lt h c.limits.max_work.bv.isLt)
    rw [h1]
    refine ⟨_, ite_eq_left h, rfl, ?_⟩
    exact congrArg (fun n => WorkCtx.mk n c.limits.max_work.val) h2
  · have h1 : workChargeModel.charge units.val (workOf c) = .error .work := ite_eq_right h
    rw [h1]
    exact ⟨_, ite_eq_right h, rfl, _, rfl, rfl⟩

/-! ## An atom type, a key type and an input -/

private def numberAtom : CodeAtom Nat where
  cost _ _ := fail .panic
  check _ _ := fail .panic
  same p q c := ok (.Ok (if p = q then .True else .False), c)
  same_stored _ _ _ := fail .panic
  duplicate a := ok a

private theorem numberAtom_returns {S E : Type} (R : Reading S E) :
    AtomReturns R numberAtom (fun a => a) fun p q s => .ok (Truth.ofDecide (p = q), s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro p q c s hs
  refine ⟨_, rfl, ?_, hs⟩
  unfold Truth.ofDecide
  by_cases h : p = q
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

private def numberKey : CodeKey Nat where
  logical_bytes _ := ok 1#u64
  order a b := ok (compare a b)
  copy a := ok a

private theorem numberKey_implements :
    KeyImplements numberKey (fun _ => 1) compare [0, 1] :=
  ⟨fun _ _ => ⟨_, rfl, one_u64, by rw [U64.max_eq, one_u64]; omega⟩, fun _ _ _ _ => rfl⟩

private def twoEntries : Slice (CodeTree Nat) :=
  Slice.from [.Atom 0, .Text "ab"] (by scalar_tac)

private theorem twoEntries_val : twoEntries.val = [.Atom 0, .Text "ab"] := Slice.from_val _ _

private theorem twoEntries_trees (z : number.Integer -> Int) :
    treesOf z twoEntries.val = [.atom 0, .text "ab"] := by
  rw [twoEntries_val]
  rfl

private theorem twoEntries_stack (z : number.Integer -> Int) :
    StackFits (treesOf z twoEntries.val) := by
  have h := usize_max_bounds
  rw [twoEntries_trees]
  simp only [StackFits, itemsSteps, treeSteps]
  omega

private theorem twoEntries_strings (z : number.Integer -> Int) :
    StringsFit (treesOf z twoEntries.val) := by
  have h := usize_max_bounds
  have h2 : ("ab" : String).utf8ByteSize = 2 := rfl
  rw [twoEntries_trees]
  simp only [StringsFit, TreeFits, StringFits, h2, true_and, and_true]
  omega

/-! ## What the premises reject -/

private theorem first_not_last : Not (PopsLast fun _ v => ok (v.val.head?, v)) := by
  intro h
  obtain ⟨rest, h1, -⟩ := h Nat (alloc.vec.Vec.from [0, 1] (by scalar_tac))
  have h2 := congrArg Prod.fst (Result.ok_injective h1)
  simp at h2

private theorem zero_no_length : Not (StringLen fun _ => ok 0#usize) := by
  intro h
  have hs : ("a" : String).utf8ByteSize = 1 := rfl
  have hm := usize_max_bounds
  obtain ⟨n, h1, h2⟩ := h "a" (by rw [StringFits, hs]; omega)
  cases Result.ok_injective h1
  rw [hs] at h2
  simp at h2

private theorem true_no_equality : Not (StringEq fun _ _ => ok true) :=
  fun h => absurd (Result.ok_injective (h "a" "b")) (by simp)

private theorem eq_no_order : Not (StringCmp fun _ _ => ok .eq) := by
  intro h
  have h1 := Result.ok_injective (h "a" "b")
  exact absurd h1 (by decide +kernel)

private theorem empty_no_clone : Not (StringClone fun _ => ok "") :=
  fun h => absurd (Result.ok_injective (h "a")) (by simp)

private theorem panic_no_bytes (text : Str) (bytes : Slice Std.U8) :
    Not (BytesOf (fun _ => fail .panic) text bytes) := by
  simp [BytesOf]

private theorem eq_no_key_order (keyBytes : CodeMapKey -> Result Std.U64)
    (z : number.Integer -> Int) (l : MapKey -> Nat) :
    Not (MapKeyCompares keyBytes (fun _ _ => ok .eq) z l) := by
  intro h
  have h1 : Ordering.eq = Ordering.lt := Result.ok_injective (h.2 (.Bool false) (.Bool true))
  cases h1

private theorem largest_no_length {n : Std.U64} (h : ok 18446744073709551615#u64 = ok n) :
    Not (n.val < U64.max) := by
  cases Result.ok_injective h
  rw [U64.max_eq]
  simp

private theorem units_need_room (c : Ctx) (h : c.work.val = c.limits.max_work.val) :
    Not (ChargeRefines (fun c _ => ok (.Ok (), c)) workChargeModel Reading.metered) := by
  intro hM
  obtain ⟨r, h1, h2⟩ := hM c (workOf c) 1#u64 rfl
  have h3 : workChargeModel.charge (1#u64).val (workOf c) = .error .work := by
    refine ite_eq_right ?_
    change Not (c.work.val + (1#u64).val <= c.limits.max_work.val)
    rw [one_u64]
    omega
  rw [h3] at h2
  cases Result.ok_injective h1
  exact h2

private theorem room_needs_success (c : Ctx) (e : Err)
    (h : c.work.val < c.limits.max_work.val) :
    Not (ChargeRefines (fun c _ => ok (.Err e, c)) workChargeModel Reading.metered) := by
  intro hM
  obtain ⟨r, h1, h2⟩ := hM c (workOf c) 1#u64 rfl
  have h3 : workChargeModel.charge (1#u64).val (workOf c) =
      .ok { workOf c with used := (workOf c).used + (1#u64).val } := by
    refine ite_eq_left ?_
    change c.work.val + (1#u64).val <= c.limits.max_work.val
    rw [one_u64]
    omega
  rw [h3] at h2
  cases Result.ok_injective h1
  exact h2

private theorem panic_no_charge (c : Ctx) (M : ChargeModel Ctx (Prod Err Ctx)) :
    Not (ChargeRefines (fun _ _ => fail .panic) M Reading.exact) := by
  intro hM
  obtain ⟨r, h1, -⟩ := hM c c 1#u64 rfl
  simp at h1

private theorem steps_replicate (n : Nat) :
    itemsSteps (List.replicate n (.atom 0 : SpecTree Nat)) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, itemsSteps, treeSteps, ih]
    omega

private theorem bytes_any (n : Nat) : exists s : String, s.utf8ByteSize = n := by
  induction n with
  | zero => exact ⟨"", rfl⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s.push 'a', ?_⟩
    rw [String.utf8ByteSize_push, hs]
    rfl

private theorem stack_too_long : exists items : List (SpecTree Nat), Not (StackFits items) :=
  ⟨List.replicate Usize.max (.atom 0), by rw [StackFits, steps_replicate]; omega⟩

private theorem string_too_long : exists items : List (SpecTree Nat), Not (StringsFit items) := by
  obtain ⟨s, hs⟩ := bytes_any Usize.max
  refine ⟨[.text s], fun h => ?_⟩
  have h1 : s.utf8ByteSize <= Usize.max / 2 := by
    simpa only [StringsFit, TreeFits, StringFits, and_true] using h
  have h2 := usize_max_bounds
  omega

/-- Proves `PremisesSatisfiable`. -/
public theorem premisesSatisfiable : PremisesSatisfiable := by
  refine ⟨⟨lastAndRest, fun s => ok (word .Usize s.utf8ByteSize), fun a b => ok (a == b),
      fun a b => ok (compareString a b), ok, ok, limitedCharge, bytesOfKey, _, ok, fun _ => 0,
      lengthOfKey, numberAtom, numberKey, twoEntries, twoEntries,
      lastAndRest_pops, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun text => ⟨text, rfl⟩,
      bytesOfKey_implements _, fun _ => rfl, ⟨limitedModel, limitedCharge_exact⟩,
      limitedCharge_metered, fun _ _ R => numberAtom_returns R, numberKey_implements,
      ?_, rfl, twoEntries_stack _, twoEntries_strings _, twoEntries_strings _⟩,
    ⟨fun c _ => ok (.Ok (), c), fun _ _ _ _ => ⟨_, rfl, rfl, trivial⟩⟩,
    fun c => ⟨c, rfl⟩, fun c => ⟨workOf c, rfl⟩, fun _ => ⟨(), trivial⟩,
    first_not_last, zero_no_length, true_no_equality, eq_no_order, empty_no_clone,
    panic_no_bytes, eq_no_key_order, ?_, ?_, ?_, ?_, units_need_room, room_needs_success,
    panic_no_charge, stack_too_long, string_too_long, ?_⟩
  · exact fun s h => ⟨_, rfl, word_val (fits_usize h)⟩
  · rw [twoEntries_val]
    exact Nat.le_refl 2
  · intro keyOrder z l h
    obtain ⟨n, h1, -, h2⟩ := h.1 (.Bool false) trivial
    exact largest_no_length h1 h2
  · intro h
    cases Result.ok_injective (h (.Bool true))
  · intro copy keyLen h
    have h1 := Result.ok_injective (h.2 0 1 (.head _) (.tail _ (.head _)))
    exact absurd h1 (by decide)
  · intro copy keyLen keyCmp h
    obtain ⟨n, h1, -, h2⟩ := h.1 0 (.head _)
    exact largest_no_length h1 h2
  · intro h
    simp [SameLength] at h

/-! ## The entries of a tree -/

private theorem entriesOf_eq {A : Type} (z : number.Integer -> Int) {n : Nat}
    (l : Aeneas.Data.ListN.ListN (CodeTree A) n) : entriesOf z l = treesOf z l.toList := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [entriesOf, ih, Aeneas.Data.ListN.ListN.toList, treesOf, List.map_cons]

private theorem sliceOf_eq {A : Type} (z : number.Integer -> Int) (s : Slice (CodeTree A)) :
    sliceOf z s = treesOf z s.val := by
  rcases s with ⟨n, l, b⟩
  exact entriesOf_eq z l

private theorem vecOf_eq {A : Type} (z : number.Integer -> Int)
    (v : alloc.vec.Vec (CodeTree A)) : vecOf z v = treesOf z v.val := by
  rcases v with ⟨s⟩
  exact sliceOf_eq z s

/-! ## Images under every function on the integers -/

private theorem mapKey_eq {a b : CodeMapKey} (h : forall z, mapKeyOf z a = mapKeyOf z b) :
    a = b := by
  have h0 := h fun _ => 0
  cases a with
  | Bool p => cases b <;> simp_all [mapKeyOf]
  | Text s => cases b <;> simp_all [mapKeyOf]
  | Integer m =>
    cases b with
    | Bool q => simp [mapKeyOf] at h0
    | Text t => simp [mapKeyOf] at h0
    | Integer n =>
      -- A function that keeps `m` apart from every other integer.
      classical
      have h1 := MapKey.integer.inj (h fun i => if i = m then 1 else 0)
      by_cases hn : n = m
      · rw [hn]
      · simp [hn] at h1

private theorem mapKeys_eq : forall {ks ls : List CodeMapKey},
    (forall z, ks.map (mapKeyOf z) = ls.map (mapKeyOf z)) -> ks = ls
  | [], [], _ => rfl
  | [], _ :: _, h => by simpa using h fun _ => 0
  | _ :: _, [], h => by simpa using h fun _ => 0
  | k :: ks, l :: ls, h => by
    have h1 : k = l := mapKey_eq fun z => (List.cons.inj (h z)).1
    have h2 : ks = ls := mapKeys_eq fun z => (List.cons.inj (h z)).2
    rw [h1, h2]

mutual
private theorem tree_eq {A : Type} : forall t u : CodeTree A,
    (forall z, treeOf z t = treeOf z u) -> t = u
  | .Atom a, u, h => by
    have h0 := h fun _ => 0
    cases u with
    | Atom b => rw [Kalyx.Spec.Value.Tree.atom.inj h0]
    | _ => simp [treeOf] at h0
  | .Text a, u, h => by
    have h0 := h fun _ => 0
    cases u with
    | Text b => rw [Kalyx.Spec.Value.Tree.text.inj h0]
    | _ => simp [treeOf] at h0
  | .List v, u, h => by
    have h0 := h fun _ => 0
    cases u with
    | List w => rw [vec_eq v w fun z => Kalyx.Spec.Value.Tree.list.inj (h z)]
    | _ => simp [treeOf] at h0
  | .Tuple v, u, h => by
    have h0 := h fun _ => 0
    cases u with
    | Tuple w => rw [vec_eq v w fun z => Kalyx.Spec.Value.Tree.tuple.inj (h z)]
    | _ => simp [treeOf] at h0
  | .Record ks v, u, h => by
    have h0 := h fun _ => 0
    cases u with
    | Record ls w =>
      rw [vec_eq v w fun z => (Kalyx.Spec.Value.Tree.record.inj (h z)).2,
        alloc.vec.Vec.ext ks ls (Kalyx.Spec.Value.Tree.record.inj h0).1]
    | _ => simp [treeOf] at h0
  | .Map ks v, u, h => by
    have h0 := h fun _ => 0
    cases u with
    | Map ls w =>
      rw [vec_eq v w fun z => (Kalyx.Spec.Value.Tree.map.inj (h z)).2,
        alloc.vec.Vec.ext ks ls
          (mapKeys_eq fun z => (Kalyx.Spec.Value.Tree.map.inj (h z)).1)]
    | _ => simp [treeOf] at h0
termination_by structural t => t

private theorem vec_eq {A : Type} : forall v w : alloc.vec.Vec (CodeTree A),
    (forall z, vecOf z v = vecOf z w) -> v = w
  | .mk s, .mk t, h => congrArg alloc.vec.Vec.mk (slice_eq s t h)
termination_by structural v => v

private theorem slice_eq {A : Type} : forall s t : Slice (CodeTree A),
    (forall z, sliceOf z s = sliceOf z t) -> s = t
  | .mk _ l _, .mk _ k _, h => Slice.ext _ _ (entries_eq l k h)
termination_by structural s => s

private theorem entries_eq {A : Type} : forall {n m : Nat}
    (l : Aeneas.Data.ListN.ListN (CodeTree A) n) (k : Aeneas.Data.ListN.ListN (CodeTree A) m),
    (forall z, entriesOf z l = entriesOf z k) -> l.toList = k.toList
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => (List.cons_ne_nil _ _ (h fun _ => 0).symm).elim
  | _, _, .cons _ _, .nil, h => (List.cons_ne_nil _ _ (h fun _ => 0)).elim
  | _, _, .cons t l, .cons u k, h => by
    have h1 : t = u := tree_eq t u fun z => (List.cons.inj (h z)).1
    have h2 : l.toList = k.toList := entries_eq l k fun z => (List.cons.inj (h z)).2
    simp only [Aeneas.Data.ListN.ListN.toList, h1, h2]
termination_by structural _ _ l => l
end

private theorem byteOf_toNat (b : Std.U8) : (byteOf b).toNat = b.val :=
  Nat.mod_eq_of_lt b.bv.isLt

/-- Proves `TreeAbstractionFaithful`. -/
public theorem treeAbstractionFaithful : TreeAbstractionFaithful := by
  refine ⟨?_, ?_, ?_, byteOf_toNat, ?_, ?_, fun _ => vecOf_eq, fun _ => sliceOf_eq, ?_,
    fun _ => tree_eq⟩
  · intro a b
    cases a <;> cases b <;> simp [truthOf]
  · intro a b
    cases a <;> cases b <;> simp [boundsOf]
  · intro a b
    refine ⟨fun h => UScalar.eq_of_val_eq ?_, congrArg byteOf⟩
    rw [← byteOf_toNat a, h, byteOf_toNat b]
  · intro z k l
    cases k <;> cases l <;> simp [mapKeyOf]
  · intro z s t
    cases s <;> cases t <;> simp [shapeOf, alloc.vec.Vec.eq_iff]
  · intro A z t u
    cases t <;> cases u <;> simp [treeOf, vecOf_eq, alloc.vec.Vec.eq_iff]

end Kalyx.Proofs.CollectionTreeText.Representation
