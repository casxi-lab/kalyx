module

public import Kalyx.Statements.CollectionTreeText.TreeRefinement
import Kalyx.Proofs.CollectionTreeText.Representation
import Mathlib.Util.CountHeartbeats
import all Aeneas.Std.Core.Cmp
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# Collection tree: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.CollectionTreeText.TreeRefinement`, whose type is exactly that statement.

A walk is a loop over a stack. For each loop, small theorems say what its body returns in
one situation, a definition says what is left to do with a stack according to the
specification, and an induction on the steps that are left joins the two. In three places
the theorem of a statement unfolds the body of a loop itself:

- `copyItemsRefines` for a first charge that fails;
- `sameKeysRefines` for two keys that compare equal;
- `equalWalkRefines` for two atoms whose comparison is unknown.

The other clauses on a loop that stops use the theorems on its body. The inductions take
the steps at the last two places as assumptions about every state of the walk, and the
theorems of the statements prove these assumptions. The functions that the extraction leaves
without a definition enter only through the premises of the statements. Mathlib is imported
so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.CollectionTreeText.TreeRefinement

open Aeneas Aeneas.Std Result
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Value
open Kalyx.Statements.CollectionTreeText

/-! ## Calls, loops and vectors -/

private theorem bind_of_ok {T U : Type} {m : Result T} {a : T} (h : m = ok a)
    (f : T -> Result U) : Std.bind m f = f a := by
  rw [h, Std.bind_ok]

private theorem lift_ok {T : Type} (a : T) : lift a = ok a := rfl

private theorem branch_ok {T X : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := X) (.Ok v) = ok (.Continue v) := rfl

private theorem branch_err {T X : Type} (e : X) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl

private theorem residual_same {T X : Type} (e : X) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame X) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Runs the calls at the head of the left-hand side, one for each equation. -/
local syntax "calls " "[" term,+ "]" : tactic
local macro_rules
  | `(tactic| calls [$h]) => `(tactic| refine (bind_of_ok $h _).trans ?_)
  | `(tactic| calls [$h, $hs,*]) =>
    `(tactic| (refine (bind_of_ok $h _).trans ?_; calls [$hs,*]))

private theorem loop_step {T U : Type} (body : T -> Result (ControlFlow T U)) (x : T) :
    loop body x = Std.bind (body x) (fun r => match r with
      | .cont y => loop body y
      | .done y => ok y) := by
  rw [loop]
  rfl

private theorem lt_len {T : Type} {s : Slice T} {i : Std.Usize} (h : i.val < s.val.length) :
    i < Slice.len s := by
  simp [h]

private theorem not_lt_len {T : Type} {s : Slice T} {i : Std.Usize}
    (h : Not (i.val < s.val.length)) : Not (i < Slice.len s) := by
  simp only [UScalar.lt_equiv, Slice.len_val]
  exact h

private theorem index_ok {T : Type} {s : Slice T} {i : Std.Usize} {x : T}
    (h : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

private theorem index_lt {T : Type} {s : Slice T} {i : Nat} {x : T} (h : s.val[i]? = some x) :
    i < s.val.length :=
  (List.getElem?_eq_some_iff.1 h).1

private theorem succ_ok (i : Std.Usize) {n : Nat} (h : i.val < n) (hn : n <= Usize.max) :
    exists j : Std.Usize, i + 1#usize = ok j /\ j.val = i.val + 1 := by
  have := Std.Usize.add_spec (x := i) (y := 1#usize) (by simp; omega)
  cases hr : i + 1#usize <;> simp_all

private theorem push_ok {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    exists w : alloc.vec.Vec T, alloc.vec.Vec.push v x = ok w /\ w.val = v.val ++ [x] := by
  have := alloc.vec.Vec.push_spec v x h
  cases hr : alloc.vec.Vec.push v x <;> simp_all

private theorem deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val :=
  Slice.from_val v.val v.property

private theorem zero_val : (0#usize).val = 0 := by simp

private theorem one_val : (1#u64).val = 1 := by simp

private theorem usize_max_pos : 0 < Usize.max := by scalar_tac

/-! ## Results that stand for a result of the specification -/

section
variable {S E B D : Type} {R : Reading S E} {of : B -> D} {call : Result (CodeOutcome B)}
  {expected : Except E (Prod D S)}

private theorem gives_err {e : Err} {c : Ctx} {x : E} (hcall : call = ok (.Err e, c))
    (hspec : expected = .error x) (hx : R.seen e c x) : Gives R of call expected :=
  ⟨_, hcall, by rw [hspec]; exact hx⟩

private theorem gives_ok {b : B} {c : Ctx} {s : S} (hcall : call = ok (.Ok b, c))
    (hspec : expected = .ok (of b, s)) (hs : R.sees c s) : Gives R of call expected :=
  ⟨_, hcall, by rw [hspec]; exact ⟨rfl, hs⟩⟩

private theorem gives_cases (h : Gives R of call expected) :
    (exists e c x, call = ok (.Err e, c) /\ expected = .error x /\ R.seen e c x) \/
    (exists b c s, call = ok (.Ok b, c) /\ expected = .ok (of b, s) /\ R.sees c s) := by
  obtain ⟨⟨r, c⟩, hcall, hA⟩ := h
  cases expected with
  | error x =>
    cases r with
    | Ok b => exact hA.elim
    | Err e => exact .inl ⟨e, c, x, hcall, rfl, hA⟩
  | ok p =>
    obtain ⟨d, s⟩ := p
    cases r with
    | Ok b =>
      obtain ⟨hd, hs⟩ := hA
      exact .inr ⟨b, c, s, hcall, by rw [hd], hs⟩
    | Err e => exact hA.elim

/-- A charge of `units`, which are `n` in the specification, fails or succeeds on both
sides. -/
private theorem charge_cases {M : ChargeModel S E} (hM : ChargeRefines chargeFn M R) {c : Ctx}
    {s : S} (hs : R.sees c s) {units : Std.U64} {n : Nat} (hn : units.val = n) :
    (exists e c1 x, chargeFn c units = ok (.Err e, c1) /\ M.charge n s = .error x /\
      R.seen e c1 x) \/
    (exists c1 s1, chargeFn c units = ok (.Ok (), c1) /\ M.charge n s = .ok s1 /\
      R.sees c1 s1) := by
  subst hn
  rcases gives_cases (hM c s units hs) with
    ⟨e, c1, x, hcall, hspec, hx⟩ | ⟨u, c1, s1, hcall, hspec, hs1⟩
  · refine .inl ⟨e, c1, x, hcall, ?_, hx⟩
    cases hm : M.charge units.val s with
    | error y => rw [hm] at hspec; cases hspec; rfl
    | ok y => rw [hm] at hspec; cases hspec
  · refine .inr ⟨c1, s1, hcall, ?_, hs1⟩
    cases hm : M.charge units.val s with
    | error y => rw [hm] at hspec; cases hspec
    | ok y => rw [hm] at hspec; cases hspec; rfl
end

/-! ## Trees -/

private theorem vecOf_eq {A : Type} (z : number.Integer -> Int)
    (v : alloc.vec.Vec (CodeTree A)) : vecOf z v = treesOf z v.val :=
  Representation.treeAbstractionFaithful.2.2.2.2.2.2.1 A z v

private theorem treesOf_length {A : Type} (z : number.Integer -> Int) (l : List (CodeTree A)) :
    (treesOf z l).length = l.length :=
  List.length_map _

private theorem steps_pos {A : Type} : forall items : List (SpecTree A), 1 <= itemsSteps items
  | [] => Nat.le_refl 1
  | _ :: _ => by rw [itemsSteps]; omega

/-- The steps that a stack has left, its top first, when `rest` gives the entries that a
frame has left. -/
public def stepsLeft {A F : Type} (z : number.Integer -> Int) (rest : F -> List (CodeTree A)) :
    List F -> Nat
  | [] => 0
  | f :: up => itemsSteps (treesOf z (rest f)) + stepsLeft z rest up

private theorem length_le_stepsLeft {A F : Type} (z : number.Integer -> Int)
    (rest : F -> List (CodeTree A)) : forall fs : List F, fs.length <= stepsLeft z rest fs
  | [] => Nat.le_refl 0
  | f :: up => by
    have := length_le_stepsLeft z rest up
    have := steps_pos (treesOf z (rest f))
    simp only [List.length_cons, stepsLeft]
    omega

private theorem stepsLeft_entry {A : Type} (z : number.Integer -> Int) {l l1 : List (CodeTree A)}
    {t : CodeTree A} (h : l = t :: l1) : itemsSteps (treesOf z l) =
      1 + treeSteps (treeOf z t) + itemsSteps (treesOf z l1) := by
  rw [h]
  rfl

/-- The entry at a position and those after it. -/
private theorem drop_entry {A : Type} {s : Slice A} {i j : Std.Usize} {x : A}
    (h : s.val[i.val]? = some x) (hj : j.val = i.val + 1) :
    s.val.drop i.val = x :: s.val.drop j.val := by
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 h
  rw [hj, List.drop_eq_getElem_cons hl, hx]

/-! ## Functions without a context -/

/-- Proves `SmallerRefines`. -/
public theorem smallerRefines : SmallerRefines := by
  intro a b
  unfold value.collection.tree.smaller smaller
  by_cases h : a.val < b.val
  · exact ⟨a, ite_eq_left (show a < b from h), (ite_eq_left h).symm⟩
  · exact ⟨b, ite_eq_right (show Not (a < b) from h), (ite_eq_right h).symm⟩

/-- Proves `SliceBoundsRefines`. -/
public theorem sliceBoundsRefines : SliceBoundsRefines := by
  intro length lo hi
  unfold value.collection.tree.slice_bounds sliceBounds
  by_cases h : length.val < hi.val
  · exact ⟨.EndBeyond, ite_eq_left (show hi > length from h), (ite_eq_left h).symm⟩
  · by_cases h1 : hi.val < lo.val
    · refine ⟨.StartAfterEnd, ?_, ?_⟩
      · exact (ite_eq_right (show Not (hi > length) from h)).trans
          (ite_eq_left (show lo > hi from h1))
      · exact ((ite_eq_right h).trans (ite_eq_left h1)).symm
    · refine ⟨.Within, ?_, ?_⟩
      · exact (ite_eq_right (show Not (hi > length) from h)).trans
          (ite_eq_right (show Not (lo > hi) from h1))
      · exact ((ite_eq_right h).trans (ite_eq_right h1)).symm

/-- Proves `FinishRefines`. -/
public theorem finishRefines : FinishRefines := by
  intro A built
  refine ⟨?_, ?_, fun keys => ?_, fun keys => ?_, fun z shape => ?_⟩
  · unfold value.collection.tree.finish
    rfl
  · unfold value.collection.tree.finish
    rfl
  · unfold value.collection.tree.finish
    rfl
  · unfold value.collection.tree.finish
    rfl
  · unfold value.collection.tree.finish
    cases shape with
    | List => exact ⟨_, rfl, congrArg Tree.list (vecOf_eq z built)⟩
    | Tuple => exact ⟨_, rfl, congrArg Tree.tuple (vecOf_eq z built)⟩
    | Record keys => exact ⟨_, rfl, congrArg (Tree.record keys.val) (vecOf_eq z built)⟩
    | Map keys =>
      exact ⟨_, rfl, congrArg (Kalyx.Spec.Value.Tree.map (keys.val.map (mapKeyOf z)))
        (vecOf_eq z built)⟩

/-! ## Charging for a comparison -/

/-- `smaller` as an equation, read off its registered statement. -/
public theorem smaller_eq (a b : Std.U64) :
    value.collection.tree.smaller a b = ok (if a < b then a else b) := by
  obtain ⟨n, hn, hv⟩ := smallerRefines a b
  rw [hn]
  refine congrArg ok (UScalar.eq_of_val_eq (hv.trans ?_))
  unfold smaller
  by_cases h : a.val < b.val
  · rw [ite_eq_left h, ite_eq_left (show a < b from h)]
  · rw [ite_eq_right h, ite_eq_right (show Not (a < b) from h)]

private theorem saturating_add_one {x : Std.U64} (h : x.val < U64.max) :
    (core.num.U64.saturating_add x 1#u64).val = x.val + 1 := by
  have hm : UScalar.max .U64 = U64.max := by simp [U64.max]
  have hv : (core.num.U64.saturating_add x 1#u64).val =
      (Min.min (UScalar.max .U64) (x.val + (1#u64).val)) % 2 ^ 64 := by
    show (BitVec.ofNat _ (Min.min (UScalar.max .U64) (x.val + (1#u64).val))).toNat = _
    rw [BitVec.toNat_ofNat]
    rfl
  rw [hv, hm, one_val]
  rw [U64.max_eq] at h ⊢
  omega

/-- One more than the smaller of two lengths below `u64::MAX`. -/
private theorem units_val {la lb : Std.U64} (ha : la.val < U64.max) (hb : lb.val < U64.max) :
    (core.num.U64.saturating_add (if la < lb then la else lb) 1#u64).val =
      smaller la.val lb.val + 1 := by
  unfold smaller
  by_cases h : la.val < lb.val
  · rw [ite_eq_left (show la < lb from h), ite_eq_left h, saturating_add_one ha]
  · rw [ite_eq_right (show Not (la < lb) from h), ite_eq_right h, saturating_add_one hb]

private theorem cast_val (n : Std.Usize) : (UScalar.cast .U64 n : Std.U64).val = n.val := by
  have hb := Usize.bounds_eq
  simp only [U32.max_eq, U64.max_eq] at hb
  have hm : n.val <= Usize.max := by scalar_tac
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.U64_numBits_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- The length of a string that fits, as a `u64`. -/
private theorem cast_len {s : String} {n : Std.Usize} (hn : n.val = s.utf8ByteSize)
    (h : StringFits s) : (UScalar.cast .U64 n : Std.U64).val = s.utf8ByteSize /\
      (UScalar.cast .U64 n : Std.U64).val < U64.max := by
  have hb := Usize.bounds_eq
  simp only [U32.max_eq, U64.max_eq] at hb
  unfold StringFits at h
  have hc := cast_val n
  rw [U64.max_eq]
  omega

/-! ## Keys -/

/-- `Key for String` measures a string by its number of bytes, as a `u64`. -/
public theorem string_logical_bytes {s : String} {n : Std.Usize} (h : lenFn s = ok n) :
    alloc.string.String.Insts.KalyxValueCollectionKeyKey.logical_bytes s =
      ok (UScalar.cast .U64 n) := by
  unfold alloc.string.String.Insts.KalyxValueCollectionKeyKey.logical_bytes
  calls [h]
  rfl

/-- `Key for String` compares by `Ord::cmp` of `String`. -/
public theorem string_order (a b : String) :
    alloc.string.String.Insts.KalyxValueCollectionKeyKey.order a b = cmpFn a b := by
  unfold alloc.string.String.Insts.KalyxValueCollectionKeyKey.order
  rfl

/-- `Key for String` copies by `Clone::clone` of `String`. -/
public theorem string_copy (s : String) :
    alloc.string.String.Insts.KalyxValueCollectionKeyKey.copy s = cloneFn s := by
  unfold alloc.string.String.Insts.KalyxValueCollectionKeyKey.copy
  rfl

/-- Proves `CompareKeysRefines`. -/
public theorem compareKeysRefines : CompareKeysRefines := by
  have equation : forall (K : Type) (inst : CodeKey K) (a b : K) (c : Ctx),
      value.collection.tree.compare_keys inst a b c = (do
        let la <- inst.logical_bytes a
        let lb <- inst.logical_bytes b
        let (charged, c1) <-
          chargeFn c (core.num.U64.saturating_add (if la < lb then la else lb) 1#u64)
        match charged with
        | .Ok _ => do
          let order <- inst.order a b
          ok (.Ok order, c1)
        | .Err e => ok (.Err e, c1)) := by
    intro K inst a b c
    unfold value.collection.tree.compare_keys
    refine congrArg (fun f => Std.bind (inst.logical_bytes a) f) (funext fun la => ?_)
    refine congrArg (fun f => Std.bind (inst.logical_bytes b) f) (funext fun lb => ?_)
    calls [smaller_eq la lb, lift_ok _]
    refine congrArg (fun f => Std.bind (chargeFn c _) f) (funext fun r => ?_)
    obtain ⟨r, c1⟩ := r
    cases r with
    | Ok u =>
      calls [branch_ok u]
      rfl
    | Err e =>
      calls [branch_err e, residual_same e]
      rfl
  refine ⟨equation, ?_, ?_⟩
  · intro S E M R hM K inst keyLen keyCmp a b hK c s hs
    obtain ⟨la, hla, hlav, hlam⟩ := hK.1 a (.head _)
    obtain ⟨lb, hlb, hlbv, hlbm⟩ := hK.1 b (.tail _ (.head _))
    have hn := units_val hlam hlbm
    rw [hlav, hlbv] at hn
    rcases charge_cases hM hs hn with ⟨e, c1, x, hc, hm, hx⟩ | ⟨c1, s1, hc, hm, hs1⟩
    · refine gives_err (e := e) (c := c1) ?_ (by simp only [compareKeys, hm]) hx
      rw [equation]
      calls [hla, hlb, hc]
      rfl
    · refine gives_ok (b := keyCmp a b) (c := c1) ?_ (by simp only [compareKeys, hm]) hs1
      rw [equation]
      calls [hla, hlb, hc, hK.2 a b (.head _) (.tail _ (.head _))]
      rfl
  · intro hlen hcmp keys hfit
    refine ⟨fun k hk => ?_, fun a b _ _ => (string_order a b).trans (hcmp a b)⟩
    obtain ⟨n, hn, hv⟩ := hlen k (hfit k hk)
    exact ⟨_, string_logical_bytes hn, cast_len hv (hfit k hk)⟩

/-! ### The comparison of two lists of keys -/

section
variable {K : Type} {inst : CodeKey K} {a b : Slice K} {c c1 : Ctx} {index : Std.Usize} {x y : K}

/-- A step of `same_keys_walk` that goes on. -/
public theorem sameKeysLoop_cont {j : Std.Usize}
    (h : value.collection.tree.same_keys_walk_loop.body inst a b c index = ok (.cont (c1, j))) :
    value.collection.tree.same_keys_walk_loop inst a b c index =
      value.collection.tree.same_keys_walk_loop inst a b c1 j := by
  conv => lhs; unfold value.collection.tree.same_keys_walk_loop
  rw [loop_step]
  exact (bind_of_ok h _).trans rfl

/-- A step of `same_keys_walk` that ends it. -/
public theorem sameKeysLoop_done {out : CodeOutcome Bool}
    (h : value.collection.tree.same_keys_walk_loop.body inst a b c index = ok (.done out)) :
    value.collection.tree.same_keys_walk_loop inst a b c index = ok out := by
  unfold value.collection.tree.same_keys_walk_loop
  rw [loop_step]
  exact (bind_of_ok h _).trans rfl

/-- `same_keys_walk` past the last pair. -/
public theorem sameKeysBody_end (h : Not (index.val < a.val.length)) :
    value.collection.tree.same_keys_walk_loop.body inst a b c index =
      ok (.done (.Ok true, c)) := by
  unfold value.collection.tree.same_keys_walk_loop.body
  exact ite_eq_right (not_lt_len h)

/-- `same_keys_walk` where the comparison of a pair fails. -/
public theorem sameKeysBody_err {e : Err} (hx : a.val[index.val]? = some x)
    (hy : b.val[index.val]? = some y)
    (hc : value.collection.tree.compare_keys inst x y c = ok (.Err e, c1)) :
    value.collection.tree.same_keys_walk_loop.body inst a b c index =
      ok (.done (.Err e, c1)) := by
  unfold value.collection.tree.same_keys_walk_loop.body
  refine (ite_eq_left (lt_len (index_lt hx))).trans ?_
  calls [index_ok hx, index_ok hy, hc, branch_err e, residual_same e]
  rfl

/-- `same_keys_walk` at a pair of different keys. -/
public theorem sameKeysBody_ne {o : Ordering} (hx : a.val[index.val]? = some x)
    (hy : b.val[index.val]? = some y)
    (hc : value.collection.tree.compare_keys inst x y c = ok (.Ok o, c1)) (ho : Not (o = .eq)) :
    value.collection.tree.same_keys_walk_loop.body inst a b c index =
      ok (.done (.Ok false, c1)) := by
  unfold value.collection.tree.same_keys_walk_loop.body
  refine (ite_eq_left (lt_len (index_lt hx))).trans ?_
  calls [index_ok hx, index_ok hy, hc, branch_ok o]
  cases o with
  | lt => rfl
  | eq => exact absurd rfl ho
  | gt => rfl

/-- `same_keys` on two lists of the same length is its walk from the first pair. -/
public theorem sameKeys_walks (h : a.val.length = b.val.length) :
    value.collection.tree.same_keys inst a b c =
      value.collection.tree.same_keys_walk_loop inst a b c 0#usize := by
  have hl : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simp [h])
  unfold value.collection.tree.same_keys
  exact ite_eq_right (by simp [hl])
end

/-- `same_keys_walk` from any pair, if it goes on to the next pair where two keys are
equal. -/
public theorem sameKeysLoop_refines {S E K : Type} {M : ChargeModel S E} {R : Reading S E}
    (hM : ChargeRefines chargeFn M R) {inst : CodeKey K} {keyLen : K -> Nat}
    {keyCmp : K -> K -> Ordering} {a b : Slice K} (hl : a.val.length = b.val.length)
    (hK : KeyImplements inst keyLen keyCmp (a.val ++ b.val))
    (advance : forall (c c1 : Ctx) (index j : Std.Usize) (x y : K),
      a.val[index.val]? = some x -> b.val[index.val]? = some y ->
      value.collection.tree.compare_keys inst x y c = ok (.Ok .eq, c1) ->
      index + 1#usize = ok j ->
        value.collection.tree.same_keys_walk_loop.body inst a b c index = ok (.cont (c1, j)))
    (n : Nat) : forall (c : Ctx) (s : S) (index : Std.Usize),
      a.val.length - index.val = n -> R.sees c s ->
        Gives R (fun v => v) (value.collection.tree.same_keys_walk_loop inst a b c index)
          (sameKeysAux M keyLen keyCmp (a.val.drop index.val) (b.val.drop index.val) s) := by
  induction n with
  | zero =>
    intro c s index hn hs
    refine gives_ok (sameKeysLoop_done (sameKeysBody_end (by omega))) ?_ hs
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), sameKeysAux]
  | succ n ih =>
    intro c s index hn hs
    obtain ⟨x, hx⟩ : exists x, a.val[index.val]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y, hy⟩ : exists y, b.val[index.val]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨j, hj, hjv⟩ := succ_ok index (index_lt hx) a.property
    have sub : forall k, List.Mem k [x, y] -> List.Mem k (a.val ++ b.val) := by
      intro k hk
      cases hk with
      | head => exact List.mem_append.2 (.inl (List.mem_of_getElem? hx))
      | tail _ hk => cases hk with
        | head => exact List.mem_append.2 (.inr (List.mem_of_getElem? hy))
        | tail _ hk => cases hk
    have hK2 : KeyImplements inst keyLen keyCmp [x, y] :=
      ⟨fun k hk => hK.1 k (sub k hk), fun k l hk hl => hK.2 k l (sub k hk) (sub l hl)⟩
    rw [drop_entry hx hjv, drop_entry hy hjv, sameKeysAux]
    rcases gives_cases (compareKeysRefines.2.1 S E M R hM K inst keyLen keyCmp x y hK2 c s hs) with
      ⟨e, c1, x1, hc, hm, hx1⟩ | ⟨o, c1, s1, hc, hm, hs1⟩
    · exact gives_err (sameKeysLoop_done (sameKeysBody_err hx hy hc)) (by rw [hm]) hx1
    · cases o with
      | eq =>
        obtain ⟨out, ho, hO⟩ := ih c1 s1 j (by omega) hs1
        refine ⟨out, (sameKeysLoop_cont (advance c c1 index j x y hx hy hc hj)).trans ho, ?_⟩
        rw [hm]
        exact hO
      | lt =>
        exact gives_ok (sameKeysLoop_done (sameKeysBody_ne hx hy hc (by simp))) (by rw [hm]) hs1
      | gt =>
        exact gives_ok (sameKeysLoop_done (sameKeysBody_ne hx hy hc (by simp))) (by rw [hm]) hs1

/-- What a successful `sameKeysAux` answers. -/
private theorem sameKeysAux_answer {S E K L : Type} (M : ChargeModel S E) (keyLen : K -> Nat)
    (keyCmp : K -> K -> Ordering) (of : K -> L)
    (hof : forall x y, keyCmp x y = .eq <-> of x = of y) :
    forall (xs ys : List K) (s s1 : S) (answer : Bool),
      sameKeysAux M keyLen keyCmp xs ys s = .ok (answer, s1) ->
        (answer = true <-> xs.map of = ys.map of)
  | [], [], s, s1, answer, h => by
    cases h
    simp
  | [], _ :: _, s, s1, answer, h => by
    cases h
    simp
  | _ :: _, [], s, s1, answer, h => by
    cases h
    simp
  | x :: xs, y :: ys, s, s1, answer, h => by
    simp only [sameKeysAux, compareKeys] at h
    cases hm : M.charge (smaller (keyLen x) (keyLen y) + 1) s with
    | error e => rw [hm] at h; cases h
    | ok s2 =>
      rw [hm] at h
      cases ho : keyCmp x y with
      | eq =>
        rw [ho] at h
        have := sameKeysAux_answer M keyLen keyCmp of hof xs ys s2 s1 answer h
        rw [this, List.map_cons, List.map_cons, List.cons.injEq]
        exact ⟨fun hr => ⟨(hof x y).1 ho, hr⟩, fun hr => hr.2⟩
      | lt =>
        rw [ho] at h
        cases h
        have : Not (of x = of y) := fun he => by rw [(hof x y).2 he] at ho; cases ho
        simp [this]
      | gt =>
        rw [ho] at h
        cases h
        have : Not (of x = of y) := fun he => by rw [(hof x y).2 he] at ho; cases ho
        simp [this]

/-- Proves `SameKeysRefines`. -/
public theorem sameKeysRefines : SameKeysRefines := by
  have stops : forall (K : Type) (inst : CodeKey K) (a b : Slice K) (index : Std.Usize) (x y : K)
      (c c1 : Ctx) (e : Err), a.val[index.val]? = some x -> b.val[index.val]? = some y ->
      value.collection.tree.compare_keys inst x y c = ok (.Err e, c1) ->
        value.collection.tree.same_keys_walk_loop inst a b c index = ok (.Err e, c1) :=
    fun _ _ _ _ _ _ _ _ _ _ hx hy hc => sameKeysLoop_done (sameKeysBody_err hx hy hc)
  have lengths : forall (K : Type) (inst : CodeKey K) (a b : Slice K) (c : Ctx),
      Not (a.val.length = b.val.length) ->
        value.collection.tree.same_keys inst a b c = ok (.Ok false, c) := by
    intro K inst a b c h
    have hl : Not (Slice.len a = Slice.len b) :=
      fun he => h (by simpa using congrArg UScalar.val he)
    unfold value.collection.tree.same_keys
    exact ite_eq_left (by simpa using hl)
  refine ⟨?_, stops, lengths, ?_⟩
  · intro K inst a b x y xs ys c c1 e ha hb hl hc
    rw [sameKeys_walks (by simp [ha, hb, hl])]
    exact stops K inst a b 0#usize x y c c1 e (by simp [ha]) (by simp [hb]) hc
  · intro S E M R hM K inst keyLen keyCmp a b hK c s hs
    have whole : Gives R (fun v => v) (value.collection.tree.same_keys inst a b c)
        (sameKeys M keyLen keyCmp a.val b.val s) := by
      unfold sameKeys
      by_cases h : a.val.length = b.val.length
      · have advance : forall (c c1 : Ctx) (index j : Std.Usize) (x y : K),
            a.val[index.val]? = some x -> b.val[index.val]? = some y ->
            value.collection.tree.compare_keys inst x y c = ok (.Ok .eq, c1) ->
            index + 1#usize = ok j ->
              value.collection.tree.same_keys_walk_loop.body inst a b c index =
                ok (.cont (c1, j)) := by
          intro c c1 index j x y hx hy hc hj
          unfold value.collection.tree.same_keys_walk_loop.body
          refine (ite_eq_left (lt_len (index_lt hx))).trans ?_
          calls [index_ok hx, index_ok hy, hc, branch_ok _, hj]
          rfl
        rw [sameKeys_walks h, ite_eq_right (by simp [h])]
        have := sameKeysLoop_refines hM h hK advance _ c s 0#usize rfl hs
        rw [zero_val, List.drop_zero, List.drop_zero] at this
        exact this
      · exact gives_ok (lengths K inst a b c h) (by rw [ite_eq_left (by simp [h])]) hs
    refine ⟨whole, fun L of hof answer c1 hcall => ?_⟩
    rcases gives_cases whole with ⟨e, c2, x, h, _, _⟩ | ⟨v, c2, s2, h, hspec, _⟩
    · rw [hcall] at h
      simp at h
    · rw [hcall] at h
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, _⟩ := h
      unfold sameKeys at hspec
      by_cases hl : a.val.length = b.val.length
      · rw [ite_eq_right (by simp [hl])] at hspec
        exact sameKeysAux_answer M keyLen keyCmp of hof _ _ _ _ _ hspec
      · rw [ite_eq_left (by simp [hl])] at hspec
        cases hspec
        refine ⟨fun h => (by cases h), fun h => absurd ?_ hl⟩
        simpa using congrArg List.length h

private theorem sameKeysAux_map {S E K L : Type} (M : ChargeModel S E) (len : L -> Nat)
    (cmp : L -> L -> Ordering) (f : K -> L) : forall (a b : List K) (s : S),
      sameKeysAux M len cmp (a.map f) (b.map f) s =
        sameKeysAux M (fun k => len (f k)) (fun k l => cmp (f k) (f l)) a b s
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: a, y :: b, s => by
    simp only [List.map_cons, sameKeysAux, compareKeys]
    rcases M.charge (smaller (len (f x)) (len (f y)) + 1) s with e | s1
    · rfl
    · dsimp only
      cases cmp (f x) (f y) with
      | eq => exact sameKeysAux_map M len cmp f a b s1
      | lt => rfl
      | gt => rfl

/-- `same_keys` on the names of two records whose strings fit. -/
public theorem sameKeys_names {S E : Type} {M : ChargeModel S E} {R : Reading S E}
    (hM : ChargeRefines chargeFn M R) (hlen : StringLen lenFn) (hcmp : StringCmp cmpFn)
    {ks ls : alloc.vec.Vec String} (hk : forall k, List.Mem k ks.val -> StringFits k)
    (hl : forall k, List.Mem k ls.val -> StringFits k) {c : Ctx} {s : S} (hs : R.sees c s) :
    Gives R (fun v => v) (value.collection.tree.same_keys
        alloc.string.String.Insts.KalyxValueCollectionKeyKey (alloc.vec.Vec.deref ks)
        (alloc.vec.Vec.deref ls) c)
      (sameKeys M stringKeyLen compareString ks.val ls.val s) := by
  have := (sameKeysRefines.2.2.2 S E M R hM String
    alloc.string.String.Insts.KalyxValueCollectionKeyKey stringKeyLen compareString
    (alloc.vec.Vec.deref ks) (alloc.vec.Vec.deref ls)
    (compareKeysRefines.2.2 hlen hcmp _ (by
      intro k hm
      rw [deref_val, deref_val] at hm
      rcases List.mem_append.1 hm with h | h
      · exact hk k h
      · exact hl k h)) c s hs).1
  rw [deref_val, deref_val] at this
  exact this

/-- `same_keys` on the keys of two maps whose strings fit. -/
public theorem sameKeys_mapKeys {S E : Type} {M : ChargeModel S E} {R : Reading S E}
    (hM : ChargeRefines chargeFn M R) {z : number.Integer -> Int} {mapKeyLen : MapKey -> Nat}
    (hkey : MapKeyCompares keyBytesFn keyOrderFn z mapKeyLen) {ks ls : alloc.vec.Vec CodeMapKey}
    (hk : forall s, List.Mem (MapKey.text s) (ks.val.map (mapKeyOf z)) -> StringFits s)
    (hl : forall s, List.Mem (MapKey.text s) (ls.val.map (mapKeyOf z)) -> StringFits s)
    {c : Ctx} {s : S} (hs : R.sees c s) :
    Gives R (fun v => v) (value.collection.tree.same_keys
        value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey (alloc.vec.Vec.deref ks)
        (alloc.vec.Vec.deref ls) c)
      (sameKeys M mapKeyLen MapKey.cmp (ks.val.map (mapKeyOf z)) (ls.val.map (mapKeyOf z)) s) := by
  have fits : forall l : alloc.vec.Vec CodeMapKey,
      (forall s, List.Mem (MapKey.text s) (l.val.map (mapKeyOf z)) -> StringFits s) ->
      forall k, List.Mem k l.val -> MapKeyFits k := by
    intro l hl k hk
    cases k with
    | Bool b => trivial
    | Integer n => trivial
    | Text t => exact hl t (List.mem_map.2 ⟨_, hk, rfl⟩)
  have := (sameKeysRefines.2.2.2 S E M R hM CodeMapKey
    value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey
    (fun k => mapKeyLen (mapKeyOf z k)) (fun k l => MapKey.cmp (mapKeyOf z k) (mapKeyOf z l))
    (alloc.vec.Vec.deref ks) (alloc.vec.Vec.deref ls)
    ⟨by
      intro k hm
      rw [deref_val, deref_val] at hm
      rcases List.mem_append.1 hm with h | h
      · exact hkey.1 k (fits ks hk k h)
      · exact hkey.1 k (fits ls hl k h), fun k l _ _ => hkey.2 k l⟩ c s hs).1
  rw [deref_val, deref_val] at this
  simp only [sameKeys, List.length_map, sameKeysAux_map]
  exact this

/-! ## Copying -/

section
variable {K : Type} {inst : CodeKey K} {keys : Slice K} {copies : alloc.vec.Vec K} {c c1 : Ctx}
  {index : Std.Usize}

/-- A step of `copy_keys` that goes on. -/
public theorem copyKeysLoop_cont {w : alloc.vec.Vec K} {j : Std.Usize}
    (h : value.collection.tree.copy_keys_loop.body inst keys c copies index =
      ok (.cont (c1, w, j))) :
    value.collection.tree.copy_keys_loop inst keys c copies index =
      value.collection.tree.copy_keys_loop inst keys c1 w j := by
  conv => lhs; unfold value.collection.tree.copy_keys_loop
  rw [loop_step]
  exact (bind_of_ok h _).trans rfl

/-- A step of `copy_keys` that ends it. -/
public theorem copyKeysLoop_done {out : CodeOutcome (alloc.vec.Vec K)}
    (h : value.collection.tree.copy_keys_loop.body inst keys c copies index = ok (.done out)) :
    value.collection.tree.copy_keys_loop inst keys c copies index = ok out := by
  unfold value.collection.tree.copy_keys_loop
  rw [loop_step]
  exact (bind_of_ok h _).trans rfl

/-- `copy_keys` past the last key. -/
public theorem copyKeysBody_end (h : Not (index.val < keys.val.length)) :
    value.collection.tree.copy_keys_loop.body inst keys c copies index =
      ok (.done (.Ok copies, c)) := by
  unfold value.collection.tree.copy_keys_loop.body
  exact ite_eq_right (not_lt_len h)

/-- `copy_keys` where the charge for a key fails. -/
public theorem copyKeysBody_err {e : Err} (h : index.val < keys.val.length)
    (hc : chargeFn c 1#u64 = ok (.Err e, c1)) :
    value.collection.tree.copy_keys_loop.body inst keys c copies index =
      ok (.done (.Err e, c1)) := by
  unfold value.collection.tree.copy_keys_loop.body
  refine (ite_eq_left (lt_len h)).trans ?_
  calls [hc, branch_err e, residual_same e]
  rfl

/-- `copy_keys` at a key. -/
public theorem copyKeysBody_key {x x1 : K} {w : alloc.vec.Vec K} {j : Std.Usize}
    (hx : keys.val[index.val]? = some x) (hc : chargeFn c 1#u64 = ok (.Ok (), c1))
    (hcopy : inst.copy x = ok x1) (hw : alloc.vec.Vec.push copies x1 = ok w)
    (hj : index + 1#usize = ok j) :
    value.collection.tree.copy_keys_loop.body inst keys c copies index =
      ok (.cont (c1, w, j)) := by
  unfold value.collection.tree.copy_keys_loop.body
  refine (ite_eq_left (lt_len (index_lt hx))).trans ?_
  calls [hc, branch_ok (), index_ok hx, hcopy, hw, hj]
  rfl
end

/-- `copy_keys` from any key, with the copies made so far. -/
public theorem copyKeysLoop_refines {S E K : Type} {M : ChargeModel S E} {R : Reading S E}
    (hM : ChargeRefines chargeFn M R) {inst : CodeKey K} (hcopy : forall k, inst.copy k = ok k)
    {keys : Slice K} (n : Nat) :
    forall (c : Ctx) (s : S) (copies : alloc.vec.Vec K) (index : Std.Usize),
      keys.val.length - index.val = n -> copies.val = keys.val.take index.val -> R.sees c s ->
        Gives R (fun v => v.val) (value.collection.tree.copy_keys_loop inst keys c copies index)
          ((copyKeys M (keys.val.drop index.val) s).map
            fun p => (keys.val.take index.val ++ p.1, p.2)) := by
  induction n with
  | zero =>
    intro c s copies index hn hcopies hs
    refine gives_ok (copyKeysLoop_done (copyKeysBody_end (by omega))) ?_ hs
    rw [List.drop_eq_nil_of_le (by omega), hcopies]
    simp [copyKeys, Except.map]
  | succ n ih =>
    intro c s copies index hn hcopies hs
    obtain ⟨x, hx⟩ : exists x, keys.val[index.val]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨j, hj, hjv⟩ := succ_ok index (index_lt hx) keys.property
    rw [drop_entry hx hjv, copyKeys]
    rcases charge_cases hM hs one_val with ⟨e, c1, x1, hc, hm, hx1⟩ | ⟨c1, s1, hc, hm, hs1⟩
    · exact gives_err (copyKeysLoop_done (copyKeysBody_err (index_lt hx) hc))
        (by rw [hm]; rfl) hx1
    · obtain ⟨w, hw, hwv⟩ := push_ok copies x (by
        have := keys.property
        rw [hcopies, List.length_take]; omega)
      have htake : keys.val.take j.val = keys.val.take index.val ++ [x] := by
        rw [hjv, List.take_add_one, hx]; rfl
      have hb := copyKeysBody_key (inst := inst) hx hc (hcopy x) hw hj
      rcases gives_cases (ih c1 s1 w j (by omega) (by rw [hwv, hcopies, htake]) hs1) with
        ⟨e, c2, x1, hcall, hspec, hx1⟩ | ⟨v, c2, s2, hcall, hspec, hs2⟩
      · refine gives_err ((copyKeysLoop_cont hb).trans hcall) ?_ hx1
        rw [hm]
        cases hk : copyKeys M (keys.val.drop j.val) s1 with
        | error x2 => rw [hk] at hspec; cases hspec; simp only [hk]; rfl
        | ok p => rw [hk] at hspec; cases hspec
      · refine gives_ok ((copyKeysLoop_cont hb).trans hcall) ?_ hs2
        rw [hm]
        cases hk : copyKeys M (keys.val.drop j.val) s1 with
        | error x2 => rw [hk] at hspec; cases hspec
        | ok p =>
          rw [hk, htake] at hspec
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hspec
          simp [hk, Except.map, <- hspec.1, hspec.2]

/-- `copy_keys` with an implementation that copies a key to the same key. -/
public theorem copyKeys_refines {S E K : Type} {M : ChargeModel S E} {R : Reading S E}
    (hM : ChargeRefines chargeFn M R) {inst : CodeKey K} (hcopy : forall k, inst.copy k = ok k)
    (keys : alloc.vec.Vec K) {c : Ctx} {s : S} (hs : R.sees c s) :
    Gives R (fun v => v.val)
      (value.collection.tree.copy_keys inst (alloc.vec.Vec.deref keys) c)
      (copyKeys M keys.val s) := by
  have := copyKeysLoop_refines hM hcopy (keys := alloc.vec.Vec.deref keys) _ c s
    (alloc.vec.Vec.new K) 0#usize rfl (by simp) hs
  rw [zero_val, List.drop_zero, List.take_zero, deref_val] at this
  have same : ((copyKeys M keys.val s).map fun p => ([] ++ p.1, p.2)) = copyKeys M keys.val s := by
    cases copyKeys M keys.val s <;> rfl
  rw [same] at this
  exact this

private theorem copyKeys_map {S E K L : Type} (M : ChargeModel S E) (f : K -> L) :
    forall (ks : List K) (s : S),
      copyKeys M (ks.map f) s = (copyKeys M ks s).map fun p => (p.1.map f, p.2)
  | [], _ => rfl
  | k :: ks, s => by
    simp only [copyKeys, List.map_cons]
    cases M.charge 1 s with
    | error e => rfl
    | ok s2 =>
      simp only [copyKeys_map M f ks s2]
      cases copyKeys M ks s2 with
      | error e => rfl
      | ok p => rfl

/-! ### What the walk has left to do -/

/-- A frame of `copy_items`: a shape, entries, the next position and the copies made. -/
public abbrev CopyFrame (A : Type) :=
  Prod CodeShape (Prod (Slice (CodeTree A)) (Prod Std.Usize (alloc.vec.Vec (CodeTree A))))

/-- The entries that a frame of `copy_items` has left. -/
public def copyRest {A : Type} (f : CopyFrame A) : List (CodeTree A) := f.2.1.val.drop f.2.2.1.val

section
variable {S E A : Type} (M : ChargeModel S E) (dup : A -> A) (z : number.Integer -> Int)

/-- What is left when the container of the shape `shape` has all its entries `all`, with the
frames below it, the nearest first. Without one, `all` is the result. -/
public def deliver : List (CopyFrame A) -> CopyShape -> List (SpecTree A) -> S ->
    Except E (Prod (List (SpecTree A)) S)
  | [], _, all, s => .ok (all, s)
  | f :: up, shape, all, s =>
    (copyItems M dup (treesOf z (copyRest f)) s).bind fun p =>
      deliver up (shapeOf z f.1) (treesOf z f.2.2.2.val ++ finish shape all :: p.1) p.2

/-- What is left when `f` is the top frame and `up` are the frames below it. -/
public def resume (f : CopyFrame A) (up : List (CopyFrame A)) (s : S) :
    Except E (Prod (List (SpecTree A)) S) :=
  (copyItems M dup (treesOf z (copyRest f)) s).bind fun p =>
    deliver M dup z up (shapeOf z f.1) (treesOf z f.2.2.2.val ++ p.1) p.2

private theorem except_bind_assoc {X Y Z : Type} (r : Except E X) (f : X -> Except E Y)
    (g : Y -> Except E Z) : (r.bind f).bind g = r.bind fun p => (f p).bind g := by
  cases r <;> rfl

variable {M dup z}

private theorem copyItems_entry {s s1 : S} (hm : M.charge 1 s = .ok s1) (t : SpecTree A)
    (l : List (SpecTree A)) : copyItems M dup (t :: l) s =
      (copyTree M dup t s1).bind fun p =>
        (copyItems M dup l p.2).bind fun q => .ok (p.1 :: q.1, q.2) := by
  simp only [copyItems, hm]
  rcases copyTree M dup t s1 with e | ⟨t1, s2⟩
  · rfl
  · dsimp only [Except.bind]
    rcases copyItems M dup l s2 with e | ⟨l1, s3⟩ <;> rfl

/-- At an entry, what is left is its copy, then the entries after it. -/
private theorem resume_entry {shape : CodeShape} {items : Slice (CodeTree A)}
    {next j : Std.Usize} {built : alloc.vec.Vec (CodeTree A)} {t : CodeTree A} {s s1 : S}
    (hm : M.charge 1 s = .ok s1) (hd : items.val.drop next.val = t :: items.val.drop j.val)
    (up : List (CopyFrame A)) : resume M dup z (shape, items, next, built) up s =
      (copyTree M dup (treeOf z t) s1).bind fun p =>
        (copyItems M dup (treesOf z (items.val.drop j.val)) p.2).bind fun q =>
          deliver M dup z up (shapeOf z shape) (treesOf z built.val ++ p.1 :: q.1) q.2 := by
  simp only [resume, copyRest, hd, treesOf, List.map_cons]
  rw [copyItems_entry hm, except_bind_assoc]
  refine congrArg (Except.bind _) (funext fun p => ?_)
  rw [except_bind_assoc]
  rfl
end

/-- A frame below the top: its next entry is under construction and not yet copied. -/
public def Waits {A : Type} (f : CopyFrame A) : Prop :=
  f.2.2.1.val <= f.2.1.val.length /\ f.2.2.2.val.length < f.2.2.1.val

/-! ### The steps of the walk -/

section
variable {A : Type} {inst : CodeAtom A} {frames rest : CopyFrames A} {shape : CodeShape}
  {items : Slice (CodeTree A)} {next j : Std.Usize} {built result : alloc.vec.Vec (CodeTree A)}
  {c c1 c2 : Ctx}

/-- A step of `copy_items` that goes on. -/
public theorem copyItemsLoop_cont {f1 : CopyFrames A} {r1 : alloc.vec.Vec (CodeTree A)}
    (h : value.collection.tree.copy_items_loop.body inst frames c result =
      ok (.cont (f1, c1, r1))) :
    value.collection.tree.copy_items_loop inst frames c result =
      value.collection.tree.copy_items_loop inst f1 c1 r1 := by
  conv => lhs; unfold value.collection.tree.copy_items_loop
  rw [loop_step]
  exact (bind_of_ok h _).trans rfl

/-- A step of `copy_items` that ends it. -/
public theorem copyItemsLoop_done {out : CodeOutcome (alloc.vec.Vec (CodeTree A))}
    (h : value.collection.tree.copy_items_loop.body inst frames c result = ok (.done out)) :
    value.collection.tree.copy_items_loop inst frames c result = ok out := by
  unfold value.collection.tree.copy_items_loop
  rw [loop_step]
  exact (bind_of_ok h _).trans rfl

/-- The copy walk is at the entry `entry` of the top frame, and the charge for this step has
succeeded. -/
public def AtEntry (frames rest : CopyFrames A) (shape : CodeShape) (items : Slice (CodeTree A))
    (next : Std.Usize) (built : alloc.vec.Vec (CodeTree A)) (entry : CodeTree A) (c c1 : Ctx) :
    Prop :=
  popFn _ frames = ok (some (shape, items, next, built), rest) /\
    chargeFn c 1#u64 = ok (.Ok (), c1) /\ next < Slice.len items /\
    Slice.index_usize items next = ok entry

/-- Unfolds the body of `copy_items` and runs it up to the match on the entry. -/
local macro "at_entry " h:term : tactic => `(tactic| (
  obtain ⟨hp, hc, hl, hi⟩ := $h
  unfold value.collection.tree.copy_items_loop.body
  calls [hp, hc, branch_ok ()]
  refine (ite_eq_left hl).trans ?_
  calls [hi]))

/-- `copy_items` with an empty stack. -/
public theorem copyBody_empty (hp : popFn _ frames = ok (none, rest)) :
    value.collection.tree.copy_items_loop.body inst frames c result =
      ok (.done (.Ok result, c)) := by
  unfold value.collection.tree.copy_items_loop.body
  calls [hp]
  rfl

/-- `copy_items` where the charge of a step fails. -/
public theorem copyBody_err {e : Err} {f : CopyFrame A} (hp : popFn _ frames = ok (some f, rest))
    (hc : chargeFn c 1#u64 = ok (.Err e, c1)) :
    value.collection.tree.copy_items_loop.body inst frames c result =
      ok (.done (.Err e, c1)) := by
  unfold value.collection.tree.copy_items_loop.body
  calls [hp, hc, branch_err e, residual_same e]
  rfl

/-- `copy_items` at a record whose names cannot be copied. -/
public theorem copyBody_record_err {e : Err} {names : alloc.vec.Vec String}
    {children : alloc.vec.Vec (CodeTree A)}
    (h : AtEntry frames rest shape items next built (.Record names children) c c1)
    (hk : value.collection.tree.copy_keys alloc.string.String.Insts.KalyxValueCollectionKeyKey
      (alloc.vec.Vec.deref names) c1 = ok (.Err e, c2)) :
    value.collection.tree.copy_items_loop.body inst frames c result =
      ok (.done (.Err e, c2)) := by
  at_entry h
  calls [hk, branch_err e, residual_same e]
  rfl

/-- `copy_items` at a map whose keys cannot be copied. -/
public theorem copyBody_map_err {e : Err} {keys : alloc.vec.Vec CodeMapKey}
    {children : alloc.vec.Vec (CodeTree A)}
    (h : AtEntry frames rest shape items next built (.Map keys children) c c1)
    (hk : value.collection.tree.copy_keys
      value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey
      (alloc.vec.Vec.deref keys) c1 = ok (.Err e, c2)) :
    value.collection.tree.copy_items_loop.body inst frames c result =
      ok (.done (.Err e, c2)) := by
  at_entry h
  calls [hk, branch_err e, residual_same e]
  rfl

/-- `finish` puts the entries into the container, and `take_children_of` takes them out
again, which is how the last frame becomes the result. -/
public theorem finish_children (z : number.Integer -> Int) (shape : CodeShape)
    (built : alloc.vec.Vec (CodeTree A)) :
    exists t, value.collection.tree.finish shape built = ok t /\
      treeOf z t = finish (shapeOf z shape) (treesOf z built.val) /\
      value.collection.tree.take_children_of t = ok built := by
  obtain ⟨t, ht, hv⟩ := (finishRefines A built).2.2.2.2 z shape
  refine ⟨t, ht, hv, ?_⟩
  unfold value.collection.tree.finish at ht
  unfold value.collection.tree.take_children_of value.collection.tree.take_children
  cases shape <;> simp only [Result.ok.injEq] at ht <;> subst ht <;>
    exact (bind_of_ok rfl _).trans rfl

/-- `copy_items` at the end of the last frame. -/
public theorem copyBody_last {rest1 : CopyFrames A} {t : CodeTree A}
    (hp : popFn _ frames = ok (some (shape, items, next, built), rest))
    (hc : chargeFn c 1#u64 = ok (.Ok (), c1)) (hl : Not (next.val < items.val.length))
    (ht : value.collection.tree.finish shape built = ok t)
    (hp1 : popFn _ rest = ok (none, rest1))
    (hr : value.collection.tree.take_children_of t = ok built) :
    value.collection.tree.copy_items_loop.body inst frames c result =
      ok (.cont (rest1, c1, built)) := by
  unfold value.collection.tree.copy_items_loop.body
  calls [hp, hc, branch_ok ()]
  refine (ite_eq_right (not_lt_len hl)).trans ?_
  calls [ht, hp1, hr]
  rfl

/-- `copy_items` at the end of a frame with another below it. -/
public theorem copyBody_up {rest1 f3 : CopyFrames A} {t : CodeTree A} {shape1 : CodeShape}
    {items1 : Slice (CodeTree A)} {next1 : Std.Usize} {built1 w : alloc.vec.Vec (CodeTree A)}
    (hp : popFn _ frames = ok (some (shape, items, next, built), rest))
    (hc : chargeFn c 1#u64 = ok (.Ok (), c1)) (hl : Not (next.val < items.val.length))
    (ht : value.collection.tree.finish shape built = ok t)
    (hp1 : popFn _ rest = ok (some (shape1, items1, next1, built1), rest1))
    (hw : alloc.vec.Vec.push built1 t = ok w)
    (hf : alloc.vec.Vec.push rest1 (shape1, items1, next1, w) = ok f3) :
    value.collection.tree.copy_items_loop.body inst frames c result =
      ok (.cont (f3, c1, result)) := by
  unfold value.collection.tree.copy_items_loop.body
  calls [hp, hc, branch_ok ()]
  refine (ite_eq_right (not_lt_len hl)).trans ?_
  calls [ht, hp1, hw, hf]
  rfl

/-- What the step `step` at an entry does, against the copy `spec` of the entry: both fail;
or the copy is made and the top frame moves on; or the entries of the container are pushed
over the top frame, which moves on. `steps` are the steps inside the entry. -/
public def CopyStep {S E : Type} (R : Reading S E) (M : ChargeModel S E) (dup : A -> A)
    (z : number.Integer -> Int) (rest : CopyFrames A) (shape : CodeShape)
    (items : Slice (CodeTree A)) (j : Std.Usize) (built result : alloc.vec.Vec (CodeTree A))
    (c1 : Ctx) (s1 : S) (steps : Nat)
    (step : Result (ControlFlow
      (Prod (CopyFrames A) (Prod Ctx (alloc.vec.Vec (CodeTree A))))
      (CodeOutcome (alloc.vec.Vec (CodeTree A)))))
    (spec : Except E (Prod (SpecTree A) S)) : Prop :=
  (exists e c2 x, step = ok (.done (.Err e, c2)) /\ spec = .error x /\ R.seen e c2 x) \/
  (exists t w f2, step = ok (.cont (f2, c1, result)) /\
    f2.val = rest.val ++ [(shape, items, j, w)] /\ w.val = built.val ++ [t] /\
    spec = .ok (treeOf z t, s1)) \/
  (exists shape1 children zero empty f3 c2 s2, step = ok (.cont (f3, c2, result)) /\
    f3.val = rest.val ++ [(shape, items, j, built)] ++ [(shape1, children, zero, empty)] /\
    zero.val = 0 /\ empty.val = [] /\ steps = itemsSteps (treesOf z children.val) /\
    spec = (copyItems M dup (treesOf z children.val) s2).bind
      (fun p => .ok (finish (shapeOf z shape1) p.1, p.2)) /\ R.sees c2 s2)

section
variable {S E : Type} {R : Reading S E} {M : ChargeModel S E} {dup : A -> A}
  {z : number.Integer -> Int} {s1 : S}

/-- A container whose entries are pushed. -/
private theorem copyStep_enter {step} {spec : Except E (Prod (SpecTree A) S)} {steps : Nat}
    (children : alloc.vec.Vec (CodeTree A)) (shape1 : CodeShape) {s2 : S}
    (room : rest.val.length + steps + 1 <= Usize.max)
    (hsteps : steps = itemsSteps (treesOf z children.val))
    (hspec : spec = (copyItems M dup (treesOf z children.val) s2).bind
      (fun p => .ok (finish (shapeOf z shape1) p.1, p.2))) (hs2 : R.sees c2 s2)
    (hstep : forall f2 f3, alloc.vec.Vec.push rest (shape, items, j, built) = ok f2 ->
      alloc.vec.Vec.push f2 (shape1, alloc.vec.Vec.deref children, 0#usize,
        alloc.vec.Vec.new (CodeTree A)) = ok f3 -> step = ok (.cont (f3, c2, result))) :
    CopyStep R M dup z rest shape items j built result c1 s1 steps step spec := by
  have hpos := steps_pos (treesOf z children.val)
  obtain ⟨f2, hf2, hv2⟩ := push_ok rest (shape, items, j, built) (by omega)
  obtain ⟨f3, hf3, hv3⟩ := push_ok f2 (shape1, alloc.vec.Vec.deref children, 0#usize,
    alloc.vec.Vec.new (CodeTree A)) (by
      rw [hv2, List.length_append, List.length_singleton]; omega)
  refine .inr (.inr ⟨shape1, _, _, _, f3, c2, s2, hstep f2 f3 hf2 hf3, by rw [hv3, hv2],
    zero_val, by simp, ?_, ?_, hs2⟩)
  · rw [deref_val]; exact hsteps
  · rw [deref_val]; exact hspec

/-- `copy_items` at an entry. -/
public theorem copyBody_entry (hM : ChargeRefines chargeFn M R) (hclone : StringClone cloneFn)
    (hkey : MapKeyCopies keyCopyFn) (hdup : AtomDuplicates inst dup) {t : CodeTree A}
    (h : AtEntry frames rest shape items next built t c c1) (hj : next + 1#usize = ok j)
    (hs1 : R.sees c1 s1) (hb : built.val.length < Usize.max)
    (room : rest.val.length + treeSteps (treeOf z t) + 1 <= Usize.max) :
    CopyStep R M dup z rest shape items j built result c1 s1 (treeSteps (treeOf z t))
      (value.collection.tree.copy_items_loop.body inst frames c result)
      (copyTree M dup (treeOf z t) s1) := by
  cases t with
  | Atom a =>
    obtain ⟨w, hw, hwv⟩ := push_ok built (value.collection.tree.Tree.Atom (dup a)) hb
    obtain ⟨f2, hf2, hv2⟩ := push_ok rest (shape, items, j, w) (by omega)
    refine .inr (.inl ⟨_, w, f2, ?_, hv2, hwv, rfl⟩)
    at_entry h
    calls [hdup a, hw, hj, hf2]
    rfl
  | Text a =>
    obtain ⟨w, hw, hwv⟩ := push_ok built (value.collection.tree.Tree.Text a) hb
    obtain ⟨f2, hf2, hv2⟩ := push_ok rest (shape, items, j, w) (by omega)
    refine .inr (.inl ⟨_, w, f2, ?_, hv2, hwv, rfl⟩)
    at_entry h
    calls [hclone a, hw, hj, hf2]
    rfl
  | List children =>
    refine copyStep_enter children .List room (by simp only [treeOf, treeSteps, vecOf_eq]) ?_ hs1
      fun f2 f3 hf2 hf3 => ?_
    · simp only [treeOf, vecOf_eq, copyTree]
      cases copyItems M dup (treesOf z children.val) s1 <;> rfl
    · at_entry h
      calls [hj, hf2, hf3]
      rfl
  | Tuple children =>
    refine copyStep_enter children .Tuple room (by simp only [treeOf, treeSteps, vecOf_eq]) ?_ hs1
      fun f2 f3 hf2 hf3 => ?_
    · simp only [treeOf, vecOf_eq, copyTree]
      cases copyItems M dup (treesOf z children.val) s1 <;> rfl
    · at_entry h
      calls [hj, hf2, hf3]
      rfl
  | Record names children =>
    rcases gives_cases (copyKeys_refines hM (inst :=
        alloc.string.String.Insts.KalyxValueCollectionKeyKey)
        (fun k => (string_copy k).trans (hclone k)) names hs1) with
      ⟨e, c2, x, hk, hm, hx⟩ | ⟨v, c2, s2, hk, hm, hs2⟩
    · exact .inl ⟨e, c2, x, copyBody_record_err h hk, by simp only [treeOf, copyTree, hm], hx⟩
    · refine copyStep_enter children (.Record v) room
        (by simp only [treeOf, treeSteps, vecOf_eq]) ?_ hs2 fun f2 f3 hf2 hf3 => ?_
      · simp only [treeOf, vecOf_eq, copyTree, hm]
        cases copyItems M dup (treesOf z children.val) s2 <;> rfl
      · at_entry h
        calls [hk, branch_ok v, hj, hf2, hf3]
        rfl
  | Map keys children =>
    rcases gives_cases (copyKeys_refines hM (inst :=
        value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey) hkey keys hs1) with
      ⟨e, c2, x, hk, hm, hx⟩ | ⟨v, c2, s2, hk, hm, hs2⟩
    · exact .inl ⟨e, c2, x, copyBody_map_err h hk,
        by simp only [treeOf, copyTree, copyKeys_map, hm, Except.map], hx⟩
    · refine copyStep_enter children (.Map v) room
        (by simp only [treeOf, treeSteps, vecOf_eq]) ?_ hs2 fun f2 f3 hf2 hf3 => ?_
      · simp only [treeOf, vecOf_eq, copyTree, copyKeys_map, hm, Except.map]
        cases copyItems M dup (treesOf z children.val) s2 <;> rfl
      · at_entry h
        calls [hk, branch_ok v, hj, hf2, hf3]
        rfl
end
end

/-- `copy_items` from any stack: `f` is the top frame and `up` are the frames below it, the
nearest first. -/
public theorem copyItemsLoop_refines {S E A : Type} (hpop : PopsLast popFn)
    (hclone : StringClone cloneFn) (hkey : MapKeyCopies keyCopyFn) {M : ChargeModel S E}
    {R : Reading S E} (hM : ChargeRefines chargeFn M R) {inst : CodeAtom A} {dup : A -> A}
    (hdup : AtomDuplicates inst dup) (z : number.Integer -> Int) (n : Nat) :
    forall (f : CopyFrame A) (up : List (CopyFrame A)) (frames : CopyFrames A) (c : Ctx) (s : S)
      (result : alloc.vec.Vec (CodeTree A)),
      frames.val = (f :: up).reverse -> stepsLeft z copyRest (f :: up) <= n ->
      stepsLeft z copyRest (f :: up) <= Usize.max -> f.2.2.1.val <= f.2.1.val.length ->
      f.2.2.2.val.length <= f.2.2.1.val -> (forall g, List.Mem g up -> Waits g) -> R.sees c s ->
        Gives R (fun v => treesOf z v.val)
          (value.collection.tree.copy_items_loop inst frames c result) (resume M dup z f up s) := by
  induction n with
  | zero =>
    intro f up _ _ _ _ _ hn
    have := length_le_stepsLeft z copyRest (f :: up)
    simp only [List.length_cons] at this
    omega
  | succ n ih =>
    intro f up frames c s result hframes hn hmax hnext hbuilt hup hs
    obtain ⟨shape, items, next, built⟩ := f
    dsimp only at hnext hbuilt
    rw [List.reverse_cons] at hframes
    obtain ⟨rest, hp, hrest⟩ := hpop _ frames
    rw [hframes, List.getLast?_concat] at hp
    rw [hframes, List.dropLast_concat] at hrest
    have hrl : rest.val.length = up.length := by rw [hrest, List.length_reverse]
    have hlu := length_le_stepsLeft z copyRest up
    have himax := items.property
    simp only [stepsLeft, copyRest] at hn hmax
    rcases charge_cases hM hs one_val with ⟨e, c1, x, hc, hm, hx⟩ | ⟨c1, s1, hc, hm, hs1⟩
    · refine gives_err (copyItemsLoop_done (copyBody_err hp hc)) ?_ hx
      have : copyItems M dup (treesOf z (items.val.drop next.val)) s = .error x := by
        cases treesOf z (items.val.drop next.val) <;> simp only [copyItems, hm]
      simp only [resume, copyRest, this]
      rfl
    by_cases hl : next.val < items.val.length
    · obtain ⟨t, ht⟩ : exists t, items.val[next.val]? = some t :=
        ⟨_, List.getElem?_eq_getElem hl⟩
      obtain ⟨j, hj, hjv⟩ := succ_ok next hl himax
      have hd := drop_entry ht hjv
      rw [stepsLeft_entry z hd] at hn hmax
      have hpos := steps_pos (treesOf z (items.val.drop j.val))
      rw [resume_entry hm hd]
      rcases copyBody_entry (result := result) (M := M) (z := z) hM hclone hkey hdup
          ⟨hp, hc, lt_len hl, index_ok ht⟩ hj hs1 (by omega) (by omega) with
        ⟨e, c2, x, hstep, hspec, hx⟩ | ⟨t1, w, f2, hstep, hf2, hw, hspec⟩ |
        ⟨shape1, children, zero, empty, f3, c2, s2, hstep, hf3, hzero, hempty, hsteps, hspec, hs2⟩
      · exact gives_err (copyItemsLoop_done hstep) (by rw [hspec]; rfl) hx
      · obtain ⟨out, ho, hO⟩ := ih (shape, items, j, w) up f2 c1 s1 result
          (by rw [hf2, hrest, List.reverse_cons]) (by simp only [stepsLeft, copyRest]; omega)
          (by simp only [stepsLeft, copyRest]; omega) (by dsimp only; omega)
          (by dsimp only; rw [hw, List.length_append, List.length_singleton]; omega) hup hs1
        refine ⟨out, (copyItemsLoop_cont hstep).trans ho, ?_⟩
        rw [hspec]
        have : resume M dup z (shape, items, j, w) up s1 =
            (copyItems M dup (treesOf z (items.val.drop j.val)) s1).bind fun q =>
              deliver M dup z up (shapeOf z shape) (treesOf z built.val ++ treeOf z t1 :: q.1)
                q.2 := by
          simp only [resume, copyRest, hw, treesOf, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.singleton_append]
        rw [this] at hO
        exact hO
      · have hcs : stepsLeft z copyRest ((shape1, children, zero, empty) ::
            (shape, items, j, built) :: up) = itemsSteps (treesOf z children.val) +
              (itemsSteps (treesOf z (items.val.drop j.val)) + stepsLeft z copyRest up) := by
          simp only [stepsLeft, copyRest, hzero, List.drop_zero]
        obtain ⟨out, ho, hO⟩ := ih (shape1, children, zero, empty) ((shape, items, j, built) :: up)
          f3 c2 s2 result (by rw [hf3, hrest, List.reverse_cons, List.reverse_cons])
          (by rw [hcs]; omega) (by rw [hcs]; omega) (by dsimp only; omega)
          (by dsimp only; rw [hempty, List.length_nil]; omega)
          (by
            intro g hg
            rcases List.mem_cons.1 hg with rfl | hg
            · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            · exact hup g hg) hs2
        refine ⟨out, (copyItemsLoop_cont hstep).trans ho, ?_⟩
        rw [hspec, except_bind_assoc]
        simp only [resume, copyRest, hzero, List.drop_zero, hempty, treesOf, List.map_nil,
          List.nil_append] at hO
        exact hO
    · obtain ⟨t, ht, htv, htc⟩ := finish_children z shape built
      have hspec : resume M dup z (shape, items, next, built) up s =
          deliver M dup z up (shapeOf z shape) (treesOf z built.val) s1 := by
        simp only [resume, copyRest, List.drop_eq_nil_of_le (Nat.le_of_not_lt hl), treesOf,
          List.map_nil, copyItems, hm, Except.bind, List.append_nil]
      rw [hspec]
      have hpos := steps_pos (treesOf z (items.val.drop next.val))
      obtain ⟨rest1, hp1, hrest1⟩ := hpop _ rest
      cases up with
      | nil =>
        rw [hrest, List.reverse_nil] at hp1 hrest1
        obtain ⟨rest2, hp2, _⟩ := hpop _ rest1
        rw [hrest1] at hp2
        exact gives_ok ((copyItemsLoop_cont (copyBody_last hp hc hl ht hp1 htc)).trans
          (copyItemsLoop_done (copyBody_empty hp2))) rfl hs1
      | cons g up =>
        obtain ⟨shape1, items1, next1, built1⟩ := g
        obtain ⟨hg1, hg2⟩ := hup _ (.head _)
        dsimp only at hg1 hg2
        have hi1 := items1.property
        rw [hrest, List.reverse_cons, List.getLast?_concat] at hp1
        rw [hrest, List.reverse_cons, List.dropLast_concat] at hrest1
        simp only [List.length_cons] at hlu
        obtain ⟨w, hw, hwv⟩ := push_ok built1 t (by omega)
        obtain ⟨f3, hf3, hv3⟩ := push_ok rest1 (shape1, items1, next1, w) (by
          rw [hrest1, List.length_reverse]; omega)
        obtain ⟨out, ho, hO⟩ := ih (shape1, items1, next1, w) up f3 c1 s1 result
          (by rw [hv3, hrest1, List.reverse_cons])
          (by simp only [stepsLeft, copyRest] at hn ⊢; omega)
          (by simp only [stepsLeft, copyRest] at hmax ⊢; omega) hg1
          (by dsimp only; rw [hwv, List.length_append, List.length_singleton]; omega)
          (fun g hg => hup g (.tail _ hg)) hs1
        refine ⟨out, (copyItemsLoop_cont (copyBody_up hp hc hl ht hp1 hw hf3)).trans ho, ?_⟩
        have : resume M dup z (shape1, items1, next1, w) up s1 =
            deliver M dup z ((shape1, items1, next1, built1) :: up) (shapeOf z shape)
              (treesOf z built.val) s1 := by
          have htv1 : finish (shapeOf z shape) (built.val.map (treeOf z)) = treeOf z t := htv.symm
          simp only [resume, deliver, copyRest, hwv, htv1, treesOf, List.map_append,
            List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
        rw [this] at hO
        exact hO

/-- The top frame has an entry next, and the charge for the step succeeds. -/
private theorem atEntry_of_next {A : Type} (hpop : PopsLast popFn) {frames : CopyFrames A}
    {entry : CodeTree A} (h : NextEntry frames entry) {c c1 : Ctx}
    (hc : chargeFn c 1#u64 = ok (.Ok (), c1)) :
    exists rest shape items next built, AtEntry frames rest shape items next built entry c c1 := by
  obtain ⟨shape, items, next, built, hlast, hentry⟩ := h
  obtain ⟨rest, hp, _⟩ := hpop _ frames
  rw [hlast] at hp
  exact ⟨rest, shape, items, next, built, hp, hc, lt_len (index_lt hentry), index_ok hentry⟩

/-- Proves `CopyItemsRefines`. -/
public theorem copyItemsRefines : CopyItemsRefines := by
  refine ⟨⟨?_, ?_⟩, fun hpop => ⟨?_, ?_, ?_⟩⟩
  · intro K inst keys c c1 e hne hc
    exact copyKeysLoop_done (copyKeysBody_err (by
      rw [zero_val]; exact List.length_pos_iff.2 hne) hc)
  · intro K inst keys copies index c c1 e hi hc
    exact copyKeysLoop_done (copyKeysBody_err hi hc)
  · intro A inst items c c1 e hc
    obtain ⟨frames, hf, hv⟩ := push_ok (alloc.vec.Vec.new (CopyFrame A))
      (value.collection.tree.CopyShape.List, items, 0#usize, alloc.vec.Vec.new (CodeTree A))
      (by simpa using usize_max_pos)
    obtain ⟨rest, hp, _⟩ := hpop _ frames
    rw [hv, List.getLast?_concat] at hp
    unfold value.collection.tree.copy_items
    calls [hf]
    unfold value.collection.tree.copy_items_loop
    rw [loop_step]
    refine (bind_of_ok (a := .done (.Err e, c1)) ?_ _).trans rfl
    unfold value.collection.tree.copy_items_loop.body
    calls [hp, hc, branch_err e, residual_same e]
    rfl
  · intro A inst frames result c c1 c2 e
    refine ⟨fun hne hc => ?_, fun names children h hc hk => ?_, fun keys children h hc hk => ?_⟩
    · obtain ⟨rest, hp, _⟩ := hpop _ frames
      rw [List.getLast?_eq_some_getLast hne] at hp
      exact copyItemsLoop_done (copyBody_err hp hc)
    · obtain ⟨_, _, _, _, _, h⟩ := atEntry_of_next hpop h hc
      exact copyItemsLoop_done (copyBody_record_err h hk)
    · obtain ⟨_, _, _, _, _, h⟩ := atEntry_of_next hpop h hc
      exact copyItemsLoop_done (copyBody_map_err h hk)
  · intro hclone hkey S E M R hM A inst dup hdup z items hsteps c s hs
    obtain ⟨frames, hf, hv⟩ := push_ok (alloc.vec.Vec.new (CopyFrame A))
      (value.collection.tree.CopyShape.List, items, 0#usize, alloc.vec.Vec.new (CodeTree A))
      (by simpa using usize_max_pos)
    have hrest : copyRest ((value.collection.tree.CopyShape.List, items, 0#usize,
        alloc.vec.Vec.new (CodeTree A)) : CopyFrame A) = items.val := by
      unfold copyRest
      rw [zero_val, List.drop_zero]
    obtain ⟨out, ho, hO⟩ := copyItemsLoop_refines hpop hclone hkey hM hdup z _
      (value.collection.tree.CopyShape.List, items, 0#usize, alloc.vec.Vec.new (CodeTree A)) []
      frames c s (alloc.vec.Vec.new (CodeTree A)) (by rw [hv]; simp) (Nat.le_refl _)
      (by simp only [stepsLeft, hrest]; exact hsteps) (by simp) (by simp)
      (fun g hg => by cases hg) hs
    refine ⟨out, ?_, ?_⟩
    · unfold value.collection.tree.copy_items
      calls [hf]
      exact ho
    · have : resume M dup z ((value.collection.tree.CopyShape.List, items, 0#usize,
          alloc.vec.Vec.new (CodeTree A)) : CopyFrame A) [] s =
            copyItems M dup (treesOf z items.val) s := by
        unfold resume
        rw [hrest]
        cases copyItems M dup (treesOf z items.val) s with
        | error e => rfl
        | ok p => simp [Except.bind, deliver, treesOf]
      rw [this] at hO
      exact hO

/-! ## Comparing -/

/-- A frame of `equal_walk`: the entries of two containers and the next position. -/
public abbrev PairFrame (A : Type) :=
  Prod (Slice (CodeTree A)) (Prod (Slice (CodeTree A)) Std.Usize)

/-- The entries that a frame of `equal_walk` has left on the left. -/
public def pairRest {A : Type} (f : PairFrame A) : List (CodeTree A) := f.1.val.drop f.2.2.val

/-- The entries that a frame of `equal_walk` has left on the right. -/
public def pairRestRight {A : Type} (f : PairFrame A) : List (CodeTree A) :=
  f.2.1.val.drop f.2.2.val

/-- Two containers with the same number of entries, whose strings left to compare fit. -/
public def PairFits {A : Type} (z : number.Integer -> Int) (f : PairFrame A) : Prop :=
  f.1.val.length = f.2.1.val.length /\ StringsFit (treesOf z (pairRest f)) /\
    StringsFit (treesOf z (pairRestRight f))

/-! ### What the walk has left to do -/

/-- Goes on with `next` unless the comparison failed or answered `false`. -/
public def onward {S E : Type} (next : Truth -> S -> Except E (Prod Truth S)) :
    Except E (Prod Truth S) -> Except E (Prod Truth S)
  | .error e => .error e
  | .ok (.false, s) => .ok (.false, s)
  | .ok (.true, s) => next .true s
  | .ok (.unknown, s) => next .unknown s

section
variable {S E A : Type} (M : ChargeModel S E) (same : A -> A -> S -> Except E (Prod Truth S))
  (mapKeyLen : MapKey -> Nat) (z : number.Integer -> Int)

/-- What is left to compare with a stack, its top first, and the answer so far. -/
public def runPairs : List (PairFrame A) -> Truth -> S -> Except E (Prod Truth S)
  | [], acc, s => .ok (acc, s)
  | f :: up, acc, s => onward (fun a s1 => runPairs up a s1)
      (equalWalk M same mapKeyLen (treesOf z (pairRest f)) (treesOf z (pairRestRight f)) acc s)
end

private theorem onward_ok {S E : Type} (next : Truth -> S -> Except E (Prod Truth S)) {a : Truth}
    (h : Not (a = .false)) (s : S) : onward next (.ok (a, s)) = next a s := by
  cases a with
  | true => rfl
  | false => exact absurd rfl h
  | unknown => rfl

private theorem onward_onward {S E : Type} (f g : Truth -> S -> Except E (Prod Truth S))
    (r : Except E (Prod Truth S)) :
    onward f (onward g r) = onward (fun a s => onward f (g a s)) r := by
  rcases r with e | ⟨a, s⟩
  · rfl
  · cases a <;> rfl

private theorem onward_return {S E : Type} (r : Except E (Prod Truth S)) :
    onward (fun a s => .ok (a, s)) r = r := by
  rcases r with e | ⟨a, s⟩
  · rfl
  · cases a <;> rfl

section
variable {S E A : Type} {M : ChargeModel S E} {same : A -> A -> S -> Except E (Prod Truth S)}
  {mapKeyLen : MapKey -> Nat}

private theorem equalWalk_err {s : S} {x : E} (hm : M.charge 1 s = .error x) {acc : Truth} :
    forall l r : List (SpecTree A), l.length = r.length ->
      equalWalk M same mapKeyLen l r acc s = .error x
  | [], [], _ => by simp only [equalWalk, hm]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, _ => by simp only [equalWalk, hm]

private theorem equalWalk_entry {s s1 : S} (hm : M.charge 1 s = .ok s1) {acc : Truth}
    (t u : SpecTree A) (l r : List (SpecTree A)) :
    equalWalk M same mapKeyLen (t :: l) (u :: r) acc s =
      onward (fun a s2 => equalWalk M same mapKeyLen l r a s2)
        (equalTree M same mapKeyLen t u acc s1) := by
  simp only [equalWalk, hm]
  rcases equalTree M same mapKeyLen t u acc s1 with e | ⟨a, s2⟩
  · rfl
  · cases a <;> rfl
end

/-! ### The steps of the walk -/

/-- The units charged for two strings of the lengths `la` and `lb`. -/
public abbrev textUnits (la lb : Std.Usize) : Std.U64 :=
  core.num.U64.saturating_add
    (if UScalar.cast .U64 la < UScalar.cast .U64 lb
      then UScalar.cast .U64 la else UScalar.cast .U64 lb) 1#u64

private theorem textUnits_val {a b : String} {la lb : Std.Usize} (ha : la.val = a.utf8ByteSize)
    (hb : lb.val = b.utf8ByteSize) (fa : StringFits a) (fb : StringFits b) :
    (textUnits la lb).val = smaller a.utf8ByteSize b.utf8ByteSize + 1 := by
  have ca := cast_len ha fa
  have cb := cast_len hb fb
  rw [textUnits, units_val ca.2 cb.2, ca.1, cb.1]

private theorem ne_ok (heq : StringEq eqFn) (a b : String) :
    core.cmp.impls.PartialEqShared.ne alloc.string.String.Insts.CoreCmpPartialEqString a b =
      ok (!(a == b)) := by
  show core.cmp.PartialEq.ne.default eqFn a b = _
  unfold core.cmp.PartialEq.ne.default
  calls [heq a b]
  cases a == b <;> rfl

private theorem len_eq_iff {T : Type} (v w : alloc.vec.Vec T) :
    alloc.vec.Vec.len v = alloc.vec.Vec.len w <-> v.val.length = w.val.length :=
  ⟨fun h => by simpa using congrArg UScalar.val h,
    fun h => UScalar.eq_of_val_eq (by simpa using h)⟩

section
variable {A : Type} {inst : CodeAtom A} {pairs rest p2 : PairFrames A} {answer : CodeTruth}
  {c c1 c2 : Ctx}

/-- A step of `equal_walk` that goes on. -/
public theorem equalWalkLoop_cont {p1 : PairFrames A} {a1 : CodeTruth}
    (h : value.collection.tree.equal_walk_loop.body inst pairs c answer =
      ok (.cont (p1, c1, a1))) :
    value.collection.tree.equal_walk_loop inst pairs c answer =
      value.collection.tree.equal_walk_loop inst p1 c1 a1 := by
  conv => lhs; unfold value.collection.tree.equal_walk_loop
  rw [loop_step]
  exact (bind_of_ok h _).trans rfl

/-- A step of `equal_walk` that ends it. -/
public theorem equalWalkLoop_done {out : CodeOutcome CodeTruth}
    (h : value.collection.tree.equal_walk_loop.body inst pairs c answer = ok (.done out)) :
    value.collection.tree.equal_walk_loop inst pairs c answer = ok out := by
  unfold value.collection.tree.equal_walk_loop
  rw [loop_step]
  exact (bind_of_ok h _).trans rfl

/-- The comparison walk is at the pair of `left` and `right`: the top frame is popped, the
charge for this step has succeeded, and the frame is pushed again at its next position,
which gives `p2`. -/
public def AtPair (pairs p2 : PairFrames A) (left right : CodeTree A) (c c1 : Ctx) : Prop :=
  exists xs ys next j rest, popFn _ pairs = ok (some (xs, ys, next), rest) /\
    chargeFn c 1#u64 = ok (.Ok (), c1) /\ next < Slice.len xs /\ next + 1#usize = ok j /\
    alloc.vec.Vec.push rest (xs, ys, j) = ok p2 /\ Slice.index_usize xs next = ok left /\
    Slice.index_usize ys next = ok right

/-- Unfolds the body of `equal_walk` and runs it up to the match on the two entries. -/
local macro "at_pair " h:term : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _, hp, hc, hl, hj, hp2, hx, hy⟩ := $h
  unfold value.collection.tree.equal_walk_loop.body
  calls [hp, hc, branch_ok ()]
  refine (ite_eq_left hl).trans ?_
  calls [hj, hp2, hx, hy]))

/-- `equal_walk` with an empty stack. -/
public theorem equalBody_empty (hp : popFn _ pairs = ok (none, rest)) :
    value.collection.tree.equal_walk_loop.body inst pairs c answer =
      ok (.done (.Ok answer, c)) := by
  unfold value.collection.tree.equal_walk_loop.body
  calls [hp]
  rfl

/-- `equal_walk` where the charge of a step fails. -/
public theorem equalBody_err {e : Err} {f : PairFrame A} (hp : popFn _ pairs = ok (some f, rest))
    (hc : chargeFn c 1#u64 = ok (.Err e, c1)) :
    value.collection.tree.equal_walk_loop.body inst pairs c answer =
      ok (.done (.Err e, c1)) := by
  unfold value.collection.tree.equal_walk_loop.body
  calls [hp, hc, branch_err e, residual_same e]
  rfl

/-- `equal_walk` at the end of a frame. -/
public theorem equalBody_end {xs ys : Slice (CodeTree A)} {next : Std.Usize}
    (hp : popFn _ pairs = ok (some (xs, ys, next), rest))
    (hc : chargeFn c 1#u64 = ok (.Ok (), c1)) (hl : Not (next.val < xs.val.length)) :
    value.collection.tree.equal_walk_loop.body inst pairs c answer =
      ok (.cont (rest, c1, answer)) := by
  unfold value.collection.tree.equal_walk_loop.body
  calls [hp, hc, branch_ok ()]
  exact ite_eq_right (not_lt_len hl)

/-- `equal_walk` at two strings where the charge for them fails. -/
public theorem equalBody_texts_err {a b : String} {la lb : Std.Usize} {e : Err}
    (h : AtPair pairs p2 (.Text a) (.Text b) c c1) (ha : lenFn a = ok la) (hb : lenFn b = ok lb)
    (hc : chargeFn c1 (textUnits la lb) = ok (.Err e, c2)) :
    value.collection.tree.equal_walk_loop.body inst pairs c answer =
      ok (.done (.Err e, c2)) := by
  at_pair h
  calls [ha, lift_ok _, hb, lift_ok _, smaller_eq _ _, lift_ok _, hc, branch_err e,
    residual_same e]
  rfl

/-- `equal_walk` at two records where the comparison of the names fails. -/
public theorem equalBody_records_err {ks ls : alloc.vec.Vec String}
    {cs ds : alloc.vec.Vec (CodeTree A)} {e : Err}
    (h : AtPair pairs p2 (.Record ks cs) (.Record ls ds) c c1)
    (hl : cs.val.length = ds.val.length)
    (hk : value.collection.tree.same_keys alloc.string.String.Insts.KalyxValueCollectionKeyKey
      (alloc.vec.Vec.deref ks) (alloc.vec.Vec.deref ls) c1 = ok (.Err e, c2)) :
    value.collection.tree.equal_walk_loop.body inst pairs c answer =
      ok (.done (.Err e, c2)) := by
  at_pair h
  refine (ite_eq_left ((len_eq_iff cs ds).2 hl)).trans ?_
  calls [hk, branch_err e, residual_same e]
  rfl

/-- `equal_walk` at two maps where the comparison of the keys fails. -/
public theorem equalBody_maps_err {ks ls : alloc.vec.Vec CodeMapKey}
    {cs ds : alloc.vec.Vec (CodeTree A)} {e : Err}
    (h : AtPair pairs p2 (.Map ks cs) (.Map ls ds) c c1) (hl : cs.val.length = ds.val.length)
    (hk : value.collection.tree.same_keys
      value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey
      (alloc.vec.Vec.deref ks) (alloc.vec.Vec.deref ls) c1 = ok (.Err e, c2)) :
    value.collection.tree.equal_walk_loop.body inst pairs c answer =
      ok (.done (.Err e, c2)) := by
  at_pair h
  refine (ite_eq_left ((len_eq_iff cs ds).2 hl)).trans ?_
  calls [hk, branch_err e, residual_same e]
  rfl

/-- What the step `step` at a pair of entries does, against their comparison `spec`: both
fail; or both answer `false`; or the walk moves on with the answer of `spec`; or the entries
of two containers are pushed. `p2` is the stack that has moved on, `steps` are the steps
inside the left entry. -/
public def EqualStep {S E : Type} (R : Reading S E) (M : ChargeModel S E)
    (same : A -> A -> S -> Except E (Prod Truth S)) (mapKeyLen : MapKey -> Nat)
    (z : number.Integer -> Int) (p2 : PairFrames A) (answer : CodeTruth) (steps : Nat)
    (step : Result (ControlFlow (Prod (PairFrames A) (Prod Ctx CodeTruth))
      (CodeOutcome CodeTruth)))
    (spec : Except E (Prod Truth S)) : Prop :=
  (exists e c2 x, step = ok (.done (.Err e, c2)) /\ spec = .error x /\ R.seen e c2 x) \/
  (exists c2 s2, step = ok (.done (.Ok .False, c2)) /\ spec = .ok (.false, s2) /\
    R.sees c2 s2) \/
  (exists a c2 s2, step = ok (.cont (p2, c2, a)) /\ Not (truthOf a = .false) /\
    spec = .ok (truthOf a, s2) /\ R.sees c2 s2) \/
  (exists cs ds zero p3 c2 s2, step = ok (.cont (p3, c2, answer)) /\
    p3.val = p2.val ++ [(cs, ds, zero)] /\ zero.val = 0 /\ cs.val.length = ds.val.length /\
    steps = itemsSteps (treesOf z cs.val) /\ StringsFit (treesOf z cs.val) /\
    StringsFit (treesOf z ds.val) /\
    spec = equalWalk M same mapKeyLen (treesOf z cs.val) (treesOf z ds.val) (truthOf answer) s2 /\
    R.sees c2 s2)

section
variable {S E : Type} {R : Reading S E} {M : ChargeModel S E}
  {same : A -> A -> S -> Except E (Prod Truth S)} {mapKeyLen : MapKey -> Nat}
  {z : number.Integer -> Int} {s1 : S}

/-- Two containers whose entries are pushed. -/
private theorem equalStep_enter {step} {spec : Except E (Prod Truth S)} {steps : Nat}
    (cs ds : alloc.vec.Vec (CodeTree A)) {s2 : S} (room : p2.val.length + steps <= Usize.max)
    (hsteps : steps = itemsSteps (treesOf z cs.val)) (hl : cs.val.length = ds.val.length)
    (fc : StringsFit (treesOf z cs.val)) (fd : StringsFit (treesOf z ds.val))
    (hspec : spec = equalWalk M same mapKeyLen (treesOf z cs.val) (treesOf z ds.val)
      (truthOf answer) s2) (hs2 : R.sees c2 s2)
    (hstep : forall p3, alloc.vec.Vec.push p2 (alloc.vec.Vec.deref cs, alloc.vec.Vec.deref ds,
      0#usize) = ok p3 -> step = ok (.cont (p3, c2, answer))) :
    EqualStep R M same mapKeyLen z p2 answer steps step spec := by
  have hpos := steps_pos (treesOf z cs.val)
  obtain ⟨p3, hp3, hv3⟩ := push_ok p2 (alloc.vec.Vec.deref cs, alloc.vec.Vec.deref ds, 0#usize)
    (by omega)
  refine .inr (.inr (.inr ⟨_, _, _, p3, c2, s2, hstep p3 hp3, hv3, zero_val, ?_⟩))
  rw [deref_val, deref_val]
  exact ⟨hl, hsteps, fc, fd, hspec, hs2⟩

/-- `equal_walk` at two atoms, if it keeps the answer `Unknown` where the comparison of the
two atoms gives it. -/
public theorem equalBody_atoms (hsame : AtomCompares R inst same) {p q : A}
    (h : AtPair pairs p2 (.Atom p) (.Atom q) c c1) (hs1 : R.sees c1 s1)
    (hans : Not (truthOf answer = .false))
    (unknown : forall c2, inst.same p q c1 = ok (.Ok .Unknown, c2) ->
      value.collection.tree.equal_walk_loop.body inst pairs c answer =
        ok (.cont (p2, c2, .Unknown))) (steps : Nat) :
    EqualStep R M same mapKeyLen z p2 answer steps
      (value.collection.tree.equal_walk_loop.body inst pairs c answer)
      (equalTree M same mapKeyLen (.atom p) (.atom q) (truthOf answer) s1) := by
  rcases gives_cases (hsame p q c1 s1 hs1) with
    ⟨e, c2, x, hcall, hspec, hx⟩ | ⟨a, c2, s2, hcall, hspec, hs2⟩
  · refine .inl ⟨e, c2, x, ?_, by simp only [equalTree, hspec], hx⟩
    at_pair h
    calls [hcall, branch_err e, residual_same e]
    rfl
  · cases a with
    | True =>
      refine .inr (.inr (.inl ⟨answer, c2, s2, ?_, hans, ?_, hs2⟩))
      · at_pair h
        calls [hcall, branch_ok _]
        rfl
      · simp only [equalTree, hspec, truthOf]
    | False =>
      refine .inr (.inl ⟨c2, s2, ?_, ?_, hs2⟩)
      · at_pair h
        calls [hcall, branch_ok _]
        rfl
      · simp only [equalTree, hspec, truthOf]
    | Unknown =>
      refine .inr (.inr (.inl ⟨.Unknown, c2, s2, unknown c2 hcall, by simp [truthOf], ?_, hs2⟩))
      simp only [equalTree, hspec, truthOf]

/-- `equal_walk` at two strings that fit. -/
public theorem equalBody_texts (hM : ChargeRefines chargeFn M R) (hlen : StringLen lenFn)
    (heq : StringEq eqFn) {a b : String} (h : AtPair pairs p2 (.Text a) (.Text b) c c1)
    (hs1 : R.sees c1 s1) (hans : Not (truthOf answer = .false)) (fa : StringFits a)
    (fb : StringFits b) (steps : Nat) :
    EqualStep R M same mapKeyLen z p2 answer steps
      (value.collection.tree.equal_walk_loop.body inst pairs c answer)
      (equalTree M same mapKeyLen (.text a) (.text b) (truthOf answer) s1) := by
  obtain ⟨la, hla, hlav⟩ := hlen a fa
  obtain ⟨lb, hlb, hlbv⟩ := hlen b fb
  rcases charge_cases hM hs1 (textUnits_val hlav hlbv fa fb) with
    ⟨e, c2, x, hc2, hm, hx⟩ | ⟨c2, s2, hc2, hm, hs2⟩
  · exact .inl ⟨e, c2, x, equalBody_texts_err h hla hlb hc2, by simp only [equalTree, hm], hx⟩
  · have hne := ne_ok heq a b
    cases hab : a == b with
    | true =>
      rw [hab] at hne
      refine .inr (.inr (.inl ⟨answer, c2, s2, ?_, hans, ?_, hs2⟩))
      · at_pair h
        calls [hla, lift_ok _, hlb, lift_ok _, smaller_eq _ _, lift_ok _, hc2, branch_ok _, hne]
        rfl
      · simp only [equalTree, hm, hab, ite_true]
    | false =>
      rw [hab] at hne
      refine .inr (.inl ⟨c2, s2, ?_, ?_, hs2⟩)
      · at_pair h
        calls [hla, lift_ok _, hlb, lift_ok _, smaller_eq _ _, lift_ok _, hc2, branch_ok _, hne]
        rfl
      · simp only [equalTree, hm, hab, Bool.false_eq_true, ite_false]

/-- `equal_walk` at two lists whose strings fit. -/
public theorem equalBody_lists {cs ds : alloc.vec.Vec (CodeTree A)}
    (h : AtPair pairs p2 (.List cs) (.List ds) c c1) (hs1 : R.sees c1 s1)
    (fc : StringsFit (treesOf z cs.val)) (fd : StringsFit (treesOf z ds.val))
    (room : p2.val.length + itemsSteps (treesOf z cs.val) <= Usize.max) :
    EqualStep R M same mapKeyLen z p2 answer (itemsSteps (treesOf z cs.val))
      (value.collection.tree.equal_walk_loop.body inst pairs c answer)
      (equalTree M same mapKeyLen (.list (treesOf z cs.val)) (.list (treesOf z ds.val))
        (truthOf answer) s1) := by
  simp only [equalTree, treesOf_length]
  by_cases hl : cs.val.length = ds.val.length
  · refine equalStep_enter cs ds room rfl hl fc fd (ite_eq_right (by simp [hl])) hs1
      fun p3 hp3 => ?_
    at_pair h
    refine (ite_eq_left ((len_eq_iff cs ds).2 hl)).trans ?_
    calls [hp3]
    rfl
  · refine .inr (.inl ⟨c1, s1, ?_, ite_eq_left (by simp [hl]), hs1⟩)
    at_pair h
    exact ite_eq_right fun he => hl ((len_eq_iff cs ds).1 he)

/-- `equal_walk` at two tuples whose strings fit. -/
public theorem equalBody_tuples {cs ds : alloc.vec.Vec (CodeTree A)}
    (h : AtPair pairs p2 (.Tuple cs) (.Tuple ds) c c1) (hs1 : R.sees c1 s1)
    (fc : StringsFit (treesOf z cs.val)) (fd : StringsFit (treesOf z ds.val))
    (room : p2.val.length + itemsSteps (treesOf z cs.val) <= Usize.max) :
    EqualStep R M same mapKeyLen z p2 answer (itemsSteps (treesOf z cs.val))
      (value.collection.tree.equal_walk_loop.body inst pairs c answer)
      (equalTree M same mapKeyLen (.tuple (treesOf z cs.val)) (.tuple (treesOf z ds.val))
        (truthOf answer) s1) := by
  simp only [equalTree, treesOf_length]
  by_cases hl : cs.val.length = ds.val.length
  · refine equalStep_enter cs ds room rfl hl fc fd (ite_eq_right (by simp [hl])) hs1
      fun p3 hp3 => ?_
    at_pair h
    refine (ite_eq_left ((len_eq_iff cs ds).2 hl)).trans ?_
    calls [hp3]
    rfl
  · refine .inr (.inl ⟨c1, s1, ?_, ite_eq_left (by simp [hl]), hs1⟩)
    at_pair h
    exact ite_eq_right fun he => hl ((len_eq_iff cs ds).1 he)

/-- `equal_walk` at two records whose strings fit. -/
public theorem equalBody_records (hM : ChargeRefines chargeFn M R) (hlen : StringLen lenFn)
    (hcmp : StringCmp cmpFn) {ks ls : alloc.vec.Vec String} {cs ds : alloc.vec.Vec (CodeTree A)}
    (h : AtPair pairs p2 (.Record ks cs) (.Record ls ds) c c1) (hs1 : R.sees c1 s1)
    (fk : forall k, List.Mem k ks.val -> StringFits k)
    (fl : forall k, List.Mem k ls.val -> StringFits k)
    (fc : StringsFit (treesOf z cs.val)) (fd : StringsFit (treesOf z ds.val))
    (room : p2.val.length + itemsSteps (treesOf z cs.val) <= Usize.max) :
    EqualStep R M same mapKeyLen z p2 answer (itemsSteps (treesOf z cs.val))
      (value.collection.tree.equal_walk_loop.body inst pairs c answer)
      (equalTree M same mapKeyLen (.record ks.val (treesOf z cs.val))
        (.record ls.val (treesOf z ds.val)) (truthOf answer) s1) := by
  simp only [equalTree, treesOf_length]
  by_cases hl : cs.val.length = ds.val.length
  · rw [ite_eq_right (by simp [hl])]
    rcases gives_cases (sameKeys_names hM hlen hcmp fk fl hs1) with
      ⟨e, c2, x, hk, hm, hx⟩ | ⟨v, c2, s2, hk, hm, hs2⟩
    · exact .inl ⟨e, c2, x, equalBody_records_err h hl hk, by rw [hm], hx⟩
    · cases v with
      | false =>
        refine .inr (.inl ⟨c2, s2, ?_, by rw [hm], hs2⟩)
        at_pair h
        refine (ite_eq_left ((len_eq_iff cs ds).2 hl)).trans ?_
        calls [hk, branch_ok _]
        rfl
      | true =>
        refine equalStep_enter cs ds room rfl hl fc fd (by rw [hm]) hs2 fun p3 hp3 => ?_
        at_pair h
        refine (ite_eq_left ((len_eq_iff cs ds).2 hl)).trans ?_
        calls [hk, branch_ok _, hp3]
        rfl
  · refine .inr (.inl ⟨c1, s1, ?_, ite_eq_left (by simp [hl]), hs1⟩)
    at_pair h
    exact ite_eq_right fun he => hl ((len_eq_iff cs ds).1 he)

/-- `equal_walk` at two maps whose strings fit. -/
public theorem equalBody_maps (hM : ChargeRefines chargeFn M R)
    (hkey : MapKeyCompares keyBytesFn keyOrderFn z mapKeyLen) {ks ls : alloc.vec.Vec CodeMapKey}
    {cs ds : alloc.vec.Vec (CodeTree A)} (h : AtPair pairs p2 (.Map ks cs) (.Map ls ds) c c1)
    (hs1 : R.sees c1 s1)
    (fk : forall s, List.Mem (MapKey.text s) (ks.val.map (mapKeyOf z)) -> StringFits s)
    (fl : forall s, List.Mem (MapKey.text s) (ls.val.map (mapKeyOf z)) -> StringFits s)
    (fc : StringsFit (treesOf z cs.val)) (fd : StringsFit (treesOf z ds.val))
    (room : p2.val.length + itemsSteps (treesOf z cs.val) <= Usize.max) :
    EqualStep R M same mapKeyLen z p2 answer (itemsSteps (treesOf z cs.val))
      (value.collection.tree.equal_walk_loop.body inst pairs c answer)
      (equalTree M same mapKeyLen (.map (ks.val.map (mapKeyOf z)) (treesOf z cs.val))
        (.map (ls.val.map (mapKeyOf z)) (treesOf z ds.val)) (truthOf answer) s1) := by
  simp only [equalTree, treesOf_length]
  by_cases hl : cs.val.length = ds.val.length
  · rw [ite_eq_right (by simp [hl])]
    rcases gives_cases (sameKeys_mapKeys hM hkey fk fl hs1) with
      ⟨e, c2, x, hk, hm, hx⟩ | ⟨v, c2, s2, hk, hm, hs2⟩
    · exact .inl ⟨e, c2, x, equalBody_maps_err h hl hk, by rw [hm], hx⟩
    · cases v with
      | false =>
        refine .inr (.inl ⟨c2, s2, ?_, by rw [hm], hs2⟩)
        at_pair h
        refine (ite_eq_left ((len_eq_iff cs ds).2 hl)).trans ?_
        calls [hk, branch_ok _]
        rfl
      | true =>
        refine equalStep_enter cs ds room rfl hl fc fd (by rw [hm]) hs2 fun p3 hp3 => ?_
        at_pair h
        refine (ite_eq_left ((len_eq_iff cs ds).2 hl)).trans ?_
        calls [hk, branch_ok _, hp3]
        rfl
  · refine .inr (.inl ⟨c1, s1, ?_, ite_eq_left (by simp [hl]), hs1⟩)
    at_pair h
    exact ite_eq_right fun he => hl ((len_eq_iff cs ds).1 he)

/-- `equal_walk` at any two entries whose strings fit, under the assumption of
`equalBody_atoms`. -/
public theorem equalBody_pair (hM : ChargeRefines chargeFn M R) (hlen : StringLen lenFn)
    (heq : StringEq eqFn) (hcmp : StringCmp cmpFn)
    (hkey : MapKeyCompares keyBytesFn keyOrderFn z mapKeyLen) (hsame : AtomCompares R inst same)
    {t u : CodeTree A} (h : AtPair pairs p2 t u c c1) (hs1 : R.sees c1 s1)
    (hans : Not (truthOf answer = .false)) (ft : TreeFits (treeOf z t))
    (fu : TreeFits (treeOf z u)) (room : p2.val.length + treeSteps (treeOf z t) <= Usize.max)
    (unknown : forall p q c2, t = .Atom p -> u = .Atom q ->
      inst.same p q c1 = ok (.Ok .Unknown, c2) ->
        value.collection.tree.equal_walk_loop.body inst pairs c answer =
          ok (.cont (p2, c2, .Unknown))) :
    EqualStep R M same mapKeyLen z p2 answer (treeSteps (treeOf z t))
      (value.collection.tree.equal_walk_loop.body inst pairs c answer)
      (equalTree M same mapKeyLen (treeOf z t) (treeOf z u) (truthOf answer) s1) := by
  cases t with
  | Atom p =>
    cases u with
    | Atom q => exact equalBody_atoms hsame h hs1 hans (fun c2 => unknown p q c2 rfl rfl) _
    | _ =>
      refine .inr (.inl ⟨c1, s1, ?_, by simp only [treeOf, equalTree], hs1⟩)
      at_pair h
      rfl
  | Text a =>
    cases u with
    | Text b => exact equalBody_texts hM hlen heq h hs1 hans ft fu _
    | _ =>
      refine .inr (.inl ⟨c1, s1, ?_, by simp only [treeOf, equalTree], hs1⟩)
      at_pair h
      rfl
  | List cs =>
    cases u with
    | List ds =>
      simp only [treeOf, vecOf_eq, TreeFits, treeSteps] at ft fu room ⊢
      exact equalBody_lists h hs1 ft fu room
    | _ =>
      refine .inr (.inl ⟨c1, s1, ?_, by simp only [treeOf, equalTree], hs1⟩)
      at_pair h
      rfl
  | Tuple cs =>
    cases u with
    | Tuple ds =>
      simp only [treeOf, vecOf_eq, TreeFits, treeSteps] at ft fu room ⊢
      exact equalBody_tuples h hs1 ft fu room
    | _ =>
      refine .inr (.inl ⟨c1, s1, ?_, by simp only [treeOf, equalTree], hs1⟩)
      at_pair h
      rfl
  | Record ks cs =>
    cases u with
    | Record ls ds =>
      simp only [treeOf, vecOf_eq, TreeFits, treeSteps] at ft fu room ⊢
      exact equalBody_records hM hlen hcmp h hs1 ft.1 fu.1 ft.2 fu.2 room
    | _ =>
      refine .inr (.inl ⟨c1, s1, ?_, by simp only [treeOf, equalTree], hs1⟩)
      at_pair h
      rfl
  | Map ks cs =>
    cases u with
    | Map ls ds =>
      simp only [treeOf, vecOf_eq, TreeFits, treeSteps] at ft fu room ⊢
      exact equalBody_maps hM hkey h hs1 ft.1 fu.1 ft.2 fu.2 room
    | _ =>
      refine .inr (.inl ⟨c1, s1, ?_, by simp only [treeOf, equalTree], hs1⟩)
      at_pair h
      rfl
end
end

/-- `equal_walk` from any stack, if it keeps the answer `Unknown` where the comparison of two
atoms gives it. -/
public theorem equalWalkLoop_refines {S E A : Type} (hpop : PopsLast popFn)
    (hlen : StringLen lenFn) (heq : StringEq eqFn) (hcmp : StringCmp cmpFn) {M : ChargeModel S E}
    {R : Reading S E} (hM : ChargeRefines chargeFn M R) (z : number.Integer -> Int)
    {mapKeyLen : MapKey -> Nat} (hkey : MapKeyCompares keyBytesFn keyOrderFn z mapKeyLen)
    {inst : CodeAtom A} {same : A -> A -> S -> Except E (Prod Truth S)}
    (hsame : AtomCompares R inst same)
    (unknown : forall (pairs p2 : PairFrames A) (p q : A) (c c1 c2 : Ctx) (answer : CodeTruth),
      AtPair pairs p2 (.Atom p) (.Atom q) c c1 -> inst.same p q c1 = ok (.Ok .Unknown, c2) ->
        value.collection.tree.equal_walk_loop.body inst pairs c answer =
          ok (.cont (p2, c2, .Unknown))) (n : Nat) :
    forall (fs : List (PairFrame A)) (pairs : PairFrames A) (c : Ctx) (s : S)
      (answer : CodeTruth), pairs.val = fs.reverse -> stepsLeft z pairRest fs <= n ->
      stepsLeft z pairRest fs <= Usize.max -> (forall f, List.Mem f fs -> PairFits z f) ->
      Not (truthOf answer = .false) -> R.sees c s ->
        Gives R truthOf (value.collection.tree.equal_walk_loop inst pairs c answer)
          (runPairs M same mapKeyLen z fs (truthOf answer) s) := by
  have empty : forall (pairs : PairFrames A) (c : Ctx) (s : S) (answer : CodeTruth),
      pairs.val = [] -> R.sees c s ->
        Gives R truthOf (value.collection.tree.equal_walk_loop inst pairs c answer)
          (.ok (truthOf answer, s)) := by
    intro pairs c s answer h hs
    obtain ⟨rest, hp, _⟩ := hpop _ pairs
    rw [h] at hp
    exact gives_ok (equalWalkLoop_done (equalBody_empty hp)) rfl hs
  induction n with
  | zero =>
    intro fs pairs c s answer hpairs hn _ _ _ hs
    cases fs with
    | nil => exact empty pairs c s answer hpairs hs
    | cons f up =>
      have := length_le_stepsLeft z pairRest (f :: up)
      simp only [List.length_cons] at this
      omega
  | succ n ih =>
    intro fs pairs c s answer hpairs hn hmax hfits hans hs
    cases fs with
    | nil => exact empty pairs c s answer hpairs hs
    | cons f up =>
    obtain ⟨xs, ys, next⟩ := f
    obtain ⟨hxy, fx, fy⟩ := hfits _ (.head _)
    have hup : forall f, List.Mem f up -> PairFits z f := fun f hf => hfits f (.tail _ hf)
    simp only [pairRest, pairRestRight] at hxy fx fy
    rw [List.reverse_cons] at hpairs
    obtain ⟨rest, hp, hrest⟩ := hpop _ pairs
    rw [hpairs, List.getLast?_concat] at hp
    rw [hpairs, List.dropLast_concat] at hrest
    have hrl : rest.val.length = up.length := by rw [hrest, List.length_reverse]
    have hlu := length_le_stepsLeft z pairRest up
    simp only [stepsLeft, pairRest] at hn hmax
    rw [runPairs]
    simp only [pairRest, pairRestRight]
    rcases charge_cases hM hs one_val with ⟨e, c1, x, hc, hm, hx⟩ | ⟨c1, s1, hc, hm, hs1⟩
    · refine gives_err (equalWalkLoop_done (equalBody_err hp hc)) ?_ hx
      rw [equalWalk_err hm _ _ (by simp [treesOf, hxy])]
      rfl
    by_cases hl : next.val < xs.val.length
    · obtain ⟨t, ht⟩ : exists t, xs.val[next.val]? = some t :=
        ⟨_, List.getElem?_eq_getElem hl⟩
      obtain ⟨u, hu⟩ : exists u, ys.val[next.val]? = some u :=
        ⟨_, List.getElem?_eq_getElem (hxy ▸ hl)⟩
      obtain ⟨j, hj, hjv⟩ := succ_ok next hl xs.property
      have hdx := drop_entry ht hjv
      have hdy := drop_entry hu hjv
      rw [stepsLeft_entry z hdx] at hn hmax
      have hpos := steps_pos (treesOf z (xs.val.drop j.val))
      rw [hdx] at fx
      rw [hdy] at fy
      simp only [treesOf, List.map_cons, StringsFit] at fx fy
      obtain ⟨p2, hp2, hv2⟩ := push_ok rest (xs, ys, j) (by omega)
      have hl2 : p2.val.length = up.length + 1 := by
        rw [hv2, List.length_append, List.length_singleton, hrl]
      have hat : AtPair pairs p2 t u c c1 :=
        ⟨xs, ys, next, j, rest, hp, hc, lt_len hl, hj, hp2, index_ok ht, index_ok hu⟩
      have hmoved : forall f, List.Mem f ((xs, ys, j) :: up) -> PairFits z f := by
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨hxy, fx.2, fy.2⟩
        · exact hup f hf
      have hsteps : stepsLeft z pairRest ((xs, ys, j) :: up) =
          itemsSteps (treesOf z (xs.val.drop j.val)) + stepsLeft z pairRest up := rfl
      have hspec : onward (fun a s1 => runPairs M same mapKeyLen z up a s1)
          (equalWalk M same mapKeyLen (treesOf z (xs.val.drop next.val))
            (treesOf z (ys.val.drop next.val)) (truthOf answer) s) =
          onward (fun a s2 => runPairs M same mapKeyLen z ((xs, ys, j) :: up) a s2)
            (equalTree M same mapKeyLen (treeOf z t) (treeOf z u) (truthOf answer) s1) := by
        rw [hdx, hdy]
        simp only [treesOf, List.map_cons]
        rw [equalWalk_entry hm, onward_onward]
        rfl
      rw [hspec]
      rcases equalBody_pair (M := M) (same := same) hM hlen heq hcmp hkey hsame hat hs1 hans
          fx.1 fy.1 (by omega) (fun p q c2 hp hq hcall =>
            unknown pairs p2 p q c c1 c2 answer (by rw [<- hp, <- hq]; exact hat) hcall) with
        ⟨e, c2, x, hstep, hs2, hx⟩ | ⟨c2, s2, hstep, he, hs2⟩ | ⟨a, c2, s2, hstep, ha, he, hs2⟩ |
        ⟨cs, ds, zero, p3, c2, s2, hstep, hv3, hzero, hcd, hcs, fc, fd, he, hs2⟩
      · exact gives_err (equalWalkLoop_done hstep) (by rw [hs2]; rfl) hx
      · exact gives_ok (equalWalkLoop_done hstep) (by rw [he]; rfl) hs2
      · rw [he, onward_ok _ ha]
        obtain ⟨out, ho, hO⟩ := ih ((xs, ys, j) :: up) p2 c2 s2 a
          (by rw [hv2, hrest, List.reverse_cons]) (by rw [hsteps]; omega) (by rw [hsteps]; omega)
          hmoved ha hs2
        exact ⟨out, (equalWalkLoop_cont hstep).trans ho, hO⟩
      · have h0 : pairRest (cs, ds, zero) = cs.val := by
          simp only [pairRest, hzero, List.drop_zero]
        have h1 : pairRestRight (cs, ds, zero) = ds.val := by
          simp only [pairRestRight, hzero, List.drop_zero]
        have hsteps1 : stepsLeft z pairRest ((cs, ds, zero) :: (xs, ys, j) :: up) =
            itemsSteps (treesOf z cs.val) +
              (itemsSteps (treesOf z (xs.val.drop j.val)) + stepsLeft z pairRest up) := by
          rw [stepsLeft, h0, hsteps]
        obtain ⟨out, ho, hO⟩ := ih ((cs, ds, zero) :: (xs, ys, j) :: up) p3 c2 s2 answer
          (by rw [hv3, hv2, hrest, List.reverse_cons, List.reverse_cons])
          (by rw [hsteps1]; omega) (by rw [hsteps1]; omega)
          (by
            intro f hf
            rcases List.mem_cons.1 hf with rfl | hf
            · exact ⟨hcd, by rw [h0]; exact fc, by rw [h1]; exact fd⟩
            · exact hmoved f hf) hans hs2
        refine ⟨out, (equalWalkLoop_cont hstep).trans ho, ?_⟩
        rw [runPairs, h0, h1, <- he] at hO
        exact hO
    · have hpos := steps_pos (treesOf z (xs.val.drop next.val))
      obtain ⟨out, ho, hO⟩ := ih up rest c1 s1 answer hrest (by omega) (by omega) hup hans hs1
      refine ⟨out, (equalWalkLoop_cont (equalBody_end hp hc hl)).trans ho, ?_⟩
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      simp only [treesOf, List.map_nil, equalWalk, hm]
      rw [onward_ok _ hans]
      exact hO

/-- The top frame has a pair next, and the charge for the step succeeds. -/
private theorem atPair_of_next {A : Type} (hpop : PopsLast popFn) {pairs : PairFrames A}
    {left right : CodeTree A} (h : NextPair pairs left right) {c c1 : Ctx}
    (hc : chargeFn c 1#u64 = ok (.Ok (), c1)) : exists p2, AtPair pairs p2 left right c c1 := by
  obtain ⟨xs, ys, next, hlast, hx, hy⟩ := h
  obtain ⟨rest, hp, hrest⟩ := hpop _ pairs
  rw [hlast] at hp
  obtain ⟨j, hj, _⟩ := succ_ok next (index_lt hx) xs.property
  have hne : 0 < pairs.val.length := by
    cases hv : pairs.val with
    | nil => rw [hv] at hlast; cases hlast
    | cons f fs => simp
  have hmax := pairs.property
  obtain ⟨p2, hp2, _⟩ := push_ok rest (xs, ys, j) (by rw [hrest, List.length_dropLast]; omega)
  exact ⟨p2, xs, ys, next, j, rest, hp, hc, lt_len (index_lt hx), hj, hp2, index_ok hx,
    index_ok hy⟩

/-- The stack with which `equal_walk` begins. -/
public theorem equalWalk_begins {A : Type} (inst : CodeAtom A) (left right : Slice (CodeTree A))
    (c : Ctx) : exists pairs : PairFrames A, pairs.val = [(left, right, 0#usize)] /\
      value.collection.tree.equal_walk inst left right c =
        value.collection.tree.equal_walk_loop inst pairs c .True := by
  obtain ⟨pairs, hp, hv⟩ := push_ok (alloc.vec.Vec.new (PairFrame A)) (left, right, 0#usize)
    (by simpa using usize_max_pos)
  refine ⟨pairs, by rw [hv]; simp, ?_⟩
  unfold value.collection.tree.equal_walk
  calls [hp]
  rfl

/-- Proves `EqualWalkRefines`. -/
public theorem equalWalkRefines : EqualWalkRefines := by
  intro hpop
  have stops : EqualWalkLoopStops := by
    intro A inst pairs answer c c1 c2 e
    refine ⟨fun hne hc => ?_, fun a b la lb h hc ha hb hc2 => ?_,
      fun ks ls cs ds h hl hc hk => ?_, fun ks ls cs ds h hl hc hk => ?_⟩
    · obtain ⟨rest, hp, _⟩ := hpop _ pairs
      rw [List.getLast?_eq_some_getLast hne] at hp
      exact equalWalkLoop_done (equalBody_err hp hc)
    · obtain ⟨_, h⟩ := atPair_of_next hpop h hc
      exact equalWalkLoop_done (equalBody_texts_err h ha hb hc2)
    · obtain ⟨_, h⟩ := atPair_of_next hpop h hc
      exact equalWalkLoop_done (equalBody_records_err h hl hk)
    · obtain ⟨_, h⟩ := atPair_of_next hpop h hc
      exact equalWalkLoop_done (equalBody_maps_err h hl hk)
  refine ⟨?_, ?_, stops, ?_⟩
  · intro A inst left right c c1 e hc
    obtain ⟨pairs, hv, hw⟩ := equalWalk_begins inst left right c
    exact hw.trans ((stops A inst pairs .True c c1 c1 e).1 (by rw [hv]; simp) hc)
  · intro A inst left right a b ls rs la lb c c1 c2 e hl hr hc ha hb hc2
    obtain ⟨pairs, hv, hw⟩ := equalWalk_begins inst left right c
    refine hw.trans ((stops A inst pairs .True c c1 c2 e).2.1 a b la lb ?_ hc ha hb hc2)
    exact ⟨left, right, 0#usize, by rw [hv]; rfl, by rw [zero_val, hl]; rfl,
      by rw [zero_val, hr]; rfl⟩
  · intro hlen heq hcmp S E M R hM z mapKeyLen hkey A inst same hsame left right hl hsteps fl fr
      c s hs
    have unknown : forall (pairs p2 : PairFrames A) (p q : A) (c c1 c2 : Ctx)
        (answer : CodeTruth), AtPair pairs p2 (.Atom p) (.Atom q) c c1 ->
        inst.same p q c1 = ok (.Ok .Unknown, c2) ->
          value.collection.tree.equal_walk_loop.body inst pairs c answer =
            ok (.cont (p2, c2, .Unknown)) := by
      intro pairs p2 p q c c1 c2 answer h hcall
      obtain ⟨xs, ys, next, j, rest, hp, hc, hlt, hj, hp2, hx, hy⟩ := h
      unfold value.collection.tree.equal_walk_loop.body
      calls [hp, hc, branch_ok ()]
      refine (ite_eq_left hlt).trans ?_
      calls [hj, hp2, hx, hy, hcall, branch_ok _]
      rfl
    obtain ⟨pairs, hv, hw⟩ := equalWalk_begins inst left right c
    have h0 : pairRest (left, right, 0#usize) = left.val := by
      unfold pairRest
      rw [zero_val, List.drop_zero]
    have h1 : pairRestRight (left, right, 0#usize) = right.val := by
      unfold pairRestRight
      rw [zero_val, List.drop_zero]
    obtain ⟨out, ho, hO⟩ := equalWalkLoop_refines hpop hlen heq hcmp hM z hkey hsame unknown _
      [(left, right, 0#usize)] pairs c s .True (by rw [hv]; rfl) (Nat.le_refl _)
      (by rw [stepsLeft, h0]; exact hsteps)
      (by
        intro f hf
        rcases List.mem_singleton.1 hf with rfl
        exact ⟨hl, by rw [h0]; exact fl, by rw [h1]; exact fr⟩) (by simp [truthOf]) hs
    refine ⟨out, hw.trans ho, ?_⟩
    rw [runPairs, h0, h1] at hO
    have : onward (fun a s1 => runPairs M same mapKeyLen z [] a s1)
        (equalWalk M same mapKeyLen (treesOf z left.val) (treesOf z right.val) (truthOf .True) s) =
          equalWalk M same mapKeyLen (treesOf z left.val) (treesOf z right.val) .true s :=
      onward_return _
    rw [this] at hO
    exact hO

/-- Proves `EqualItemsRefines`. -/
public theorem equalItemsRefines : EqualItemsRefines := by
  have equation : forall (A : Type) (inst : CodeAtom A) (left right : Slice (CodeTree A))
      (c : Ctx), value.collection.tree.equal_items inst left right c =
        if left.val.length = right.val.length
        then value.collection.tree.equal_walk inst left right c
        else ok (.Ok .False, c) := by
    intro A inst left right c
    unfold value.collection.tree.equal_items
    by_cases h : left.val.length = right.val.length
    · have hl : Slice.len left = Slice.len right := UScalar.eq_of_val_eq (by simp [h])
      rw [ite_eq_left h]
      exact ite_eq_right (by simp [hl])
    · have hl : Not (Slice.len left = Slice.len right) :=
        fun he => h (by simpa using congrArg UScalar.val he)
      rw [ite_eq_right h]
      exact ite_eq_left (by simpa using hl)
  refine ⟨equation, ?_⟩
  intro hpop hlen heq hcmp S E M R hM z mapKeyLen hkey A inst same hsame left right hsteps fl fr
    c s hs
  rw [equation]
  unfold equalItems
  rw [treesOf_length, treesOf_length]
  by_cases h : left.val.length = right.val.length
  · rw [ite_eq_left h, ite_eq_right (by simp [h])]
    exact (equalWalkRefines hpop).2.2.2 hlen heq hcmp S E M R hM z mapKeyLen hkey A inst same
      hsame left right h hsteps fl fr c s hs
  · rw [ite_eq_right h, ite_eq_left (by simp [h])]
    exact gives_ok rfl rfl hs

end Kalyx.Proofs.CollectionTreeText.TreeRefinement
