module

public import Kalyx.Statements.CollectionTreeText.TextRefinement
import Mathlib.Util.CountHeartbeats

/-!
# Collection text scans: proofs

One theorem for each registered statement of
`Kalyx.Statements.CollectionTreeText.TextRefinement`, whose type is exactly that statement.

The theorem on each scan unfolds one step of the generated loop itself, case by
case, inside an induction on the number of bytes that are left. The other lemmas
speak of the library of Aeneas and of the bits of a byte, and of no extracted
function. Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Value
open Kalyx.Statements.CollectionTreeText

namespace Kalyx.Proofs.CollectionTreeText.TextRefinement

/-! ## The library of Aeneas -/

private theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok v) = ok (.Continue v) := rfl

private theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl

private theorem residual_same {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem bind_of_ok {A B : Type} {m : Result A} {a : A} (h : m = ok a)
    (f : A -> Result B) : Std.bind m f = f a := by
  rw [h, Std.bind_ok]

private theorem lift_ok {A : Type} (a : A) : lift a = ok a := rfl

/-- A loop runs its body once and goes on from there. -/
private theorem loop_step {A B : Type} (body : A -> Result (ControlFlow A B)) (x : A) :
    loop body x = Std.bind (body x) (fun r => match r with
      | .cont y => loop body y
      | .done y => ok y) := by
  rw [loop]
  rfl

private theorem index_ok {A : Type} (s : Slice A) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

private theorem succ_ok (i : Std.Usize) {n : Nat} (h : i.val < n) (hn : n <= Usize.max) :
    exists j : Std.Usize, i + 1#usize = ok j /\ j.val = i.val + 1 := by
  have := Std.Usize.add_spec (x := i) (y := 1#usize) (by simp; omega)
  cases hr : i + 1#usize <;> simp_all

/-! ## The first byte of a character -/

/-- The test of the two high bits, for each of the 256 bytes. -/
private theorem high_bits : forall n : Fin 256,
    (((UScalar.mk (BitVec.ofFin n) : Std.U8) &&& 192#u8) != 128#u8) =
      startsCharacter (byteOf (UScalar.mk (BitVec.ofFin n))) := by
  decide +kernel

/-- Proves `StartsCharacterRefines`. -/
public theorem startsCharacterRefines : StartsCharacterRefines := by
  intro b
  unfold value.collection.text.starts_character
  refine (bind_of_ok (lift_ok (b &&& 192#u8)) _).trans ?_
  exact congrArg ok (high_bits b.bv.toFin)

/-! ## The scans -/

/-- Proves `CharCountRefines`. -/
public theorem charCountRefines : CharCountRefines := by
  intro S E M R hM text bytes hb c s hs
  have hmax := bytes.property
  have h1 : (1#u64).val = 1 := by simp
  -- The scan from any byte, with no more characters counted than bytes read.
  have scan : forall (n : Nat) (c : Ctx) (s : S) (count index : Std.Usize),
      bytes.val.length - index.val = n -> index.val <= bytes.val.length ->
      count.val <= index.val -> R.sees c s ->
        Gives R (fun n => n.val) (value.collection.text.char_count_loop c bytes count index)
          (charCountAux M ((bytes.val.drop index.val).map byteOf) count.val s) := by
    intro n
    induction n with
    | zero =>
      intro c s count index hn hi _ hs
      have he : index.val = bytes.val.length := by omega
      have hlt : Not (index < Slice.len bytes) := by simp [he]
      have step : value.collection.text.char_count_loop.body bytes c count index =
          ok (.done (.Ok count, c)) := by
        unfold value.collection.text.char_count_loop.body
        exact ite_eq_right hlt
      unfold value.collection.text.char_count_loop
      rw [loop_step]
      refine ⟨_, (bind_of_ok step _).trans rfl, ?_⟩
      rw [he, List.drop_length]
      exact ⟨rfl, hs⟩
    | succ n ih =>
      intro c s count index hn hi hc hs
      have hl : index.val < bytes.val.length := by omega
      have hlt : index < Slice.len bytes := by simp [hl]
      rw [List.drop_eq_getElem_cons hl, List.map_cons, charCountAux]
      obtain ⟨⟨r, c1⟩, hr, hA⟩ := hM c s 1#u64 hs
      rw [h1] at hA
      unfold value.collection.text.char_count_loop
      rw [loop_step]
      cases hm : M.charge 1 s with
      | error x =>
        rw [hm] at hA
        cases r with
        | Ok u => exact hA.elim
        | Err e =>
          have step : value.collection.text.char_count_loop.body bytes c count index =
              ok (.done (.Err e, c1)) := by
            unfold value.collection.text.char_count_loop.body
            refine (ite_eq_left hlt).trans ?_
            refine (bind_of_ok hr _).trans ?_
            exact (bind_of_ok (branch_err e) _).trans
              ((bind_of_ok (residual_same e) _).trans rfl)
          exact ⟨_, (bind_of_ok step _).trans rfl, hA⟩
      | ok s1 =>
        rw [hm] at hA
        cases r with
        | Err e => exact hA.elim
        | Ok u =>
          obtain ⟨j, hj, hjv⟩ := succ_ok index hl hmax
          obtain ⟨k, hk, hkv⟩ := succ_ok count (n := bytes.val.length) (by omega) hmax
          have hsb := startsCharacterRefines bytes.val[index.val]
          cases hst : startsCharacter (byteOf bytes.val[index.val]) with
          | true =>
            rw [hst] at hsb
            have hadd : (if true = true then count + 1#usize else ok count) = ok k :=
              (ite_eq_left rfl).trans hk
            have step : value.collection.text.char_count_loop.body bytes c count index =
                ok (.cont (c1, k, j)) := by
              unfold value.collection.text.char_count_loop.body
              refine (ite_eq_left hlt).trans ?_
              refine (bind_of_ok hr _).trans ?_
              refine (bind_of_ok (branch_ok u) _).trans ?_
              refine (bind_of_ok (index_ok bytes index hl) _).trans ?_
              refine (bind_of_ok hsb _).trans ?_
              refine (bind_of_ok hadd _).trans ?_
              exact (bind_of_ok hj _).trans rfl
            obtain ⟨out, ho, hO⟩ := ih c1 s1 k j (by omega) (by omega) (by omega) hA.2
            rw [hjv, hkv] at hO
            exact ⟨out, (bind_of_ok step _).trans ho, hO⟩
          | false =>
            rw [hst] at hsb
            have hadd : (if false = true then count + 1#usize else ok count) = ok count :=
              ite_eq_right Bool.false_ne_true
            have step : value.collection.text.char_count_loop.body bytes c count index =
                ok (.cont (c1, count, j)) := by
              unfold value.collection.text.char_count_loop.body
              refine (ite_eq_left hlt).trans ?_
              refine (bind_of_ok hr _).trans ?_
              refine (bind_of_ok (branch_ok u) _).trans ?_
              refine (bind_of_ok (index_ok bytes index hl) _).trans ?_
              refine (bind_of_ok hsb _).trans ?_
              refine (bind_of_ok hadd _).trans ?_
              exact (bind_of_ok hj _).trans rfl
            obtain ⟨out, ho, hO⟩ := ih c1 s1 count j (by omega) (by omega) (by omega) hA.2
            rw [hjv] at hO
            exact ⟨out, (bind_of_ok step _).trans ho, hO⟩
  obtain ⟨out, ho, hO⟩ := scan _ c s 0#usize 0#usize rfl (by simp) (by simp) hs
  refine ⟨out, ?_, ?_⟩
  · unfold value.collection.text.char_count
    exact (bind_of_ok hb _).trans ho
  · have h0 : (0#usize).val = 0 := by simp
    rw [h0, List.drop_zero] at hO
    exact hO

/-- Proves `CharOffsetRefines`. -/
public theorem charOffsetRefines : CharOffsetRefines := by
  intro S E M R hM text bytes hb position c s hs
  have hmax := bytes.property
  have h1 : (1#u64).val = 1 := by simp
  -- The scan from any byte, with no more characters seen than bytes read.
  have scan : forall (n : Nat) (c : Ctx) (s : S) (seen index : Std.Usize),
      bytes.val.length - index.val = n -> index.val <= bytes.val.length ->
      seen.val <= index.val -> R.sees c s ->
        Gives R (fun n => n.val)
          (value.collection.text.char_offset_loop position c bytes seen index)
          (charOffsetAux M ((bytes.val.drop index.val).map byteOf) position.val index.val
            seen.val s) := by
    intro n
    induction n with
    | zero =>
      intro c s seen index hn hi _ hs
      have he : index.val = bytes.val.length := by omega
      have hlt : Not (index < Slice.len bytes) := by simp [he]
      have step : value.collection.text.char_offset_loop.body position bytes c seen index =
          ok (.done (.Ok (Slice.len bytes), c)) := by
        unfold value.collection.text.char_offset_loop.body
        exact ite_eq_right hlt
      unfold value.collection.text.char_offset_loop
      rw [loop_step]
      refine ⟨_, (bind_of_ok step _).trans rfl, ?_⟩
      rw [he, List.drop_length]
      exact ⟨by simp, hs⟩
    | succ n ih =>
      intro c s seen index hn hi hc hs
      have hl : index.val < bytes.val.length := by omega
      have hlt : index < Slice.len bytes := by simp [hl]
      rw [List.drop_eq_getElem_cons hl, List.map_cons, charOffsetAux]
      obtain ⟨⟨r, c1⟩, hr, hA⟩ := hM c s 1#u64 hs
      rw [h1] at hA
      unfold value.collection.text.char_offset_loop
      rw [loop_step]
      cases hm : M.charge 1 s with
      | error x =>
        rw [hm] at hA
        cases r with
        | Ok u => exact hA.elim
        | Err e =>
          have step : value.collection.text.char_offset_loop.body position bytes c seen index =
              ok (.done (.Err e, c1)) := by
            unfold value.collection.text.char_offset_loop.body
            refine (ite_eq_left hlt).trans ?_
            refine (bind_of_ok hr _).trans ?_
            exact (bind_of_ok (branch_err e) _).trans
              ((bind_of_ok (residual_same e) _).trans rfl)
          exact ⟨_, (bind_of_ok step _).trans rfl, hA⟩
      | ok s1 =>
        rw [hm] at hA
        cases r with
        | Err e => exact hA.elim
        | Ok u =>
          obtain ⟨j, hj, hjv⟩ := succ_ok index hl hmax
          obtain ⟨k, hk, hkv⟩ := succ_ok seen (n := bytes.val.length) (by omega) hmax
          have hsb := startsCharacterRefines bytes.val[index.val]
          cases hst : startsCharacter (byteOf bytes.val[index.val]) with
          | true =>
            rw [hst] at hsb
            by_cases hp : seen = position
            · -- The character at the position: the offset is the index, not the position.
              have step : value.collection.text.char_offset_loop.body position bytes c seen index =
                  ok (.done (.Ok index, c1)) := by
                unfold value.collection.text.char_offset_loop.body
                refine (ite_eq_left hlt).trans ?_
                refine (bind_of_ok hr _).trans ?_
                refine (bind_of_ok (branch_ok u) _).trans ?_
                refine (bind_of_ok (index_ok bytes index hl) _).trans ?_
                refine (bind_of_ok hsb _).trans ?_
                exact (ite_eq_left rfl).trans ((ite_eq_left hp).trans rfl)
              refine ⟨_, (bind_of_ok step _).trans rfl, ?_⟩
              have : (seen.val == position.val) = true := by simp [hp]
              simp only [this, ite_true]
              exact ⟨rfl, hA.2⟩
            · have step : value.collection.text.char_offset_loop.body position bytes c seen index =
                  ok (.cont (c1, k, j)) := by
                unfold value.collection.text.char_offset_loop.body
                refine (ite_eq_left hlt).trans ?_
                refine (bind_of_ok hr _).trans ?_
                refine (bind_of_ok (branch_ok u) _).trans ?_
                refine (bind_of_ok (index_ok bytes index hl) _).trans ?_
                refine (bind_of_ok hsb _).trans ?_
                refine (ite_eq_left rfl).trans ((ite_eq_right hp).trans ?_)
                exact (bind_of_ok hk _).trans ((bind_of_ok hj _).trans rfl)
              obtain ⟨out, ho, hO⟩ := ih c1 s1 k j (by omega) (by omega) (by omega) hA.2
              refine ⟨out, (bind_of_ok step _).trans ho, ?_⟩
              have hpv : Not (seen.val = position.val) := fun h => hp (UScalar.eq_of_val_eq h)
              have : (seen.val == position.val) = false := by simp [hpv]
              simp only [this, ite_true, Bool.false_eq_true, ite_false]
              rw [hjv, hkv] at hO
              exact hO
          | false =>
            rw [hst] at hsb
            have step : value.collection.text.char_offset_loop.body position bytes c seen index =
                ok (.cont (c1, seen, j)) := by
              unfold value.collection.text.char_offset_loop.body
              refine (ite_eq_left hlt).trans ?_
              refine (bind_of_ok hr _).trans ?_
              refine (bind_of_ok (branch_ok u) _).trans ?_
              refine (bind_of_ok (index_ok bytes index hl) _).trans ?_
              refine (bind_of_ok hsb _).trans ?_
              exact (ite_eq_right Bool.false_ne_true).trans ((bind_of_ok hj _).trans rfl)
            obtain ⟨out, ho, hO⟩ := ih c1 s1 seen j (by omega) (by omega) (by omega) hA.2
            refine ⟨out, (bind_of_ok step _).trans ho, ?_⟩
            simp only [Bool.false_eq_true, ite_false]
            rw [hjv] at hO
            exact hO
  obtain ⟨out, ho, hO⟩ := scan _ c s 0#usize 0#usize rfl (by simp) (by simp) hs
  refine ⟨out, ?_, ?_⟩
  · unfold value.collection.text.char_offset
    exact (bind_of_ok hb _).trans ho
  · have h0 : (0#usize).val = 0 := by simp
    rw [h0, List.drop_zero] at hO
    exact hO

end Kalyx.Proofs.CollectionTreeText.TextRefinement
