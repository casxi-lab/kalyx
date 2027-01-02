module

public import Kalyx.Statements.RegistryLookup.Refinement
import Kalyx.Proofs.Registry.Records
import Mathlib.Util.CountHeartbeats

/-!
# Function registry, records and lookup: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.RegistryLookup.Refinement`, whose type is exactly that statement.

Each of `namedRefines`, `lookupRefines`, `resolveRefines` and `recordRefines`
unfolds its function itself, with its loop if it has one, and uses the theorem of
another of the four functions where it calls one. `lookupRefines` and
`recordRefines` also compare the table of the records with the specification, and
`resolveRefines` also unfolds `Error::new`. The invariant of a loop and the
comparison of the table stand inside the theorem. So an edit of the body of one of
the four functions that makes it break its statement fails in the theorem about
that function, and an edit that changes a value of the table fails in
`lookupRefines` and `recordRefines`. An edit of the text of the message, or of the
body of the private function `text`, which the translation leaves out, fails in no
theorem. Without the call of `text` in `resolve` the statements would not compile.

The lemmas beside them speak of the library of Aeneas and of the readings, and of
no translated function. Mathlib is imported so that the gate counts the heartbeats
of each theorem.
-/

open Aeneas
open Aeneas.Std hiding Error
open Aeneas.Std.Result
open KalyxGen.RegistryLookup
open Kalyx.Spec.Registry
open Kalyx.Statements.RegistryLookup

namespace Kalyx.Proofs.RegistryLookup.Refinement

/-! ## The library of Aeneas -/

private theorem bind_of_ok {A B : Type} {m : Result A} {a : A} (h : m = ok a)
    (f : A → Result B) : Std.bind m f = f a := by
  rw [h, Std.bind_ok]

private theorem lift_ok {A : Type} (a : A) : lift a = ok a := rfl

/-- A loop runs its body once and goes on from there. -/
private theorem loop_step {A B : Type} (body : A → Result (ControlFlow A B)) (x : A) :
    loop body x = Std.bind (body x) (fun r => match r with
      | .cont y => loop body y
      | .done y => ok y) := by
  rw [loop]
  rfl

private theorem array_index {A : Type} {n : Usize} (a : Std.Array A n) (i : Usize) {x : A}
    (h : a.val[i.val]? = some x) : Std.Array.index_usize a i = ok x := by
  simp [Std.Array.index_usize, h]

private theorem slice_index {A : Type} (s : Slice A) (i : Usize) {x : A}
    (h : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

/-- An index below a length that a `usize` can hold has a successor. -/
private theorem succ_ok (i : Usize) {n : Nat} (h : i.val < n) (hn : n ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have := Usize.add_spec (x := i) (y := 1#usize) (by simp; omega)
  cases hr : i + 1#usize <;> simp_all

/-! ## The representation loses nothing -/

/-- A function that `back` undoes is faithful. -/
private theorem faithful_of_inverse {A B : Type} {of : A → B} (back : B → A)
    (inverse : ∀ a : A, back (of a) = a) : Faithful of :=
  fun a1 a2 => ⟨fun h => (inverse a1).symm.trans ((congrArg back h).trans (inverse a2)),
    congrArg of⟩

/-- A faithful function is faithful on lists. -/
private theorem list_map {A B : Type} {of : A → B} (h : Faithful of) : Faithful (List.map of) :=
  fun _ _ => List.map_inj_right fun a1 a2 => (h a1 a2).1

/-- The identifier of the same name. -/
private def idBack : Key → registry.FunctionId
  | .sin => .Sin
  | .cos => .Cos
  | .tan => .Tan
  | .asin => .Asin
  | .acos => .Acos
  | .atan => .Atan
  | .exp => .Exp
  | .log => .Log
  | .sqrt => .Sqrt
  | .rootn => .Rootn
  | .abs => .Abs

private theorem key_faithful : Faithful keyOf :=
  faithful_of_inverse idBack fun id => by cases id <;> rfl

/-- The role of the same name in the code. -/
private def roleBack : Role → registry.FunctionRole
  | .operand => .Operand
  | .degree => .Degree

private theorem role_faithful : Faithful roleOf :=
  faithful_of_inverse roleBack fun r => by cases r <;> rfl

private theorem byte_faithful : Faithful byteOf := by
  refine fun b1 b2 => ⟨fun h => UScalar.eq_of_val_eq ?_, congrArg byteOf⟩
  have h1 := b1.hBounds
  have h2 := b2.hBounds
  have h := congrArg UInt8.toNat h
  simp only [byteOf, UInt8.toNat_ofNat'] at h
  simp at h1 h2
  omega

private theorem scalar_faithful : Faithful fun n : Usize => n.val :=
  fun _ _ => ⟨UScalar.eq_of_val_eq, congrArg _⟩

private theorem bytes_faithful : Faithful bytesOf :=
  fun s1 s2 => (list_map byte_faithful _ _).trans (Slice.eq_iff s1 s2).symm

/-- Arrays are the same when a faithful function gives the same lists. -/
private theorem array_map {A B : Type} {of : A → B} (h : Faithful of) (n : Usize) :
    Faithful fun a : Std.Array A n => a.val.map of :=
  fun a1 a2 => (list_map h _ _).trans (Std.Array.eq_iff a1 a2).symm

private theorem record_faithful : Faithful recordOf := by
  refine fun r1 r2 => ⟨fun h => ?_, congrArg recordOf⟩
  cases r1
  cases r2
  injection h with key bytes length arity roles
  dsimp only at key bytes length arity roles
  rw [(key_faithful _ _).1 key, (array_map byte_faithful _ _ _).1 bytes,
    (scalar_faithful _ _).1 length, (scalar_faithful _ _).1 arity,
    (array_map role_faithful _ _ _).1 roles]

/-- Proves `LookupRepresentationFaithful`. -/
public theorem lookupRepresentationFaithful : LookupRepresentationFaithful := by
  exact ⟨⟨key_faithful, fun key => ⟨idBack key, by cases key <;> rfl⟩⟩,
    ⟨role_faithful, fun role => ⟨roleBack role, by cases role <;> rfl⟩⟩,
    bytes_faithful,
    fun _ _ => ⟨key_faithful _ _, array_map byte_faithful _ _ _, scalar_faithful _ _,
      scalar_faithful _ _, array_map role_faithful _ _ _, record_faithful _ _⟩⟩

/-! ## The comparison -/

/-- Proves `NamedRefines`. -/
public theorem namedRefines : NamedRefines := by
  intro r bytes hr
  have capacity : r.name.val.length = 8 := by simp
  have room := bytes.property
  unfold registry.named
  by_cases hl : r.length.val = bytes.val.length
  · -- From every index on, the loop compares the bytes that are left.
    have scan : ∀ (n : Nat) (index : Usize), r.length.val - index.val = n →
        index.val ≤ r.length.val → registry.named_loop r.name r.length bytes index =
          ok (((r.name.val.take r.length.val).drop index.val).map byteOf ==
            (bytes.val.drop index.val).map byteOf) := by
      intro n
      induction n with
      | zero =>
        intro index hn hi
        have he : index.val = r.length.val := by omega
        have step : registry.named_loop.body r.name r.length bytes index = ok (.done true) := by
          unfold registry.named_loop.body
          exact ite_eq_right (by simp [he])
        unfold registry.named_loop
        rw [loop_step]
        refine (bind_of_ok step _).trans (congrArg ok ?_)
        simp [he, hl]
      | succ n ih =>
        intro index hn hi
        have h1 : index.val < (r.name.val.take r.length.val).length := by simp; omega
        have h2 : index.val < bytes.val.length := by omega
        have stored : r.name.val[index.val]? = some (r.name.val.take r.length.val)[index.val] := by
          simp
        have given : bytes.val[index.val]? = some bytes.val[index.val] :=
          List.getElem?_eq_getElem h2
        rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2, List.map_cons,
          List.map_cons, List.cons_beq_cons]
        generalize (r.name.val.take r.length.val)[index.val] = x at stored ⊢
        generalize bytes.val[index.val] = y at given ⊢
        unfold registry.named_loop
        rw [loop_step]
        by_cases hxy : x = y
        · obtain ⟨j, hj, hjv⟩ := succ_ok index h2 room
          have step : registry.named_loop.body r.name r.length bytes index = ok (.cont j) := by
            unfold registry.named_loop.body
            refine (ite_eq_left (by simp; omega)).trans ?_
            refine (bind_of_ok (array_index _ _ stored) _).trans ?_
            refine (bind_of_ok (slice_index _ _ given) _).trans ?_
            exact (ite_eq_right (by simp [hxy])).trans ((bind_of_ok hj _).trans rfl)
          refine (bind_of_ok step _).trans ((ih j (by omega) (by omega)).trans ?_)
          simp [hxy, hjv]
        · have step : registry.named_loop.body r.name r.length bytes index =
              ok (.done false) := by
            unfold registry.named_loop.body
            refine (ite_eq_left (by simp; omega)).trans ?_
            refine (bind_of_ok (array_index _ _ stored) _).trans ?_
            refine (bind_of_ok (slice_index _ _ given) _).trans ?_
            exact ite_eq_left (by simpa using hxy)
          refine (bind_of_ok step _).trans (congrArg ok ?_)
          have hb : (byteOf x == byteOf y) = false :=
            beq_eq_false_iff_ne.2 fun h => hxy ((byte_faithful _ _).1 h)
          rw [hb, Bool.false_and]
    refine (ite_eq_right ?_).trans ((scan _ 0#usize rfl (by simp)).trans (congrArg ok ?_))
    · simp [UScalar.eq_equiv, hl]
    · simp [Record.named, Record.bytes, recordOf, bytesOf, hl, List.map_take]
  · refine (ite_eq_left ?_).trans (congrArg ok ?_)
    · simp [hl]
    · simp [Record.named, recordOf, bytesOf, hl]

/-! ## The lookup -/

/-- Proves `LookupRefines`. -/
public theorem lookupRefines : LookupRefines := by
  intro bytes
  have table : registry.RECORDS.val.map recordOf = records := by decide +kernel
  have size : registry.RECORDS.val.length = 11 := by simp
  have short : ∀ r ∈ registry.RECORDS.val, r.length.val ≤ 8 := fun r hr =>
    (by decide +kernel : ∀ s ∈ records, s.length ≤ 8) (recordOf r)
      (table ▸ List.mem_map_of_mem hr)
  -- From every index on, the loop finds the first of the records that are left.
  have scan : ∀ (n : Nat) (index : Usize), 11 - index.val = n → index.val ≤ 11 →
      registry.lookup_loop bytes index =
        ok (((registry.RECORDS.val.drop index.val).find?
          fun r => (recordOf r).named (bytesOf bytes)).map (·.id)) := by
    intro n
    induction n with
    | zero =>
      intro index hn hi
      have he : index.val = 11 := by omega
      have step : registry.lookup_loop.body bytes index = ok (.done none) := by
        unfold registry.lookup_loop.body
        exact (bind_of_ok (lift_ok _) _).trans (ite_eq_right (by simp [he]))
      unfold registry.lookup_loop
      rw [loop_step]
      refine (bind_of_ok step _).trans (congrArg ok ?_)
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl
    | succ n ih =>
      intro index hn hi
      have hlt : index.val < registry.RECORDS.val.length := by omega
      have read := array_index _ _ (List.getElem?_eq_getElem hlt)
      have call := namedRefines _ bytes (short _ (List.getElem_mem hlt))
      rw [List.drop_eq_getElem_cons hlt, List.find?_cons]
      generalize registry.RECORDS.val[index.val] = r at read call ⊢
      unfold registry.lookup_loop
      rw [loop_step]
      cases hr : (recordOf r).named (bytesOf bytes) with
      | true =>
        have step : registry.lookup_loop.body bytes index = ok (.done (some r.id)) := by
          unfold registry.lookup_loop.body
          refine (bind_of_ok (lift_ok _) _).trans ((ite_eq_left (by simp; omega)).trans ?_)
          refine (bind_of_ok read _).trans ?_
          exact (bind_of_ok (call.trans (congrArg ok hr)) _).trans (ite_eq_left rfl)
        exact (bind_of_ok step _).trans rfl
      | false =>
        obtain ⟨j, hj, hjv⟩ := succ_ok index (n := 11) (by omega) (by scalar_tac)
        have step : registry.lookup_loop.body bytes index = ok (.cont j) := by
          unfold registry.lookup_loop.body
          refine (bind_of_ok (lift_ok _) _).trans ((ite_eq_left (by simp; omega)).trans ?_)
          refine (bind_of_ok read _).trans ?_
          refine (bind_of_ok (call.trans (congrArg ok hr)) _).trans ((ite_eq_right nofun).trans ?_)
          exact (bind_of_ok hj _).trans rfl
        refine (bind_of_ok step _).trans ((ih j (by omega) (by omega)).trans ?_)
        rw [hjv]
  refine ⟨_, scan _ 0#usize rfl (by simp), ?_⟩
  unfold lookup
  rw [← table, List.find?_map, Option.map_map, Option.map_map]
  rfl

/-! ## The entry -/

/-- Proves `ResolveRefines`. -/
public theorem resolveRefines : ResolveRefines := by
  intro bytes span
  obtain ⟨found, call, same⟩ := lookupRefines bytes
  rw [← same]
  unfold registry.resolve
  cases found with
  | some id => exact ⟨id, (bind_of_ok call _).trans rfl, rfl⟩
  | none =>
    have frames : Std.Array.to_slice (Std.Array.empty error.CauseFrame) =
        Slice.new error.CauseFrame := (Slice.eq_iff _ _).2 (by simp [Std.Array.empty])
    have fault (owned : String) :
        error.Error.new (core.convert.IntoFrom (core.convert.FromSame String)) .Syntax span owned =
          ok { cause := .Fault .Syntax, span := span, message := owned,
               frames := Slice.new error.CauseFrame } := by
      unfold error.Error.new
      refine (bind_of_ok (a := owned) rfl _).trans ((bind_of_ok (lift_ok _) _).trans ?_)
      rw [frames]
    -- The statement does not fix the text of the message, which is read off the code.
    unfold unknownName
    exact ⟨_, (bind_of_ok call _).trans (congrArg (Std.bind _) (funext fun owned =>
      (bind_of_ok (fault owned) _).trans rfl))⟩

/-! ## The records -/

/-- Proves `RecordRefines`. -/
public theorem recordRefines : RecordRefines := by
  intro id
  unfold registry.record
  have read (i : Usize) {expected : Record}
      (h : registry.RECORDS.val[i.val]?.map recordOf = some expected) :
      ReturnsAs recordOf (Std.Array.index_usize registry.RECORDS i) expected := by
    obtain ⟨r, hr, same⟩ := Option.map_eq_some_iff.1 h
    exact ⟨r, array_index _ _ hr, same⟩
  cases id <;> exact read _ (by decide +kernel)

/-- Proves `LookupInvertsRecord`. -/
public theorem lookupInvertsRecord : LookupInvertsRecord := by
  intro bytes id
  obtain ⟨found, call, same⟩ := lookupRefines bytes
  obtain ⟨r, access, stored⟩ := recordRefines id
  have exact_name : (record (keyOf id)).bytes = (r.name.val.take r.length.val).map byteOf := by
    rw [← stored, List.map_take]
    rfl
  have finds : found = some id ↔ bytes.val = r.name.val.take r.length.val := by
    refine Iff.trans ?_ ((Registry.Records.lookupFindsNames.1 (bytesOf bytes) (keyOf id)).trans ?_)
    · rw [← same]
      cases found with
      | none => simp
      | some i => simpa using (key_faithful i id).symm
    · rw [exact_name]
      exact list_map byte_faithful _ _
  rw [call, access]
  refine ⟨fun h => ⟨r, rfl, finds.1 (ok_injective h)⟩, ?_⟩
  rintro ⟨r', h, same_name⟩
  cases ok_injective h
  rw [finds.2 same_name]

end Kalyx.Proofs.RegistryLookup.Refinement
