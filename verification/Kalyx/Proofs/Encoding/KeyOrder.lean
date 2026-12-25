module

public import Kalyx.Statements.Encoding.Collections
public import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.SyntaxTrees
import Kalyx.Proofs.Value.Collections
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: texts, map keys and the canonical form of collection values

* The codecs of texts and map keys, with the limit that each of them can exceed, as
  `Reads` and as unique spellings.
* The order of texts is the one of their UTF-8 bytes, and that of keys is transitive.
* The canonical form of a value: its atoms are canonical and its keys ascend, it keeps
  what makes a value well formed, a canonical value is its own, and the order in which
  the entries of a record or a map and the captures of a function came does not matter.
-/

namespace Kalyx.Proofs.Encoding.KeyOrder

open Kalyx.Spec.Value (MapKey compareChars compareString stringLeDec)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.SyntaxTrees
open Kalyx.Proofs.Encoding.CompositeValues
open Kalyx.Proofs.Value.Collections

/-! ## Texts and map keys -/

private theorem decodeText_encodeText (limit : Nat) (chars : List Char) (rest : List Byte) :
    decodeText limit (encodeText chars ++ rest) =
      if (utf8 chars).length <= limit then .ok (chars, rest)
      else .error (.resourceLimit .inputBytes) := by
  rw [encodeText, List.append_assoc, decodeText, readSize_encodeNat]
  by_cases h : (utf8 chars).length <= limit
  · simp only [h, ite_true, ok_bind, readBytes_append _ rest (utf8_lt_256 chars), decodeUtf8_utf8]
  · simp only [h, ite_false]
    rfl

public theorem decodeText_fitsOrLimit (limit : Nat) (chars : List Char) (rest : List Byte) :
    DecFitsOrLimit (decodeText limit (encodeText chars ++ rest)) ((utf8 chars).length <= limit)
      (chars, rest) :=
  ⟨fun h => by rw [decodeText_encodeText, ite_eq_left h],
    fun h => ⟨.inputBytes, by rw [decodeText_encodeText, ite_eq_right h]⟩⟩

public theorem decodeText_sound (limit : Nat) (chars : List Char) (bs rest : List Byte)
    (h : decodeText limit bs = .ok (chars, rest)) : bs = encodeText chars ++ rest := by
  obtain ⟨p, hp, h⟩ := (bind_eq_ok_iff _ _ _).mp h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok_iff _ _ _).mp h
  obtain ⟨_, hs⟩ := readSize_sound _ _ _ _ _ hp
  obtain ⟨hb, hl, _⟩ := readBytes_sound _ _ _ _ hq
  cases hu : decodeUtf8 q.1 with
  | none => simp only [hu] at h; cases h
  | some cs =>
    simp only [hu] at h
    cases h
    rw [hs, hb, <- hl, decodeUtf8_sound _ _ hu, encodeText, List.append_assoc]

/-- A map key reads back in front of any bytes, or names the limit that it exceeds. -/
public theorem decodeMapKey_encodeMapKey (M : Reval) (W : WireLimits) (k : MapKey)
    (bs : List Byte) : decodeMapKey W (encodeMapKey k ++ bs) =
      match firstLimitFailure (WireField.check M W) (MapKey.wireFields k) with
      | none => .ok (k, bs)
      | some f => .error (.resourceLimit f) := by
  cases k with
  | bool b => cases b <;> rfl
  | integer z =>
    change (decodeInt W.maxIntegerBits false (encodeInt z ++ bs)).map _ = _
    rw [decodeInt_encode _ _ z (fun h => by cases h)]
    rcases Nat.lt_or_ge W.maxIntegerBits z.natAbs.size with h | h
    · simp [MapKey.wireFields, firstLimitFailure, WireField.check, exceeds, h,
        Nat.not_le.mpr h, Except.map]
    · simp [MapKey.wireFields, firstLimitFailure, WireField.check, exceeds, h,
        Nat.not_lt.mpr h, Except.map]
  | text s =>
    have he (cs : List Byte) : decodeMapKey W (0x02 :: cs) =
      (decodeText W.maxInputBytes cs).map fun p => (.text (.ofList p.1), p.2) := rfl
    change decodeMapKey W (0x02 :: (encodeText s.toList ++ bs)) = _
    rw [he, decodeText_encodeText, <- utf8Size_eq]
    rcases Nat.lt_or_ge W.maxInputBytes (utf8Size s.toList) with h | h
    · simp [MapKey.wireFields, firstLimitFailure, WireField.check, exceeds, h,
        Nat.not_le.mpr h, Except.map]
    · simp [MapKey.wireFields, firstLimitFailure, WireField.check, exceeds, h,
        Nat.not_lt.mpr h, Except.map]

public theorem reads_mapKey (M : Reval) (W : WireLimits) (k : MapKey) (rest : List Byte) :
    Reads (decodeMapKey W (encodeMapKey k ++ rest)) True
      (forall f, f ∈ MapKey.wireFields k -> FieldFits M W f) True (k, rest) := by
  have hf : firstLimitFailure (WireField.check M W) (MapKey.wireFields k) = none <->
      forall f, f ∈ MapKey.wireFields k -> FieldFits M W f := by
    refine (firstLimitFailure_eq_none_iff _ _).trans (forall₂_congr fun f h => ?_)
    cases k with
    | bool => cases h
    | integer | text => cases List.mem_singleton.mp h; exact exceeds_eq_none_iff _ _ _
  rw [decodeMapKey_encodeMapKey M, <- hf]
  cases firstLimitFailure (WireField.check M W) (MapKey.wireFields k) with
  | none => exact ⟨rfl, trivial, rfl, trivial⟩
  | some f => exact .inr (Option.some_ne_none f)

public theorem decodeMapKey_sound (W : WireLimits) (k : MapKey) (bs rest : List Byte)
    (h : decodeMapKey W bs = .ok (k, rest)) : bs = encodeMapKey k ++ rest := by
  unfold decodeMapKey at h
  split at h
  · obtain ⟨⟨b, r⟩, hp, he⟩ := (map_eq_ok_iff _ _ _).mp h
    obtain ⟨t, ht, hb⟩ := readEnumByte_eq_ok _ _ _ _ hp
    cases he
    rw [ht, flagOfByte_eq_ok hb]
    rfl
  · obtain ⟨⟨z, r⟩, hp, h⟩ := (map_eq_ok_iff _ _ _).mp h
    cases h
    rw [(decodeInt_sound _ _ _ _ _ hp).2.2]
    rfl
  · obtain ⟨⟨chars, r⟩, hp, h⟩ := (map_eq_ok_iff _ _ _).mp h
    cases h
    rw [decodeText_sound _ _ _ _ hp]
    simp only [encodeMapKey, String.toList_ofList]
    rfl
  · cases h

public theorem encodeMapKey_inj (j k : MapKey) : encodeMapKey j = encodeMapKey k <-> j = k := by
  refine ⟨fun h => ?_, congrArg encodeMapKey⟩
  obtain ⟨W, hW⟩ : exists W : WireLimits, forall f, f ∈ MapKey.wireFields j ->
      FieldFits .permissive W f := by
    refine ⟨wireLimits (limitsGenerous (match j with
      | .bool _ => 0
      | .integer z => z.natAbs.size
      | .text s => utf8Size s.toList)), fun f hf => ?_⟩
    cases j with
    | bool => cases hf
    | integer | text => cases List.mem_singleton.mp hf; exact Nat.le_refl _
  have hj := reads_eq_ok (reads_mapKey .permissive W j []) trivial hW trivial
  rw [h] at hj
  exact congrArg Prod.fst (reads_of_eq_ok (reads_mapKey .permissive W k []) hj).1

public theorem decodeMapKey_tag_invalid (W : WireLimits) (t : Byte) (bs : List Byte)
    (ht : 0x02 < t) : decodeMapKey W (t :: bs) = .error .invalid := by
  dsimp only [Byte] at t ht
  unfold decodeMapKey
  split <;> first | rfl | (rename_i h; cases h; exact absurd ht (by decide))

public theorem decodeMapKey_bool_invalid (W : WireLimits) (b : Byte) (bs : List Byte)
    (hb : 0x01 < b) : decodeMapKey W (0x00 :: b :: bs) = .error .invalid := by
  have h : flagOfByte b = .error .invalid := by
    dsimp only [Byte] at b hb
    unfold flagOfByte
    split <;> first | rfl | exact absurd hb (by decide)
  change ((flagOfByte b).map _).map _ = _
  rw [h]
  rfl

/-! ## The order of texts -/

/-- The UTF-8 bytes of a scalar value. -/
private def scalarBytes (n : Nat) : List Nat :=
  if n <= 0x7F then [n]
  else if n <= 0x7FF then [n / 64 + 0xC0, n % 64 + 0x80]
  else if n <= 0xFFFF then [n / 4096 + 0xE0, n / 64 % 64 + 0x80, n % 64 + 0x80]
  else [n / 262144 + 0xF0, n / 4096 % 64 + 0x80, n / 64 % 64 + 0x80, n % 64 + 0x80]

private theorem scalar_lt (c : Char) : c.val.toNat < 0x110000 := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  omega

private theorem utf8_cons (c : Char) (cs : List Char) :
    utf8 (c :: cs) = scalarBytes c.val.toNat ++ utf8 cs := by
  have hc := scalar_lt c
  have h : (String.utf8EncodeChar c).map UInt8.toNat = scalarBytes c.val.toNat := by
    unfold String.utf8EncodeChar scalarBytes
    dsimp only
    repeat' split
    all_goals
      simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat', List.cons.injEq, and_true]
      omega
  rw [utf8, List.flatMap_cons, List.map_append, h]
  rfl

/-- The bytes of two scalar values differ, and the first ones that do are in the order of the
values, so what follows does not matter. -/
private theorem scalarBytes_lt {m n : Nat} (h : m < n) (xs ys : List Nat) :
    scalarBytes m ++ xs < scalarBytes n ++ ys := by
  have hd (k : Nat) : k / 64 / 64 = k / 4096 /\ k / 4096 / 64 = k / 262144 :=
    ⟨Nat.div_div_eq_div_mul .., Nat.div_div_eq_div_mul ..⟩
  have hle (k : Nat) : m / k <= n / k := Nat.div_le_div_right (Nat.le_of_lt h)
  have hs := And.intro (hle 64) (And.intro (hle 4096) (hle 262144))
  have hm := hd m
  have hn := hd n
  unfold scalarBytes
  repeat' split
  all_goals
    simp only [List.cons_append, List.nil_append, List.cons_lt_cons_iff]
    omega

private theorem append_lt_append_iff (zs xs ys : List Nat) : zs ++ xs < zs ++ ys <-> xs < ys := by
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [List.cons_append, List.cons_append, List.cons_lt_cons_self, ih]

private theorem compareChars_lt_iff : forall cs ds : List Char,
    compareChars cs ds = .lt <-> utf8 cs < utf8 ds
  | [], [] => iff_of_false (fun h => by cases h) (List.not_lt_nil _)
  | _ :: _, [] => iff_of_false (fun h => by cases h) (List.not_lt_nil _)
  | [], d :: ds => by
    refine iff_of_true rfl ?_
    rw [utf8_cons, scalarBytes]
    repeat' split
    all_goals exact List.nil_lt_cons _ _
  | c :: cs, d :: ds => by
    rw [utf8_cons, utf8_cons]
    simp only [compareChars, UInt32.lt_iff_toNat_lt]
    rcases Nat.lt_trichotomy c.val.toNat d.val.toNat with h | h | h
    · exact iff_of_true (ite_eq_left h) (scalarBytes_lt h _ _)
    · rw [h, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), append_lt_append_iff]
      exact compareChars_lt_iff cs ds
    · rw [ite_eq_right (Nat.lt_asymm h), ite_eq_left h]
      exact iff_of_false (fun h => by cases h) (List.lt_asymm (scalarBytes_lt h _ _))

/-- Texts and names stand in the order of their UTF-8 bytes. -/
public theorem compareString_lt_iff (a b : String) :
    compareString a b = .lt <-> utf8 a.toList < utf8 b.toList :=
  compareChars_lt_iff a.toList b.toList

/-- A key of a kind with a smaller tag comes before every key of a kind with a larger
one. -/
public theorem mapKey_ltDec_of_tag_lt (j k : MapKey) (h : j.tag < k.tag) : j.ltDec k = true := by
  cases j <;> cases k <;> first | rfl | exact absurd h (by simp [MapKey.tag])

public theorem ident_ltDec_trans (x y z : Ident) (h : x.ltDec y = true) (h' : y.ltDec z = true) :
    x.ltDec z = true :=
  (ident_ltDec_iff x z).mpr
    (compareString_lt_trans ((ident_ltDec_iff x y).mp h) ((ident_ltDec_iff y z).mp h'))

public theorem mapKey_ltDec_trans (i j k : MapKey) (h : i.ltDec j = true) (h' : j.ltDec k = true) :
    i.ltDec k = true :=
  (mapKey_ltDec_iff i k).mpr
    (mapKey_lt_trans ((mapKey_ltDec_iff i j).mp h) ((mapKey_ltDec_iff j k).mp h'))

/-! ## Sorting by a key -/

private theorem lt_iff_le_ne {K : Type} {cmp : K -> K -> Ordering}
    (h : forall a b, cmp a b = .eq <-> a = b) (a b : K) :
    (cmp a b == .lt) = true <-> (cmp a b != .gt) = true /\ Ne a b := by
  rw [Ne, <- h]
  cases cmp a b <;> decide

private theorem ident_cmp_eq_iff (x y : Ident) : compareString x.name y.name = .eq <-> x = y := by
  rw [compareString_eq_iff]
  cases x; cases y; simp

/-- `le` is a total order of keys, and `lt` is its strict part. -/
private structure TotalOrder {K : Type} (le lt : K -> K -> Bool) : Prop where
  trans : forall a b c, le a b = true -> le b c = true -> le a c = true
  total : forall a b, (le a b || le b a) = true
  strict : forall a b, lt a b = true <-> le a b = true /\ Ne a b
  strict_trans : forall a b c, lt a b = true -> lt b c = true -> lt a c = true

private theorem identOrder :
    TotalOrder (fun x y : Ident => stringLeDec x.name y.name) Ident.ltDec where
  trans _ _ _ := stringLeDec_trans
  total _ _ := stringLeDec_total _ _
  strict := lt_iff_le_ne ident_cmp_eq_iff
  strict_trans := ident_ltDec_trans

private theorem mapKeyOrder : TotalOrder MapKey.leDec MapKey.ltDec where
  trans _ _ _ := mapKey_leDec_trans
  total := mapKey_leDec_total
  strict := lt_iff_le_ne mapKey_cmp_eq_iff
  strict_trans := mapKey_ltDec_trans

section Sorting

variable {K V : Type} {le lt : K -> K -> Bool}

private theorem nodup_sortKeyed (es : List (Prod K V)) :
    ((sortKeyed le es).map Prod.fst).Nodup <-> (es.map Prod.fst).Nodup :=
  ((List.mergeSort_perm _ _).map Prod.fst).nodup_iff

private theorem pairwise_sortKeyed (o : TotalOrder le lt) (es : List (Prod K V)) :
    ((sortKeyed le es).map Prod.fst).Pairwise fun a b => le a b = true :=
  List.pairwise_map.mpr (List.pairwise_mergeSort (fun a b c => o.trans a.1 b.1 c.1)
    (fun a b => o.total a.1 b.1) es)

/-- Sorted keys ascend strictly exactly when none is repeated. -/
private theorem ascending_sortKeyed [DecidableEq K] (o : TotalOrder le lt)
    (es : List (Prod K V)) :
    ascending lt ((sortKeyed le es).map Prod.fst) = true <-> (es.map Prod.fst).Nodup := by
  rw [<- nodup_sortKeyed (le := le), ascending, decide_eq_true_iff]
  exact ⟨fun h => h.imp fun h => ((o.strict _ _).mp h).2,
    fun h => ((pairwise_sortKeyed o es).and h).imp fun h => (o.strict _ _).mpr h⟩

private theorem sortKeyed_eq_self {es : List (Prod K V)}
    (h : (es.map Prod.fst).Pairwise fun a b => le a b = true) : sortKeyed le es = es :=
  List.mergeSort_of_pairwise (List.pairwise_map.mp h)

/-- Without a repeated key, sorting forgets the order in which the entries came. -/
private theorem sortKeyed_perm [DecidableEq K] (o : TotalOrder le lt) {es fs : List (Prod K V)}
    (hp : es.Perm fs) (hn : (es.map Prod.fst).Nodup) : sortKeyed le es = sortKeyed le fs := by
  have hs (gs : List (Prod K V)) (h : (gs.map Prod.fst).Nodup) :
      (sortKeyed le gs).Pairwise fun a b => lt a.1 b.1 = true :=
    List.pairwise_map.mp (of_decide_eq_true ((ascending_sortKeyed o gs).mpr h))
  exact eq_of_perm_pairwise_strict Prod.fst (fun a b => lt a b = true)
    (fun k h => ((o.strict k k).mp h).2 rfl) o.strict_trans _ _
    ((List.mergeSort_perm es _).trans (hp.trans (List.mergeSort_perm fs _).symm)) (hs es hn)
    (hs fs ((hp.map Prod.fst).nodup_iff.mp hn))

end Sorting

/-! ## The canonical form -/

private theorem kind_canonicalize (v : DataValue) : v.canonicalize.kind = v.kind := by
  cases v with
  | atom a => rw [canonicalize_atom]; exact part1Value_kind_canonicalize a
  | text => rw [canonicalize_text]
  | list => rw [canonicalize_list]; rfl
  | tuple => rw [canonicalize_tuple]; rfl
  | record => rw [canonicalize_record]; rfl
  | map => rw [canonicalize_map]; rfl
  | iterator => rw [canonicalize_iterator]; rfl
  | function => rw [canonicalize_function]; rfl
  | program => rw [canonicalize_program]
  | stream => rw [canonicalize_stream]

/-- A canonical form meets a condition exactly when the value meets the one that it comes
from. -/
private theorem on_canonicalize {C D : Cond}
    (hn : forall {V : Type} (es : List (Prod Ident V)),
      D.names ((sortKeyed (fun x y => stringLeDec x.name y.name) es).map Prod.fst) = true <->
        C.names (es.map Prod.fst) = true)
    (hk : forall {V : Type} (es : List (Prod MapKey V)),
      D.keys ((sortKeyed MapKey.leDec es).map Prod.fst) = true <-> C.keys (es.map Prod.fst) = true)
    (hl : forall s : LeafStage DataValue, D.leaf s = C.leaf s)
    (hs : forall p t, D.code p t = C.code p t)
    (ha : forall a : Part1Value, D.field (.atom a.canonicalize) <-> C.field (.atom a))
    (hf : forall f, (forall a, Ne f (.atom a)) -> (D.field f <-> C.field f)) (v : DataValue) :
    D.On v.canonicalize <-> C.On v := by
  have hz (z : Int) : D.field (.integer z) <-> C.field (.integer z) := hf _ (by simp)
  have hc (n : Nat) : D.field (.counter n) <-> C.field (.counter n) := hf _ (by simp)
  have hp (n : Nat) : D.field (.labels n) <-> C.field (.labels n) := hf _ (by simp)
  have hu (n : Nat) : D.field (.string n) <-> C.field (.string n) := hf _ (by simp)
  have hw (k : MapKey) (f : WireField) (h : f ∈ MapKey.wireFields k) : D.field f <-> C.field f := by
    cases k with
    | bool => cases h
    | integer z => cases List.mem_singleton.mp h; exact hz z
    | text s => cases List.mem_singleton.mp h; exact hu _
  have ht (t : SyntaxTree) (f : WireField) (h : f ∈ t.fields) : D.field f <-> C.field f :=
    hf f fun a he => syntax_no_atom t a (he ▸ h)
  induction v using dataValue_induct with
  | atom a => rw [canonicalize_atom, on_atom, on_atom]; exact ha a
  | text chars => rw [canonicalize_text, on_text, on_text]; exact hu _
  | list vs ih =>
    rw [canonicalize_list, on_list, on_list, List.forall_mem_map]; exact forall₂_congr ih
  | tuple vs ih =>
    rw [canonicalize_tuple, on_tuple, on_tuple, List.forall_mem_map]; exact forall₂_congr ih
  | record es ih =>
    rw [canonicalize_record, on_record, on_record]
    refine and_congr ((hn _).trans (by rw [List.map_map]; rfl)) ?_
    simp only [sortKeyed, List.mem_mergeSort, List.forall_mem_map]
    exact forall₂_congr fun e he => and_congr (hu _) (ih e he)
  | map es ih =>
    rw [canonicalize_map, on_map, on_map]
    refine and_congr ((hk _).trans (by rw [List.map_map]; rfl)) ?_
    simp only [sortKeyed, List.mem_mergeSort, List.forall_mem_map]
    exact forall₂_congr fun e he => and_congr (forall₂_congr (hw e.1)) (ih e he)
  | iterator root ih =>
    rw [canonicalize_iterator]
    induction root with
    | leaf s =>
      rw [stageValues_leaf] at ih
      rw [stageMap, Stage.sorted, on_leaf, on_leaf, D.leaf_map, hl,
        leafMap_held _ _ _ canonicalize_list, List.forall_mem_map,
        show (s.map _).numbers = _ from stageMap_numbers _ (.leaf s)]
      exact and_congr Iff.rfl (and_congr (forall₂_congr fun z _ => hz z) (forall₂_congr ih))
    | zip l r p ihl ihr =>
      simp only [stageValues_zip, List.mem_append] at ih
      rw [stageMap, Stage.sorted, on_zip, on_zip]
      refine and_congr (ihl fun v hv => ih v (.inl (.inl hv)))
        (and_congr (ihr fun v hv => ih v (.inl (.inr hv))) ?_)
      cases p with
      | none => simp
      | some v => simpa using ih v (.inr (by simp))
    | apply kind s f ihs =>
      simp only [stageValues_apply, List.mem_append, List.mem_singleton] at ih
      rw [stageMap, Stage.sorted, on_apply, on_apply, <- canonicalize_function]
      exact and_congr (ihs fun v hv => ih v (.inl hv)) (ih _ (.inr rfl))
  | function f ih =>
    rw [canonicalize_function, on_function, on_function]
    refine and_congr ((hn _).trans (by rw [Func.map, List.map_map]; rfl))
      (and_congr (iff_of_eq (congrArg (. = true) (hs _ f.code)))
        (and_congr (forall₂_congr (ht f.code)) ?_))
    simp only [Func.sorted, Func.map, sortKeyed, List.mem_mergeSort, List.forall_mem_map]
    exact forall₂_congr fun e he => and_congr (hu _) (ih e he)
  | program t =>
    rw [canonicalize_program, on_program, on_program, hs]
    exact and_congr_right' (forall₂_congr (ht t))
  | stream g =>
    rw [canonicalize_stream, on_stream, on_stream]
    exact and_congr (hc _) (and_congr (hp _) (forall₂_congr fun n _ => hc n))

private theorem canonicalize_wellFormed (v : DataValue) :
    v.canonicalize.WellFormed <-> v.WellFormed := by
  rw [wellFormed_iff, wellFormed_iff]
  exact on_canonicalize (by simp [wellFormedCond, nodup_sortKeyed])
    (by simp [wellFormedCond, nodup_sortKeyed]) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) v

/-- What canonicalizing achieves for every value, well formed or not: canonical atoms, and
keys that do not descend. A value of this kind is its own canonical form. -/
private def settledCond : Cond where
  names ks := decide (ks.Pairwise fun x y => stringLeDec x.name y.name = true)
  keys ks := decide (ks.Pairwise fun j k => j.leDec k = true)
  field := onAtoms Part1Value.Canonical

private theorem canonicalize_settled (v : DataValue) : settledCond.On v.canonicalize :=
  (on_canonicalize (C := {}) (D := settledCond)
    (fun es => iff_of_true (decide_eq_true (pairwise_sortKeyed identOrder es)) rfl)
    (fun es => iff_of_true (decide_eq_true (pairwise_sortKeyed mapKeyOrder es)) rfl)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun a => iff_of_true (part1Value_canonical_canonicalize a) trivial)
    (fun f hf => by cases f with
      | atom a => exact absurd rfl (hf a)
      | _ => exact Iff.rfl) v).mpr (on_default v)

private theorem canonicalize_atoms (v : DataValue) :
    forall a, a ∈ v.canonicalize.atoms -> a.Canonical :=
  (forall_atoms _ _).mpr (canonicalize_settled v).2

public theorem canonicalize_good {v : DataValue} (h : v.WellFormed) : Good v.canonicalize :=
  (on_canonicalize (C := wellFormedCond) (D := goodCond)
    (fun es => (ascending_sortKeyed identOrder es).trans decide_eq_true_iff.symm)
    (fun es => (ascending_sortKeyed mapKeyOrder es).trans decide_eq_true_iff.symm)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) v).mpr
      ((wellFormed_iff v).mp h)

public theorem canonicalize_plain {v : DataValue} (h : v.WellFormed) : Plain v.canonicalize :=
  plain_of_wellFormed ((canonicalize_wellFormed v).mpr h) (canonicalize_atoms v)

private theorem map_eq_self {A : Type} {f : A -> A} {xs : List A}
    (h : forall x, x ∈ xs -> f x = x) : xs.map f = xs :=
  (List.map_congr_left h).trans (List.map_id' xs)

private theorem sorted_stageMap_eq_self {root : Stage DataValue}
    (h : forall v, v ∈ stageValues root -> v.canonicalize = v) :
    (stageMap DataValue.canonicalize root).sorted = root := by
  induction root with
  | leaf s =>
    rw [stageValues_leaf] at h
    exact congrArg Stage.leaf (leafMap_eq_self canonicalize_list s h)
  | zip l r p ihl ihr =>
    simp only [stageValues_zip, List.mem_append] at h
    have hp : p.map DataValue.canonicalize = p := by
      cases p with
      | none => rfl
      | some v => exact congrArg some (h v (.inr (by simp)))
    rw [stageMap, Stage.sorted, ihl fun v hv => h v (.inl (.inl hv)),
      ihr fun v hv => h v (.inl (.inr hv)), hp]
  | apply kind s f ih =>
    simp only [stageValues_apply, List.mem_append, List.mem_singleton] at h
    have hf : (f.map DataValue.canonicalize).sorted = f :=
      DataValue.function.inj ((canonicalize_function f).symm.trans (h _ (.inr rfl)))
    rw [stageMap, Stage.sorted, ih fun v hv => h v (.inl hv), hf]

private theorem settled_eq_self {v : DataValue} (h : settledCond.On v) : v.canonicalize = v := by
  induction v using dataValue_induct with
  | atom a => rw [canonicalize_atom, part1Value_canonicalize_eq_self a ((on_atom _ a).mp h)]
  | text chars => exact canonicalize_text chars
  | list vs ih =>
    rw [canonicalize_list, map_eq_self fun v hv => ih v hv ((on_list _ vs).mp h v hv)]
  | tuple vs ih =>
    rw [canonicalize_tuple, map_eq_self fun v hv => ih v hv ((on_tuple _ vs).mp h v hv)]
  | record es ih =>
    have h := (on_record _ es).mp h
    rw [canonicalize_record, map_eq_self fun e he => by rw [ih e he (h.2 e he).2],
      sortKeyed_eq_self (of_decide_eq_true h.1)]
  | map es ih =>
    have h := (on_map _ es).mp h
    rw [canonicalize_map, map_eq_self fun e he => by rw [ih e he (h.2 e he).2],
      sortKeyed_eq_self (of_decide_eq_true h.1)]
  | iterator root ih =>
    rw [canonicalize_iterator,
      sorted_stageMap_eq_self fun v hv => ih v hv (on_stageValues h v hv)]
  | function f ih =>
    have h := (on_function _ f).mp h
    rw [canonicalize_function, Func.sorted, Func.map,
      map_eq_self fun e he => by rw [ih e he (h.2.2.2 e he).2],
      sortKeyed_eq_self (of_decide_eq_true h.1)]
  | program t => exact canonicalize_program t
  | stream g => exact canonicalize_stream g

public theorem canonicalize_eq_self {v : DataValue} (h : v.Canonical) : v.canonicalize = v :=
  have h := (canonical_iff v).mp h
  settled_eq_self (on_of h h
    (fun _ h _ => decide_eq_true ((of_decide_eq_true h).imp fun h =>
      ((identOrder.strict _ _).mp h).1))
    (fun _ h _ => decide_eq_true ((of_decide_eq_true h).imp fun h =>
      ((mapKeyOrder.strict _ _).mp h).1)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ h _ => h))

/-- A canonical value is written as it stands. -/
public theorem encode_of_canonical {v : DataValue} (h : v.Canonical) :
    v.encode = version :: v.encodeBody := by
  rw [DataValue.encode, canonicalize_eq_self h]

public theorem encode_record_perm (es fs : List (Prod Ident DataValue)) (hp : es.Perm fs)
    (hn : (es.map Prod.fst).Nodup) :
    (DataValue.record es).encode = (DataValue.record fs).encode := by
  rw [DataValue.encode, DataValue.encode, canonicalize_record, canonicalize_record,
    sortKeyed_perm identOrder (hp.map _) (by rw [List.map_map]; exact hn)]

public theorem encode_map_perm (es fs : List (Prod MapKey DataValue)) (hp : es.Perm fs)
    (hn : (es.map Prod.fst).Nodup) : (DataValue.map es).encode = (DataValue.map fs).encode := by
  rw [DataValue.encode, DataValue.encode, canonicalize_map, canonicalize_map,
    sortKeyed_perm mapKeyOrder (hp.map _) (by rw [List.map_map]; exact hn)]

/-- The order in which the captures of a function came does not change its encoding. -/
public theorem encode_function_perm (f : Func DataValue) (es : List (Prod Ident DataValue))
    (hp : f.captures.Perm es) (hn : (f.captures.map Prod.fst).Nodup) :
    (DataValue.function f).encode = (DataValue.function { f with captures := es }).encode := by
  have h := sortKeyed_perm identOrder (hp.map fun e => (e.1, e.2.canonicalize))
    (by rw [List.map_map]; exact hn)
  rw [DataValue.encode, DataValue.encode, canonicalize_function, canonicalize_function, Func.sorted,
    Func.sorted, Func.map, Func.map, h]

/-- Proves `CompositeCanonicalization`. -/
public theorem compositeCanonicalization : CompositeCanonicalization :=
  ⟨fun v => ⟨settled_eq_self (canonicalize_settled v), kind_canonicalize v,
      congrArg (fun k => k.descriptor.tag) (kind_canonicalize v), canonicalize_wellFormed v,
      fun h => ((canonical_wellFormed_iff _).mpr ⟨canonicalize_plain h, canonicalize_good h⟩).1,
      canonicalize_eq_self⟩,
    fun _ => rfl, fun _ _ => Eq.symm, fun _ _ _ => Eq.trans, cost_pos⟩

end Kalyx.Proofs.Encoding.KeyOrder
