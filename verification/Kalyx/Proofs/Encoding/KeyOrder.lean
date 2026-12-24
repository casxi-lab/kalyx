module

public import Kalyx.Statements.Encoding.Collections
public import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Value.Collections
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: texts, map keys and the canonical form of collection values

* The codecs of texts and map keys: a text and a key read back in front of any bytes, or a
  limit that they exceed is reported, and what is read is the encoding of what it gives.
* The order of texts is the one of their UTF-8 bytes. Those of names and of keys are
  transitive, and keys of different kinds stand in the order of their tags.
* Sorting by a key: sorted keys ascend strictly exactly when none is repeated, and then the
  order in which the entries of a record or a map came does not change its encoding.

What the planned proofs still need belongs here.
-/

namespace Kalyx.Proofs.Encoding.KeyOrder

open Kalyx.Spec.Value (MapKey compareChars compareString stringLeDec)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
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

private theorem map_eq_self {A : Type} {f : A -> A} {xs : List A}
    (h : forall x, x ∈ xs -> f x = x) : xs.map f = xs :=
  (List.map_congr_left h).trans (List.map_id' xs)

public theorem encode_record_perm (es fs : List (Prod Ident DataValue)) (hp : es.Perm fs)
    (hn : (es.map Prod.fst).Nodup) :
    (DataValue.record es).encode = (DataValue.record fs).encode := by
  rw [DataValue.encode, DataValue.encode, canonicalize_record, canonicalize_record,
    sortKeyed_perm identOrder (hp.map _) (by rw [List.map_map]; exact hn)]

public theorem encode_map_perm (es fs : List (Prod MapKey DataValue)) (hp : es.Perm fs)
    (hn : (es.map Prod.fst).Nodup) : (DataValue.map es).encode = (DataValue.map fs).encode := by
  rw [DataValue.encode, DataValue.encode, canonicalize_map, canonicalize_map,
    sortKeyed_perm mapKeyOrder (hp.map _) (by rw [List.map_map]; exact hn)]

end Kalyx.Proofs.Encoding.KeyOrder
