module

public import Kalyx.Statements.Encoding.CollectionWitnesses
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: proof of the collection and iterator witnesses

Proves `CompositeWitnesses`. The bytes, the cost and the depth of each witness are closed
terms that reduce to those of the statement. That the bytes decode to the value is an instance
of the round trip of all values instead (`reads`, `witnessed`): reducing `decode` on nested
iterators repeats the values inside too often. The kernel evaluates each refusal
(`of_endsWith`). `Kalyx.Proofs.Encoding.SessionWitnesses` uses the same three lemmas.
-/

namespace Kalyx.Proofs.Encoding.CollectionWitnesses

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.CompositeRoundTrip

/-- The atoms of the witnesses: reduced fractions, truth values and opaque payloads. -/
@[expose] public def plainAtom : Part1Value -> Bool
  | .number f => f.isReduced
  | .truth _ | .structured .. => true
  | _ => false

private theorem of_plainAtom {a : Part1Value} (h : plainAtom a = true) :
    a.Canonical /\ Accepted witnessReval a := by
  cases a with
  | number f => exact ⟨of_decide_eq_true (p := Nat.Coprime f.num.natAbs f.den) h, trivial⟩
  | truth => exact ⟨trivial, trivial⟩
  | structured => exact ⟨trivial, rfl⟩
  | _ => cases h

/-- A value whose parts are canonical, legal and accepted and that fits the limits is what its
encoding decodes to. -/
public theorem reads {v : DataValue} {T : CommandTable} {L : Limits}
    (ha : v.atoms.all plainAtom = true) (hk : v.keysAscend = true) (hw : v.WellFormed)
    (hs : v.everywhere (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ t => t.accepted T) = true)
    (hf : v.checkClassFits witnessReval (wireLimits L) = none)
    (hr : v.checkRecheck witnessReval L = none)
    (hl : (v.cost witnessReval).nodes <= L.maxNodes /\
      (v.cost witnessReval).bytes <= L.maxStorageBytes /\
        v.encodeBody.length + 1 <= L.maxInputBytes) :
    DataValue.decode witnessReval T L v.encode = .ok v := by
  have ha (a : Part1Value) (h : List.Mem a v.atoms) := of_plainAtom (List.all_eq_true.mp ha a h)
  exact compositeRoundTripAndSoundness.2.1 witnessReval T L v ⟨fun a h => (ha a h).1, hk⟩ hw
    ⟨fun a h => (ha a h).2, hs⟩ ⟨⟨hf, hr, hl.1, hl.2.1⟩, hl.2.2⟩

/-- Such a value within the limits of the witnesses is a witness. -/
public theorem witnessed {v : DataValue} {T : CommandTable} {bytes : List Byte}
    {nodes storage depth : Nat} (hb : version :: v.encodeBody = bytes)
    (hc : v.cost witnessReval = Storage.mk nodes storage) (hd : v.depth witnessReval = depth)
    (ha : v.atoms.all plainAtom = true) (hk : v.keysAscend = true) (hw : v.WellFormed)
    (hs : v.everywhere (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ t => t.accepted T) = true)
    (hf : v.checkClassFits witnessReval (wireLimits collectionLimits) = none)
    (hr : v.checkRecheck witnessReval collectionLimits = none)
    (hl : nodes <= 256 /\ storage <= 256 /\ bytes.length <= 256) :
    Witnessed v bytes nodes storage depth T := by
  subst hb
  have h := reads ha hk hw hs hf hr
    ⟨by rw [hc]; exact hl.1, by rw [hc]; exact hl.2.1, hl.2.2⟩
  have he := encode_of_canonical
    ((compositeRoundTripAndSoundness.2.2.2.2.2 _ _ _ _ _).mp h).1
  exact ⟨he, he ▸ h, hc, hd⟩

/-- Whether a read ends with the rejection `e`. -/
@[expose] public def endsWith {A : Type} (e : Rejection) : Dec A -> Bool
  | .ok _ => false
  | .error e' => decide (e' = e)

public theorem of_endsWith {A : Type} {r : Dec A} {e : Rejection} (h : endsWith e r = true) :
    r = .error e := by
  cases r with
  | ok _ => cases h
  | error e' => exact congrArg Except.error (of_decide_eq_true h)

/-- Proves `CompositeWitnesses`. -/
public theorem compositeWitnesses : CompositeWitnesses := by
  refine ⟨?_, ?_, ?_, ?_, encode_record_perm _ _ (.swap _ _ _) (by decide), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 11 exact witnessed (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  all_goals exact of_endsWith (by decide +kernel)

end Kalyx.Proofs.Encoding.CollectionWitnesses
