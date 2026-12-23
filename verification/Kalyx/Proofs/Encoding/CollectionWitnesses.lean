module

public import Kalyx.Statements.Encoding.CollectionWitnesses
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: proof of the collection and iterator witnesses

Proves `CompositeWitnesses`. The bytes, the cost and the depth of each witness are closed
terms that reduce to those of the statement, and so does each refusal. That the bytes decode
to the value is an instance of the round trip of all values instead: reducing `decode` on
nested iterators repeats the values inside too often.
-/

namespace Kalyx.Proofs.Encoding.CollectionWitnesses

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.CompositeRoundTrip

/-- The atoms of the witnesses: reduced fractions and truth values. -/
private def plainAtom : Part1Value -> Bool
  | .number f => f.isReduced
  | .truth _ => true
  | _ => false

private theorem of_plainAtom {a : Part1Value} (h : plainAtom a = true) :
    a.Canonical /\ Accepted witnessReval a := by
  cases a with
  | number f => exact ⟨of_decide_eq_true (p := Nat.Coprime f.num.natAbs f.den) h, trivial⟩
  | truth => exact ⟨trivial, trivial⟩
  | _ => cases h

/-- A value as it stands is a witness when its parts are canonical and legal and it fits
the limits. -/
private theorem witnessed {v : DataValue} {bytes : List Byte} {nodes storage depth : Nat}
    (hb : version :: v.encodeBody = bytes) (hc : v.cost witnessReval = Storage.mk nodes storage)
    (hd : v.depth witnessReval = depth) (ha : v.atoms.all plainAtom = true)
    (hk : v.keysAscend = true) (hw : v.WellFormed)
    (hf : v.checkClassFits witnessReval (wireLimits collectionLimits) = none)
    (hr : v.checkRecheck witnessReval collectionLimits = none)
    (hl : nodes <= 256 /\ storage <= 256 /\ bytes.length <= 256) :
    Witnessed v bytes nodes storage depth := by
  have ha (a : Part1Value) (h : List.Mem a v.atoms) := of_plainAtom (List.all_eq_true.mp ha a h)
  have hv : v.Canonical := ⟨fun a h => (ha a h).1, hk⟩
  have he : v.encode = bytes := (encode_of_canonical hv).trans hb
  refine ⟨he, ?_, hc, hd⟩
  subst hb
  have hfit : v.Fits witnessReval collectionLimits :=
    ⟨⟨hf, hr, by rw [hc]; exact hl.1, by rw [hc]; exact hl.2.1⟩, hl.2.2⟩
  rw [<- he]
  exact compositeRoundTripAndSoundness.2.1 witnessReval collectionLimits v hv hw
    (fun a h => (ha a h).2) hfit

/-- Proves `CompositeWitnesses`. -/
public theorem compositeWitnesses : CompositeWitnesses := by
  refine ⟨?_, ?_, ?_, ?_, encode_record_perm _ _ (.swap _ _ _) (by decide), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact witnessed rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

end Kalyx.Proofs.Encoding.CollectionWitnesses
