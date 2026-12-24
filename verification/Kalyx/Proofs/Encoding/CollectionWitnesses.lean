module

public import Kalyx.Statements.Encoding.CollectionWitnesses
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: the collection and iterator witnesses, planned proof

The theorem of the registered statement `CompositeWitnesses`, and lemmas for it.

The theorem is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`.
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

/-- Proves `CompositeWitnesses`. -/
public theorem compositeWitnesses : CompositeWitnesses := by
  sorry

end Kalyx.Proofs.Encoding.CollectionWitnesses
