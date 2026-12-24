module

public import Kalyx.Statements.Encoding.Collections
public import Kalyx.Statements.Encoding.Iterators
public import Kalyx.Statements.Encoding.Witnesses

/-!
# Concrete witnesses for collection values and iterators

The registered statement `CompositeWitnesses` fixes the bytes, the cost and the depth of a
value of each of the six kinds, with each of the three kinds of map keys and each of
the six stages, and one refusal for each of the main rules.
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits MapKey)
open Kalyx.Spec.Encoding

/-! ## Witness constants -/

/-- The integers of a list as values of the kind `number`. -/
def valuesOf (zs : List Int) : List DataValue :=
  zs.map fun z => .atom (.number (RawFraction.mk z 1 Nat.one_pos))

/-- The truth value `true`. -/
def valueTrue : DataValue := .atom (.truth .true)

/-- Limits for the witnesses, 256 in every field. -/
def collectionLimits : Limits := limitsGenerous 256

/-- Decoding under the limits of the witnesses, with the commands of a table. -/
def readWitness (bytes : List Byte) (table : CommandTable := []) : Dec DataValue :=
  DataValue.decode witnessReval table collectionLimits bytes

/-- `v` has these bytes as its encoding and is what they decode to, and it has this cost
and this depth. -/
def Witnessed (v : DataValue) (bytes : List Byte) (nodes storage depth : Nat)
    (table : CommandTable := []) : Prop :=
  v.encode = bytes /\ readWitness bytes table = .ok v /\
    v.cost witnessReval = Storage.mk nodes storage /\ v.depth witnessReval = depth

/-- User functions that give no result. -/
def noResults : Applying := fun _ _ => none

/-- The pairs of the lists `[1]` and `[7]`, at the start. -/
def zipWitness : Stage DataValue :=
  .zip (.leaf (.cursor (valuesOf [1]) 0)) (.leaf (.cursor (valuesOf [7]) 0)) none

/-! ## The registered witness statement -/

/-- Bytes, costs, depths and refusals (`ENC-R02`, `ENC-R04`, `ENC-R06`, `ENC-R07`):
* a text of two characters in three bytes; the list and the tuple of `1/2` and `true`; a
  record whose keys are ordered by encoding; and a map with a key of each kind, in the
  order `true`, `-1`, `"1"`;
* a cursor, a range, a count, a `zip` with a pending value, a product on its way and a
  repeating stage;
* the outcomes of a `zip`, which skips when it takes its left value and stays done;
* `unsupported` for a reserved tag and `invalid` for an unknown one inside a list; `invalid` for
  a key tag `0x03`, unordered keys, a step 0, a cursor behind its list, `done` before the
  last positions, a stage tag `0x08` and an iterator without stages;
* `ResourceLimit` for the depth and for the nodes of a list that needs one more. -/
def CompositeWitnesses : Prop :=
  Witnessed (.text ['a', '\u00E9']) [0x01, 0x44, 0x03, 0xFF, 0x61, 0xC3, 0xA9] 1 11 0 /\
  Witnessed (.list [.atom (.number fracHalf), valueTrue])
    [0x01, 0x45, 0x02, 0xFF, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF, 0x23, 0x11] 3 15 2 /\
  Witnessed (.tuple [.atom (.number fracHalf), valueTrue])
    [0x01, 0x46, 0x02, 0xFF, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF, 0x23, 0x11] 3 15 2 /\
  Witnessed (.record [(identAbc, valueTrue), (identX, .text ['x'])])
    [0x01, 0x47, 0x02, 0xFF, 0x03, 0xFF, 0x61, 0x62, 0x63, 0x23, 0x11, 0x01, 0xFF, 0x78, 0x44,
      0x01, 0xFF, 0x78] 3 22 1 /\
  (DataValue.record [(identX, .text ['x']), (identAbc, valueTrue)]).encode =
    (DataValue.record [(identAbc, valueTrue), (identX, .text ['x'])]).encode /\
  Witnessed
    (.map [(.bool true, valueTrue), (.integer (-1), valueTrue), (.text "1", valueTrue)])
    [0x01, 0x48, 0x03, 0xFF, 0x00, 0x01, 0x23, 0x11, 0x01, 0x01, 0x01, 0xFF, 0x23, 0x11, 0x02,
      0x01, 0xFF, 0x31, 0x23, 0x11] 4 18 1 /\
  Witnessed (.iterator (.leaf (.cursor (valuesOf [1, 2]) 0)))
    [0x01, 0x49, 0x01, 0xFF, 0x00, 0x45, 0x02, 0xFF, 0x17, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x17,
      0x00, 0x02, 0xFF, 0x01, 0xFF, 0xFF] 5 44 3 /\
  Witnessed (.iterator (.leaf (.range 0 2 1)))
    [0x01, 0x49, 0x01, 0xFF, 0x01, 0x00, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0x01, 0xFF] 5 40 1 /\
  Witnessed (.iterator (.leaf (.count 0 1)))
    [0x01, 0x49, 0x01, 0xFF, 0x02, 0x00, 0xFF, 0x00, 0x01, 0xFF] 4 33 1 /\
  Witnessed (.iterator (zipWitness.after noResults 1))
    [0x01, 0x49, 0x03, 0xFF, 0x00, 0x45, 0x01, 0xFF, 0x17, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x01,
      0xFF, 0x00, 0x45, 0x01, 0xFF, 0x17, 0x00, 0x07, 0xFF, 0x01, 0xFF, 0xFF, 0x03, 0xFF, 0x01,
      0xFF, 0x01, 0x17, 0x00, 0x01, 0xFF, 0x01, 0xFF] 9 91 4 /\
  Witnessed (.iterator (.leaf
      (.enumeration .product [valuesOf [1, 2], valuesOf [3, 4, 5]] 0 [1, 1] false)))
    [0x01, 0x49, 0x01, 0xFF, 0x04, 0x00, 0x02, 0xFF, 0x45, 0x02, 0xFF, 0x17, 0x00, 0x01, 0xFF,
      0x01, 0xFF, 0x17, 0x00, 0x02, 0xFF, 0x01, 0xFF, 0x45, 0x03, 0xFF, 0x17, 0x00, 0x03, 0xFF,
      0x01, 0xFF, 0x17, 0x00, 0x04, 0xFF, 0x01, 0xFF, 0x17, 0x00, 0x05, 0xFF, 0x01, 0xFF, 0xFF,
      0x01, 0xFF, 0x01, 0xFF, 0x00] 9 104 3 /\
  Witnessed (.iterator (.leaf (.repeats (.list (valuesOf [1, 2])))))
    [0x01, 0x49, 0x01, 0xFF, 0x07, 0x45, 0x02, 0xFF, 0x17, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x17,
      0x00, 0x02, 0xFF, 0x01, 0xFF] 5 43 3 /\
  zipWitness.outcomes noResults 4 = [.skips, .yields (.tuple (valuesOf [1, 7])), .done, .done] /\
  readWitness [0x01, 0x45, 0x01, 0xFF, 0xC0] = .error .unsupported /\
  readWitness [0x01, 0x45, 0x01, 0xFF, 0x50] = .error .invalid /\
  readWitness [0x01, 0x48, 0x01, 0xFF, 0x03, 0x23, 0x11] = .error .invalid /\
  readWitness [0x01, 0x48, 0x02, 0xFF, 0x01, 0x00, 0xFF, 0x23, 0x11, 0x00, 0x01, 0x23, 0x11] =
    .error .invalid /\
  readWitness [0x01, 0x49, 0x01, 0xFF, 0x01, 0x00, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0xFF] =
    .error .invalid /\
  readWitness [0x01, 0x49, 0x01, 0xFF, 0x00, 0x45, 0xFF, 0x01, 0xFF] = .error .invalid /\
  readWitness (version :: (DataValue.iterator (.leaf
    (.enumeration .combination [valuesOf [1, 2, 3]] 2 [0, 1] true))).encodeBody) =
    .error .invalid /\
  readWitness [0x01, 0x49, 0x01, 0xFF, 0x08, 0x00, 0xFF, 0x00, 0x01, 0xFF] = .error .invalid /\
  readWitness [0x01, 0x49, 0xFF] = .error .invalid /\
  DataValue.decode witnessReval [] { collectionLimits with maxDepth := 1 }
    [0x01, 0x45, 0x01, 0xFF, 0x45, 0xFF] = .error (.resourceLimit .depth) /\
  DataValue.decode witnessReval [] { collectionLimits with maxNodes := 1 }
    [0x01, 0x45, 0x01, 0xFF, 0x45, 0xFF] = .error (.resourceLimit .nodes)

end Kalyx.Statements.Encoding

end
