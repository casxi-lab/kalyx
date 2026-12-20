module

public meta import Kalyx.Spec.Fields.Laws
public meta import Kalyx.Spec.Value.Kinds
public meta import Kalyx.Spec.Value.Truth
public meta import Kalyx.Spec.Value.Collections
public meta import Kalyx.Spec.Value.Cost
public meta import Kalyx.Spec.Value.TreeText

/-!
# Executable specification tests for the value model

Concrete `#guard` checks exercising every value-model rule, every `COL-R08`
cost formula (container `(1, 8)`, string `(1, 8 + b)`, key extra `(0, b(k))`),
and all ten collection tree/text functions planned for implementation
refinement.
-/

namespace Kalyx.SpecTests.Value

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value

/-! ## Sample atom type and costing for executable tests -/

/-- Sample atom domain with definite integers, unified truth values, and
symbolic atoms. -/
meta inductive SampleAtom where
  | num (n : Int)
  | truth (t : Truth)
  | sym (name : String)

/-- Stored-form boolean equality on `SampleAtom`. -/
meta def sampleAtomEq : SampleAtom -> SampleAtom -> Bool
  | .num a, .num b => a == b
  | .truth a, .truth b => a == b
  | .sym a, .sym b => a == b
  | _, _ => false

/-- Three-valued equality on sample atoms: `truth` uses unified `Truth.equal`,
`num` decides exactly, `sym` is `true` on equal names and `unknown` otherwise,
and distinct atom classes are `false`. -/
meta def sampleEq : SampleAtom -> SampleAtom -> Truth
  | .num a, .num b => Truth.ofDecide (a = b)
  | .truth a, .truth b => Truth.equal a b
  | .sym a, .sym b => if a == b then .true else .unknown
  | _, _ => .false

/-- Unit atom costing (`(1, 8)` per atom) with text-key UTF-8 byte length. -/
meta def sampleCosting : Costing SampleAtom where
  atomCost _ := Storage.mk 1 8
  nodes_pos _ := Nat.le_refl 1
  mapKeyBytes
    | .bool _ => 1
    | .integer _ => 8
    | .text s => s.utf8ByteSize
  text_key_bytes _ := rfl

meta def sampleMapKeyLen : MapKey -> Nat
  | .bool _ => 1
  | .integer _ => 8
  | .text s => s.utf8ByteSize

/-- Compare two `ValueOutcome (Val SampleAtom)` results using stored-form
equality on values. -/
meta def valOutcomeEq : ValueOutcome (Val SampleAtom) -> ValueOutcome (Val SampleAtom) -> Bool
  | .value a, .value b => storedEq sampleAtomEq a b
  | .fault a, .fault b => a == b
  | .resourceLimit a, .resourceLimit b => a == b
  | .cancelled, .cancelled => true
  | .deadlineExceeded, .deadlineExceeded => true
  | _, _ => false

/-! ## Value-kind registry (`N = 53` active + 4 reserved = 57 slots) -/

#guard ValueKind.all.length == 53
#guard (ValueKind.all.filter fun k => k.descriptor.origin == .existing0102).length == 37
#guard (ValueKind.all.filter fun k => k.descriptor.origin == .release03).length == 16
#guard totalRegisteredSlots == 57
#guard ValueKind.all.all fun k => isKindName k.descriptor.name
#guard resolveConstructibleTag 0x00 == .value .term
#guard resolveConstructibleTag 0x23 == .value .truth
#guard resolveConstructibleTag 0x48 == .value .map
#guard resolveConstructibleTag 0x4C == .value .binary64
#guard resolveConstructibleTag 0x4E == .value .polynomial
#guard resolveConstructibleTag 0x4F == .value .assumptionScope
#guard resolveConstructibleTag 0xC0 == .fault .unsupported
#guard resolveConstructibleTag 0xC1 == .fault .unsupported
#guard resolveConstructibleTag 0xC2 == .fault .unsupported
#guard resolveConstructibleTag 0xC3 == .fault .unsupported
#guard resolveConstructibleTag 0xC4 == .fault .invalidEncoding
#guard resolveConstructibleTag 0xFF == .fault .invalidEncoding

/-! ## Closed five-ring `ErasedPolynomial` and finite `binary64` display -/

#guard BaseScalarRing.all.length == 5
#guard
  let p : ErasedPoly Nat Nat := ErasedPoly.mk .rationals 1 42
  let q : ErasedPoly Nat Nat := ErasedPoly.mk .primeField 1 42
  p.downcast .rationals == some (1, 42) &&
    p.downcast .primeField == none &&
    ErasedPoly.checkPair (fun _ x y => x == y) p p == .value () &&
    ErasedPoly.checkPair (fun _ x y => x == y) p q == .fault .variableMismatch

#guard mkBinary64Bits 0x0000000000000000 == .value 0x0000000000000000
#guard mkBinary64Bits 0x8000000000000000 == .value 0x8000000000000000
#guard mkBinary64Bits 0x7ff0000000000000 == .fault .invalidEncoding
#guard mkBinary64Bits 0x7ff8000000000000 == .fault .invalidEncoding
#guard mkBinary64Bits 0xfff0000000000000 == .fault .invalidEncoding
#guard binary64Display 0x0000000000000000 == "binary64(0x0000000000000000)"
#guard binary64Display 0x8000000000000000 == "binary64(0x8000000000000000)"
#guard binary64Display 0x3ff8000000000000 == "binary64(0x3ff8000000000000)"
#guard binary64Display 0x3fb999999999999a == "binary64(0x3fb999999999999a)"
#guard binary64Display 0x0000000000000001 == "binary64(0x0000000000000001)"
#guard (binary64Display 0x3ff8000000000000).utf8ByteSize == 28

/-! ## Unified `Truth` and `MapKey` cross-kind total order -/

#guard Truth.equal .true .true == .true
#guard Truth.equal .false .false == .true
#guard Truth.equal .true .false == .false
#guard Truth.equal .true .unknown == .unknown
#guard Truth.equal .unknown .unknown == .unknown
#guard Truth.storedEq .unknown .unknown == true
#guard Truth.and .unknown .false == .false
#guard Truth.and .unknown .true == .unknown
#guard filterDecision (some .true) == .keep
#guard filterDecision (some .false) == .skip
#guard filterDecision (some .unknown) == .state .undecided
#guard filterDecision none == .fault .unsupported

#guard MapKey.ofTruth .false == .value (.bool Bool.false)
#guard MapKey.ofTruth .true == .value (.bool Bool.true)
#guard MapKey.ofTruth .unknown == .fault .unsupported
#guard MapKey.cmp (.bool Bool.false) (.bool Bool.true) == .lt
#guard MapKey.cmp (.bool Bool.true) (.integer (-100)) == .lt
#guard MapKey.cmp (.integer (-5)) (.integer 0) == .lt
#guard MapKey.cmp (.integer 9999) (.text "") == .lt
#guard MapKey.cmp (.text "a") (.text "ab") == .lt
#guard MapKey.cmp (.text "ab") (.text "b") == .lt

/-! ## Unordered record/map construction and `max_depth` boundary rule -/

#guard
  let m1 : ValueOutcome (Val SampleAtom) :=
    mapOfEntries [(.text "k", .atom (.num 3)), (.bool Bool.false, .atom (.num 1)),
      (.integer (-2), .atom (.num 2))]
  let m2 : ValueOutcome (Val SampleAtom) :=
    mapOfEntries [(.integer (-2), .atom (.num 2)), (.text "k", .atom (.num 3)),
      (.bool Bool.false, .atom (.num 1))]
  match m1, m2 with
  | .value v1, .value v2 =>
    storedEq sampleAtomEq v1 v2 &&
      valOutcomeEq (lookupTruth v1 .unknown) (.fault .unsupported) &&
      valOutcomeEq (lookupTruth v1 .false) (.value (.atom (.num 1)))
  | _, _ => false

#guard
  let dup : ValueOutcome (Val SampleAtom) :=
    mapOfEntries [(.integer 1, .atom (.num 1)), (.integer 1, .atom (.num 2))]
  valOutcomeEq dup (.fault .invalidBinding)

#guard
  let badRec : ValueOutcome (Val SampleAtom) :=
    recordOfEntries [("1bad", .atom (.num 1))]
  valOutcomeEq badRec (.fault .invalidBinding)

#guard (nestList 129 (.atom (SampleAtom.num 0))).depth == 129
#guard checkDepthFor .literalParse Limits.default.maxDepth 129 == .resourceLimit .depth
#guard checkDepthFor .wireEncode Limits.default.maxDepth 129 == .resourceLimit .depth
#guard checkDepthFor .wireDecode Limits.default.maxDepth 129 == .resourceLimit .depth
#guard checkDepthFor .runtimeConstruct Limits.default.maxDepth 129 == .value ()
#guard checkDepthFor .runtimeTraverse Limits.default.maxDepth 129 == .value ()

/-! ## `COL-R08` cost formulas (at least one spec test per formula) -/

-- Formula 1: container overhead `(1, 8)`
#guard cost sampleCosting (.list []) == Storage.mk 1 8
#guard cost sampleCosting (.tuple []) == Storage.mk 1 8
#guard cost sampleCosting (.record []) == Storage.mk 1 8
#guard cost sampleCosting (.map []) == Storage.mk 1 8

-- Formula 2: string cost `(1, 8 + b)` (ASCII and multibyte UTF-8)
#guard cost sampleCosting (.text "a".toList) == Storage.mk 1 9
#guard cost sampleCosting (.text "abc".toList) == Storage.mk 1 11
#guard cost sampleCosting (.text [Char.ofNat 0x00E9]) == Storage.mk 1 10

-- COL-R08 worked example: `[5, 7, "a"]` under unit atom cost `(1, 8)` costs `(4, 33)`
#guard
  let v : Val SampleAtom := .list [.atom (.num 5), .atom (.num 7), .text "a".toList]
  cost sampleCosting v == Storage.mk 4 33

-- Formula 3: key extra `(0, b(k))` for record and map entries
#guard
  let r : Val SampleAtom := .record [("ab", .atom (.num 1)), ("xyz", .atom (.num 2))]
  cost sampleCosting r == Storage.mk 3 (8 + 2 + 8 + 3 + 8)
#guard
  let m : Val SampleAtom :=
    .map [(.bool Bool.true, .atom (.num 1)), (.text "hi", .atom (.num 2))]
  cost sampleCosting m == Storage.mk 3 (8 + 1 + 8 + 2 + 8)

-- Unified pool admission priority: `nodes` before `storageBytes`
#guard checkStorage { Limits.default with maxNodes := 2, maxStorageBytes := 10 }
  (Storage.mk 1 8) (Storage.mk 2 8) == .resourceLimit .nodes
#guard checkStorage { Limits.default with maxNodes := 10, maxStorageBytes := 10 }
  (Storage.mk 1 8) (Storage.mk 2 8) == .resourceLimit .storageBytes

/-! ## Collection tree and text core (all 10 refinement functions) -/

-- 1. starts_character
#guard startsCharacter 0x00 == true
#guard startsCharacter 0x7F == true
#guard startsCharacter 0x80 == false
#guard startsCharacter 0xBF == false
#guard startsCharacter 0xC0 == true
#guard startsCharacter 0xF4 == true

-- 2. char_count ("e-acute" 0xC3 0xA9 + 'a' 0x61 = 3 bytes, 2 chars)
#guard
  let bytes : List UInt8 := [0xC3, 0xA9, 0x61]
  charCount workChargeModel bytes (WorkCtx.mk 0 3) == .ok (2, (WorkCtx.mk 3 3)) &&
    charCount workChargeModel bytes (WorkCtx.mk 0 2) == .error .work

-- 3. char_offset
#guard
  let bytes : List UInt8 := [0xC3, 0xA9, 0x61]
  charOffset workChargeModel bytes 0 (WorkCtx.mk 0 1) == .ok (0, (WorkCtx.mk 1 1)) &&
    charOffset workChargeModel bytes 1 (WorkCtx.mk 0 3) == .ok (2, (WorkCtx.mk 3 3)) &&
    charOffset workChargeModel bytes 2 (WorkCtx.mk 0 3) == .ok (3, (WorkCtx.mk 3 3)) &&
    charOffset workChargeModel bytes 1 (WorkCtx.mk 0 2) == .error .work

-- 4. smaller
#guard smaller 3 7 == 3
#guard smaller 9 4 == 4

-- 5. slice_bounds
#guard sliceBounds 5 1 4 == .within
#guard sliceBounds 5 4 2 == .startAfterEnd
#guard sliceBounds 5 6 7 == .endBeyond
#guard sliceBounds 5 7 6 == .endBeyond

-- 6. compare_keys
#guard compareKeys workChargeModel stringKeyLen compareString "ab" "abcd" (WorkCtx.mk 0 3) ==
  .ok (.lt, (WorkCtx.mk 3 3))
#guard compareKeys workChargeModel stringKeyLen compareString "ab" "abcd" (WorkCtx.mk 0 2) ==
  .error .work
#guard compareKeys workChargeModel sampleMapKeyLen MapKey.cmp
  (.bool Bool.true) (.integer 0) (WorkCtx.mk 0 2) == .ok (.lt, (WorkCtx.mk 2 2))

-- 7. finish
#guard
  let t := finish (.record ["a"]) [Tree.atom (SampleAtom.num 1)]
  match t with
  | .record ["a"] [.atom (.num 1)] => true
  | _ => false

-- 8. copy_items
#guard
  let items : List (Tree SampleAtom) :=
    [.atom (.num 1), .map [.bool Bool.false] [.text "ok"]]
  match copyItems workChargeModel id items (WorkCtx.mk 0 10) with
  | .ok (copied, ctx') =>
    ctx'.used == copyItemsWork items &&
      storedEqList sampleAtomEq (treeListToVals copied) (treeListToVals items)
  | .error _ => false

-- 9 & 10. equal_items and equal_walk (including Unknown preservation and False short-circuit)
#guard
  let sameHook : SampleAtom -> SampleAtom -> WorkCtx -> Except LimitField (Prod Truth WorkCtx) :=
    fun p q ctx => .ok (sampleEq p q, ctx)
  let t1 : List (Tree SampleAtom) := [.list [.atom (.sym "x"), .atom (.num 1)]]
  let t2 : List (Tree SampleAtom) := [.list [.atom (.sym "y"), .atom (.num 1)]]
  let t3 : List (Tree SampleAtom) := [.list [.atom (.sym "y"), .atom (.num 2)]]
  (match equalItems workChargeModel sameHook sampleMapKeyLen t1 t2 (WorkCtx.mk 0 20) with
   | .ok (.unknown, _) => true
   | _ => false) &&
  (match equalItems workChargeModel sameHook sampleMapKeyLen t1 t3 (WorkCtx.mk 0 20) with
   | .ok (.false, _) => true
   | _ => false) &&
  (equalItems workChargeModel sameHook sampleMapKeyLen t1 [] (WorkCtx.mk 0 0) == .ok (.false, (WorkCtx.mk 0 0)))

end Kalyx.SpecTests.Value
