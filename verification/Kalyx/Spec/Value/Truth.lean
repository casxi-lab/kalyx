module

public import Kalyx.Spec.Value.Kinds

/-!
# Value model: unified three-valued Truth and typed MapKey total order

This module specifies:

* the unified three-valued `Truth` type (`false`, `true`, `unknown`),
  absorbing `Boolean` so there is no independent boolean value kind
  (`docs/components/value/contract.md#unified-truth-system`,
  `docs/components/shared-results/contract.md`);
* strong Kleene conjunction (`Truth.and`), three-valued equality
  (`Truth.equal`), soundness for propositions (`Truth.Sound`), and iterator
  `filter` predicate classification (`filterDecision`);
* typed map keys (`MapKey`: `bool`, `integer`, `text`) with 1-byte key-kind
  tags (`0x00 Bool < 0x01 Integer < 0x02 Text`), rejection of `Truth.unknown`
  as a map key with `unsupported`, and the tag-first lexicographical total
  order (`MapKey.cmp`, `MapKey.lt`, `MapKey.le`).
-/

@[expose] public section

namespace Kalyx.Spec.Value

/-! ## Unified three-valued `Truth` -/

/-- The single unified truth type of kalyx: `true` and `false` are reliable
(absorbing boolean literals without a separate boolean kind), while `unknown`
carries no information about which of the other two holds. -/
inductive Truth where
  | false
  | true
  | unknown
  deriving DecidableEq, Repr

/-- Embed a definite two-valued boolean into `Truth`. -/
def Truth.ofBool : Bool -> Truth
  | Bool.false => .false
  | Bool.true => .true

/-- Extract a definite boolean from `Truth`, returning `none` on `unknown`. -/
def Truth.toBool? : Truth -> Option Bool
  | .false => some Bool.false
  | .true => some Bool.true
  | .unknown => none

/-- Strong Kleene conjunction (`Truth::and` in
`docs/components/shared-results/contract.md#combinations`): `false` if either
operand is `false`; otherwise `unknown` if either is `unknown`; otherwise
`true`. -/
def Truth.and : Truth -> Truth -> Truth
  | .false, _ => .false
  | _, .false => .false
  | .true, .true => .true
  | _, _ => .unknown

/-- Soundness of a three-valued truth answer for a proposition `P`:
`true` implies `P`, `false` implies `Not P`, and `unknown` asserts nothing. -/
def Truth.Sound (t : Truth) (P : Prop) : Prop :=
  (t = .true -> P) /\ (t = .false -> Not P)

/-- Three-valued truth answer of a decidable proposition (never `unknown`). -/
def Truth.ofDecide (P : Prop) [Decidable P] : Truth :=
  if P then .true else .false

/-- User-level three-valued structural equality on `Truth` values:
`equal true true = true`, `equal false false = true`,
`equal true false = false`, `equal false true = false`, and whenever either
operand is `unknown`, `equal` returns `unknown`. -/
def Truth.equal : Truth -> Truth -> Truth
  | .true, .true => .true
  | .false, .false => .true
  | .true, .false => .false
  | .false, .true => .false
  | _, _ => .unknown

/-- Stored-form two-valued equality on `Truth` (matching Rust `PartialEq`/`Eq`
`==`, where `unknown == unknown` is `true`). -/
def Truth.storedEq (a b : Truth) : Bool :=
  a == b

/-- Classification of an iterator `filter` predicate result:
`some .true` keeps the element, `some .false` skips it, `some .unknown`
settles to `MathState.undecided`, and `none` (a non-`Truth` value) fails with
`ValueFault.unsupported`. -/
inductive FilterOutcome where
  | keep
  | skip
  | state (s : MathState)
  | fault (f : ValueFault)
  deriving DecidableEq, Repr

/-- Semantics of a `filter` predicate result (`some t` when the predicate
evaluates to a `Truth` value, `none` when it evaluates to any other value
kind). -/
def filterDecision : Option Truth -> FilterOutcome
  | some .true => .keep
  | some .false => .skip
  | some .unknown => .state .undecided
  | none => .fault .unsupported

/-! ## Typed map keys (`MapKey`) and cross-kind total order -/

/-- A typed key of a `map` collection (`docs/components/value/contract.md`):
`bool` (tag `0x00`), `integer` (tag `0x01`), or `text` (tag `0x02`). -/
inductive MapKey where
  | bool (b : Bool)
  | integer (n : Int)
  | text (s : String)
  deriving DecidableEq, Repr

/-- Independent 1-byte key-kind tag of a `MapKey`:
`0x00` for `bool`, `0x01` for `integer`, `0x02` for `text`. -/
def MapKey.tag : MapKey -> Nat
  | .bool _ => 0x00
  | .integer _ => 0x01
  | .text _ => 0x02

/-- Construct a `MapKey` from a unified `Truth` value: definite truth values
produce `MapKey.bool`, while `Truth.unknown` is rejected with
`ValueFault.unsupported`. -/
def MapKey.ofTruth : Truth -> ValueOutcome MapKey
  | .false => .value (.bool Bool.false)
  | .true => .value (.bool Bool.true)
  | .unknown => .fault .unsupported

/-- Total order on booleans (`false < true`). -/
def compareBool : Bool -> Bool -> Ordering
  | Bool.false, Bool.true => .lt
  | Bool.true, Bool.false => .gt
  | _, _ => .eq

/-- Lexicographical comparison of character lists by Unicode scalar value
(identical to UTF-8 byte lexicographical order on valid UTF-8 strings). -/
def compareChars : List Char -> List Char -> Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c :: cs, d :: ds =>
    if c.val < d.val then .lt
    else if d.val < c.val then .gt
    else compareChars cs ds

/-- UTF-8 byte / Unicode scalar lexicographical comparison of strings. -/
def compareString (a b : String) : Ordering :=
  compareChars a.toList b.toList

/-- Strict UTF-8 / Unicode scalar order on strings. -/
def stringLt (a b : String) : Prop :=
  compareString a b = .lt

/-- Decidable non-strict string order. -/
def stringLeDec (a b : String) : Bool :=
  compareString a b != .gt

/-- Cross-kind tag-first total order on `MapKey`:
`0x00 Bool < 0x01 Integer < 0x02 Text`, and within each kind `false < true`,
mathematical integer order, and UTF-8 / Unicode scalar order. -/
def MapKey.cmp (a b : MapKey) : Ordering :=
  match a, b with
  | .bool x, .bool y => compareBool x y
  | .integer x, .integer y => compare x y
  | .text x, .text y => compareString x y
  | x, y => compare x.tag y.tag

/-- Strict total order relation on `MapKey`. -/
def MapKey.lt (a b : MapKey) : Prop :=
  MapKey.cmp a b = .lt

/-- Non-strict total order relation on `MapKey`. -/
def MapKey.le (a b : MapKey) : Prop :=
  MapKey.cmp a b != .gt

/-- Decidable strict order on `MapKey`. -/
def MapKey.ltDec (a b : MapKey) : Bool :=
  MapKey.cmp a b == .lt

/-- Decidable non-strict order on `MapKey`. -/
def MapKey.leDec (a b : MapKey) : Bool :=
  MapKey.cmp a b != .gt

end Kalyx.Spec.Value

end
