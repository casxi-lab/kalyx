module

public import KalyxGen.RegistryLookup.Funs
public import Kalyx.Spec.Registry.Records

/-!
# Function registry, records and lookup: representation

How the values of the identity fields of the function registry
(`src/registry.rs`), as Aeneas translates them into `KalyxGen.RegistryLookup`,
stand for values of their specification, `Kalyx.Spec.Registry.Records`. A type
written with the module name of the source, such as `registry.FunctionId`, is the
translated Rust type, and the plain name, `Key`, is the type of the
specification.

- `keyOf` and `roleOf` send each constructor to the one of its name. Every
  constructor is written out, so a variant added to the code does not compile
  here before it is read.
- `bytesOf` reads a slice of bytes, the argument of a lookup, byte by byte.
- `recordOf` reads the five fields of a record, the stored name with all its
  eight bytes and not with the first `length` alone.
- `ReturnsAs` says that a call of a translated function returns normally, with a
  result that stands for a given value.
- `unknownName` is what `resolve` is to do for a name that no record has. It
  calls `registry.text`, the one function that the translation leaves without a
  body.

None of the readings loses anything, which `LookupRepresentationFaithful` in
`Kalyx.Statements.RegistryLookup.Refinement` states.
-/

@[expose] public section

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryLookup
open Kalyx.Spec.Registry

namespace Kalyx.Statements.RegistryLookup

/-! ## Values of the code as values of the specification -/

/-- The key of the same name. -/
def keyOf : registry.FunctionId → Key
  | .Sin => .sin
  | .Cos => .cos
  | .Tan => .tan
  | .Asin => .asin
  | .Acos => .acos
  | .Atan => .atan
  | .Exp => .exp
  | .Log => .log
  | .Sqrt => .sqrt
  | .Rootn => .rootn
  | .Abs => .abs

/-- The role of the same name. -/
def roleOf : registry.FunctionRole → Role
  | .Operand => .operand
  | .Degree => .degree

/-- A byte, by its value. -/
def byteOf (b : U8) : UInt8 := UInt8.ofNat b.val

/-- The bytes of a slice, in their order. -/
def bytesOf (bytes : Slice U8) : List UInt8 := bytes.val.map byteOf

/-- A record, by its five fields: all eight stored bytes of the name, and the
roles of both positions, also of one that is not used. -/
def recordOf (r : registry.FunctionRecord) : Record :=
  { key := keyOf r.id
    «name» := r.name.val.map byteOf
    length := r.length.val
    arity := r.arity.val
    roles := r.roles.val.map roleOf }

/-! ## Calls -/

/-- The call `call` of a translated function returns normally, which excludes a
panic and an endless loop, and its result stands under `of` for `expected`. -/
def ReturnsAs {A B : Type} (of : A → B) (call : Result A) (expected : B) : Prop :=
  ∃ result : A, call = .ok result ∧ of result = expected

/-- The entry for a name that no record has: `registry.text` is called with the
text `message`, and with the string that it returns the result is an error, the
fault `Syntax` with the span `span` and without a cause frame. If the call of
`registry.text` does not return, neither does this. -/
noncomputable def unknownName (message : Str) (span : Option error.Span) :
    Result (core.result.Result registry.FunctionId error.Error) := do
  let owned ← registry.text message
  .ok (.Err
    { cause := .Fault .Syntax, span := span, message := owned,
      frames := Slice.new error.CauseFrame })

end Kalyx.Statements.RegistryLookup

end
