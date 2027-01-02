module

public import Kalyx.Statements.RegistryLookup.Vectors
public meta import Kalyx.Statements.RegistryLookup.Vectors

/-!
# Function registry: the lookup of the code on its vectors

The 36 vectors of `LookupVectorWitnesses`, run when this module is built, so that
they are checked whether that statement is proved yet or not. Each is compared
twice, on the functions that Aeneas translates from `src/registry.rs` and on
those of the specification that the refinement statements compare them with.

`resolve` cannot be run as it is, since it calls `registry.text`, which has no
body. `resolveWith` is its code with any function in the place of
`registry.text`, and the kernel checks that `resolve` is `resolveWith` of
`registry.text`, by unfolding both. So the tests run the whole code of `resolve`
with two functions in that place, one that returns a string and one that does
not return.

Further checks compare `named` with the specification on records that the table
does not have, and each constructor of the code with the one of its name.
-/

namespace Kalyx.SpecTests.RegistryLookup.VectorTests

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryLookup
open Kalyx.Spec.Registry
open Kalyx.Statements.RegistryLookup

/-! ## Reading a call -/

/-- What a call returns, `none` when it does not return normally. -/
meta def returned {A : Type} (call : Result A) : Option A :=
  match call.match with
  | .ok a => some a
  | _ => none

/-- The code of `resolve`, with `text` in the place of `registry.text`. -/
meta def resolveWith (text : Str → Result String) (bytes : Slice U8) (span : Option error.Span) :
    Result (core.result.Result registry.FunctionId error.Error) := do
  let o ← registry.lookup bytes
  match o with
  | none =>
    let s ← text (toStr "unknown function")
    let e ← error.Error.new (core.convert.IntoFrom (core.convert.FromSame String))
      error.FaultKind.Syntax span s
    .ok (.Err e)
  | some id => .ok (.Ok id)

example : registry.resolve = resolveWith registry.text := rfl

/-- The key that an entry gives; `none` when it does not return or fails. -/
meta def keyIn : Option (core.result.Result registry.FunctionId error.Error) → Option Key
  | some (.Ok id) => some (keyOf id)
  | _ => none

/-- The two offsets of a span. -/
meta def offsets (span : Option error.Span) : Option (Nat × Nat) :=
  span.map fun s => (s.start.val, s.«end».val)

/-- Whether an entry fails with the fault `Syntax`, this span, this message and no
cause frame. -/
meta def unknownIn (span : Option error.Span) (message : String) :
    Option (core.result.Result registry.FunctionId error.Error) → Bool
  | some (.Err { cause := .Fault .Syntax, span := s, message := m, frames := f }) =>
    offsets s == offsets span && m == message && f.val.isEmpty
  | _ => false

/-- The entry of the specification, with the span read by its offsets. -/
meta def entry (bytes : Slice U8) (span : Option error.Span) :
    Except Kalyx.Spec.ResultStates.Error Key :=
  resolve (bytesOf bytes) ((offsets span).map fun s => { start := s.1, stop := s.2 })

/-- A registered name: the code gives the key, whatever `registry.text` does, and
so does the specification. -/
meta def resolves (bytes : Slice U8) (span : Option error.Span) (key : Key) : Bool :=
  keyIn (returned (resolveWith (fun _ => .ok "text") bytes span)) == some key &&
    keyIn (returned (resolveWith (fun _ => .fail .panic) bytes span)) == some key &&
    match entry bytes span with
    | .ok k => k == key
    | .error _ => false

/-- A name of no record: the code fails with the string that `registry.text`
returns, and does not return when that does not; the specification fails with
the same kind and span, without a cause frame and without an exceeded limit. -/
meta def fails (bytes : Slice U8) (span : Option error.Span) : Bool :=
  unknownIn span "text" (returned (resolveWith (fun _ => .ok "text") bytes span)) &&
    (returned (resolveWith (fun _ => .fail .panic) bytes span)).isNone &&
    match entry bytes span with
    | .ok _ => false
    | .error e => e.kind == .fault .syntax && e.frames.isEmpty && e.exceeded.isNone &&
      e.span.map (fun s => (s.start, s.stop)) == offsets span

/-! ## The vectors -/

/-- The eleven keys in the order of the contract. -/
meta def keys : List Key :=
  [.sin, .cos, .tan, .asin, .acos, .atan, .exp, .log, .sqrt, .rootn, .abs]

-- The 11 names, on `lookup` and with the span of the name on `resolve`. The
-- identifiers of the vectors are those of the names, in the order of the contract.
#guard Vectors.names.length == 11
#guard Vectors.names.map (fun v => keyOf v.2.1) == keys
#guard Vectors.names.all fun v =>
  returned (registry.lookup v.1) |>.map (Option.map keyOf) |> (· == some (some (keyOf v.2.1)))
#guard Vectors.names.all fun v => lookup (bytesOf v.1) == some (keyOf v.2.1)
#guard Vectors.names.all fun v =>
  resolves v.1 (some { start := 0#usize, «end» := v.2.2 }) (keyOf v.2.1)

-- The 12 slices that no record has as its name, with the span from 4 to 8.
#guard Vectors.unknownNames.length == 12 && offsets (some Vectors.inner) == some (4, 8)
#guard Vectors.unknownNames.all fun bytes =>
  (returned (registry.lookup bytes)).map (Option.map keyOf) == some none
#guard Vectors.unknownNames.all fun bytes => lookup (bytesOf bytes) == none
#guard Vectors.unknownNames.all fun bytes => fails bytes (some Vectors.inner)

-- The 2 vectors without a span.
#guard resolves (toStr "sin") none .sin
#guard fails (toStr "foo") none

-- The 11 records: what the code returns, the vector, and the specification.
#guard Vectors.records.length == 11 && Vectors.records.map (fun v => keyOf v.1) == keys
#guard Vectors.records.all fun v =>
  (returned (registry.record v.1)).map recordOf == some (recordOf v.2)
#guard Vectors.records.map (fun v => recordOf v.2) == records

-- The bytes of the names that the vectors write as text.
#guard Vectors.names.map (fun v => bytesOf v.1) ==
  [[115, 105, 110], [99, 111, 115], [116, 97, 110], [97, 115, 105, 110], [97, 99, 111, 115],
    [97, 116, 97, 110], [101, 120, 112], [108, 111, 103], [115, 113, 114, 116],
    [114, 111, 111, 116, 110], [97, 98, 115]]
#guard Vectors.names.all fun v => v.2.2.val == (bytesOf v.1).length
#guard Vectors.unknownNames.map (fun bytes => (bytesOf bytes).length) ==
  [0, 4, 3, 3, 2, 4, 3, 3, 8, 9, 12, 7]
#guard (Vectors.unknownNames.take 2).map bytesOf == [[], [115, 105, 110, 0]]

/-! ## `named` on other records -/

/-- A record with these eight stored bytes and this length. -/
meta def stored (bytes : Std.Array U8 8#usize) (length : Usize) : registry.FunctionRecord :=
  { id := .Abs, «name» := bytes, length := length, arity := 1#usize,
    roles := Array.make 2#usize [.Operand, .Degree] }

/-- The bytes `a` to `h`, which fill the capacity of a name. -/
meta def eight : Std.Array U8 8#usize :=
  Array.make 8#usize [97#u8, 98#u8, 99#u8, 100#u8, 101#u8, 102#u8, 103#u8, 104#u8]

-- The code and the specification agree on the eleven records and on records of
-- every length up to 8, for the names of the vectors and the prefixes of `abcdefghi`.
#guard (Vectors.records.map (·.2) ++
    [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize, 7#usize, 8#usize].map
      (stored eight)).all fun r =>
  (Vectors.names.map (·.1) ++ Vectors.unknownNames ++
      [toStr "a", toStr "ab", toStr "abc", toStr "abcd", toStr "abcde", toStr "abcdef",
        toStr "abcdefg", toStr "abcdefgh", toStr "abcdefghi", toStr "bbc", toStr "abcdefgg"]).all
    fun bytes => returned (registry.named r bytes) == some ((recordOf r).named (bytesOf bytes))

-- A full name is found, and its last byte counts. With a length beyond the capacity,
-- and a slice of the same length that agrees with all eight stored bytes, the code
-- reads past them and panics, which is why `NamedRefines` has a bound.
#guard returned (registry.named (stored eight 8#usize) (toStr "abcdefgh")) == some true
#guard returned (registry.named (stored eight 8#usize) (toStr "abcdefgg")) == some false
#guard (returned (registry.named (stored eight 9#usize) (toStr "abcdefghi"))).isNone

/-! ## The readings -/

-- The 11 identifiers and the 2 roles, each with the constructor of its name.
#guard [registry.FunctionId.Sin, .Cos, .Tan, .Asin, .Acos, .Atan, .Exp, .Log, .Sqrt, .Rootn,
    .Abs].map keyOf == keys
#guard [registry.FunctionRole.Operand, .Degree].map roleOf == [.operand, .degree]

-- A record is read with the bytes after its length and with the role of an unused
-- position, and each of its fields goes to the field of its name.
#guard recordOf (stored eight 2#usize) ==
  ⟨.abs, [97, 98, 99, 100, 101, 102, 103, 104], 2, 1, [.operand, .degree]⟩

end Kalyx.SpecTests.RegistryLookup.VectorTests
