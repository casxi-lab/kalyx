module

public import Kalyx.Statements.RegistryLookup.Representation

/-!
# Function registry, records and lookup: concrete results

Vectors for the functions of `src/registry.rs` that read the identity fields,
with the results that the registry contract
(`docs/components/registry/contract.md`, "Identity fields" and "Lookup and the
entry") prescribes. The results are written in the constructors of the code and
not computed by the specification or read through
`Kalyx.Statements.RegistryLookup.Representation`, so they also fix which
identifier and which role of the code is meant, by its name.
`LookupVectorWitnesses` states that the translated functions give them, and
`Kalyx.SpecTests.RegistryLookup.VectorTests` evaluates the same lists.

A name is written as text. `toStr` is the slice of the bytes of its UTF-8
encoding, here one ASCII byte for each character, and `\x00` is a zero byte.
-/

@[expose] public section

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryLookup

namespace Kalyx.Statements.RegistryLookup

namespace Vectors

/-- The eleven names, each with its identifier and its number of bytes, which is
the end of the span that the caller gives when the input is the name alone. -/
def names : List (Str × registry.FunctionId × Usize) :=
  [(toStr "sin", .Sin, 3#usize), (toStr "cos", .Cos, 3#usize), (toStr "tan", .Tan, 3#usize),
    (toStr "asin", .Asin, 4#usize), (toStr "acos", .Acos, 4#usize),
    (toStr "atan", .Atan, 4#usize), (toStr "exp", .Exp, 3#usize), (toStr "log", .Log, 3#usize),
    (toStr "sqrt", .Sqrt, 4#usize), (toStr "rootn", .Rootn, 5#usize),
    (toStr "abs", .Abs, 3#usize)]

/-- Twelve slices that are the name of no record: the empty one; `sin` with a
zero byte; `sin` in two other cases; a prefix, an extension, and a change of the
last and of the first byte; the eight stored bytes of `rootn`, and these with a
ninth; a text longer than any stored name; and a reserved predicate. -/
def unknownNames : List Str :=
  [toStr "", toStr "sin\x00", toStr "SIN", toStr "Sin", toStr "si", toStr "sinh", toStr "sim",
    toStr "bin", toStr "rootn\x00\x00\x00", toStr "rootn\x00\x00\x00\x00",
    toStr "sqrtsqrtsqrt", toStr "is_real"]

/-- A span from the byte 4 to the byte 8. -/
def inner : error.Span := { start := 4#usize, «end» := 8#usize }

/-- The eleven records, field by field. -/
def records : List (registry.FunctionId × registry.FunctionRecord) :=
  [(.Sin,
      { id := .Sin, length := 3#usize, arity := 1#usize,
        «name» := Array.make 8#usize [115#u8, 105#u8, 110#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Cos,
      { id := .Cos, length := 3#usize, arity := 1#usize,
        «name» := Array.make 8#usize [99#u8, 111#u8, 115#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Tan,
      { id := .Tan, length := 3#usize, arity := 1#usize,
        «name» := Array.make 8#usize [116#u8, 97#u8, 110#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Asin,
      { id := .Asin, length := 4#usize, arity := 1#usize,
        «name» := Array.make 8#usize [97#u8, 115#u8, 105#u8, 110#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Acos,
      { id := .Acos, length := 4#usize, arity := 1#usize,
        «name» := Array.make 8#usize [97#u8, 99#u8, 111#u8, 115#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Atan,
      { id := .Atan, length := 4#usize, arity := 1#usize,
        «name» := Array.make 8#usize [97#u8, 116#u8, 97#u8, 110#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Exp,
      { id := .Exp, length := 3#usize, arity := 1#usize,
        «name» := Array.make 8#usize [101#u8, 120#u8, 112#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Log,
      { id := .Log, length := 3#usize, arity := 1#usize,
        «name» := Array.make 8#usize [108#u8, 111#u8, 103#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Sqrt,
      { id := .Sqrt, length := 4#usize, arity := 1#usize,
        «name» := Array.make 8#usize [115#u8, 113#u8, 114#u8, 116#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] }),
    (.Rootn,
      { id := .Rootn, length := 5#usize, arity := 2#usize,
        «name» := Array.make 8#usize [114#u8, 111#u8, 111#u8, 116#u8, 110#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Degree] }),
    (.Abs,
      { id := .Abs, length := 3#usize, arity := 1#usize,
        «name» := Array.make 8#usize [97#u8, 98#u8, 115#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8],
        roles := Array.make 2#usize [.Operand, .Operand] })]

end Vectors

/-- The translated functions on 36 inputs, each with its written-out result:
* `lookup` returns the identifier of each of the eleven names, and `resolve`
  returns it too, with the span of the name;
* `lookup` returns `None` for the twelve slices of `unknownNames`, and `resolve`
  is the call of `registry.text` with some text, followed by the fault `Syntax`
  with the span from 4 to 8 and without a cause frame;
* `resolve` without a span returns the identifier of `sin`, and for `foo` it is
  that call followed by the same fault without a span;
* `record` returns the eleven records, each with its five fields.

For the thirteen names that no record has, the statement says of `resolve` what
`ResolveRefines` says, an equation: whether the call of `registry.text` returns
is not stated.

Together with `RecordRefines` it rejects a reading that exchanges two identifiers
or the two roles, which `LookupRepresentationFaithful` alone would allow. -/
def LookupVectorWitnesses : Prop :=
  (∀ v ∈ Vectors.names, registry.lookup v.1 = .ok (some v.2.1) ∧
      registry.resolve v.1 (some { start := 0#usize, «end» := v.2.2 }) = .ok (.Ok v.2.1)) ∧
    (∀ bytes ∈ Vectors.unknownNames, registry.lookup bytes = .ok none ∧
      ∃ message, registry.resolve bytes (some Vectors.inner) =
        unknownName message (some Vectors.inner)) ∧
    registry.resolve (toStr "sin") none = .ok (.Ok .Sin) ∧
    (∃ message, registry.resolve (toStr "foo") none = unknownName message none) ∧
    ∀ v ∈ Vectors.records, registry.record v.1 = .ok v.2

end Kalyx.Statements.RegistryLookup

end
