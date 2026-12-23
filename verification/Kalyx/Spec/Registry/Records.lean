module

public import Kalyx.Spec.ResultStates.Core

/-!
# Function registry: keys, records and lookup

A2 specification of the identity fields of the function registry, written from
its contract (`docs/components/registry/contract.md`, "Principles", "Identity
fields" and "Lookup and the entry"), not from the code.

The registry holds eleven records in a fixed order. A record has a key, a name
of at most eight ASCII bytes that is stored in eight bytes with zero bytes
after it, a length, an arity and the role of each of two argument positions. A
name is looked up as a list of bytes, so a name that ends in zero bytes, such
as `sin\0`, is not the name of a record although the stored bytes begin with
it. A name that no record has is a syntax error at the entry, with the span
that the caller gives.
-/

@[expose] public section

namespace Kalyx.Spec.Registry

open Kalyx.Spec.ResultStates (Error FaultKind Span)

/-! ## Keys and records -/

/-- The eleven registered functions (`FunctionId`). -/
inductive Key where
  | sin | cos | tan | asin | acos | atan | exp | log | sqrt | rootn | abs
  deriving DecidableEq, Repr

/-- The keys in the order of the records. -/
def Key.all : List Key :=
  [.sin, .cos, .tan, .asin, .acos, .atan, .exp, .log, .sqrt, .rootn, .abs]

/-- The role of an argument position (`FunctionRole`). -/
inductive Role where
  /-- A value argument; also what an unused position holds. -/
  | operand
  /-- The degree of `rootn`, a value argument like the operand. -/
  | degree
  deriving DecidableEq, Repr

/-- The identity fields of a record (`FunctionRecord`). -/
structure Record where
  key : Key
  /-- The eight stored bytes: the name, then zero bytes. -/
  name : List UInt8
  /-- The number of bytes of the name. -/
  length : Nat
  /-- The number of arguments of a call. -/
  arity : Nat
  /-- The roles of the two argument positions. -/
  roles : List Role
  deriving DecidableEq, Repr

/-- The bytes of an ASCII text. -/
def ascii (text : String) : List UInt8 := text.toList.map fun c => UInt8.ofNat c.toNat

/-- The record of a key (`record`). -/
def record : Key -> Record
  | .sin => ⟨.sin, ascii "sin\x00\x00\x00\x00\x00", 3, 1, [.operand, .operand]⟩
  | .cos => ⟨.cos, ascii "cos\x00\x00\x00\x00\x00", 3, 1, [.operand, .operand]⟩
  | .tan => ⟨.tan, ascii "tan\x00\x00\x00\x00\x00", 3, 1, [.operand, .operand]⟩
  | .asin => ⟨.asin, ascii "asin\x00\x00\x00\x00", 4, 1, [.operand, .operand]⟩
  | .acos => ⟨.acos, ascii "acos\x00\x00\x00\x00", 4, 1, [.operand, .operand]⟩
  | .atan => ⟨.atan, ascii "atan\x00\x00\x00\x00", 4, 1, [.operand, .operand]⟩
  | .exp => ⟨.exp, ascii "exp\x00\x00\x00\x00\x00", 3, 1, [.operand, .operand]⟩
  | .log => ⟨.log, ascii "log\x00\x00\x00\x00\x00", 3, 1, [.operand, .operand]⟩
  | .sqrt => ⟨.sqrt, ascii "sqrt\x00\x00\x00\x00", 4, 1, [.operand, .operand]⟩
  | .rootn => ⟨.rootn, ascii "rootn\x00\x00\x00", 5, 2, [.operand, .degree]⟩
  | .abs => ⟨.abs, ascii "abs\x00\x00\x00\x00\x00", 3, 1, [.operand, .operand]⟩

/-- The records in their order (`RECORDS`). -/
def records : List Record := Key.all.map record

/-- The name of a record: the first `length` of its stored bytes. -/
def Record.bytes (r : Record) : List UInt8 := r.name.take r.length

/-- Whether a byte is an ASCII letter. -/
def isLetter (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- The form of a registered name: an ASCII letter, and then ASCII letters,
digits and `_`. -/
def nameForm : List UInt8 -> Bool
  | [] => false
  | b :: rest => isLetter b && rest.all fun c => isLetter c || (48 ≤ c && c ≤ 57) || c == 95

/-! ## Reserved words -/

/-- The words that the architecture reserves by position ("Reserved names"),
other than the names of the registered functions: the constants and
`undefined`, the special forms, the literal heads, the truth values, the
condition heads, the heads of other start symbols, the generator of a number
field, and the names that are never constants. The predicates `is_<name>` are
reserved by their prefix (`predicatePrefix`). -/
def reservedWords : List String :=
  ["pi", "i", "undefined",
    "piecewise", "derivative", "substitute",
    "root", "croot",
    "true", "false",
    "and", "or", "not", "defined",
    "field", "field_element", "Icc", "Ico", "Ioc", "Ioo", "Ici", "Iic", "Ioi", "Iio",
    "union", "reals",
    "a",
    "e", "E", "I", "Pi", "inf", "empty"]

/-- The prefix of the property predicates. -/
def predicatePrefix : List UInt8 := ascii "is_"

/-! ## Lookup and the entry -/

/-- Whether a name is the name of the record (`named`): the lengths are equal,
and then the bytes. -/
def Record.named (r : Record) (name : List UInt8) : Bool :=
  r.length == name.length && r.bytes == name

/-- The key of the record with a name (`lookup`), or none. -/
def lookup (name : List UInt8) : Option Key := (records.find? (·.named name)).map (·.key)

/-- The entry of the registry (`resolve`): the key of a name, or a syntax error
with the span that the caller gives. The text of the message is not part of the
interface, and no statement fixes it. -/
def resolve (name : List UInt8) (span : Option Span) : Except Error Key :=
  match lookup name with
  | some key => .ok key
  | none =>
    .error { cause := .fault .syntax, span := span, frames := [], message := "unknown function" }

/-- The fault of a call of a record with `count` arguments that is found before
the domain: a syntax error for a number other than the arity, and none for the
arity. -/
def arityFault (key : Key) (count : Nat) : Option FaultKind :=
  if count = (record key).arity then none else some .syntax

end Kalyx.Spec.Registry

end
