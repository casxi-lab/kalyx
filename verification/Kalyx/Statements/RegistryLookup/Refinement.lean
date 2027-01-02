module

public import Kalyx.Statements.RegistryLookup.Representation

/-!
# Function registry, records and lookup: refinement statements

Registered A3 statements about the four functions of `src/registry.rs` that
read the identity fields, as translated into `KalyxGen.RegistryLookup`. They are
written from the specification, `Kalyx.Spec.Registry.Records`, and from the
registry contract (`docs/components/registry/contract.md`, "Identity fields" and
"Lookup and the entry").

| Translated function | Function of the specification | Statement |
| --- | --- | --- |
| `named` | `Record.named` | `NamedRefines` |
| `lookup` | `lookup` | `LookupRefines` |
| `resolve` | `resolve` | `ResolveRefines` |
| `record` | `record` | `RecordRefines` |

`LookupRepresentationFaithful` says that the readings of the code lose nothing,
which the statements of the table need to mean what they seem to mean, and
`LookupInvertsRecord` joins `lookup` and `record` in the code itself. With them,
what `RecordsFollowKeys` of `Kalyx.Statements.Registry.Records` says about the
record of each key, and the first clause of `LookupFindsNames`, hold for the code.
The order in which the code stores the records is not stated. The two clauses
about `resolve` hold for it as far as `ResolveRefines` goes, which says how it
treats `registry.text`.

No statement has a hypothesis. `NamedRefines` speaks of the records whose length
is at most the eight bytes that a name has.
-/

@[expose] public section

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryLookup
open Kalyx.Spec.Registry

namespace Kalyx.Statements.RegistryLookup

/-! ## The representation loses nothing -/

/-- Two values stand under `of` for the same value only if they are the same. -/
def Faithful {A B : Type} (of : A → B) : Prop := ∀ a1 a2 : A, of a1 = of a2 ↔ a1 = a2

/-- The readings of the code keep every difference:
* the identifiers and the keys correspond one to one, and so do the roles of the
  code and those of the specification;
* two slices stand for the same list of bytes exactly when they are the same;
* two records stand for records that agree in the key, in the eight bytes of the
  stored name, in the length, in the arity or in the two roles exactly when they
  agree in the field that holds that part, and for the same record exactly when
  they are the same.

It rejects a reading that leaves out a field, that stops after the first
`length` bytes of a name, that leaves out the role of an unused position, or
that sends two identifiers to one key. Under such a reading the statements below
would hold for code that errs in the same part. It allows a reading that loses
nothing and exchanges two constructors, such as two keys, or two positions, such
as those of the two roles: `LookupVectorWitnesses` and the checks of
`Kalyx.SpecTests.RegistryLookup.VectorTests` compare the constructors by name, and
the positions. -/
def LookupRepresentationFaithful : Prop :=
  (Faithful keyOf ∧ ∀ key : Key, ∃ id, keyOf id = key) ∧
    (Faithful roleOf ∧ ∀ role : Role, ∃ r, roleOf r = role) ∧
    Faithful bytesOf ∧
    ∀ r1 r2 : registry.FunctionRecord,
      ((recordOf r1).key = (recordOf r2).key ↔ r1.id = r2.id) ∧
      ((recordOf r1).«name» = (recordOf r2).«name» ↔ r1.name = r2.name) ∧
      ((recordOf r1).length = (recordOf r2).length ↔ r1.length = r2.length) ∧
      ((recordOf r1).arity = (recordOf r2).arity ↔ r1.arity = r2.arity) ∧
      ((recordOf r1).roles = (recordOf r2).roles ↔ r1.roles = r2.roles) ∧
      (recordOf r1 = recordOf r2 ↔ r1 = r2)

/-! ## The comparison and the lookup -/

/-- For every record with a length of at most eight, also one that is not in the
table, and for every slice of bytes, `named` returns normally, and its answer is
that of `Record.named`: the slice has the length of the record, and its bytes
are the first bytes of the stored name.

The bound is part of what is said and not an assumption about the code. A name
is stored in eight bytes, so for a longer length `named` reads past them and
panics when the slice has that length and agrees with all eight. The eleven
records meet the bound, by `RecordRefines`, so `LookupRefines` has none.

It rejects a comparison that accepts a prefix or an extension of the name,
leaves out the first or the last byte, ignores the case, or panics. -/
def NamedRefines : Prop :=
  ∀ (r : registry.FunctionRecord) (bytes : Slice U8), r.length.val ≤ 8 →
    registry.named r bytes = .ok ((recordOf r).named (bytesOf bytes))

/-- For every slice of bytes, of any length, `lookup` returns normally, with the
identifier of the key that `lookup` of the specification gives, or with `None`
where that gives none.

It rejects a search that leaves out a record, such as the last one; one that
gives the identifier of another record; one that finds a name that no record
has, such as `si`, `sinh`, `SIN` or `sin` with a zero byte after it; and one
that panics or does not end. -/
def LookupRefines : Prop :=
  ∀ bytes : Slice U8, ReturnsAs (Option.map keyOf) (registry.lookup bytes) (lookup (bytesOf bytes))

/-- `resolve`, for every slice of bytes and every span, given or not:
* where `lookup` of the specification gives a key, it returns normally, with the
  identifier of that key and no error;
* where that gives none, there is a text such that `resolve` is the call of
  `registry.text` with this text, followed by the error that holds the returned
  string: the fault `Syntax`, with the span of the caller and without a cause
  frame (`unknownName`). These are the kind, the span and the frames that
  `resolve` of the specification gives.

`registry.text` is a private function of `src/registry.rs` that the translation
leaves without a body: its generated declaration only gives its type, and nothing
is assumed about it. So the second part is an equation between two calls. It does
not say that `resolve` returns for a name that no record has: if `registry.text`
did not return, `resolve` would not return either. That `registry.text` returns
normally, and that it is one call of `String::from`, is trusted after review and
not proved. The text is not stated. The equation still fixes the error: proved
without an assumption about `registry.text`, it holds for every function in its
place, also for one that always returns.

It rejects an entry that gives an identifier for an unregistered name, reports
another kind of fault or an exceeded limit, drops or changes the span, adds a
cause frame, or fails for a registered name. -/
def ResolveRefines : Prop :=
  ∀ (bytes : Slice U8) (span : Option error.Span),
    match lookup (bytesOf bytes) with
    | some key => ∃ id, registry.resolve bytes span = .ok (.Ok id) ∧ keyOf id = key
    | none => ∃ message : Str, registry.resolve bytes span = unknownName message span

/-! ## The records -/

/-- For every identifier, `record` returns normally, and the five fields of its
result are those of `record` of the specification for the key of that name: the
key, the eight stored bytes of the name with the zero bytes after it, the
length, the arity and the roles of both positions.

It rejects an access that gives the record of another identifier, two exchanged
records, a changed byte, also one after the name, a length that is not that of
the name or is larger than the capacity, `rootn` with one argument, and `rootn`
without the role of its degree. -/
def RecordRefines : Prop :=
  ∀ id : registry.FunctionId, ReturnsAs recordOf (registry.record id) (record (keyOf id))

/-- `lookup` and `record` are inverse to each other in the code: for every slice
of bytes and every identifier, `lookup` returns this identifier exactly when the
slice is the name of the record that `record` returns for it, the first `length`
of its stored bytes.

It speaks of the code alone, without a value of the specification. It rejects a
lookup and an access that do not belong together, also where each of them is
consistent: a record that no name finds, and a name that finds the identifier of
another record. -/
def LookupInvertsRecord : Prop :=
  ∀ (bytes : Slice U8) (id : registry.FunctionId),
    registry.lookup bytes = .ok (some id) ↔
      ∃ r, registry.record id = .ok r ∧ bytes.val = r.name.val.take r.length.val

end Kalyx.Statements.RegistryLookup

end
