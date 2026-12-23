module

public import Kalyx.Spec.Registry.Semantics

/-!
# Statements about the records and the lookup of the function registry

Registered A2 statements about `Kalyx.Spec.Registry.Records` and the outcome of
a call, by the requirements of the registry contract
(`docs/components/registry/contract.md`) that they check:

| Requirement | Statement |
| --- | --- |
| FUN-R01, FUN-R02, the identity fields | `RecordsFollowKeys` |
| FUN-R01, one name per record; "Lookup and the entry" | `LookupFindsNames` |
| FUN-R02, the order of the errors of a call | `CallErrorOrder` |

Each docstring says what the clauses mean and names the wrong implementations
that they reject.
-/

@[expose] public section

namespace Kalyx.Statements.Registry

open Kalyx.Spec.Registry

/-- The records are those of the table of the identity fields:
* in the order of the table, each has the key, the name, the length, the arity
  and the two argument roles written here;
* the record of a key is the record of the list with that key;
* the name is stored in eight bytes, with zero bytes after the length, and has
  between one and eight bytes, a letter first and then letters, digits and `_`;
* no two records have the same name, no name is a reserved word, and none begins
  with `is_`.

It rejects a changed name, two exchanged records, `rootn` with one argument or
without the role of its degree, a length that differs from the name or exceeds
the capacity, and a byte other than zero in the padding. -/
def RecordsFollowKeys : Prop :=
  records.map (fun r => (r.key, r.bytes, r.length, r.arity, r.roles)) =
    [(.sin, ascii "sin", 3, 1, [.operand, .operand]),
      (.cos, ascii "cos", 3, 1, [.operand, .operand]),
      (.tan, ascii "tan", 3, 1, [.operand, .operand]),
      (.asin, ascii "asin", 4, 1, [.operand, .operand]),
      (.acos, ascii "acos", 4, 1, [.operand, .operand]),
      (.atan, ascii "atan", 4, 1, [.operand, .operand]),
      (.exp, ascii "exp", 3, 1, [.operand, .operand]),
      (.log, ascii "log", 3, 1, [.operand, .operand]),
      (.sqrt, ascii "sqrt", 4, 1, [.operand, .operand]),
      (.rootn, ascii "rootn", 5, 2, [.operand, .degree]),
      (.abs, ascii "abs", 3, 1, [.operand, .operand])] ∧
    (∀ key, record key ∈ records ∧ (record key).key = key) ∧
    (∀ r ∈ records, r.name.length = 8 ∧ 1 ≤ r.length ∧ r.length ≤ 8 ∧ nameForm r.bytes ∧
      ∀ b ∈ r.name.drop r.length, b = 0) ∧
    (records.map (·.bytes)).Nodup ∧
    ∀ r ∈ records, r.bytes ∉ reservedWords.map ascii ∧ ¬predicatePrefix <+: r.bytes

/-- Lookup is exact on every list of bytes, whatever its length:
* `lookup` gives a key exactly for the name of its record, so a record is found
  by one list of bytes only;
* `resolve` succeeds with that key exactly then, whatever the span;
* for any other list `resolve` fails with a syntax error that has the span of
  the caller, given or not, and neither a cause frame nor an exceeded limit.

It rejects a search that leaves out the last record, compares only a prefix or
skips the first or the last byte, so that `si`, `sinh` or `sin` with a zero byte
is found; one that ignores the case; an alias; and an entry that reports another
error or changes the span. -/
def LookupFindsNames : Prop :=
  (∀ name key, lookup name = some key ↔ name = (record key).bytes) ∧
    (∀ name span key, resolve name span = .ok key ↔ name = (record key).bytes) ∧
    ∀ name span, (∀ key, name ≠ (record key).bytes) →
      ∃ e, resolve name span = .error e ∧ e.cause = .fault .syntax ∧ e.span = span ∧
        e.frames = [] ∧ e.exceeded = none

/-- The outcome of a call with any arguments:
* a syntax error exactly when the number of arguments is not the arity of the
  record, whatever the arguments are;
* an argument outside the domain exactly when their number is right and the
  record has no value at them;
* a value exactly when their number is right and it is the value of the record;
* a degree of `rootn` that is not a positive integer is outside the domain, not
  a syntax error.

It rejects a check of the domain before the number of arguments, and a syntax
error for a degree such as 0, `1/2` or `π`. -/
def CallErrorOrder : Prop :=
  (∀ key args, call key args = .error .syntax ↔ args.length ≠ (record key).arity) ∧
    (∀ key args, call key args = .error .outsideDomain ↔
      args.length = (record key).arity ∧ value key args = none) ∧
    (∀ key args v, call key args = .ok v ↔
      args.length = (record key).arity ∧ value key args = some v) ∧
    ∀ u d : ℂ, (¬∃ m : ℤ, 1 ≤ m ∧ d = m) → call .rootn [u, d] = .error .outsideDomain

end Kalyx.Statements.Registry

end
