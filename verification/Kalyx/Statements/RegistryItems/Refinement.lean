module

public import Kalyx.Statements.RegistryItems.Representation
public import Kalyx.Spec.Registry.Facts

/-!
# Function registry, items and identities: refinement statements

Registered A3 statements about the two functions of `src/registry.rs` that read
the slots and the identity list, as translated into `KalyxGen.RegistryItems`.
They are written from the specification, `Kalyx.Spec.Registry`, and from the
registry contract (`docs/components/registry/contract.md`, "The record schema"
to "Exemption list").

| Translated function | Value of the specification | Statement |
| --- | --- | --- |
| `items` | `items` | `ItemsRefine` |
| `identity` | the entry of `identities` with this identifier | `IdentityRefines` |
| both | `registry` | `CodeTableIsRegistry` |

`ItemsRepresentationFaithful` says that the readings of the code lose nothing,
which the other statements need to mean what they seem to mean. `codeTable` is
the whole table read from the two functions. It is `registry`, so each of the 14
registered statements of `Kalyx.Statements.Registry.Items`, which speak of
`registry`, holds for the code; `CodeFactsHold` says this of the verified set.

A label that is true of its record but is not that of the contract, such as
`Zero` in place of `ZeroPi` for `asin` at 0, can pass those 14 statements, and so
can any other method in the slot `expansion`, also one that is not valid for the
record. `ItemsRefine` rejects both, since it compares the labels themselves.

No statement has a hypothesis, and the code of the two functions calls nothing
that the translation leaves without a body.
-/

@[expose] public section

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryItems
open Kalyx.Spec.Registry

namespace Kalyx.Statements.RegistryItems

/-! ## The representation loses nothing -/

/-- Two values stand under `of` for the same value only if they are the same. -/
def Faithful {A B : Type} (of : A → B) : Prop := ∀ a1 a2 : A, of a1 = of a2 ↔ a1 = a2

/-- `of` reads the enumeration of a filled slot: different constructors stand for
different things, `empty`, the constructor `Empty`, for no value, and each value of
the specification is that of a constructor. -/
def ReadsSlot {A B : Type} (of : A → Option B) (empty : A) : Prop :=
  Faithful of ∧ of empty = none ∧ ∀ b : B, ∃ a, of a = some b

/-- All four entries of a quarter-turn table have a value, or all are `Empty`. -/
def WholeTable (turns : Std.Array registry.FunctionQuarterValue 4#usize) : Prop :=
  (∀ x ∈ turns.val, x ≠ .Empty) ∨ ∀ x ∈ turns.val, x = .Empty

/-- The readings of the code keep every difference:
* the identifiers of the records and the keys correspond one to one, and `idOf`
  is the inverse; so do the identifiers, the classes and the conditions of the
  identities and those of the specification, and `identityIds` holds all ten
  identifiers;
* each of the 25 enumerations of the filled slots stands for the enumeration of
  its slot, one to one, and its `Empty` for no value;
* each of the ten enumerations of the exempt slots stands for the empty label of
  its slot, or of either of its two slots;
* two `FunctionItems` are read as the same list of labels exactly when they are
  the same in all 39 fields, and in each of the four entries of the quarter-turn
  table;
* the list has one label for each of the 39 slots, in the order of the filled
  and then of the exempt slots, exactly when the quarter-turn table is whole.
  Otherwise, when some of its entries are `Empty` and others are not, the
  specification has no label for the table, and the list has four labels for it;
* two entries of the identity list are read as the same entry exactly when they
  are the same in all five fields, and in both positions of the records.

It rejects a reading that leaves out a field or an entry of the quarter-turn
table, that stops at `count` of the records of an entry, that sends two labels of
a slot to one, that gives `Empty` the meaning of a value, or that never gives some
value of the specification. Under such a reading the statements below would hold
for code that errs in the same part. It allows a reading that loses nothing and
exchanges two labels of one slot, two slots of one enumeration, such as the values
at 1 and at -1, two entries of the quarter-turn table, or the two positions of the
records of an identity: `ItemsVectorWitnesses` and the checks of
`Kalyx.SpecTests.RegistryItems.VectorTests` compare the constructors, the fields
and the positions. -/
def ItemsRepresentationFaithful : Prop :=
  (Faithful keyOf ∧ ∀ key : Key, keyOf (idOf key) = key) ∧
    (Faithful identityIdOf ∧ (∀ x : IdentityId, ∃ id, identityIdOf id = x) ∧
      ∀ id, id ∈ identityIds) ∧
    (Faithful identityClassOf ∧ ∀ x : IdentityClass, ∃ c, identityClassOf c = x) ∧
    (Faithful identityConditionOf ∧ ∀ x : IdentityCondition, ∃ c, identityConditionOf c = x) ∧
    (ReadsSlot domainOf .Empty ∧ ReadsSlot supportOf .Empty ∧ ReadsSlot cutOf .Empty ∧
      ReadsSlot closedSideOf .Empty ∧ ReadsSlot cutValueOf .Empty ∧
      ReadsSlot principalRangeOf .Empty ∧ ReadsSlot pointValueOf .Empty ∧
      ReadsSlot familyOf .Empty ∧ ReadsSlot quarterValueOf .Empty ∧
      ReadsSlot undefinedPointsOf .Empty ∧ ReadsSlot periodOf .Empty ∧
      ReadsSlot parityOf .Empty ∧ ReadsSlot signRuleOf .Empty ∧
      ReadsSlot conjugationOf .Empty ∧ ReadsSlot zerosAndPolesOf .Empty ∧
      ReadsSlot derivativeOf .Empty ∧ ReadsSlot regionOf .Empty ∧
      ReadsSlot expansionOf .Empty ∧ ReadsSlot poleExpansionOf .Empty ∧
      ReadsSlot kernelOf .Empty ∧ ReadsSlot requirementOf .Empty ∧
      ReadsSlot taylorModelOf .Empty ∧ ReadsSlot binary64Of .Empty ∧
      ReadsSlot analyticityOf .Empty ∧ ReadsSlot inferenceOf .Empty) ∧
    ((∀ x, branchExpansionOf x = .empty .branchExpansion) ∧
      (∀ slot x, atInfinityOf slot x = .empty slot) ∧
      (∀ x, antiderivativeOf x = .empty .antiderivative) ∧
      (∀ x, integrationResultOf x = .empty .integrationResult) ∧
      (∀ x, derivativeFamilyOf x = .empty .derivativeFamily) ∧
      (∀ x, summationOf x = .empty .summation) ∧ (∀ x, inversionOf x = .empty .inversion) ∧
      (∀ x, limitRuleOf x = .empty .limitRule) ∧ (∀ x, outputNameOf x = .empty .outputName) ∧
      ∀ x, dimensionsOf x = .empty .dimensions) ∧
    Faithful itemsOf ∧
    (∀ i, (itemsOf i).map (·.slot) = filledSlots ++ exemptSlots ↔ WholeTable i.quarter_turns) ∧
    Faithful identityOf

/-! ## The two functions -/

/-- For every identifier, `items` returns normally, and the labels of its result
are those of `items` of the specification for the key of that name, slot by slot:
the 28 labels of the filled slots, the quarter-turn table with its four values
among them, and `Empty` in the 11 exempt slots.

It rejects an access that gives the items of another record, and any changed
label in any of the 429 cells, whether what it states is false of the function,
true of it, or nothing: for example a cut of `log` left out, `Zero` in place of
`ZeroPi` for `asin` at 0, another method of a series, a quarter turn of a record
without the family `QuarterTurns`, or a value in an exempt slot. -/
def ItemsRefine : Prop :=
  ∀ id : registry.FunctionId, ReturnsAs itemsOf (registry.items id) (items (keyOf id))

/-- For every identifier, `identity` returns normally, and its result is the entry
of the identity list of the specification with that identifier, in all five
fields: the identifier, the class, the condition, the records and their number.

Both positions of the records are compared and not the first `count` alone, so an
entry with one record repeats it in the second position, as the contract says.

It rejects an access that gives another entry, another class or condition of an
entry, such as `exp (log u) = u` at every `u`, two exchanged or changed records,
a wrong number of them, and another record in the position after them. -/
def IdentityRefines : Prop :=
  ∀ id : registry.FunctionIdentityId, ∃ entry, registry.identity id = .ok entry ∧
    identities.find? (·.id = identityIdOf id) = some (identityOf entry)

/-! ## The table of the code -/

/-- The table that the two functions of the code give: the items of each record,
by a call of `items`, and the entries of the identity list, by a call of
`identity` for each identifier of `identityIds`, in the order of that list. A call
that does not return normally gives no label, or no entry. No record of `registry`
is without labels, and its list has ten entries, so a table with such a call is
not `registry`. -/
def codeTable : Table :=
  { items := fun key =>
      match (registry.items (idOf key)).match with
      | .ok i => itemsOf i
      | _ => []
    identities := identityIds.flatMap fun id =>
      match (registry.identity id).match with
      | .ok entry => [identityOf entry]
      | _ => [] }

/-- The table read from the code is the registry of the specification: every
label of every record and every entry of the identity list.

The order of the entries is that of `identityIds`, a list of the reading and not
of the code. So it only makes the two lists comparable, and the order in which the
static tables of the code hold their records, items and entries is not stated.

The 14 registered statements of `Kalyx.Statements.Registry.Items` speak of
`registry`, so each of them holds for the table of the code: the domains, the
cuts, the principal ranges, the values, the symmetries, the zeros and poles, the
derivatives, the analyticity, the inferred classes, the numerical slots, the
identities, the exempt slots, the verified set, and the false facts that it
rejects.

It rejects what `ItemsRefine` and `IdentityRefines` reject. -/
def CodeTableIsRegistry : Prop := codeTable = registry

/-- The verified set that is computed from the table of the code has 247 facts,
all different, and each of them holds: what the label states of the function of
its record, and what the entry states of its two sides. The set is computed by
`Table.facts`, as that of `registry` is, so another label in a filled slot other
than `expansion` changes the set. The 11 labels of `expansion` are not in it, and
no statement verifies them; `ItemsRefine` compares them with those of the
specification. It also rejects a quarter-turn table that is `Empty` in part, which
has no label and which the set may not show.

It rejects a false fact in the set, a label in it that is changed to one that
states nothing, which leaves the set with fewer facts, and a table that gives no
facts at all. -/
def CodeFactsHold : Prop :=
  (∀ fact ∈ codeTable.facts, fact.Holds) ∧ codeTable.facts.length = 247 ∧ codeTable.facts.Nodup

end Kalyx.Statements.RegistryItems

end
