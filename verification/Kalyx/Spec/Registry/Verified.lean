module

public import Kalyx.Spec.Registry.Items

/-!
# Function registry: the verified set

A2 specification of the set of registered facts that the statements prove
(`docs/components/registry/contract.md`, FUN-R07). A fact is a cell of the
table, a record with the label of one slot, or an entry of the identity list.

The set is computed from a table (`Table.facts`), not listed: every cell of a
filled slot belongs to it, except a label that states nothing about the
function (`Table.silent`) and the slots that no statement verifies yet
(`unverifiedSlots`). So the same function gives the set of a changed table, and
a changed cell that states a false fact cannot leave the set. `falseFacts` holds
the changes that the statements must reject, one for each registered mutant of
the code that changes one value of the items or of the identity list.
-/

@[expose] public section

namespace Kalyx.Spec.Registry

/-! ## Facts -/

/-- A registered fact: a label of a record, or an entry of the identity list.
`Fact.Holds` of `Kalyx.Spec.Registry.Facts` gives what it states. -/
inductive Fact where
  | cell (key : Key) (label : Label)
  | identity (entry : IdentityEntry)
  deriving DecidableEq, Repr

/-- The 28 slots that every record fills. -/
def filledSlots : List Slot := Slot.all.filter (· ∉ exemptSlots)

/-- The filled slots that no statement verifies yet: the method of the series
at a regular point. -/
def unverifiedSlots : List Slot := [.expansion]

/-- Whether the label of a slot states nothing about the function: `NoValue`
at a point, `NoFamily`, `NoSignRule`, `SingleValued`, `NotEligible`, and a
quarter-turn table of a record without the family `QuarterTurns` whose four
entries are all `NoQuarterTurns`. One `NoQuarterTurns` among other entries, or
in a record of that family, is a fact, and a false one. The labels `NoCut`,
`NoPoints`, `NoPeriod`, `NoParity`, `NoZeros`, `NoPoles` and `NoRequirement`
state facts. -/
def Table.silent (table : Table) (key : Key) (slot : Slot) : Bool :=
  match table.label key slot with
  | .atZero .noValue | .atOne .noValue | .atMinusOne .noValue | .atUnit .noValue => true
  | .family .noFamily | .signRule .noSignRule => true
  | .principalRange .singleValued | .taylorModel .notEligible => true
  | .quarterTurns entries =>
    entries = QuarterTable.none && table.label key .family ≠ .family .quarterTurns
  | _ => false

/-! ## The parts of the table -/

/-- The part of a cell of a filled slot. -/
inductive Part where
  | verified | silent | unverified
  deriving DecidableEq, Repr

/-- The part of the cell of a record in a filled slot. -/
def Table.part (table : Table) (key : Key) (slot : Slot) : Part :=
  if slot ∈ unverifiedSlots then .unverified
  else if table.silent key slot then .silent
  else .verified

/-- The cells of the filled slots, record by record. -/
def cells : List (Key × Slot) := Key.all.flatMap fun key => filledSlots.map (key, ·)

/-- The cells of a part. -/
def Table.cellsOf (table : Table) (part : Part) : List (Key × Slot) :=
  cells.filter fun cell => table.part cell.1 cell.2 = part

/-- The verified set of a table: the facts of its verified cells, and its
identities. -/
def Table.facts (table : Table) : List Fact :=
  (table.cellsOf .verified).map (fun cell => .cell cell.1 (table.label cell.1 cell.2)) ++
    table.identities.map .identity

/-! ## Changed tables -/

/-- The table with one fact in the place of another: the label takes the slot
of its record, and the entry the place of the identity with its name. -/
def Table.replace (table : Table) : Fact -> Table
  | .cell key label =>
    { table with
      items := fun k =>
        if k = key then (table.items k).map fun l => if l.slot = label.slot then label else l
        else table.items k }
  | .identity entry =>
    { table with
      identities := table.identities.map fun e => if e.id = entry.id then entry else e }

/-- The false facts that the statements must reject, each by one change of the
registry: a value of `log` at 0; `asin` differentiable on its closed interval;
`log` without a cut, or with a value at its branch point; a cut of `sin`; a cut
of `rootn` at degree 1; `sqrt` differentiable at 0; `cos π = 1`; the period
`π` of `exp`; `tan` defined at its poles; `log` as its own derivative; an odd
`cos`; the rule `√u = -u` for `u ≤ 0`; a quarter turn of `tan` left out; `log`
holomorphic on its whole domain; a complex derivative of `abs`; no period of
`sin`; no parity of `abs`; and `exp (log u) = u` at every `u`, 0 included. -/
def falseFacts : List Fact :=
  [.cell .log (.atZero .zero),
    .cell .asin (.region .domain),
    .cell .log (.cut .noCut),
    .cell .log (.cut .root),
    .cell .sin (.cut .logarithm),
    .cell .rootn (.cut .root),
    .cell .sqrt (.region .offCutOrRealDomain),
    .cell .cos (.quarterTurns ⟨.one, .zero, .one, .zero⟩),
    .cell .exp (.period .pi),
    .cell .tan (.domain .total),
    .cell .log (.derivative .itself),
    .cell .cos (.parity .odd),
    .cell .sqrt (.signRule .modulus),
    .cell .tan (.quarterTurns ⟨.zero, .noQuarterTurns, .zero, .undefined⟩),
    .cell .log (.region .domain),
    .cell .abs (.region .offCutOrRealNonzero),
    .cell .sin (.period .noPeriod),
    .cell .abs (.parity .noParity),
    .identity ⟨.expLog, .unconditional, .nonzero, [.exp, .log], 2⟩]

end Kalyx.Spec.Registry

end
