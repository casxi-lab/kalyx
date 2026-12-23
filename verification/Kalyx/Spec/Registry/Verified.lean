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
the code that changes one value of the items or of the identity list, and
`otherFalseFacts` one more for each slot of the set and each class of identities
in which those have none, with a second one at the point `i`.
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

/-- 21 more false facts. The first 18 are a false label in each slot of the
verified set in which `falseFacts` changes none, so that no slot can state
something that holds of every record: `asin` with complex arguments; `log`
without a side of its cut; the value of `log` on the cut of `sqrt`; the range of
`asin` for `acos`; `acos 1 = π/2`; `atan (-1) = π/4`; `|i| = i`; quarter turns
of `exp`; `log` with a value at every argument; `log` commuting with conjugation
at -1; `acos 0 = 0`; no pole of `tan`; the kernel and the binary64 entry of
`cos` for `sin`; `asin` without the real enclosure; an eligible `tan`, whose
derivative is a power of a call and not of the operand; `log` as an entire
function; and real values of `log` at the negative reals. Then the value of
`asin` at -1 given as its value at `i`, where it has none: the value of `abs` is
1 at both points, so `|i| = i` alone would not tell them apart. The last two are
false identities of the two classes that `falseFacts` leaves out:
`log (exp u) = u` under no condition, and `exp (log u) = u` with a left side that
is defined at every `u`. -/
def otherFalseFacts : List Fact :=
  [.cell .asin (.support .complex),
    .cell .log (.closedSide .noCut),
    .cell .sqrt (.cutValue .logarithm),
    .cell .acos (.principalRange .closedHalfPi),
    .cell .acos (.atOne .halfPi),
    .cell .atan (.atMinusOne .quarterPi),
    .cell .abs (.atUnit .argument),
    .cell .exp (.family .quarterTurns),
    .cell .log (.undefinedPoints .noPoints),
    .cell .log (.conjugation .onDomain),
    .cell .acos (.zerosAndPoles .zeroAtOrigin),
    .cell .tan (.poleExpansion .noPoles),
    .cell .sin (.kernel .cosine),
    .cell .asin (.requirement .noRequirement),
    .cell .tan (.taylorModel .eligible),
    .cell .sin (.binary64 .cosine),
    .cell .log (.analyticity .entire),
    .cell .log (.inference .realOnReals),
    .cell .asin (.atUnit .minusHalfPi),
    .identity ⟨.logExp, .underAssumption, .noCondition, [.log, .exp], 2⟩,
    .identity ⟨.expLog, .keepsLeftDomain, .noCondition, [.exp, .log], 2⟩]

end Kalyx.Spec.Registry

end
