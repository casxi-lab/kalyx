module

public import Kalyx.Spec.Registry.Facts

/-!
# Statements about the registered facts of the function registry

Registered A2 statements about the items of the records and the identity list
(`Kalyx.Spec.Registry.Items`), by the requirements of the registry contract
(`docs/components/registry/contract.md`) that they check:

| Requirement | Statement |
| --- | --- |
| FUN-R05, domains; FUN-R03, undefined points | `DomainsExact` |
| FUN-R05, cuts and the values on them | `CutsExact` |
| FUN-R05, principal ranges | `PrincipalRanges` |
| FUN-R03, special values | `PointValues` |
| FUN-R03, "Special values and symmetries" | `Symmetries` |
| FUN-R04, poles; "Special values and symmetries", "Series" | `ZerosAndPoles` |
| FUN-R04, derivatives and their regions | `DerivativesOnRegions` |
| "Other fields" | `AnalyticityHolds`, `InferenceHolds` |
| "Numerical evaluation" | `NumericalSlots` |
| FUN-R06, identities | `IdentitiesHold` |
| "Exemption list" | `ExemptSlotsEmpty` |
| FUN-R07, the verified set | `VerifiedFacts`, `FalseFactsRejected` |

A statement reads the label of a record in a slot from the table (`Table.label`)
and asserts what the label states of the function of the record (`Label.Holds`),
which `Kalyx.Spec.Registry.Facts` defines without the table. Together the
statements from `DomainsExact` to `IdentitiesHold` cover the verified set. Each
docstring says what the clauses mean and names what they reject: wrong labels,
and wrong readings of the functions behind them. A wrong label that happens to
be true of its record is left to the test that compares the whole table with the
contract.
-/

@[expose] public section

namespace Kalyx.Statements.Registry

open Kalyx.Spec.Registry

/-- For every record, at every degree:
* it has a value exactly where the condition of its domain label holds;
* a record with the support `Real` has real arguments and real values only, and
  one with the support `Complex` has a value at every argument that is not real;
* the listed undefined points are outside the domain, and a record that lists
  none has a value at any arguments of the right number. A list need not hold
  every point outside the domain. The excluded degrees are 0, the negative
  integers, the rationals that are not integers, `π`, `i`, and the algebraic
  constants.

It rejects `tan` defined at its poles, `log` with the domain `Total`, `rootn`
with a value at degree 0, and `asin` or `atan` with complex arguments. -/
def DomainsExact : Prop :=
  ∀ key, (registry.label key .domain).Holds key ∧ (registry.label key .support).Holds key ∧
    (registry.label key .undefinedPoints).Holds key

/-- For every record, at every degree:
* its jumps, the points of its domain where it is not continuous within its
  domain, are exactly those of its cut label, and the cut is their closure: the
  negative reals and `(-∞, 0]` for `log`, `sqrt` and `rootn` from degree 2, and
  none for the other records and for `rootn` of degree 1. The branch point 0 is
  outside the domain of `log`; `sqrt`, and `rootn` from degree 2, are 0 and
  continuous there, so both of their one-sided limits are 0;
* at a point of the cut that is in the domain the value is the limit from the
  closed upper half-plane, and at every jump the limit from below exists and is
  another;
* the value at a jump `u`, so at a negative real, is `ln |u| + π i` for `log` and
  `|u| ^ (1/n) e ^ (i π / n)` for a root of the degree `n`.

It rejects `log` without a cut or with the cut of a root, a cut of `sin`, a cut
of `rootn` at degree 1, a jump at 0, a cut of `tan` through its poles, and a
value taken from below, such as `log (-1) = -π i`. -/
def CutsExact : Prop :=
  ∀ key, (registry.label key .cut).Holds key ∧ (registry.label key .closedSide).Holds key ∧
    (registry.label key .cutValue).Holds key

/-- The records with a principal range are exactly the six inverse functions.
For each of them, at every degree, the set of its label is the set of its
values, and the value at `u` is the one point of the set that `sin`, `cos`,
`tan`, `exp` or the power of the degree takes to `u`.

It rejects a range that is too wide or too narrow at an end, such as
`-π ≤ Im w` for `log`, the range of `asin` for `acos`, and the real cube root of
a negative number. -/
def PrincipalRanges : Prop :=
  (∀ key, registry.label key .principalRange ≠ .principalRange .singleValued ↔
      key ∈ [Key.asin, .acos, .atan, .log, .sqrt, .rootn]) ∧
    ∀ key, (registry.label key .principalRange).Holds key

/-- For every record, at every degree:
* each registered value at 0, 1, -1 and `i` is that of the record, which is
  defined there;
* the value families hold: the quarter turns by the remainder modulo 4, the
  principal roots of rationals with their exact rational values, and the
  modulus of `q`, `c π` and `c i`;
* each entry of a quarter-turn table is the value at that quarter turn in every
  period, in both directions, and the entry `Undefined` is a point without a
  value.

It rejects a value of `log` at 0, `cos π = 1`, `acos 0 = 0`, `tan` with a value
or without an entry at `π/2`, and `rootn(-8, 3) = -2`. -/
def PointValues : Prop :=
  ∀ key, (registry.label key .atZero).Holds key ∧ (registry.label key .atOne).Holds key ∧
    (registry.label key .atMinusOne).Holds key ∧ (registry.label key .atUnit).Holds key ∧
    (registry.label key .family).Holds key ∧
    (registry.label key .family = .family .quarterTurns ∨
        registry.label key .quarterTurns ≠ .quarterTurns QuarterTable.none →
      (registry.label key .quarterTurns).Holds key)

/-- For every record, at every degree:
* its periods, those of its domain included, are exactly the integer multiples
  of the registered one, and 0 alone for `NoPeriod`;
* it has the registered parity or reflection formula, and for `NoParity` it has
  no formula `f(-u) = s f(u) + c` with any numbers `s` and `c`, where a formula
  counts only when the record has one at every degree;
* `|x| = x` for a real `x ≥ 0` and `|x| = -x` for a real `x ≤ 0`, the rules of
  `abs`; the label `NoSignRule` of the other records states nothing;
* it commutes with conjugation at every operand, or for `OffCut` at every
  operand off its cut and at no jump.

It rejects the period `π` of `exp` or `2 π` of `tan`, `sin` without a period, an
odd `cos`, `abs` without a parity, `acos` with `acos (-u) = -acos u`, the sign
rule for `sqrt`, and `log` commuting with conjugation at -1. -/
def Symmetries : Prop :=
  ∀ key, (registry.label key .period).Holds key ∧ (registry.label key .parity).Holds key ∧
    (registry.label key .signRule).Holds key ∧ (registry.label key .conjugation).Holds key

/-- For every record, at every degree, its zeros and its poles are exactly those
of its label. A pole is a point with a punctured neighbourhood in which the
record is holomorphic, and at which its absolute value tends to infinity; every
pole is simple and outside the domain. The records without a pole say so, and
near each pole of `tan` the record is the quotient of the sine by the cosine,
which vanishes there while the sine does not.

It rejects a missing or an additional zero, such as `acos 0 = 0`, `tan` without
a pole, and a pole of `log` at its branch point. -/
def ZerosAndPoles : Prop :=
  ∀ key, (registry.label key .zerosAndPoles).Holds key ∧
    (registry.label key .poleExpansion).Holds key

/-- For every record, at every degree:
* wherever the record has a derivative with respect to its operand, in the
  complex plane or along the real line, the registered formula is defined and is
  that derivative;
* both regions are open. The holomorphic region is exactly the set of the points
  with a complex derivative, so it holds no point of a cut, it is empty for the
  real-only records and for `abs`, and it is the whole plane for `rootn` of
  degree 1. The record has a derivative along the real line at every point of
  the real region, and at no real point outside both regions;
* a region off the cut is that of a record that has a cut at some degree, and
  one that also leaves out 0 on real paths is that of a record that has, at some
  degree, a value and no derivative at 0.

So the formula is the derivative on both regions, and outside them the record has
none.
It rejects the region `[-1, 1]` for `asin`, a region of `log` or of a root that
holds a negative real in the complex plane, a real region of `sqrt` with 0, a
complex region of `abs`, a region of `atan` that is only `(-1, 1)`, a region of
`sin` off a cut, the region of `sqrt` for `log`, `log` as its own derivative, and
a missing sign in the derivative of `acos`. -/
def DerivativesOnRegions : Prop :=
  ∀ key, (registry.label key .derivative).Holds key ∧ (registry.label key .region).Holds key

/-- For every record, at every degree:
* `sin`, `cos` and `exp` have a complex derivative everywhere and are real at the
  reals;
* `tan` has one exactly on its domain, which is open and not the whole plane,
  has a pole at every other point, and is real at the reals of its domain;
* `log`, `sqrt` and `rootn` have one exactly at the points of the domain off the
  cut, so `rootn` of degree 1 on the whole plane, and are real at the positive
  reals. This clause states nothing of the values at the negative reals;
* `asin` and `acos` have the reals of `[-1, 1]` as their domain and are
  real-analytic exactly on `(-1, 1)`, so at neither end, even from inside the
  domain; `atan` has a real domain and is real-analytic on the whole real line;
* `abs` is holomorphic on no nonempty open set, and it is defined at 0 and not
  real-analytic there.

It rejects `tan` or `log` as an entire function, `asin` real-analytic at 1, and
an analytic `abs`. -/
def AnalyticityHolds : Prop := ∀ key, (registry.label key .analyticity).Holds key

/-- For every record, at every degree, the classes of its values follow from
those of its argument as its label says. For a root of a negative argument, the
value is not real from degree 2, imaginary only at degree 2, and the argument
itself at degree 1.

It rejects real values of `log` or `sqrt` for every real argument, an imaginary
value of `rootn` for a negative argument at every degree, a real value of `sin`
for every argument, and `exp` with the classes of `abs`, 0 at 0. -/
def InferenceHolds : Prop := ∀ key, (registry.label key .inference).Holds key

/-- The four slots of the numerical evaluation:
* they hold the labels written here, record by record;
* the kernel and the binary64 entry of a record compute the function of that
  record, `Root` at the degree of the record and `PrincipalRoot` at the degree of
  the call, for the binary64 entry at real operands with real values;
* a real enclosure is required exactly of the records with the support `Real`,
  whose domain holds only reals, and every other record has a value at some
  operand that is not real;
* an eligible record has at every real of its domain a derivative along the real
  line that is a constant times an eligible record of the same operand or an
  integer power of the operand.

It rejects exchanged kernels, a kernel of `sqrt` at another degree, `asin`
without the real enclosure, and an eligible `tan`, `sqrt` or `abs`. -/
def NumericalSlots : Prop :=
  (Key.all.map fun key => [registry.label key .kernel, registry.label key .requirement,
      registry.label key .taylorModel, registry.label key .binary64]) =
    [[.kernel .sine, .requirement .noRequirement, .taylorModel .eligible, .binary64 .sine],
      [.kernel .cosine, .requirement .noRequirement, .taylorModel .eligible, .binary64 .cosine],
      [.kernel .tangent, .requirement .noRequirement, .taylorModel .notEligible,
        .binary64 .tangent],
      [.kernel .arcsine, .requirement .realEnclosure, .taylorModel .notEligible,
        .binary64 .arcsine],
      [.kernel .arccosine, .requirement .realEnclosure, .taylorModel .notEligible,
        .binary64 .arccosine],
      [.kernel .arctangent, .requirement .realEnclosure, .taylorModel .notEligible,
        .binary64 .arctangent],
      [.kernel .exponential, .requirement .noRequirement, .taylorModel .eligible,
        .binary64 .exponential],
      [.kernel .logarithm, .requirement .noRequirement, .taylorModel .eligible,
        .binary64 .logarithm],
      [.kernel .root, .requirement .noRequirement, .taylorModel .notEligible,
        .binary64 .squareRoot],
      [.kernel .root, .requirement .noRequirement, .taylorModel .notEligible,
        .binary64 .principalRoot],
      [.kernel .modulus, .requirement .noRequirement, .taylorModel .notEligible,
        .binary64 .absoluteValue]] ∧
    (∀ key, (registry.label key .kernel).Holds key ∧ (registry.label key .requirement).Holds key ∧
      (registry.label key .taylorModel).Holds key ∧ (registry.label key .binary64).Holds key) ∧
    (∀ key, registry.label key .requirement = .requirement .realEnclosure ↔
      registry.label key .support = .support .real) ∧
    ∀ key, registry.label key .taylorModel = .taylorModel .eligible →
      key.HasRuleIn (Key.all.filter fun k => registry.label k .taylorModel = .taylorModel .eligible)

/-- The identity list has the ten entries of the contract, in its order, and
each of them holds:
* an `Unconditional` entry at every operand, with both sides undefined together;
* an entry `UnderAssumption` where its condition holds, with both sides defined;
* an entry that `KeepsLeftDomain` where its left side is defined, which is
  exactly where its condition holds, while its right side is defined everywhere.

Of the entries of this list, not of the classes, it also states that an entry has
no condition exactly when it is `Unconditional`, and that an entry
`UnderAssumption` has both sides defined at every operand and fails wherever its
condition does not hold. So an entry whose left side is undefined somewhere is
not one of them. The condition of `log(exp u) = u` is the strip `-π < Im u ≤ π`, not only the real
line, and the power of a root holds for every degree `n ≥ 1` and every exponent
`k ≥ 1`. An entry names the records of the calls of its two sides, and every
record is named by at least one entry.

It rejects `exp(log u) = u` as `Unconditional` or `UnderAssumption`,
`log(exp u) = u` for every `u` or only for a real one, `√(u²) = |u|` for a
complex `u`, and an entry that names a record that is not in it. -/
def IdentitiesHold : Prop :=
  registry.identities.map (·.id) =
    [.sqrtEqRootn, .rootnOne, .absAbs, .rootPow, .sqrtSq, .logExp, .expLog, .sinAsin, .cosAcos,
      .tanAtan] ∧
    (∀ entry ∈ registry.identities, entry.Holds) ∧
    (∀ entry ∈ registry.identities,
      entry.cls = .unconditional ↔ entry.condition = .noCondition) ∧
    (∀ entry ∈ registry.identities, entry.cls = .underAssumption →
      ∀ l r, Sides entry.id l r → ∀ u,
        (l u).isSome ∧ (r u).isSome ∧ (¬entry.condition.At u → l u ≠ r u)) ∧
    ∀ key, ∃ entry ∈ registry.identities, key ∈ entry.records.take entry.count

/-- Each record has one label for each of the 39 slots. The label is `Empty`
exactly in the 11 slots of the exemption list, for every record, and in none of
the other 28.

It rejects a value in an exempt slot without a change of the list, an empty slot
outside the list, and a slot that is given twice or left out. -/
def ExemptSlotsEmpty : Prop :=
  Slot.all.length = 39 ∧ Slot.all.Nodup ∧ (∀ slot, slot ∈ Slot.all) ∧
    exemptSlots.length = 11 ∧ exemptSlots.Nodup ∧
    (∀ key slot, ((registry.items key).filter (·.slot = slot)).length = 1) ∧
    ∀ key slot, registry.label key slot = .empty slot ↔ slot ∈ exemptSlots

/-- The verified set of the registry:
* every fact in it holds;
* it has 247 facts, all different: 237 labels and the ten identities;
* the 308 cells of the filled slots are 237 verified ones, 60 whose label states
  nothing and 11 that no statement verifies, which are those of the slot
  `expansion` and no others;
* the set follows the table: in every table, not only this one, each label of a
  filled slot other than `expansion` is a fact of the verified set, and so is
  each identity. The labels that state nothing are left out, and they are
  written out here and not read from the function that computes the set:
  `NoValue` at the four points, `NoFamily`, `NoSignRule`, `SingleValued`,
  `NotEligible`, and four `NoQuarterTurns` in a record without the family
  `QuarterTurns`.

It rejects a registered fact that is false, an empty verified set, and a set
that leaves out a label that states a fact, also when a label that states nothing
takes its place and the numbers stay the same. -/
def VerifiedFacts : Prop :=
  (∀ fact ∈ registry.facts, fact.Holds) ∧ registry.facts.length = 247 ∧ registry.facts.Nodup ∧
    registry.identities.length = 10 ∧ cells.length = 308 ∧
    (∀ key slot, (key, slot) ∈ cells ↔ slot ∉ exemptSlots) ∧
    (registry.cellsOf .verified).length = 237 ∧ (registry.cellsOf .silent).length = 60 ∧
    (registry.cellsOf .unverified).length = 11 ∧
    (∀ key slot, (key, slot) ∈ registry.cellsOf .unverified ↔ slot = .expansion) ∧
    ∀ table : Table,
      (∀ key slot, slot ∉ exemptSlots → slot ≠ .expansion →
        table.label key slot ∉
          [.atZero .noValue, .atOne .noValue, .atMinusOne .noValue, .atUnit .noValue,
            .family .noFamily, .signRule .noSignRule, .principalRange .singleValued,
            .taylorModel .notEligible] →
        ¬(table.label key slot = .quarterTurns
            ⟨.noQuarterTurns, .noQuarterTurns, .noQuarterTurns, .noQuarterTurns⟩ ∧
          table.label key .family ≠ .family .quarterTurns) →
        .cell key (table.label key slot) ∈ table.facts) ∧
      ∀ entry ∈ table.identities, .identity entry ∈ table.facts

/-- 40 wrong registries, each with one changed label or entry, are rejected: the
changed fact is in the verified set of the changed table and not in that of the
registry, and what it states is false. The changed table has the label of the
registry in every other cell and, under the same names in the same order, every
other entry of the identity list. The 19 of `falseFacts` are changes that
registered mutants of the code make. Of the 21 of `otherFalseFacts`, 18 lie in
the other slots, one is a second label at `i`, and two are entries of the other
two classes. So every slot of the verified set has a false label among the 40,
and every class of identities a false entry.

It rejects a slot whose labels all hold, whatever the record; a class whose
entries all hold; the values at `i` read at 1 or -1; a verified set that loses a
changed cell, such as a quarter turn of `tan` left out; and a change of a table
that reaches a second cell or entry, or drops one. -/
def FalseFactsRejected : Prop :=
  falseFacts.length = 19 ∧ otherFalseFacts.length = 21 ∧ (falseFacts ++ otherFalseFacts).Nodup ∧
    (∀ fact ∈ falseFacts ++ otherFalseFacts,
      fact ∈ (registry.replace fact).facts ∧ fact ∉ registry.facts ∧ ¬fact.Holds) ∧
    (∀ fact ∈ falseFacts ++ otherFalseFacts,
      (∀ key slot, (registry.replace fact).label key slot = registry.label key slot ∨
        fact = .cell key ((registry.replace fact).label key slot)) ∧
      (registry.replace fact).identities.map (·.id) = registry.identities.map (·.id) ∧
      ∀ entry ∈ (registry.replace fact).identities,
        entry ∈ registry.identities ∨ fact = .identity entry) ∧
    (∀ slot, slot ∉ exemptSlots → slot ≠ .expansion →
      ∃ key label, .cell key label ∈ falseFacts ++ otherFalseFacts ∧ label.slot = slot) ∧
    ∀ cls : IdentityClass,
      ∃ entry, .identity entry ∈ falseFacts ++ otherFalseFacts ∧ entry.cls = cls

end Kalyx.Statements.Registry

end
