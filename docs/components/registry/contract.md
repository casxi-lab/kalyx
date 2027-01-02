# Function registry

This contract states the function registry of kalyx: the static record of
each of the eleven functions of function expressions, `sin`, `cos`, `tan`,
`asin`, `acos`, `atan`, `exp`, `log`, `sqrt`, `rootn` and `abs`, with the
identity fields and the 39 slots of its schema; the identity list, which
relates calls of several records or nested calls; the exemption list; and
the lookup of a name. It applies to the module `src/registry.rs`, with its
tests in `src/registry/tests.rs`. The
[architecture](../../architecture.md#function-knowledge) places the
component among the foundations and states that function knowledge lives
only in the registry. The errors belong to the
[errors and result states](../errors/contract.md).

**Status.** Implemented in `src/registry.rs`, at tier A1 (tested with a
written contract). Only six of its functions are at tier A3 (implementation
proved), under two formal targets of `verification/targets.json`: `named`,
`lookup`, `resolve` and `record` under `function-registry-lookup`, and `items`
and `identity` under `function-registry-items`. The 13
[refinement statements](#refinement-of-the-lookup-and-the-items) of these
targets, which compare the code with the specification, are proved. For a name
that the registry does not hold, what is proved of `resolve` is an equation with
the call of the private function `text`, which builds the message; that `text`
returns, and `resolve` with it, is trusted after review, not proved. The 17
[registered statements](#requirements-and-statements) about the tables of the
specification are proved as well. The
registry is a crate-internal module: it has no public interface, and the
public names of the crate root do not change. It is ported from the
registry of the earlier implementation, as [PORTING](../../../PORTING.md)
records. The call constructor of the term core reads its records and its
identity list ([terms](../terms/contract.md#the-call-constructor)), and the
[assumption system](../assumptions/contract.md) reads the property-inference
slot of its records; its first
production caller is the function-expression baseline of
release 0.2, with the derivatives and Taylor/Laurent series of function
expressions (`functions`, `fexpr`, `simplify`, `f-refine`, `ask`, `f-ask`,
`f-diff` and `f-series`), and the call constructor and assumption system, in
the same release, are not counted
as the first caller. The registry fixes all its slots at once, an exception
that the [architecture](../../architecture.md#components) lists; in release
0.3 the four numerical evaluation slots (`kernel`, `requirement`,
`taylor_model` and `binary64`) are filled for all eleven records, read by
`src/numerical/framework.rs` (`dispatch_registered`) and
`src/binary64/elementary.rs` (`evaluate` and `evaluate_root`), while
`taylor_model` carries no release 0.3 production caller and is listed as an
exception in the [architecture](../../architecture.md#components).

## Scope

- **Included.** The identity fields of the eleven records; the record
  schema of 39 slots and the value of every slot for every record; the
  meaning of each domain label as a condition; the identity list of ten
  entries; the exemption list of 11 slots; lookup by name and the entry
  that reports a name that the registry does not hold; completeness and
  consistency tests of the records across local normalization,
  differentiation, series expansion and numerical evaluation; the
  representation of the records for proof.
- **Planned.** The slots of the [exemption list](#exemption-list), each with
  its release.
- **Excluded.** Declared functions: names resolve only against the
  registry. Aliases: every record has one name.

## Interface

The module is declared as `mod registry;` in `src/lib.rs`, and its items are
`pub(crate)`:

- `FunctionId`, the identifier of a record, with the eleven variants `Sin`,
  `Cos`, `Tan`, `Asin`, `Acos`, `Atan`, `Exp`, `Log`, `Sqrt`, `Rootn` and
  `Abs` in the order of the records.
- `FunctionRecord`, the identity fields, with `id`, `name`, `length`,
  `arity` and `roles`, and `FunctionRole`, the role of an argument position,
  `Operand` or `Degree`.
- `lookup(name: &[u8]) -> Option<FunctionId>` and
  `resolve(name: &[u8], span: Option<Span>) -> Result<FunctionId>`, as
  [lookup and the entry](#lookup-and-the-entry) state.
- `record(id: FunctionId) -> FunctionRecord` and
  `items(id: FunctionId) -> FunctionItems`, which return copies of the two
  parts of a record.
- `FunctionItems`, the 39 slots, one field each, and the 35 enumerations of
  the slots, as the [record schema](#the-record-schema) states: the four
  values at points share one enumeration, and so do the two behaviours at
  infinity.
- `FunctionIdentity`, an entry of the [identity list](#identity-list), with
  `FunctionIdentityId`, `FunctionIdentityClass` and
  `FunctionIdentityCondition`, and
  `identity(id: FunctionIdentityId) -> FunctionIdentity`.

No function of the module takes a request context, and none charges work.

## Rules

### Principles

- **Static.** The registry is an immutable table of records fixed at compile
  time. There is no registration at run time and no global mutable state, so
  the meaning of a name never depends on what was registered before it.
- **One identifier per name.** Each registered name has its own record and
  its own identifier, a variant of a fieldless enumeration. The records are
  kept in the order `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `exp`,
  `log`, `sqrt`, `rootn`, `abs`. `sqrt` and `rootn` are separate records,
  and `sqrt(u)` denotes the same value as `rootn(u, 2)`, the entry
  `sqrt_eq_rootn` of the identity list.
- **Function knowledge in the registry only.** What the library knows about
  one registered function is a slot of its record; what relates calls of
  several records, or nested calls, is an entry of the identity list. No
  other module holds such knowledge of its own, as the
  [architecture](../../architecture.md#function-knowledge) states.
- **Names that the registry does not hold.** Lookup finds exactly the record
  of a registered name and nothing for every other name. No registered name
  is one of the words that the architecture reserves by position
  ([reserved names](../../architecture.md#reserved-names)): the constants
  `pi` and `i`, `undefined`, the special forms `piecewise`, `derivative` and
  `substitute`, the literal heads `root` and `croot`, the truth values, the
  condition heads `and`, `or`, `not` and `defined`, the heads of other start
  symbols, the generator `a` of a number field and the names that are never
  constants; and no registered name starts with `is_`, the prefix of the
  property predicates.
- **No declared functions.** kalyx does not support declared functions.
  There is no table of declarations to look in, and the entry reports every
  name that the registry does not hold as `Fault(Syntax)`.
- **Lookup and access are free.** Lookup compares the name with the eleven
  registered names, so its work is bounded independently of the input, and
  access from an identifier returns a copy. Neither takes a request context
  or charges work: the registry has no charge point.

### Representation

The registry is written to be proved, in the shapes that the qualification
cases `registry-records` and `registry-items` of the proof tooling
translate:

- A record is plain data, kept in two static tables in the order of the
  records: `RECORDS` holds the identity fields and `ITEMS` the slots, and the
  identity list is a third static table, `IDENTITIES`. The records and the
  entries are `Copy` structures whose fields are fieldless enumerations,
  arrays of them, byte arrays or `usize` counts. Records hold no term,
  closure, function pointer, string or request context, so the module
  depends on no term, `Context` or formatting.
- A name is a byte array of 8 bytes with a length, the name in the first
  `length` bytes followed by zero bytes, written as a zero-padded byte-string
  literal such as `*b"rootn\0\0\0"`; no name is a `&str`.
- Lookup is an index loop over the records that calls the helper `named`,
  which compares the length and then the bytes in a loop of its own. Access
  from an identifier is an exhaustive `match` that returns a copy of the
  record, of its items or of an entry.
- The tables are written out in the source; no macro generates them.
- A slot whose value depends on the degree of `rootn`, such as its cut, is a
  template that its reader instantiates at the degree of the call.
- The only string literal in the code of the module is the message of the
  error of the entry; the reason of the lint expectation of the module is
  an argument of an attribute, outside every function.

### Identity fields

| Field | Content | Code |
| --- | --- | --- |
| Identifier | A variant of the fieldless enumeration `FunctionId`, named like the record | `id` |
| Name | An ASCII letter, followed by ASCII letters, digits and `_`, so that the lexer reads it as one name; at most 8 bytes; unique, and none of the reserved words of [principles](#principles) | `name`, zero-padded, and `length` |
| Aliases | None: every record has one name | — |
| Arity | The fixed number of arguments: 2 for `rootn`, 1 for every other record | `arity` |
| Argument roles | `Operand`, a complex argument, at the first position of every record; `Degree`, the degree $n$ of `rootn`, at its second position: an ordinary value argument, like the operand, and the call is defined only where its value is a positive integer, as the domain label `PositiveDegree` states. The positions from the arity on are unused and hold `Operand` | `roles` |

The call constructor of the term core makes the checks of a call that read
the arity and the roles, a wrong number of arguments as `Syntax` before any
domain and the degree by the class of its value
([the call constructor](../terms/contract.md#the-call-constructor)).

### The record schema

The schema has 39 slots in seven groups. Each slot is one field of
`FunctionItems`, of a fieldless enumeration, or for the quarter-turn table an
array of four of them; the four values at points share one enumeration,
`FunctionPointValue`, and the two behaviours at infinity share
`FunctionAtInfinity`, and every other slot has its own. Every slot
enumeration has the variant `Empty`, which only the 11 slots of the
[exemption list](#exemption-list) hold; every other slot is filled for all
eleven records. A value that states that nothing applies, such as `NoValue`,
`NoCut`, `SingleValued` or `NoPoles`, or a region whose holomorphic part is
empty, is an ordinary value of its slot.

| # | Group | Slot | Field | Records filled |
| --- | --- | --- | --- | --- |
| 1 | Node, domain and branch cuts | Domain label | `domain` | 11 |
| 2 | Node, domain and branch cuts | Support | `support` | 11 |
| 3 | Node, domain and branch cuts | Cut and its sharp part | `cut` | 11 |
| 4 | Node, domain and branch cuts | Closed side of the cut | `closed_side` | 11 |
| 5 | Node, domain and branch cuts | Value on the cut | `cut_value` | 11 |
| 6 | Node, domain and branch cuts | Principal range | `principal_range` | 11 |
| 7 | Special values and symmetries | Value at 0 | `at_zero` | 11 |
| 8 | Special values and symmetries | Value at 1 | `at_one` | 11 |
| 9 | Special values and symmetries | Value at $-1$ | `at_minus_one` | 11 |
| 10 | Special values and symmetries | Value at $i$ | `at_unit` | 11 |
| 11 | Special values and symmetries | Value family | `family` | 11 |
| 12 | Special values and symmetries | Quarter-turn table | `quarter_turns` | 11 |
| 13 | Special values and symmetries | Undefined points | `undefined_points` | 11 |
| 14 | Special values and symmetries | Period | `period` | 11 |
| 15 | Special values and symmetries | Parity | `parity` | 11 |
| 16 | Special values and symmetries | Sign rules | `sign_rule` | 11 |
| 17 | Special values and symmetries | Conjugate symmetry | `conjugation` | 11 |
| 18 | Special values and symmetries | Zeros and poles | `zeros_and_poles` | 11 |
| 19 | Derivatives | Derivative formula | `derivative` | 11 |
| 20 | Derivatives | Regions | `region` | 11 |
| 21 | Series | Regular-point method, with its validity condition | `expansion` | 11 |
| 22 | Series | Expansion at a pole | `pole_expansion` | 11 |
| 23 | Series | Expansion at a branch point | `branch_expansion` | exempt |
| 24 | Series | Behaviour as the operand tends to $+\infty$ | `at_plus_infinity` | exempt |
| 25 | Series | Behaviour as the operand tends to $-\infty$ | `at_minus_infinity` | exempt |
| 26 | Numerical evaluation | Enclosure kernel | `kernel` | 11 |
| 27 | Numerical evaluation | Argument requirement | `requirement` | 11 |
| 28 | Numerical evaluation | Taylor-model eligibility | `taylor_model` | 11 |
| 29 | Numerical evaluation | binary64 entry | `binary64` | 11 |
| 30 | Connection rules | Antiderivatives | `antiderivative` | exempt |
| 31 | Connection rules | Integration results | `integration_result` | exempt |
| 32 | Connection rules | Derivative-closed family | `derivative_family` | exempt |
| 33 | Connection rules | Summation | `summation` | exempt |
| 34 | Connection rules | Equation inversion | `inversion` | exempt |
| 35 | Connection rules | Limit rules | `limit_rule` | exempt |
| 36 | Other fields | Output names | `output_name` | exempt |
| 37 | Other fields | Dimensions and angles | `dimensions` | exempt |
| 38 | Other fields | Analyticity | `analyticity` | 11 |
| 39 | Other fields | Property inference | `inference` | 11 |

So 28 slots are filled for all eleven records, and 11 are exempt. The sources
that a record relies on are not a slot: they are the DLMF sections of the
[normative source](#normative-source).

### Node, domain and branch cuts

| Record | Domain label | Support | Cut | Closed side | Value on the cut | Principal range |
| --- | --- | --- | --- | --- | --- | --- |
| `sin` | `Total` | `Complex` | `NoCut` | `NoCut` | `NoCut` | `SingleValued` |
| `cos` | `Total` | `Complex` | `NoCut` | `NoCut` | `NoCut` | `SingleValued` |
| `tan` | `CosineNonzero` | `Complex` | `NoCut` | `NoCut` | `NoCut` | `SingleValued` |
| `asin` | `RealUnitInterval` | `Real` | `NoCut` | `NoCut` | `NoCut` | `ClosedHalfPi` |
| `acos` | `RealUnitInterval` | `Real` | `NoCut` | `NoCut` | `NoCut` | `ZeroToPi` |
| `atan` | `Real` | `Real` | `NoCut` | `NoCut` | `NoCut` | `OpenHalfPi` |
| `exp` | `Total` | `Complex` | `NoCut` | `NoCut` | `NoCut` | `SingleValued` |
| `log` | `Nonzero` | `Complex` | `Logarithm` | `Above` | `Logarithm` | `LogarithmStrip` |
| `sqrt` | `Total` | `Complex` | `Root` | `Above` | `Root` | `RootArgument` |
| `rootn` | `PositiveDegree` | `Complex` | `RootFromDegreeTwo` | `Above` | `Root` | `RootArgument` |
| `abs` | `Total` | `Complex` | `NoCut` | `NoCut` | `NoCut` | `SingleValued` |

The domain labels are fieldless; each stands for a condition on the operand
$u$ and the degree $n$ under which the record has a value, exactly: the
record is defined if and only if the condition holds. The conditions are
written in the notation of the [conditions](../../architecture.md#conditions)
of function values, with comparisons and
the predicates `is_real` and `is_integer` of the properties real and integer
of the [assumption system](../assumptions/contract.md):

| Label | Condition | Records |
| --- | --- | --- |
| `Total` | `true` | `sin`, `cos`, `exp`, `sqrt`, `abs` |
| `CosineNonzero` | `cos(u) != 0` | `tan` |
| `RealUnitInterval` | `and(is_real(u), u >= -1, u <= 1)` | `asin`, `acos` |
| `Real` | `is_real(u)` | `atan` |
| `Nonzero` | `u != 0` | `log` |
| `PositiveDegree` | `and(is_integer(n), n >= 1)` | `rootn` |

When the builder of function values builds a call of `tan`, `asin`, `acos`,
`atan`, `log` or `rootn`, it adds the condition of its label to
the condition of the value
([domains of calls](../../architecture.md#domains-of-calls)).

The other slots of the group:

- **Support.** `Complex`: complex arguments, with a value at every operand
  that is not real. `Real`: real arguments only, with real values, so the
  record is continuous only along real paths.
- **Cut and its sharp part.** The cut is the closure of its sharp part, the
  points of the domain where the record is not continuous within its
  domain, so both are unique; a point outside the domain, such as a pole of
  `tan` or a non-real argument of `asin`, `acos` or `atan`, is never a jump.
  `NoCut`: no cut. `Logarithm`: the nonpositive real axis
  $(-\infty, 0]$, with jumps on $(-\infty, 0)$; the branch point 0 is
  outside the domain and in the closure of the jumps. `Root`: the same set
  and jumps, and the record is defined and continuous at the branch point 0,
  where its value and its limits from both sides are 0.
  `RootFromDegreeTwo`: `Root` for a degree of at least 2, and no cut for
  degree 1. `asin`, `acos` and `atan` are real only, so their complex cuts
  lie outside their domain.
- **Closed side.** The side from which the record takes its value on its
  cut, the side reached when circling the branch point counterclockwise.
  `Above`: from above, the closed upper half-plane, the side of a cut along
  the negative real axis; at a jump the limit from below exists and is
  another number. `NoCut`: no cut, so no side.
- **Value on the cut.** The limit from the closed side at a jump $u$ of the
  cut. `Logarithm`: $\ln \lvert u \rvert + \pi i$ at a negative real $u$, so
  $\log(-1) = \pi i$. `Root`: $\lvert u \rvert^{1/n} e^{i \pi / n}$ at a
  negative real $u$, for the degree $n$ of the call, which is 2 for `sqrt`, so
  $\sqrt{u} = i \sqrt{\lvert u \rvert}$ there. `NoCut`: no value on a cut.
- The closed side and the value on the cut apply on the cut that the cut
  slot gives at the degree of the call, so not for `rootn` of degree 1.
- **Principal range.** The set of all values of the principal branch: the
  value at $u$ is the one point of the set that the inverted function, such
  as $\sin$ for `asin` or the $n$-th power for a root, takes to $u$.
  `SingleValued`: the record has no branch to choose. `ClosedHalfPi`:
  $[-\pi/2, \pi/2]$. `ZeroToPi`: $[0, \pi]$. `OpenHalfPi`:
  $(-\pi/2, \pi/2)$. `LogarithmStrip`: the values $w$ with
  $-\pi \lt \mathrm{Im}\, w \le \pi$. `RootArgument`: 0 at 0, and otherwise
  the values whose argument lies in $(-\pi/n, \pi/n]$, for the degree $n$ of
  the call, which is 2 for `sqrt`.

### Special values and symmetries

| Record | At 0 | At 1 | At $-1$ | At $i$ | Value family | Quarter turns 0 to 3 |
| --- | --- | --- | --- | --- | --- | --- |
| `sin` | `Zero` | `NoValue` | `NoValue` | `NoValue` | `QuarterTurns` | `Zero`, `One`, `Zero`, `MinusOne` |
| `cos` | `One` | `NoValue` | `NoValue` | `NoValue` | `QuarterTurns` | `One`, `Zero`, `MinusOne`, `Zero` |
| `tan` | `Zero` | `NoValue` | `NoValue` | `NoValue` | `QuarterTurns` | `Zero`, `Undefined`, `Zero`, `Undefined` |
| `asin` | `ZeroPi` | `HalfPi` | `MinusHalfPi` | `NoValue` | `NoFamily` | `NoQuarterTurns` |
| `acos` | `HalfPi` | `ZeroPi` | `Pi` | `NoValue` | `NoFamily` | `NoQuarterTurns` |
| `atan` | `ZeroPi` | `QuarterPi` | `MinusQuarterPi` | `NoValue` | `NoFamily` | `NoQuarterTurns` |
| `exp` | `One` | `NoValue` | `NoValue` | `NoValue` | `NoFamily` | `NoQuarterTurns` |
| `log` | `NoValue` | `Zero` | `NoValue` | `NoValue` | `NoFamily` | `NoQuarterTurns` |
| `sqrt` | `Argument` | `Argument` | `NoValue` | `NoValue` | `PrincipalRoots` | `NoQuarterTurns` |
| `rootn` | `Argument` | `Argument` | `NoValue` | `NoValue` | `PrincipalRoots` | `NoQuarterTurns` |
| `abs` | `NoValue` | `NoValue` | `NoValue` | `One` | `Modulus` | `NoQuarterTurns` |

| Record | Undefined points | Period | Parity | Sign rules | Conjugate symmetry | Zeros and poles |
| --- | --- | --- | --- | --- | --- | --- |
| `sin` | `NoPoints` | `TwoPi` | `Odd` | `NoSignRule` | `OnDomain` | `MultiplesOfPi` |
| `cos` | `NoPoints` | `TwoPi` | `Even` | `NoSignRule` | `OnDomain` | `OddHalfPiMultiples` |
| `tan` | `OddHalfPiMultiples` | `Pi` | `Odd` | `NoSignRule` | `OnDomain` | `TangentZerosAndPoles` |
| `asin` | `BeyondOneOrImaginary` | `NoPeriod` | `Odd` | `NoSignRule` | `OnDomain` | `ZeroAtOrigin` |
| `acos` | `BeyondOneOrImaginary` | `NoPeriod` | `Reflection` | `NoSignRule` | `OnDomain` | `ZeroAtOne` |
| `atan` | `ImaginaryMultiples` | `NoPeriod` | `Odd` | `NoSignRule` | `OnDomain` | `ZeroAtOrigin` |
| `exp` | `NoPoints` | `TwoPiI` | `NoParity` | `NoSignRule` | `OnDomain` | `NoZeros` |
| `log` | `Zero` | `NoPeriod` | `NoParity` | `NoSignRule` | `OffCut` | `ZeroAtOne` |
| `sqrt` | `NoPoints` | `NoPeriod` | `NoParity` | `NoSignRule` | `OffCut` | `ZeroAtOrigin` |
| `rootn` | `ExcludedDegrees` | `NoPeriod` | `NoParity` | `NoSignRule` | `OffCut` | `ZeroAtOrigin` |
| `abs` | `NoPoints` | `NoPeriod` | `Even` | `Modulus` | `OnDomain` | `ZeroAtOrigin` |

- **Values at 0, 1, $-1$ and $i$.** The value of the record at an exact
  argument inside its domain, with the form in which it is built. `NoValue`:
  no registered value. `Zero` and `One`: the integers 0 and 1. `Argument`:
  the argument itself, which the roots return at their fixed points 0 and 1,
  for every degree. `ZeroPi`, `HalfPi`, `MinusHalfPi`, `Pi`, `QuarterPi` and
  `MinusQuarterPi`: $0 \pi$, $\pi/2$, $-\pi/2$, $\pi$, $\pi/4$ and
  $-\pi/4$, each the product of a rational and $\pi$, as the inverse
  trigonometric functions write every value, 0 as $0 \pi$. So the
  registered values are $\sin 0 = \tan 0 = 0$, $\cos 0 = \exp 0 = 1$,
  $\log 1 = 0$, $\sqrt{0} = 0$, $\sqrt{1} = 1$, $\mathrm{rootn}(0, n) = 0$,
  $\mathrm{rootn}(1, n) = 1$, `asin`, `acos` and `atan` at $-1$, 0 and 1,
  and $\lvert i \rvert = 1$. Values that DLMF tabulates elsewhere, such as
  $\sin(\pi/6) = 1/2$ or $\log(-1) = \pi i$, are not registered values.
- **Value family.** `NoFamily`: no family. `QuarterTurns`: the rational
  multiples $q \pi$ with an integer $2q$, whose value at the quarter turn
  $k = 2q \bmod 4$, the remainder from 0 to 3 for a negative $q$ too, is
  entry $k$ of the quarter-turn table. `PrincipalRoots`: the principal roots
  of rationals; degree 1 is the identity, and a rational root has its exact
  principal value: the root of $q$ is the rational $s$ exactly when
  $s^n = q$ and, from degree 2, $s \ge 0$. `Modulus`: $\lvert q \rvert$,
  $\lvert c \pi \rvert = \lvert c \rvert \pi$ and
  $\lvert c i \rvert = \lvert c \rvert$ for rationals $q$ and $c$.
- **Quarter-turn table.** The values at $k \pi/2$ for $k = 0, 1, 2, 3$:
  `Zero`, `One` and `MinusOne`, the integers, and `Undefined`, outside the
  domain. A record without the family `QuarterTurns` holds `NoQuarterTurns`
  at each of the four positions.
- **Undefined points.** The exact arguments outside the domain that the call
  constructor rejects with `OutsideDomain`; they are domain
  facts, never values, and need not be all points outside the domain.
  `NoPoints`: none, and the record has a value at every argument.
  `OddHalfPiMultiples`: $q \pi$ with $2q$ an odd integer.
  `BeyondOneOrImaginary`: a rational $q$ with $\lvert q \rvert \gt 1$, and
  $c i$ with a rational $c \ne 0$. `ImaginaryMultiples`: $c i$ with a rational
  $c \ne 0$. `Zero`: 0. `ExcludedDegrees`: a degree that is 0, a negative
  integer, a rational that is not an integer, or a constant: $\pi$, $i$, or a
  real or complex
  [algebraic constant](../../architecture.md#algebraic-numbers-as-terms).
- **Period.** The registered period generates all periods of the record,
  which are its integer multiples and no others: `TwoPi` ($2 \pi$), `Pi`
  ($\pi$) and `TwoPiI` ($2 \pi i$). `NoPeriod`: no period but 0.
- **Parity.** A record has a parity only when it has it at every degree.
  `NoParity`: no parity and no reflection formula, so no formula
  $f(-u) = s f(u) + c$ with any numbers $s$ and $c$; `rootn` has none,
  although it is odd at degree 1. `Odd`: $f(-u) = -f(u)$. `Even`:
  $f(-u) = f(u)$. `Reflection`: $f(-u) = \pi - f(u)$, the reflection formula
  $\arccos(-u) = \pi - \arccos u$.
- **Sign rules.** `NoSignRule`: none. `Modulus`: $\lvert u \rvert = u$ for a
  proved nonnegative $u$, and $\lvert u \rvert = -u$ for a proved
  nonpositive $u$.
- **Conjugate symmetry.** Where $f(\bar u) = \overline{f(u)}$ holds.
  `OnDomain`: at every argument of the domain, trivially for the real-only
  `asin`, `acos` and `atan`. `OffCut`: at every argument of the domain off
  the cut that the cut slot gives at the degree of the call; on the cut the
  value is that from the closed side, and its conjugate that from the other
  side, so the symmetry fails at every jump.
- **Zeros and poles.** `MultiplesOfPi`: the zeros $k \pi$ for the integers
  $k$, and no pole. `OddHalfPiMultiples`: the zeros $q \pi$ with $2q$ an odd
  integer, and no pole. `TangentZerosAndPoles`: the zeros $k \pi$ and the
  simple poles $q \pi$ with $2q$ an odd integer, outside the domain.
  `ZeroAtOrigin` and `ZeroAtOne`: the one zero 0 or 1, and no pole.
  `NoZeros`: no zero and no pole. A pole is a point at which the modulus of
  the record tends to infinity and which has a punctured neighbourhood where
  the record is holomorphic, so the branch point 0 of `log` and the roots is
  not a pole.

### Derivatives

| Record | Formula | Regions |
| --- | --- | --- |
| `sin` | `Cosine` | `Domain` |
| `cos` | `NegativeSine` | `Domain` |
| `tan` | `InverseCosineSquared` | `Domain` |
| `asin` | `Arcsine` | `RealOpenUnitInterval` |
| `acos` | `Arccosine` | `RealOpenUnitInterval` |
| `atan` | `Arctangent` | `RealLine` |
| `exp` | `Itself` | `Domain` |
| `log` | `Reciprocal` | `OffCutOrRealDomain` |
| `sqrt` | `RootPower` | `OffCutOrRealNonzero` |
| `rootn` | `RootPower` | `OffCutOrRealNonzero` |
| `abs` | `Sign` | `RealNonzero` |

- **Formula.** The derivative with respect to the operand $u$, as a template
  in $u$ and in the call itself, which differentiation multiplies by the
  derivative of $u$, the chain rule. `Cosine`: $\cos u$. `NegativeSine`:
  $-\sin u$. `InverseCosineSquared`: $\cos(u)^{-2}$. `Arcsine`:
  $1/\sqrt{1 - u^2}$. `Arccosine`: $-1/\sqrt{1 - u^2}$, both with the
  principal square root. `Arctangent`: $1/(1 + u^2)$. `Itself`: the call
  itself. `Reciprocal`: $u^{-1}$. `RootPower`:
  $(1/n) (\mathrm{rootn}(u, n)^{n - 1})^{-1}$ for the degree $n$ of the call,
  2 for `sqrt`, and 1 for degree 1. `Sign`: 1 for $u \gt 0$ and $-1$ for
  $u \lt 0$, built as the case split on the two half-lines of its region,
  which keeps the derivative formal at 0. The derivative with respect to the
  degree of `rootn` does not apply: a degree takes only natural values.
- **Regions.** One slot gives both regions where the formula holds: the
  holomorphic region and the region on real paths, along which the variable
  and the operand are proved real; elsewhere, at cuts, cusps and the edges
  of a region, the derivative stays formal. Outside the two regions the
  record is not differentiable: the holomorphic region is the set of all
  points where it has a complex derivative, and at a real point outside both
  it has no derivative along the real line. `Domain`: the whole domain on
  every path. `OffCutOrRealDomain`, for a record with a cut: off the cut on
  every path, and along real paths on the whole domain.
  `OffCutOrRealNonzero`, for a record with a cut and with a value at the
  branch point 0: off the cut on every path, and along real paths at the
  nonzero operands, since the record is not differentiable at the branch
  point 0; at degree 1 there is no cut, and the holomorphic region is the
  whole plane, 0 included. `RealOpenUnitInterval`, `RealLine` and
  `RealNonzero`: along real paths only, on $(-1, 1)$, on the real line and at
  the nonzero operands; the holomorphic region of these is the empty set, a
  value of the slot. `RealNonzero` adds no condition of its own, since the
  case split of `Sign` leaves 0 out, so it is the region of the formula `Sign`
  and of no other.

### Series

| Record | Regular-point method | Expansion at a pole |
| --- | --- | --- |
| `sin` | `SineRecurrence` | `NoPoles` |
| `cos` | `CosineRecurrence` | `NoPoles` |
| `tan` | `TangentQuotient` | `TangentQuotient` |
| `asin` | `ArcsineIntegral` | `NoPoles` |
| `acos` | `ArccosineIntegral` | `NoPoles` |
| `atan` | `ArctangentIntegral` | `NoPoles` |
| `exp` | `ExponentialRecurrence` | `NoPoles` |
| `log` | `LogarithmIntegral` | `NoPoles` |
| `sqrt` | `RootComposition` | `NoPoles` |
| `rootn` | `RootComposition` | `NoPoles` |
| `abs` | `ModulusSign` | `NoPoles` |

- **Regular-point method.** How the truncated power series of a call is
  computed from the series of its operand at a regular point, one whose
  constant term $u_0$ is in the domain of the call and, for a record with a
  cut, off the cut. Every method needs that condition, and `ArcsineIntegral`,
  `ArccosineIntegral`, `ArctangentIntegral` and `ModulusSign` need more, which
  their sentences state: `asin` has no series at 1 and `abs` none at 0,
  although both are points of the domain. `ExponentialRecurrence`: the
  recurrence $n f_n = \sum_k k u_k f_{n-k}$ of $f' = u' f$. `SineRecurrence`
  and `CosineRecurrence`: the coupled recurrences of $s' = u' c$ and
  $c' = -u' s$, giving $s$ or $c$. `LogarithmIntegral`: the value at $u_0$
  plus the integral of $u'/u$. `TangentQuotient`: the quotient of the sine and
  the cosine series. `RootComposition`: $\exp(\log(u)/n)$ for the degree $n$
  of the call, and at degree 1, where there is no cut, the series of $u$
  itself, also for $u_0 = 0$. `ArcsineIntegral`: the value at $u_0$ plus the
  formal termwise integral of $u' / \sqrt{1 - u^2}$, along real paths with
  $u_0 \in (-1, 1)$. `ArccosineIntegral`: the value at $u_0$ plus the formal
  termwise integral of $-u' / \sqrt{1 - u^2}$, along real paths with
  $u_0 \in (-1, 1)$. `ArctangentIntegral`: the value at $u_0$ plus the formal
  termwise integral of $u' / (1 + u^2)$, along real paths with real $u_0$.
  `ModulusSign`: the series of $u$ for a constant term proved positive, and of
  $-u$ for one proved negative, along real paths.
- **Expansion at a pole.** `TangentQuotient`: the Laurent series of `tan` at
  a constant term where the cosine vanishes, the quotient of the sine and
  the cosine series, for an operand that is not constant, since the cosine
  series of a constant one is 0. `NoPoles`: the record has no pole.
- The expansion at a branch point and the behaviour at $+\infty$ and
  $-\infty$ are in the [exemption list](#exemption-list).

### Numerical evaluation

| Record | Enclosure kernel | Argument requirement | Taylor-model eligibility | binary64 entry |
| --- | --- | --- | --- | --- |
| `sin` | `Sine` | `NoRequirement` | `Eligible` | `Sine` |
| `cos` | `Cosine` | `NoRequirement` | `Eligible` | `Cosine` |
| `tan` | `Tangent` | `NoRequirement` | `NotEligible` | `Tangent` |
| `asin` | `Arcsine` | `RealEnclosure` | `NotEligible` | `Arcsine` |
| `acos` | `Arccosine` | `RealEnclosure` | `NotEligible` | `Arccosine` |
| `atan` | `Arctangent` | `RealEnclosure` | `NotEligible` | `Arctangent` |
| `exp` | `Exponential` | `NoRequirement` | `Eligible` | `Exponential` |
| `log` | `Logarithm` | `NoRequirement` | `Eligible` | `Logarithm` |
| `sqrt` | `Root` | `NoRequirement` | `NotEligible` | `SquareRoot` |
| `rootn` | `Root` | `NoRequirement` | `NotEligible` | `PrincipalRoot` |
| `abs` | `Modulus` | `NoRequirement` | `NotEligible` | `AbsoluteValue` |

- **Enclosure kernel (`FunctionKernel`).** The certified enclosure kernel run
  on the operand enclosure at the working precision. `Sine`, `Cosine`,
  `Tangent`, `Exponential`, `Logarithm`, `Root` (with degree 2 for `sqrt` and
  the call degree for `rootn`), and `Modulus` run on complex rectangles;
  `Arcsine`, `Arccosine`, and `Arctangent` run on the real part of the
  enclosure and wrap their real enclosure result in a complex ball. Numerical
  dispatch lives in `src/numerical/framework.rs` (`dispatch_registered`),
  outside the provable-subset module list of `numerical` and outside the
  frozen exact-path modules; it reads `kernel` and `requirement` through
  `registry::items`, routes all eleven functions exclusively to the certified
  elementary enclosure kernels in `src/numerical/elementary.rs`, and returns
  `NumericResult<ComplexBall>` with `Guarantee::Certified` (never `binary64`
  or `f64`).
- **Argument requirement (`FunctionRequirement`).** The precondition checked
  on the operand enclosure before the kernel runs. `NoRequirement`: no
  precondition beyond the kernel's own domain check. `RealEnclosure`: requires
  a real enclosure whose imaginary part is the singleton 0 (`asin`, `acos`,
  `atan`); an imaginary part that excludes 0 fails at zero work with
  `Fault(OutsideDomain)`, and any non-singleton imaginary part containing 0
  settles at zero work to `NumericStatus::IndeterminateDomain`
  (`MathState::Undecided`) without invoking the kernel.
- **Taylor-model eligibility (`FunctionTaylorModel`).** `Eligible` for `sin`,
  `cos`, `exp`, and `log` (4 of 11 records), and `NotEligible` for `tan`,
  `asin`, `acos`, `atan`, `sqrt`, `rootn`, and `abs` (7 of 11 records). An
  eligible record has a derivative formula valid on its whole real domain,
  and the formula names only eligible records of the same operand, the call
  itself, or an integer power of the operand; a power of another call, such
  as $\cos(u)^{-2}$ for `tan`, does not count. In this table the formula of
  each eligible record is a constant times one of these. This slot is a pure
  static fieldless enumeration carrying no Taylor-model algorithm; it has no
  release 0.3 production caller and is listed as a stage-gate exception in
  [architecture](../../architecture.md#components), with release 0.6
  numerical quadrature (`nquad`) as its first production caller.
- **binary64 entry (`FunctionBinary64`).** All 11 of 11 records have a
  reproducible binary64 scalar entry (`Sine`, `Cosine`, `Tangent`, `Arcsine`,
  `Arccosine`, `Arctangent`, `Exponential`, `Logarithm`, `SquareRoot`,
  `PrincipalRoot`, and `AbsoluteValue`), read by `src/binary64/elementary.rs`
  (`evaluate` and `evaluate_root`) via `registry::lookup` and
  `registry::items` outside `src/registry.rs` so the exact-path module stays
  isolated from `binary64`. The label speaks only of real operands with a
  real value: there it names the function of the record, `PrincipalRoot` at
  the degree of the call.

### Connection rules

Every slot of connection rules is in the [exemption list](#exemption-list):
the antiderivatives, the integration results, the derivative-closed family,
the summation, the equation inversion and the limit rules.

### Other fields

| Record | Analyticity | Property inference |
| --- | --- | --- |
| `sin` | `Entire` | `RealOnReals` |
| `cos` | `Entire` | `RealOnReals` |
| `tan` | `Meromorphic` | `RealOnReals` |
| `asin` | `RealAnalyticOnOpenUnitInterval` | `RealValued` |
| `acos` | `RealAnalyticOnOpenUnitInterval` | `RealValued` |
| `atan` | `RealAnalyticOnReals` | `RealValued` |
| `exp` | `Entire` | `Exponential` |
| `log` | `OffCut` | `Logarithm` |
| `sqrt` | `OffCut` | `Root` |
| `rootn` | `OffCut` | `Root` |
| `abs` | `NotAnalytic` | `Modulus` |

- **Analyticity.** Where the record is analytic, and whether it is real on the
  real axis. `Entire`: holomorphic on the whole plane, and real on the real
  axis. `Meromorphic`: holomorphic on its domain, with a pole at every point
  outside it, and real on the reals of its domain.
  `RealAnalyticOnOpenUnitInterval`: real-analytic on $(-1, 1)$, and not at the
  ends of its domain, where no convergent real power series gives the values,
  not even on the side of the domain alone. `RealAnalyticOnReals`:
  real-analytic on the real line. These two have no complex domain. `OffCut`:
  holomorphic on its domain off the cut that the cut slot gives at the degree
  of the call, so on the whole plane for `rootn` of degree 1, and real on the
  positive reals. `NotAnalytic`: holomorphic on no nonempty open set, and not
  real-analytic at 0.
- **Property inference.** The classes of the values of a call from the
  classes of its argument. `RealValued`: real on the whole domain.
  `RealOnReals`: real for a real argument. `Modulus`: 0 for a zero argument,
  positive for a nonzero argument and nonnegative for every argument.
  `Exponential`: positive for a real argument and nonzero for every
  argument. `Logarithm`: real for a positive argument. `Root`: for a
  negative argument, not real from degree 2, imaginary only at degree 2, and
  the argument itself at degree 1; positive for a positive argument,
  nonnegative for a nonnegative argument and nonzero for a nonzero argument.
- The output names and the dimensions and angles are in the
  [exemption list](#exemption-list).

### Identity list

Knowledge that relates calls of several records, or nested calls, is kept
in the identity list `IDENTITIES`, not in a record. Each entry has an
identifier `FunctionIdentityId`, named like the entry, the records that it
names, its class and its condition. Its two sides are those that the table
states. The classes are:

- `Unconditional`: both sides have the same domain, and the entry needs no
  assumption, so the call constructor or the term core may apply it
  ([rules of the call constructor](../../architecture.md#rules-of-the-call-constructor)).
- `UnderAssumption`: the entry holds where its condition, an assumption
  about the operand, holds.
- `KeepsLeftDomain`: the left side is defined exactly where its condition
  holds, and the right side everywhere, so the entry keeps the domain of
  its left side as a condition.

| Entry | Statement | Class | Condition | Records |
| --- | --- | --- | --- | --- |
| `sqrt_eq_rootn` | $\mathrm{rootn}(u, 2) = \sqrt{u}$, for the literal degree 2 | `Unconditional` | `NoCondition` | `sqrt`, `rootn` |
| `rootn_one` | $\mathrm{rootn}(u, 1) = u$, for the literal degree 1 | `Unconditional` | `NoCondition` | `rootn` |
| `abs_abs` | $\lvert \lvert u \rvert \rvert = \lvert u \rvert$ | `Unconditional` | `NoCondition` | `abs` |
| `root_pow` | $\mathrm{rootn}(u, n)^k = u^{\lfloor k/n \rfloor} \mathrm{rootn}(u, n)^{k \bmod n}$ for a literal degree $n$ and every integer $k \ge 1$, with `sqrt` as the root of degree 2 | `Unconditional` | `NoCondition` | `sqrt`, `rootn` |
| `sqrt_sq` | $\sqrt{u^2} = \lvert u \rvert$ | `UnderAssumption` | `Real`: a real $u$ | `sqrt`, `abs` |
| `log_exp` | $\log(\exp u) = u$ | `UnderAssumption` | `PrincipalStrip`: $-\pi \lt \mathrm{Im}\, u \le \pi$ | `log`, `exp` |
| `exp_log` | $\exp(\log u) = u$ | `KeepsLeftDomain` | `Nonzero`: $u \ne 0$ | `exp`, `log` |
| `sin_asin` | $\sin(\arcsin u) = u$ | `KeepsLeftDomain` | `RealUnitInterval`: a real $u$ with $-1 \le u \le 1$ | `sin`, `asin` |
| `cos_acos` | $\cos(\arccos u) = u$ | `KeepsLeftDomain` | `RealUnitInterval`: a real $u$ with $-1 \le u \le 1$ | `cos`, `acos` |
| `tan_atan` | $\tan(\arctan u) = u$ | `KeepsLeftDomain` | `Real`: a real $u$ | `tan`, `atan` |

Every record is named by at least one entry. An entry names its records in
the first `count` positions of `records`, and the positions from `count` on
repeat the first record. The two `UnderAssumption` entries of the table have
both sides defined at every operand, and their sides differ wherever the
condition does not hold. In `root_pow` the power $0^0$ is 1, as in the
[powers](../terms/contract.md#powers) of the term core. The merge of
exponentials, $\exp a \exp b = \exp(a + b)$, and the inverse compositions in
the other direction, such as $\arcsin(\sin u) = u$, are not entries.

### Exemption list

The 11 slots of the list hold `Empty` for every record. Each is listed with
the release that is planned to fill it; a change of the list is reviewed
like a change of the meaning of the records.

| Group | Slot | Release | Planned with |
| --- | --- | --- | --- |
| Connection rules | Antiderivatives | 0.5 | indefinite integration |
| Connection rules | Integration results | 0.5 | indefinite and definite integration |
| Connection rules | Derivative-closed family | 0.5 | indefinite integration |
| Connection rules | Summation | 0.5 | sums and products |
| Connection rules | Equation inversion | 0.5 | transcendental equations |
| Connection rules | Limit rules | 0.5 | limits |
| Behaviour at infinity and at branch points | Expansion at a branch point | 0.5 | series beyond Taylor and Laurent |
| Behaviour at infinity and at branch points | Behaviour as the operand tends to $+\infty$ | 0.5 | series beyond Taylor and Laurent |
| Behaviour at infinity and at branch points | Behaviour as the operand tends to $-\infty$ | 0.5 | series beyond Taylor and Laurent |
| Output names, dimensions and angles | Output names | 0.7 | structured output |
| Output names, dimensions and angles | Dimensions and angles | 0.7 | quantity arithmetic and the settings context |

The list has these three groups only. Every other slot is filled for all
eleven records.

### Lookup and the entry

- **Lookup.** `lookup(name)` is a total function on byte slices: it returns
  the identifier of the record whose `length` equals the length of `name`
  and whose first `length` name bytes equal it, and `None` for every other
  slice, such as the empty name, a name longer than 8 bytes, a name that
  differs in case, or one that ends in zero bytes, such as `sin\0`, since
  the padding is not part of a name.
- **The entry.** `resolve(name, span)` returns the identifier that `lookup`
  gives, and for a name that the registry does not hold fails with
  `Fault(Syntax)` and the span `span` that its caller gives, such as the
  span of the name in the input. It looks in no other table.
- **No charges.** Neither takes a request context, and their work is
  bounded by the eleven records and the capacity of 8 bytes of a name.
  Access by identifier, `record`, `items` and `identity`, is an exhaustive
  `match` that returns a copy. None of them charges work: the registry has
  no charge point.

## Normative source

The normative source of definitions, notation, principal branches, branch
cuts and special values is the NIST Digital Library of Mathematical
Functions, Release 1.2.8 of 2026-09-15 (see [references](#references)). A
record follows DLMF except where a deviation is listed below.

| Record | DLMF sections |
| --- | --- |
| `sin`, `cos`, `tan` | 4.14 (definitions and periods), 4.16 (elementary properties), 4.17 (special values), 4.19 (Maclaurin series), 4.20 (derivatives), 4.21 (identities) |
| `asin`, `acos`, `atan` | 4.23(ii) (principal values), 4.23(iii) (reflection formulas), 4.23(vii) (special values), 4.24(i) (power series), 4.24(ii) (derivatives) |
| `exp` | 4.2(iii) (definition, series and period), 4.4(ii) (special values), 4.7(ii) (derivatives) |
| `log` | 4.2(i) (principal value and cut), 4.4(i) (special values), 4.6(i) (power series), 4.7(i) (derivatives), 4.8(i) (identities) |
| `sqrt`, `rootn` | 4.2(iv) (principal powers), 4.6(ii) (power series), 4.7(ii) (derivatives), 4.8(ii) (identities) |
| `abs` | 1.9(i) (modulus and phase) |

| Topic | DLMF | Library |
| --- | --- | --- |
| Names | $\ln$, $\arcsin$, $\arccos$, $\arctan$, $z^{1/2}$, $z^{1/n}$ and $\lvert z \rvert$ | `log`, `asin`, `acos`, `atan`, `sqrt`, `rootn` and `abs`; the names do not change the definitions |
| Values on a cut | The closed definition (4.2(i)) treats the cut as two sets of points, so the principal logarithm and powers are two-valued there, and the principal phase lies in $[-\pi, \pi]$ (1.9(i)) | One value: the limit from above, so $-\pi \lt \mathrm{Im} \log u \le \pi$, the single-valued principal phase that 1.9(i) and 4.2(i) also describe; there is no signed zero |
| Inverse trigonometric functions | Complex principal branches with cuts (4.23(ii)) | Real only: `asin` and `acos` on $[-1, 1]$ and `atan` on $\mathbb{R}$ |
| Poles and singular points | Tables list $\infty$ at poles, such as $\tan(\pi/2)$ (Table 4.17.1) | There are no infinite values: a pole, $\log 0$ and a root of degree 0 are outside the domain |
| Roots at zero | Powers are defined for $z \ne 0$ (4.2(iv)) | $\sqrt[n]{0} = 0$ for every degree $n \ge 1$, the continuous extension |

Two conventions follow DLMF but may surprise users: the root of a negative
real number is the principal value, so $\sqrt[3]{-8}$ is not $-2$, and the
modulus is not holomorphic, so $\lvert u \rvert$ has a derivative only on
real paths.

## Requirements

The requirement identifiers are those of the function registry of the
earlier implementation of the casξ computer algebra system; they are never
renumbered or reused. Each entry states the part of the requirement that the
records of kalyx meet, and the tests that are its evidence, in
`src/registry/tests.rs`; a name that starts with `items::` is that of a test
in the module `items` of that file.

### FUN-R01

**Lookup by name.** Lookup is total and the names are unique: every
registered name finds exactly one record, and a name that is not registered
finds none.

- **Implemented here.** `lookup`, `resolve` and the names of the records, as
  [lookup and the entry](#lookup-and-the-entry) state.
- **Evidence.** Positive: `lookup_finds_exactly_the_registered_names`, also
  through the entry, `names_are_unique_padded_identifiers` and
  `records_follow_the_keys_of_the_contract`. Negative:
  `unregistered_names_are_not_resolved`,
  `registered_names_are_not_reserved`, and
  `lookup_agrees_with_the_keys_on_a_name_corpus`, which looks up the
  registered names, 52 names of no record, the special forms, the reserved
  words, 400 edits of registered names and 400 random names, from the seed
  `0x5eed_f00d_0001`, through `lookup` and the entry.

### FUN-R02

**Call errors.** The number of arguments is checked first: a number other
than the arity of the record is a syntax error, which comes before the
domain check; with the right number of arguments, an argument outside the
domain is `OutsideDomain`; the degree of `rootn` is an ordinary argument,
and a degree that is not a positive integer is outside the domain.

- **Implemented here.** The part of the record: the arity and the argument
  roles of the [identity fields](#identity-fields), with the degree as an
  ordinary value argument, and the domain label `PositiveDegree`. The checks
  of a call are made by the call constructor of the term core, in
  `src/term/call.rs`.
- **Evidence.** `only_rootn_takes_a_degree`; the labels in
  `items_are_those_of_the_contract`; and, in `tests/terms.rs`,
  `unknown_names_and_wrong_arities_fail_with_syntax_before_the_domain`,
  `rootn_degrees_outside_the_positive_integers_fail`,
  `rootn_degree_beyond_max_exponent_is_a_resource_limit` and
  `calls_outside_their_domain_on_exact_arguments_fail`.

### FUN-R03

**Special values.** A registered special value is a value of the record at
a point inside its domain; a value assigned by convention outside the
domain is never registered, and an undefined point is a domain fact, never
a value.

- **Implemented here.** The values at 0, 1, $-1$ and $i$, the value
  families with the quarter-turn tables, and the undefined points of
  [special values and symmetries](#special-values-and-symmetries).
- **Evidence.** `items_are_those_of_the_contract`,
  `items::values_are_built_in_the_form_of_their_record`,
  `items::special_values_are_those_of_the_specification`,
  `items::quarter_turns_are_the_values_at_multiples_of_half_pi`,
  `items::root_values_are_the_principal_roots`,
  `items::periods_are_those_of_the_specification`,
  `items::parities_are_those_of_the_specification`,
  `items::only_abs_has_sign_rules`,
  `items::items_follow_the_records`,
  `completeness_and_consistency::completeness_traverses_all_eleven_records_and_thirty_nine_slots`,
  `completeness_and_consistency::all_required_slot_categories_and_identities_are_filled_for_all_eleven_functions`
  and
  `completeness_and_consistency::registered_names_parse_and_display_canonically_for_all_eleven_functions`.

### FUN-R04

**Derivative formulas.** Each record has a derivative formula with respect
to its operand on an open region of the holomorphic path, of real paths or
both, and no region holds a pole of `tan`, an end of the domain of `asin` or
`acos`, the cusp 0 of `abs` or, on the holomorphic path, a point of the cut
of `log`, of `sqrt` or, from degree 2, of `rootn`.

- **Implemented here.** The formula and the regions of
  [derivatives](#derivatives).
- **Evidence.** `items_are_those_of_the_contract`,
  `items::derivatives_are_those_of_the_specification`,
  `items::regions_hold_exactly_where_the_records_are_differentiable`,
  `items::only_the_sign_formula_has_the_real_nonzero_region`,
  `completeness_and_consistency::completeness_exercises_refine_differentiate_and_series_entries_for_all_eleven_functions`
  and
  `completeness_and_consistency::derivative_and_series_slots_agree_at_regular_points_for_all_eleven_functions`.

### FUN-R05

**Domains and branch cuts.** The domain of each record is a condition that
holds exactly where it has a value; the cut is the closure of the points of
the domain where the record jumps; the value on the cut is the limit from
above; and each multivalued record takes its principal range.

- **Implemented here.** The domain labels with their conditions, the
  support, the cut, the closed side, the value on the cut and the principal
  range of [node, domain and branch cuts](#node-domain-and-branch-cuts).
- **Evidence.** `items_are_those_of_the_contract`,
  `items::domains_are_those_of_the_specification`,
  `items::only_the_inverse_functions_are_real_only`,
  `items::cuts_are_those_of_the_specification`,
  `items::sqrt_has_the_items_of_rootn_of_degree_two`,
  `completeness_and_consistency::all_required_slot_categories_and_identities_are_filled_for_all_eleven_functions`
  and the negative
  example `log_value_on_the_cut_is_not_from_below`.

### FUN-R06

**Identities.** An identity relates calls of the records, with its
applicability class: unconditional, under assumptions, or keeping the
domain of its left side.

- **Implemented here.** The [identity list](#identity-list).
- **Evidence.** `identities_are_those_of_the_contract`,
  `completeness_and_consistency::all_required_slot_categories_and_identities_are_filled_for_all_eleven_functions`
  and the negative
  example `exp_log_keeps_the_domain_of_its_left_side`.

### FUN-R07

**Admission to the verified set.** A registered fact enters the verified set
only with its proof.

- **Specified here.** The specification computes the set, the facts to be
  proved, from its own table of the registry, so another label in a filled slot
  other than that of the regular-point method changes the set. Of the 308
  labels of the 28 filled slots, 237 are in it; 60 state nothing of the
  function: `NoValue`, `NoFamily`, `NoSignRule`, `SingleValued`, `NotEligible`
  and the quarter-turn tables of the records without the family `QuarterTurns`;
  and 11, those of the regular-point method, are not verified by any statement.
  With the ten identities the set has 247 facts. The statement `VerifiedFacts`
  says that every one of them holds, and that in every table the only labels of
  the other 27 slots left out are those that state nothing; it lists these by
  name and does not read them from the function that computes the set. The
  statement `FalseFactsRejected` says that 40 false facts, each a change of one
  label or entry and of no other, enter the set of the changed table and do not
  hold: 19 that mutants of the code make, and 21 more. Of these, 18 are one
  label in each slot that the 19 leave unchanged, one is a second label at $i$,
  and two are entries of the two identity classes that the 19 leave out. So each
  of the 27 slots has a false label, and each of the three classes a false entry.
- **Evidence.** The specification tests `verifiedFactCount`,
  `verifiedFactPartition`, `unverifiedSlots` and `falseFactsAreNew`, in
  [`verification/Kalyx/SpecTests/Registry/Tests.lean`](../../../verification/Kalyx/SpecTests/Registry/Tests.lean).
- **State.** Both statements speak of the table of the specification only, and
  they are proved: every fact of the set of the specification holds. That the
  table of the code is the same, and that its set has 247 facts which all hold,
  is what the statements `CodeTableIsRegistry` and `CodeFactsHold`
  [say](#refinement-of-the-lookup-and-the-items), which are proved as well. The
  11 labels of the regular-point method are not verified for the code either; it
  is proved only that the code has those of the specification.

### Requirements and statements

The Lean specification of the registry is in
[`verification/Kalyx/Spec/Registry/`](../../../verification/Kalyx/Spec/Registry).
It is written from this contract and not from the code: the records with
their lookup, the slots and the identity list as tables, the functions of the
records as partial functions of complex numbers, what each label and each
entry states of these functions, and the verified set. A label is read at
every degree $n \ge 1$ of `rootn`. The 17 propositions of
[`verification/Kalyx/Statements/Registry/`](../../../verification/Kalyx/Statements/Registry)
are its registered statements. 13 of them check requirements:

| Requirement | Statement | Content |
| --- | --- | --- |
| [FUN-R01](#fun-r01), [FUN-R02](#fun-r02) | `RecordsFollowKeys` | The identity fields of the eleven records, their order, and the uniqueness and the form of the names |
| [FUN-R01](#fun-r01) | `LookupFindsNames` | `lookup` and `resolve` on every list of bytes |
| [FUN-R02](#fun-r02) | `CallErrorOrder` | The outcome of a call: the number of arguments, then the domain, then the value |
| [FUN-R03](#fun-r03), [FUN-R05](#fun-r05) | `DomainsExact` | The domain labels, the support and the undefined points |
| [FUN-R03](#fun-r03) | `PointValues` | The values at 0, 1, $-1$ and $i$, the value families and the quarter-turn tables |
| [FUN-R03](#fun-r03) | `Symmetries` | The periods, parities, sign rules and conjugate symmetries |
| [FUN-R04](#fun-r04) | `ZerosAndPoles` | The zeros, the poles and the expansion at a pole |
| [FUN-R04](#fun-r04) | `DerivativesOnRegions` | The derivative formulas and both regions |
| [FUN-R05](#fun-r05) | `CutsExact` | The cuts with their jumps, the closed side and the value on the cut |
| [FUN-R05](#fun-r05) | `PrincipalRanges` | The principal ranges |
| [FUN-R06](#fun-r06) | `IdentitiesHold` | The ten entries, each by its class |
| [FUN-R07](#fun-r07) | `VerifiedFacts` | Every fact of the verified set, the number of its facts, and the labels left out of it |
| [FUN-R07](#fun-r07) | `FalseFactsRejected` | The 40 false facts, with a label or more in each slot of the set and an entry of each identity class |

The texts of FUN-R03 and FUN-R04 do not name all that two of these state.
`Symmetries` is listed under FUN-R03, whose evidence has the tests of the
periods, the parities and the sign rules, and `ZerosAndPoles` under FUN-R04,
whose regions leave out the poles. The other four statements check rules that
have no requirement of their own:

| Rule | Statement | Content |
| --- | --- | --- |
| [Other fields](#other-fields) | `AnalyticityHolds` | Where each record is analytic, and where it is real |
| [Other fields](#other-fields) | `InferenceHolds` | The classes of the values from the classes of the argument |
| [Numerical evaluation](#numerical-evaluation) | `NumericalSlots` | The 44 labels of the four slots, and what they state |
| [Exemption list](#exemption-list) | `ExemptSlotsEmpty` | `Empty` exactly in the 11 slots of the list |

`verification/statements.json` registers all 17 as proved, by the theorems of
[`verification/Kalyx/Proofs/Registry/`](../../../verification/Kalyx/Proofs/Registry).
None of the 17 is about the code; the
[refinement statements](#refinement-of-the-lookup-and-the-items) compare
`src/registry.rs` with the specification. The 12 tests of
[`verification/Kalyx/SpecTests/Registry/`](../../../verification/Kalyx/SpecTests/Registry),
checked with `#guard`, compare the tables of the specification with those of
this contract, written out again in the tests, and check the lookup, the
errors of a call and the verified set. They also reject wrong labels of the
specification that the 17 statements allow, such as `Zero` in place of `ZeroPi`
for `asin` at 0.

### Refinement of the lookup and the items

Two formal targets of `verification/targets.json` cover the code of the
registry: `function-registry-lookup` for `named`, `lookup`, `resolve` and
`record`, and `function-registry-items` for `items` and `identity`. Their 13
statements compare these functions, as Charon and Aeneas translate them from
`src/registry.rs`, with the specification. They are in
[`verification/Kalyx/Statements/RegistryLookup/`](../../../verification/Kalyx/Statements/RegistryLookup)
and
[`verification/Kalyx/Statements/RegistryItems/`](../../../verification/Kalyx/Statements/RegistryItems).
All 13 are proved, none of them under a hypothesis, by the theorems of
[`verification/Kalyx/Proofs/RegistryLookup/`](../../../verification/Kalyx/Proofs/RegistryLookup)
and
[`verification/Kalyx/Proofs/RegistryItems/`](../../../verification/Kalyx/Proofs/RegistryItems),
and the six functions are at tier A3. `function-registry-lookup` reaches two
more functions of kalyx, which it lists as `unclosed`: `text`, at which it is
cut, and `Error::new` of `src/error.rs`, which it translates. Neither has a
statement of its own, and neither counts as proved.

| Statement | Requirement or rule | Content |
| --- | --- | --- |
| `LookupRepresentationFaithful` | [FUN-R01](#fun-r01), [FUN-R02](#fun-r02) | The reading of the identifiers, the roles, the byte slices and the records of the code as values of the specification loses nothing, neither a field of a record nor a byte after its name |
| `NamedRefines` | [FUN-R01](#fun-r01) | `named` returns the answer of the specification for every byte slice and every record with a length of at most 8, the capacity of a name |
| `LookupRefines` | [FUN-R01](#fun-r01) | `lookup` returns the identifier that the specification finds, or `None`, for every byte slice |
| `ResolveRefines` | [FUN-R01](#fun-r01), [lookup and the entry](#lookup-and-the-entry) | `resolve` returns the identifier of a registered name; for every other name it is the call of `text`, followed by the error with the returned string, `Fault(Syntax)` with the span of the caller and without a cause frame |
| `RecordRefines` | [FUN-R01](#fun-r01), [FUN-R02](#fun-r02) | `record` returns the five [identity fields](#identity-fields) of each of the eleven records, the zero bytes after the name included |
| `LookupInvertsRecord` | [FUN-R01](#fun-r01), [FUN-R02](#fun-r02) | In the code itself, `lookup` returns an identifier exactly for the name in its record |
| `LookupVectorWitnesses` | [FUN-R01](#fun-r01), [FUN-R02](#fun-r02) | The results of `lookup`, `resolve` and `record` on 36 inputs, written out |
| `ItemsRepresentationFaithful` | [The record schema](#the-record-schema) | The reading of the 35 slot enumerations, of the items and of the entries of the identity list loses nothing, neither one of the 39 fields nor an entry of the quarter-turn table |
| `ItemsRefine` | [FUN-R03](#fun-r03), [FUN-R04](#fun-r04), [FUN-R05](#fun-r05), [exemption list](#exemption-list), [numerical evaluation](#numerical-evaluation), [other fields](#other-fields) | `items` returns the labels of the specification in all 39 slots of each of the eleven records |
| `IdentityRefines` | [FUN-R06](#fun-r06) | `identity` returns the five fields of each of the ten entries, with both positions of the records |
| `CodeTableIsRegistry` | [FUN-R03](#fun-r03), [FUN-R04](#fun-r04), [FUN-R05](#fun-r05), [FUN-R06](#fun-r06) | The table read from `items` and `identity` is the table of the specification |
| `CodeFactsHold` | [FUN-R07](#fun-r07) | The verified set computed from the table of the code has 247 facts, all different, and each of them holds |
| `ItemsVectorWitnesses` | [FUN-R03](#fun-r03), [FUN-R06](#fun-r06) | The results of the two functions on all 21 inputs, written out |

- **The statements about the specification.** `CodeTableIsRegistry` says that the
  table of the code is the table `registry` of the specification. 14 of the 17
  statements about the specification speak of this table, those of
  `verification/Kalyx/Statements/Registry/Items.lean`, so each of them carries
  over to the code. `RecordsFollowKeys` carries over by `RecordRefines` in what it
  says of the record of each identifier, not in the order of the records, and
  `LookupFindsNames` by `LookupRefines`, `LookupInvertsRecord` and
  `ResolveRefines`, the part about the error of the entry only as far as the next
  point says. `CallErrorOrder` is about the two checks that the call constructor
  makes in `src/term/call.rs`. Neither target has this code, so no target lists
  that statement, and it stays one about the specification. The component lane
  `registry` checks the 17 proofs, and the lane `registry-code` the modules of the
  13 refinement statements.
- **What is trusted.** No statement has a hypothesis. The translation leaves one
  function without a body, the private function `text`, which builds the message
  of the error of the entry. `ResolveRefines`, and `LookupVectorWitnesses` with its
  13 vectors of `resolve` for names that the registry does not hold, assume
  nothing about it: for such a name they equate the call of `resolve` with the
  call of `text` and what follows it, and if `text` did not return, neither
  would `resolve`. So the kind, the span and the missing cause frames of the
  error are stated of the code. That `text` returns normally, and with it
  `resolve` for such a name, is trusted after review, and so is that `text` is
  one call of `String::from`. The text of the message is not stated.
- **What is not stated.** Besides the text of the message, no statement gives the
  order in which the code stores its three static tables, the records, the items
  and the identity list: the functions of both targets read them by a name or an
  identifier, so another order, with the accesses changed to match, gives the same
  results. Nor does a statement bound the work of a lookup or say that it is not
  charged: `LookupRefines` says that `lookup` returns, not after how many steps.
- **The labels themselves.** The 14 statements do not fix every label. They reject
  a false fact of the verified set, and also one label that states a fact when
  another that states nothing takes its place: with `NoValue` for `sin` at 0 the
  set has 246 facts, and `VerifiedFacts` says 247. They allow some wrong labels
  that are true of their record, such as `Zero` in place of `ZeroPi` for `asin` at
  0, and any other method in the slot `expansion`, also one that is not valid for
  the record, such as `CosineRecurrence` for `sin`. `ItemsRefine` rejects both
  kinds, since it compares the labels themselves. The representation statements
  allow a reading of the code that exchanges two names, two fields of one
  enumeration or two positions, and loses nothing. The vectors and the
  specification tests in
  [`verification/Kalyx/SpecTests/RegistryLookup/`](../../../verification/Kalyx/SpecTests/RegistryLookup)
  and
  [`verification/Kalyx/SpecTests/RegistryItems/`](../../../verification/Kalyx/SpecTests/RegistryItems)
  compare by name: every constructor of the identifiers, the roles, the 35 slot
  enumerations and the three enumerations of the identity list, and every field
  of `FunctionItems`. They also compare the positions of the quarter turns, of the
  roles and of the records of an entry.
- **Mutants.** `verification/targets.json` registers 32 edits of the source, 12
  for the lookup and 20 for the items, and names for each the one theorem that
  must fail on it: for the lookup those of `RecordRefines` (7), `NamedRefines`
  (3), `LookupRefines` (1) and `ResolveRefines` (1), and for the items those of
  `ItemsRefine` (19) and `IdentityRefines` (1). The gate runs each of them
  with its target. `cargo xtask formal mutants` makes edits of its own
  ([source mutants](../../formal-verification.md#source-mutants)); it has not run
  on these two targets.

## Deviations of the earlier implementation

The contract of the registry of the earlier implementation listed seven
deviations of its code from its rules. All seven are corrected here, each
with a test that rejects it:

- **The cut, its side and its value.** The value on the cut and the
  principal range were not registry data, and the modules that read the
  cut decided it in their own code. They are slots now, with the closed side
  of the cut; `log_value_on_the_cut_is_not_from_below` rejects a value on
  the cut of `log` taken from below.
- **Relational knowledge.** The inverse compositions, $\exp(\log u)$,
  $\log(\exp u)$, $\lvert \lvert u \rvert \rvert$, $\sqrt{u^2}$ and the
  powers of roots were rules of the builder, without a list. They are
  entries of the identity list now, each with its class;
  `exp_log_keeps_the_domain_of_its_left_side` rejects
  $\exp(\log u) = u$ as an unconditional entry.
- **Other fields.** Analyticity did not exist, nor output names or
  dimensions and angles. Analyticity is filled for every record, and the
  other two are in the exemption list; `abs_is_not_analytic` rejects a
  missing analyticity and an analytic modulus.
- **Declared functions.** The earlier contract described a second table of
  declared functions to look in. Names resolve only against the registry
  now; `unregistered_names_are_not_resolved` checks that names a user might
  declare, such as `f`, `g` and `foo`, fail with `Syntax` at the entry, with
  the span of the caller.
- **The degree of a root** was held only as an integer literal of the call
  node, so a degree that did not normalize to a number, and that its class
  did not decide, failed as unsupported, and the degree had a bound of its
  own. The record gives the degree as an ordinary value argument, and the
  call constructor of the term core checks it by the class of its value: a
  degree that is 0, a negative integer, a rational that is not an integer,
  or a constant, $\pi$, $i$ or a real or complex algebraic constant, fails
  with `OutsideDomain`, and any other degree that is not a number, such as a
  symbol, builds the call
  (`rootn_degrees_outside_the_positive_integers_fail` in `tests/terms.rs`;
  for the algebraic constants
  `algebraic_literal_grammar_rejects_bad_arity_poly_and_index` and
  `complex_algebraic_literal_grammar_rejects_bad_arity_poly_and_index` in
  `tests/syntax.rs`).
  The bound of a degree is now `max_exponent`, a change of behaviour: a
  degree beyond the smaller of `max_exponent` and $2^{63} - 1$ fails with
  `ResourceLimit` naming `max_exponent`, as an exponent does
  (`rootn_degree_beyond_max_exponent_is_a_resource_limit`).
- **Slots with markers.** Slots carried the markers *not implemented* and
  *not applicable*. Every slot is now filled for all eleven records or listed
  in the exemption list, including the parity and regular-point expansion
  methods of `asin`, `acos`, and `atan`, with zero non-exempt `Empty` entries
  (`registry_fills_asin_acos_atan_expansion_slots_with_zero_non_exempt_empty`
  and
  `completeness_and_consistency::derivative_and_series_slots_agree_at_regular_points_for_all_eleven_functions`).
- **No exemption list and no tests of completeness.** The exemption list is
  above, and completeness and consistency tests traverse all eleven records
  across all 39 slots through local normalization, differentiation, series
  expansion and numerical evaluation
  (`completeness_and_consistency::completeness_traverses_all_eleven_records_and_thirty_nine_slots`,
  `completeness_and_consistency::completeness_exercises_refine_differentiate_and_series_entries_for_all_eleven_functions`,
  `completeness_and_consistency::numerical_dispatch_routes_all_eleven_functions_through_certified_kernels`,
  `completeness_and_consistency::empty_numerical_slot_fails_completeness`,
  `completeness_and_consistency::clearing_any_non_exempt_slot_on_any_record_fails_completeness`
  and
  `completeness_and_consistency::removing_any_exemption_while_slot_stays_empty_fails_completeness`).

## Testing obligations

1. **Records and names.** The order, names, arities and roles of the records
   are checked against the keys written out in the tests, and every
   registered name round-trips through parsing and canonical display:
   `records_follow_the_keys_of_the_contract`,
   `names_are_unique_padded_identifiers`, `only_rootn_takes_a_degree` and
   `completeness_and_consistency::registered_names_parse_and_display_canonically_for_all_eleven_functions`.
2. **Lookup.** Positive and negative examples of lookup and of the entry,
   with the span of the caller: `lookup_finds_exactly_the_registered_names`,
   `registered_names_are_not_reserved`,
   `lookup_agrees_with_the_keys_on_a_name_corpus` and
   `unregistered_names_are_not_resolved`.
3. **Slots and completeness.** Every slot of every record is compared with
   the tables of this contract, written out in the tests, and the number of
   records that fill each slot is counted: `items_are_those_of_the_contract`,
   `registry_fills_asin_acos_atan_expansion_slots_with_zero_non_exempt_empty`,
   `completeness_and_consistency::completeness_traverses_all_eleven_records_and_thirty_nine_slots`,
   `completeness_and_consistency::completeness_exercises_refine_differentiate_and_series_entries_for_all_eleven_functions`,
   `completeness_and_consistency::numerical_dispatch_routes_all_eleven_functions_through_certified_kernels`,
   `completeness_and_consistency::all_required_slot_categories_and_identities_are_filled_for_all_eleven_functions`
   and, in `src/binary64/elementary.rs`,
   `tests::registry_binary64_slot_drives_all_eleven_reproducible_functions`.
   The tests of the module `items` check the records against each other,
   against the documented meaning of their variants, and against exact
   rational and certified enclosure oracles with zero floating-point or
   platform math library calls:
   `items::items_follow_the_records`,
   `items::domains_are_those_of_the_specification`,
   `items::only_the_inverse_functions_are_real_only`,
   `items::cuts_are_those_of_the_specification`,
   `items::special_values_are_those_of_the_specification`,
   `items::values_are_built_in_the_form_of_their_record`,
   `items::quarter_turns_are_the_values_at_multiples_of_half_pi`,
   `items::root_values_are_the_principal_roots`,
   `items::periods_are_those_of_the_specification`,
   `items::parities_are_those_of_the_specification`,
   `items::only_abs_has_sign_rules`,
   `items::sqrt_has_the_items_of_rootn_of_degree_two`,
   `items::derivatives_are_those_of_the_specification`,
   `items::regions_hold_exactly_where_the_records_are_differentiable`,
   `items::only_the_sign_formula_has_the_real_nonzero_region`,
   `items::expansions_are_those_of_the_baseline`,
   `items::singular_points_are_those_of_the_baseline`,
   `items::kernels_and_requirements_are_those_of_the_baseline`,
   `items::real_kernels_run_exactly_on_real_enclosures`,
   `items::only_the_root_heads_have_the_root_kernel`,
   `items::only_sin_cos_exp_and_log_are_taylor_eligible`,
   `items::kernels_enclose_the_values_of_the_specification` (291 in-domain
   samples verified through `dispatch_registered` and an independent
   pure-rational Taylor and inverse oracle), and
   `items::inferred_properties_hold_at_samples_of_every_class`.
4. **Identity list.** `identities_are_those_of_the_contract` compares the
   entries with the table of this contract and checks that every record is
   named by an entry.
5. **Cross-slot and high-precision numerical consistency.**
   `completeness_and_consistency::derivative_and_series_slots_agree_at_regular_points_for_all_eleven_functions`
   compares $f^{(k)}(c) / k!$ from the derivative slot against the series
   slot coefficients $a_k$ through order 6 ($0 \le k \le 5$) at eighteen
   regular points covering all eleven functions and both branches of `abs`,
   using exact canonical term equality.
   `completeness_and_consistency::registry_numerical_dispatch_matches_mpmath_random_110_rows`
   loads `tests/fixtures/mpmath-registry-random.tsv` (110 rows: 10
   deterministic points for each of the 11 registered functions, 50-digit
   outward decimal brackets), evaluates every point through
   `dispatch_registered` at 128-bit precision, verifies that every certified
   enclosure intersects its reference bracket in exact rational arithmetic,
   and confirms 10 kernel dispatches per function.
6. **Negative examples of the corrected deviations.**
   `log_value_on_the_cut_is_not_from_below`,
   `exp_log_keeps_the_domain_of_its_left_side`, `abs_is_not_analytic`,
   `unregistered_names_are_not_resolved`,
   `registry_fills_asin_acos_atan_expansion_slots_with_zero_non_exempt_empty`,
   `completeness_and_consistency::empty_numerical_slot_fails_completeness`,
   `completeness_and_consistency::clearing_any_non_exempt_slot_on_any_record_fails_completeness`,
   `completeness_and_consistency::removing_any_exemption_while_slot_stays_empty_fails_completeness`,
   and, in `tests/terms.rs`,
   `rootn_degrees_outside_the_positive_integers_fail` and
   `rootn_degree_beyond_max_exponent_is_a_resource_limit`.
7. **No context.** `lookup_and_record_access_take_no_context` binds lookup,
   the entry and the three accessors to function types without a request
   context, and looks up one registered and one unregistered name through
   them.
8. **Independent evidence.** No test computes a function in binary64
   arithmetic or with the platform's mathematics library, and no test in
   `src/registry/tests.rs` asserts the message of an error.

## Extractability

The registry was planned for an upgrade to tier A3 in release 0.3, so it is
written in the provable subset of Rust from its first change, as the
[architecture](../../architecture.md#verification-tiers) requires. Two formal
targets cover it, and the
[refinement statements](#refinement-of-the-lookup-and-the-items) are about the
translation of their six functions: `named`, `lookup`, `resolve` and `record` in
`function-registry-lookup`, and `items` and `identity` in
`function-registry-items`. The subset is that of the krepi
convention on the provable subset of Rust, as
[formal verification](../../formal-verification.md#provable-subset-and-design-rules)
cites it: the constructs R1 to R7, the provable design rules 1 to 9 and the
loop shapes.

- **Constructs.** No function item is passed as a value (R1), no
  `Iterator::any` (R2) or `Iterator::flatten` (R3) is called, no closure is
  given to a combinator or an adapter (R4), and no mutable borrow is taken
  (R5). The enumerations have names that are unique in kalyx: `FunctionId`,
  `FunctionRole`, the slot enumerations from `FunctionDomain` to
  `FunctionInference`, `FunctionIdentityId`, `FunctionIdentityClass` and
  `FunctionIdentityCondition` (R6). R7 concerns the enumerations of
  hand-written Lean that generated code uses: no generated code uses those of
  the specification, which are public, and the proofs declare none.
- **Loop shapes.** `named` and `lookup` have one loop each, an index loop
  whose condition is a comparison and from which they return; neither uses
  `?`. Every other function is loopless.
- **Design rules.** Lookup and access read only the static tables and write
  nothing (1). Nothing is allocated, but the `String` of the message of the
  error of the entry (2). The records refer to each other only by
  identifier, and there is no `static mut` (3). The work of lookup is
  bounded by the eleven records and the 8 bytes of a name, and access has no
  loop (4). Every fact of a record is a field (5). The tables are private to
  the module, so only its accessors read them (6). The only `cfg` is
  `#[cfg(test)]` on the test module; the lint expectation of the module,
  which holds while no record holds the variant `Empty` of a slot that every
  record fills, is selected by `cfg_attr` and changes no shape (7). There
  is no `Cell` or `RefCell` (8). The library forbids `unsafe` code (9).
- **External declarations.** An extraction needs the length and the indexing
  of byte slices and arrays, and, for the error of the entry, `Error::new` and
  the private function `text`, which builds the message and is one call of
  `String::from`. The target `function-registry-lookup` is cut at `text`:
  the formal target `result-states` already declares `String::from`, and two
  targets may not both reach one external item
  ([rule R6](../../conventions/provable-subset.md#enumeration-names-across-targets-r6)).
  The kind and the span of the error stay in the translated code. That `text`
  makes only this call is established by review, not by a proof. No test of the
  Rust code reads the message of `resolve`. The specification test
  [`VectorTests.lean`](../../../verification/Kalyx/SpecTests/RegistryLookup/VectorTests.lean)
  writes its text out and compares the translated `resolve` with it, so with
  another text in the code that test does not compile; no statement gives the
  text. The string literal of the message brings a proof by
  `decide +kernel`, which adds no `_native` axiom. The names of the records
  are zero-padded byte-string literals in a static table, the shape of the
  qualification case `registry-records`.

The module list of the component, the files that the `subset` step of
`cargo xtask check` checks against the provable subset and that
`cargo xtask formal check` inventories, holds the registry with its
directory:

```paths
src/registry.rs
src/registry
```

## Open obligations

None. The functions `named`, `lookup`, `resolve`, `record`, `items` and
`identity` of `src/registry.rs` are proved at tier A3 under the formal targets
`function-registry-lookup` and `function-registry-items` of
`verification/targets.json`. That `text`, the one other function of the file,
returns normally, and that it is one call of `String::from`, is trusted after
review, not proved. That `resolve` returns for a name that the registry does not
hold therefore rests on this trust, as
[Refinement of the lookup and the items](#refinement-of-the-lookup-and-the-items)
states.

## Current deviations

None: the code and the tests follow every rule above.

## References

- F. W. J. Olver, A. B. Olde Daalhuis, D. W. Lozier, B. I. Schneider,
  R. F. Boisvert, C. W. Clark, B. R. Miller, B. V. Saunders, H. S. Cohl and
  M. A. McClain (eds.), *NIST Digital Library of Mathematical Functions*,
  [https://dlmf.nist.gov/](https://dlmf.nist.gov/), Release 1.2.8 of
  2026-09-15. Chapter 4 (elementary functions) and section 1.9 (complex
  numbers).
- W. Kahan, "Branch cuts for complex elementary functions, or much ado about
  nothing's sign bit", 1987 (placement of cuts and the side of continuity).
