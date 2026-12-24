module

public import Kalyx.Statements.Encoding.CollectionWitnesses

/-!
# Concrete witnesses for programs, user functions, streams and the stages that apply functions

The registered statement `SessionKindWitnesses` fixes the bytes, the cost and the depth of
programs in which every shape of the syntax stands, of functions, of a stream and of
iterators that apply a function, one refusal for each of the main rules, and the limits that
are exceeded first. It also gives a user function that meets the `ApplyLaws` and a parameter
with `Reval.AcceptsIntegers`, so what `IteratorResumption` says of these is not empty.
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Value (Limits)
open Kalyx.Spec.Encoding

/-! ## Witness constants -/

/-- The identifier `s`. -/
def named (s : String) (valid : validIdent s = true := by decide) : Ident :=
  Ident.mk s valid

/-- The command name `s`. -/
def commandNamed (s : String) (valid : validCommand s = true := by decide) : CommandName :=
  CommandName.mk s valid

/-- Two commands: `col-field` takes a value and any word, and `precision` two or four operands,
the second one `nearest` or `up`. -/
def commandWitness : CommandTable :=
  [CommandRow.mk (commandNamed "col-field") (some [2]) [(1, none)],
    CommandRow.mk (commandNamed "precision") (some [2, 4])
      [(1, some [named "nearest", named "up"])]]

/-- A node without children. -/
def leafOf (shape : Shape) : SyntaxTree := .node shape []

/-- A natural number as an expression. -/
def numeral (n : Nat) : SyntaxTree := leafOf (.number n 1)

/-- A variable as an expression. -/
def variableOf (x : Ident) : SyntaxTree := leafOf (.symbol x)

/-- The square of an expression. -/
def squareOf (t : SyntaxTree) : SyntaxTree := .node .power [t, numeral 2]

/-- An expression as a statement. -/
def statementOf (t : SyntaxTree) : SyntaxTree := .node .expr [t]

/-- The block of some statements. -/
def blockOf (ts : List SyntaxTree) : SyntaxTree := .node (.block ts.length) ts

/-- The program of some statements. -/
def programOf (ts : List SyntaxTree) : DataValue := .program (blockOf ts)

/-- The function `sq(x) = x^2`. -/
def squareFunction : Func DataValue :=
  .mk (.mk (named "sq") .immediate [identX]) (squareOf (variableOf identX)) []

/-- The integer of at most 256 bits that a value is, in the form in which ranges and counts
yield one. -/
def integerOf : DataValue -> Option Int
  | .atom (.structured .term payload) =>
    match decodeInt 256 false (payload.tail.map UInt8.toNat) with
    | .ok (z, _) => if integerTerm z = payload then some z else none
    | .error _ => none
  | _ => none

/-- What `sq` gives for such an integer; it stops on every other value. -/
def squares : Applying := fun _ v => (integerOf v).map fun z => .ofInt (z * z)

/-- A predicate that is `true` for each such integer but 0. -/
def nonzeros : Applying := fun _ v =>
  (integerOf v).map fun z => .atom (.truth (if z = 0 then .false else .true))

/-- The key of 32 bytes `0x00` to `0x1F`. -/
def keyWitness : List UInt8 := (List.range 32).map UInt8.ofNat

/-! ## The registered witness statement -/

/-- Bytes, costs, depths, refusals and limits (`ENC-R02`, `ENC-R04` to `ENC-R07`):
* ten programs, in which each of the 35 codes stands: `{ let x = 2; return x * x }`,
  `{ if x == 0 then { 1 } else { return call f(x) } }`, `{ for k in [1, 2] do { k + 1 }; 0 }`,
  `{ fn g(x) = x^2; call g(3) }`, a text of two characters and `-1.50`, the forms `sin(pi)`,
  `undefined`, `derivative`, `substitute`, `root` and `croot`, a `piecewise` with every kind of
  condition but a comparison, a tuple with a record and a map with a key of each kind, a
  command with values and a word, and two operators, two names and two keys in the order of
  the source;
* a delayed function without parameters, a function with two captures, a stream with two
  labels, and a `map` and a `filter` of a range and a `filter` of a count;
* a word `pi` and a symbol `true` are accepted;
* `invalid` for an empty block, a `return` that is not the last statement, a user call inside
  a list, a list in the body of an immediate function, itself and in a call, the codes `0x23`
  and `0xC0`, a third operator and a third kind of operand, the number `1/3`, `let pi`, a user
  call of `sin`, a command that the table does not have, a repeated parameter, the command name
  `col-`, a repeated name and a repeated key, each of these three before a number that exceeds
  a limit, unordered captures, a stage that names another row than the one before it, a
  function in a stage with its tag, and another algorithm of a stream; and `unsupported` for a
  captured value with a reserved tag;
* the limits of the depth and of an integer, the latter also when a name is refused, of the
  number of operands before they are read, and of a counter and a path;
* the program with the number 1/3 as its one expression has a spelling of its own although it
  is not well formed; no text gives this tree, since `{ 1/3 }` divides the number 1 by 3;
* `squares` meets the `ApplyLaws`; a `map` with it goes on after one step, and a `filter` skips
  a value, or stops without a result;
* `witnessReval` accepts the integers that ranges yield; a `zip` has taken 0 from the range on
  its left while the `filter` on its right has left a value out, and its state with this
  integer, a `term` and not a `number`, decodes and goes on. -/
def SessionKindWitnesses : Prop :=
  let x := variableOf identX
  let a := variableOf (named "a")
  let b := variableOf (named "b")
  let c := variableOf (named "c")
  let one := numeral 1
  let range : Stage DataValue := .leaf (.range 0 2 1)
  Witnessed (programOf [.node (.letIn identX) [numeral 2],
      .node .ret [.node (.product [.times]) [x, x]]])
    [0x01, 0x4B, 0x02, 0xFF, 0x1C, 0x01, 0xFF, 0x78, 0x00, 0x02, 0xFF, 0x01, 0xFF, 0x1F, 0x07,
      0x02, 0xFF, 0x00, 0x03, 0x01, 0xFF, 0x78, 0x03, 0x01, 0xFF, 0x78]
    8 19 3 /\
  Witnessed (programOf [.node .ifThen [.node (.comparison .eq) [x, numeral 0],
      blockOf [statementOf one], blockOf [.node .ret [.node (.usercall (named "f") 1) [x]]]]])
    [0x01, 0x4B, 0x01, 0xFF, 0x20, 0x15, 0x00, 0x03, 0x01, 0xFF, 0x78, 0x00, 0xFF, 0x01, 0xFF,
      0x01, 0xFF, 0x1B, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x01, 0xFF, 0x1F, 0x21, 0x01, 0xFF, 0x66,
      0x01, 0xFF, 0x03, 0x01, 0xFF, 0x78]
    13 21 4 /\
  Witnessed (programOf [.node (.forIn (named "k")) [.node (.list 2) [one, numeral 2],
      blockOf [statementOf (.node (.sum [.plus]) [variableOf (named "k"), one])]],
      statementOf (numeral 0)])
    [0x01, 0x4B, 0x02, 0xFF, 0x1E, 0x01, 0xFF, 0x6B, 0x10, 0x02, 0xFF, 0x00, 0x01, 0xFF, 0x01,
      0xFF, 0x00, 0x02, 0xFF, 0x01, 0xFF, 0x01, 0xFF, 0x1B, 0x06, 0x02, 0xFF, 0x00, 0x03, 0x01,
      0xFF, 0x6B, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x1B, 0x00, 0xFF, 0x01, 0xFF]
    13 40 4 /\
  Witnessed (programOf [.node (.localfn (.mk (named "g") .immediate [identX])) [squareOf x],
      statementOf (.node (.usercall (named "g") 1) [numeral 3])])
    [0x01, 0x4B, 0x02, 0xFF, 0x1D, 0x01, 0xFF, 0x67, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x78, 0x05,
      0x03, 0x01, 0xFF, 0x78, 0x00, 0x02, 0xFF, 0x01, 0xFF, 0x1B, 0x21, 0x01, 0xFF, 0x67, 0x01,
      0xFF, 0x00, 0x03, 0xFF, 0x01, 0xFF]
    10 32 4 /\
  Witnessed (programOf [statementOf (leafOf (.text ['a', '\u00E9'])),
      statementOf (.node .negate [leafOf (.number 3 2)])])
    [0x01, 0x4B, 0x02, 0xFF, 0x1B, 0x0F, 0x03, 0xFF, 0x61, 0xC3, 0xA9, 0x1B, 0x04, 0x00, 0x03,
      0xFF, 0x02, 0xFF]
    7 26 3 /\
  Witnessed (programOf ([.node (.call (named "sin") 1) [leafOf (.constant .pi)],
      leafOf .undefined, .node (.derivative identX) [squareOf x, one],
      .node (.substitute [identX]) [x, one],
      .node .root [.node (.sum [.minus]) [squareOf x, numeral 2], one],
      .node .croot [.node (.sum [.plus]) [squareOf x, one], numeral 0]].map statementOf))
    [0x01, 0x4B, 0x06, 0xFF, 0x1B, 0x08, 0x03, 0xFF, 0x73, 0x69, 0x6E, 0x01, 0xFF, 0x01, 0x00,
      0x1B, 0x02, 0x1B, 0x0A, 0x01, 0xFF, 0x78, 0x05, 0x03, 0x01, 0xFF, 0x78, 0x00, 0x02, 0xFF,
      0x01, 0xFF, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x1B, 0x0B, 0x01, 0xFF, 0x01, 0xFF, 0x78, 0x03,
      0x01, 0xFF, 0x78, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x1B, 0x0C, 0x06, 0x02, 0xFF, 0x01, 0x05,
      0x03, 0x01, 0xFF, 0x78, 0x00, 0x02, 0xFF, 0x01, 0xFF, 0x00, 0x02, 0xFF, 0x01, 0xFF, 0x00,
      0x01, 0xFF, 0x01, 0xFF, 0x1B, 0x0D, 0x06, 0x02, 0xFF, 0x00, 0x05, 0x03, 0x01, 0xFF, 0x78,
      0x00, 0x02, 0xFF, 0x01, 0xFF, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x00, 0xFF, 0x01, 0xFF]
    33 80 5 /\
  Witnessed (programOf [statementOf (.node .piecewise [
      .node (.and 2) [.node .defined [x],
        .node (.or 2) [.node .not [.node (.property .real) [x]], leafOf (.ctrue true)]],
      one, numeral 2])])
    [0x01, 0x4B, 0x01, 0xFF, 0x1B, 0x09, 0x19, 0x02, 0xFF, 0x17, 0x03, 0x01, 0xFF, 0x78, 0x1A,
      0x02, 0xFF, 0x18, 0x16, 0x01, 0x03, 0x01, 0xFF, 0x78, 0x14, 0x01, 0x00, 0x01, 0xFF, 0x01,
      0xFF, 0x00, 0x02, 0xFF, 0x01, 0xFF]
    14 22 7 /\
  Witnessed (programOf [statementOf (.node (.tuple 3) [leafOf (.truth true),
      .node (.record [named "a"]) [one],
      .node (.map [.bool false, .integer 2, .text "b"]) [one, numeral 3, numeral 4]])])
    [0x01, 0x4B, 0x01, 0xFF, 0x1B, 0x11, 0x03, 0xFF, 0x0E, 0x01, 0x12, 0x01, 0xFF, 0x01, 0xFF,
      0x61, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x13, 0x03, 0xFF, 0x00, 0x00, 0x01, 0x00, 0x02, 0xFF,
      0x02, 0x01, 0xFF, 0x62, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x00, 0x03, 0xFF, 0x01, 0xFF, 0x00,
      0x04, 0xFF, 0x01, 0xFF]
    11 65 4 /\
  Witnessed (programOf [statementOf (.node (.commandcall (commandNamed "precision")
      [.value, .word (named "nearest"), .value, .value]) [numeral 40, one, numeral 0])])
    [0x01, 0x4B, 0x01, 0xFF, 0x1B, 0x22, 0x09, 0xFF, 0x70, 0x72, 0x65, 0x63, 0x69, 0x73, 0x69,
      0x6F, 0x6E, 0x04, 0xFF, 0x00, 0x01, 0x07, 0xFF, 0x6E, 0x65, 0x61, 0x72, 0x65, 0x73, 0x74,
      0x00, 0x00, 0x00, 0x28, 0xFF, 0x01, 0xFF, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x00, 0xFF, 0x01,
      0xFF]
    8 43 3 commandWitness /\
  Witnessed (programOf [
      statementOf (.node (.sum [.plus, .minus]) [a, b, c]),
      statementOf (.node (.product [.times, .over]) [a, b, c]),
      statementOf (.node (.record [named "b", named "a"]) [one, numeral 2]),
      statementOf (.node (.substitute [named "y", identX]) [x, one, numeral 2])])
    [0x01, 0x4B, 0x04, 0xFF, 0x1B, 0x06, 0x03, 0xFF, 0x00, 0x01, 0x03, 0x01, 0xFF, 0x61, 0x03,
      0x01, 0xFF, 0x62, 0x03, 0x01, 0xFF, 0x63, 0x1B, 0x07, 0x03, 0xFF, 0x00, 0x01, 0x03, 0x01,
      0xFF, 0x61, 0x03, 0x01, 0xFF, 0x62, 0x03, 0x01, 0xFF, 0x63, 0x1B, 0x12, 0x02, 0xFF, 0x01,
      0xFF, 0x62, 0x01, 0xFF, 0x61, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x00, 0x02, 0xFF, 0x01, 0xFF,
      0x1B, 0x0B, 0x02, 0xFF, 0x01, 0xFF, 0x79, 0x01, 0xFF, 0x78, 0x03, 0x01, 0xFF, 0x78, 0x00,
      0x01, 0xFF, 0x01, 0xFF, 0x00, 0x02, 0xFF, 0x01, 0xFF]
    21 55 3 /\
  Witnessed (.function (.mk (.mk (named "g") .delayed []) (blockOf [.node .ret [numeral 0]]) []))
    [0x01, 0x4A, 0x01, 0xFF, 0x67, 0x01, 0xFF, 0x01, 0xFF, 0x1F, 0x00, 0xFF, 0x01, 0xFF, 0xFF]
    4 13 3 /\
  Witnessed (.function (.mk (.mk (named "h") .immediate [identX])
      (.node (.sum [.plus]) [x, a])
      [(named "a", .atom (.number fracHalf)), (named "b", .list [.text ['x']])]))
    [0x01, 0x4A, 0x01, 0xFF, 0x68, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x78, 0x06, 0x02, 0xFF, 0x00,
      0x03, 0x01, 0xFF, 0x78, 0x03, 0x01, 0xFF, 0x61, 0x02, 0xFF, 0x01, 0xFF, 0x61, 0x17, 0x00,
      0x01, 0xFF, 0x02, 0xFF, 0x01, 0xFF, 0x62, 0x45, 0x01, 0xFF, 0x44, 0x01, 0xFF, 0x78]
    8 39 3 /\
  Witnessed (.stream (.mk keyWitness (by decide) 300 [0, 7]))
    [0x01, 0x4D, 0x01, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B,
      0x0C, 0x0D, 0x0E, 0x0F, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A,
      0x1B, 0x1C, 0x1D, 0x1E, 0x1F, 0x2D, 0x01, 0xFF, 0x02, 0xFF, 0xFF, 0x07, 0xFF]
    1 64 0 /\
  Witnessed (.iterator (.apply .map range squareFunction))
    [0x01, 0x49, 0x02, 0xFF, 0x01, 0x00, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0x01, 0xFF, 0x05, 0xFF,
      0x02, 0xFF, 0x73, 0x71, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x78, 0x05, 0x03, 0x01, 0xFF, 0x78,
      0x00, 0x02, 0xFF, 0x01, 0xFF, 0xFF]
    11 75 4 /\
  Witnessed (.iterator (.apply .filter range squareFunction))
    [0x01, 0x49, 0x02, 0xFF, 0x01, 0x00, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0x01, 0xFF, 0x06, 0xFF,
      0x02, 0xFF, 0x73, 0x71, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x78, 0x05, 0x03, 0x01, 0xFF, 0x78,
      0x00, 0x02, 0xFF, 0x01, 0xFF, 0xFF]
    11 74 4 /\
  Witnessed (.iterator (.apply .filter (.leaf (.count 0 1)) squareFunction))
    [0x01, 0x49, 0x02, 0xFF, 0x02, 0x00, 0xFF, 0x00, 0x01, 0xFF, 0x06, 0xFF, 0x02, 0xFF, 0x73,
      0x71, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x78, 0x05, 0x03, 0x01, 0xFF, 0x78, 0x00, 0x02, 0xFF,
      0x01, 0xFF, 0xFF]
    10 67 4 /\
  (forall v, List.Mem v [
      programOf [statementOf (.node (.commandcall (commandNamed "col-field")
        [.value, .word (named "pi")]) [x])],
      programOf [statementOf (variableOf (named "true"))]] ->
    readWitness v.encode commandWitness = .ok v) /\
  (forall v, List.Mem v [
      programOf [],
      programOf [.node .ret [one], statementOf one],
      programOf [statementOf (.node (.list 1) [.node (.usercall (named "f") 0) []])],
      .function (.mk (.mk (named "f") .immediate []) (leafOf (.list 0)) []),
      .function (.mk (.mk (named "f") .immediate [])
        (.node (.call (named "g") 1) [leafOf (.list 0)]) []),
      programOf [statementOf (leafOf (.number 1 3))],
      programOf [.node (.letIn (named "pi")) [one]],
      programOf [statementOf (.node (.usercall (named "sin") 1) [one])],
      programOf [statementOf (.node (.commandcall (commandNamed "col-len") [.value]) [x])],
      .function (.mk (.mk (named "f") .immediate [identX, identX]) x []),
      .function (.mk (.mk (named "f") .immediate []) one
        [(named "b", valueTrue), (named "a", valueTrue)])] ->
    readWitness (version :: v.encodeBody) commandWitness = .error .invalid) /\
  (forall body, List.Mem body [
      [0x4B, 0x01, 0xFF, 0x1B, 0x23], [0x4B, 0x01, 0xFF, 0x1B, 0xC0],
      [0x4B, 0x01, 0xFF, 0x1B, 0x06, 0x02, 0xFF, 0x02, 0x02, 0x02],
      [0x4B, 0x01, 0xFF, 0x1B, 0x22, 0x01, 0xFF, 0x66, 0x01, 0xFF, 0x02, 0x02],
      [0x4B, 0x01, 0xFF, 0x1B, 0x22, 0x04, 0xFF, 0x63, 0x6F, 0x6C, 0x2D] ++ encodeNat (10 ^ 12),
      0x4D :: 0x02 :: keyWitness.map UInt8.toNat ++ [0xFF, 0xFF]] ->
    readWitness (version :: body) commandWitness = .error .invalid) /\
  DataValue.decode witnessReval [] { collectionLimits with maxIntegerBits := 8 }
    [0x01, 0x4B, 0x01, 0xFF, 0x1B, 0x13, 0x03, 0xFF, 0x01, 0x00, 0x01, 0xFF, 0x01, 0x00, 0x01,
      0xFF, 0x01, 0x00, 0x02, 0x02, 0xFF, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x00, 0x01, 0xFF, 0x01,
      0xFF, 0x00, 0x01, 0xFF, 0x01, 0xFF] = .error .invalid /\
  readWitness [0x01, 0x4B, 0x01, 0xFF, 0x1B, 0x12, 0x03, 0xFF, 0x01, 0xFF, 0x78, 0x01, 0xFF,
    0x78, 0x00, 0x02, 0xFF] = .error .invalid /\
  readWitness [0x01, 0x4A, 0x01, 0xFF, 0x66, 0x00, 0xFF, 0x02, 0x01, 0xFF, 0x01, 0xFF, 0x61,
    0xC0] = .error .unsupported /\
  readWitness (encodeTable [.leaf (.range 0 2 1), .leaf (.range 0 2 1),
    .apply .map 0 squareFunction]) = .error .invalid /\
  DataValue.decode witnessReval [] { collectionLimits with maxInputBytes := 4096 }
    ([0x01, 0x49, 0x02, 0xFF, 0x01, 0x00, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0x01, 0xFF, 0x05, 0xFF] ++
      (DataValue.function squareFunction).encodeBody) = .error .invalid /\
  (let v := programOf [statementOf (Nat.repeat (fun t => .node .negate [t]) 4 one)];
    v.depth witnessReval = 6 /\
    DataValue.decode witnessReval [] { collectionLimits with maxDepth := 6 } v.encode = .ok v /\
    DataValue.decode witnessReval [] { collectionLimits with maxDepth := 5 } v.encode =
      .error (.resourceLimit .depth)) /\
  readWitness (programOf [.node (.letIn (named "pi")) [one],
    statementOf (numeral (2 ^ 256))]).encode = .error (.resourceLimit .integerBits) /\
  readWitness ([0x01, 0x4B, 0x01, 0xFF, 0x1B, 0x22, 0x01, 0xFF, 0x66] ++ encodeNat (10 ^ 12)) =
    .error (.resourceLimit .nodes) /\
  readWitness (DataValue.stream (.mk keyWitness (by decide) (2 ^ 64) [])).encode =
    .error (.resourceLimit .integerBits) /\
  (let v := DataValue.stream (.mk keyWitness (by decide) 0 [1, 2, 3]);
    DataValue.decode witnessReval [] { collectionLimits with maxDepth := 3 } v.encode = .ok v /\
    DataValue.decode witnessReval [] { collectionLimits with maxDepth := 2 } v.encode =
      .error (.resourceLimit .depth)) /\
  (let v := programOf [statementOf (leafOf (.number 1 3))];
    v.Spelled /\ Not v.WellFormed) /\
  ApplyLaws witnessReval commandWitness squares /\
  (let s : Stage DataValue := .apply .map range squareFunction;
    s.outcomes squares 3 = [.yields (.ofInt 0), .yields (.ofInt 1), .done] /\
    exists t, readWitness (DataValue.iterator (s.after squares 1)).encode = .ok (.iterator t) /\
      t.outcomes squares 2 = [.yields (.ofInt 1), .done]) /\
  (let s : Stage DataValue := .apply .filter range squareFunction;
    s.outcomes nonzeros 3 = [.skips, .yields (.ofInt 1), .done] /\
    s.advance noResults = (.stops, s)) /\
  witnessReval.AcceptsIntegers /\
  (let s : Stage DataValue := .zip range (.apply .filter range squareFunction) none;
    s.outcomes nonzeros 3 = [.skips, .skips, .yields (.tuple [.ofInt 0, .ofInt 1])] /\
    Witnessed (.iterator (s.after nonzeros 2))
      [0x01, 0x49, 0x04, 0xFF, 0x01, 0x00, 0x01, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0x01, 0xFF, 0x01,
        0x00, 0x01, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0x01, 0xFF, 0x06, 0x01, 0xFF, 0x02, 0xFF, 0x73,
        0x71, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x78, 0x05, 0x03, 0x01, 0xFF, 0x78, 0x00, 0x02, 0xFF,
        0x01, 0xFF, 0xFF, 0x03, 0xFF, 0x02, 0xFF, 0x01, 0x00, 0x05, 0xFF, 0x17, 0x00, 0xFF, 0x01,
        0xFF]
      17 137 5)

end Kalyx.Statements.Encoding

end
