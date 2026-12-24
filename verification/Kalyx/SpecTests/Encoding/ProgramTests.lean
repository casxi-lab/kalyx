module

public meta import Kalyx.Spec.Encoding.CompositeEntryPoints
meta import all Kalyx.SpecTests.Encoding.Tests
meta import all Kalyx.SpecTests.Encoding.CollectionTests

/-!
# Executable specification tests for programs, user functions and streams

Concrete `#guard` tests of the third part of the encoding:
* every shape of the syntax with its bytes, costs and depths;
* what is refused where it is read: shapes in other positions, codes outside the tables,
  illegal numbers and counts, repeated names, and the spelling of commands and words;
* what is refused last: names with a meaning of their own, the arguments of registered
  functions, and commands that the table does not allow;
* user functions with their captures, random streams, and the stages that apply a function,
  with their forecasts and steps;
* stored values and the context-accounted entry points for the nine kinds that are not atoms.

The parameter `strict`, the table `commands` and the helpers are those of the tests of the
first two parts.
-/

namespace Kalyx.SpecTests.Encoding.Programs

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits MapKey Truth)
open Kalyx.Spec.Context (CoreState)
open Kalyx.Spec.Encoding
open Kalyx.SpecTests.Encoding
open Kalyx.SpecTests.Encoding.Collections

/-! ## Fixtures -/

meta def hexDigit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
/-- Bytes from their hexadecimal digits. -/
meta def hex (s : String) : List Byte :=
  (s.splitOn " ").map fun w => w.toList.foldl (fun n c => 16 * n + hexDigit c) 0
/-- A canonical value with its bytes, its cost and its depth, which it needs in full. -/
meta def sample (v : DataValue) (bytes : String) (nodes size depth : Nat) : Bool :=
  v.encode == hex bytes && costs v nodes size depth

meta def leaf (shape : Shape) : SyntaxTree := .node shape []
meta def lit (n : Nat) : SyntaxTree := leaf (.number n 1)
meta def var (s : String) : SyntaxTree := leaf (.symbol (ident s))
meta def add (a b : SyntaxTree) : SyntaxTree := .node (.sum [.plus]) [a, b]
meta def square (t : SyntaxTree) : SyntaxTree := .node .power [t, lit 2]
meta def use (f : String) (args : List SyntaxTree) : SyntaxTree :=
  .node (.usercall (ident f) args.length) args
meta def run (command : String) (operands : List Operand) (values : List SyntaxTree) :
    SyntaxTree :=
  .node (.commandcall (row command none).name operands) values
meta def word (s : String) : Operand := .word (ident s)
meta def stmt (t : SyntaxTree) : SyntaxTree := .node .expr [t]
meta def give (t : SyntaxTree) : SyntaxTree := .node .ret [t]
meta def letIn (x : String) (t : SyntaxTree) : SyntaxTree := .node (.letIn (ident x)) [t]
meta def block (ts : List SyntaxTree) : SyntaxTree := .node (.block ts.length) ts
meta def prog (ts : List SyntaxTree) : DataValue := .program (block ts)
/-- A program of one expression. -/
meta def only (t : SyntaxTree) : DataValue := prog [stmt t]
/-- The program of one expression is refused. -/
meta def refusedAt (t : SyntaxTree) : Bool := refused (only t)
/-- A number that exceeds `maxIntegerBits` of `big`. -/
meta def huge : SyntaxTree := lit (2 ^ 4096)

meta def func (name : String) (params : List String) (body : SyntaxTree)
    (captures : List (Prod Ident DataValue) := []) : Func DataValue :=
  .mk (.mk (ident name) .immediate (params.map ident)) body captures
meta def procedure (name : String) (statements : List SyntaxTree)
    (captures : List (Prod Ident DataValue) := []) : Func DataValue :=
  .mk (.mk (ident name) .delayed []) (block statements) captures

/-! ## Programs -/

#guard sample (only (lit 1))
    "01 4b 01 ff 1b 00 01 ff 01 ff"
    4 13 2
meta def product : DataValue :=
  prog [letIn "x" (lit 2), give (.node (.product [.times]) [var "x", var "x"])]
#guard sample product
    "01 4b 02 ff 1c 01 ff 78 00 02 ff 01 ff 1f 07 02 ff 00 03 01 ff 78 03 01 ff 78"
    8 19 3
#guard sample (prog [.node .ifThen [.node (.comparison .eq) [var "x", lit 0], block [stmt (lit 1)],
      block [give (use "f" [var "x"])]]])
    "01 4b 01 ff 20 15 00 03 01 ff 78 00 ff 01 ff 01 ff 1b 00 01 ff 01 ff 01 ff 1f 21 01 ff 66 01 \
    ff 03 01 ff 78"
    13 21 4
#guard sample (prog [.node (.forIn (ident "k")) [.node (.list 2) [lit 1, lit 2],
      block [stmt (add (var "k") (lit 1))]], stmt (lit 0)])
    "01 4b 02 ff 1e 01 ff 6b 10 02 ff 00 01 ff 01 ff 00 02 ff 01 ff 01 ff 1b 06 02 ff 00 03 01 ff \
    6b 00 01 ff 01 ff 1b 00 ff 01 ff"
    13 40 4
#guard sample (prog [.node (.localfn (.mk (ident "g") .immediate [idX])) [square (var "x")],
      stmt (use "g" [lit 3])])
    "01 4b 02 ff 1d 01 ff 67 00 01 ff 01 ff 78 05 03 01 ff 78 00 02 ff 01 ff 1b 21 01 ff 67 01 ff \
    00 03 ff 01 ff"
    10 32 4
#guard sample (prog [stmt (leaf (.text "a\u00E9".toList)),
      stmt (.node .negate [leaf (.number 3 2)])])
    "01 4b 02 ff 1b 0f 03 ff 61 c3 a9 1b 04 00 03 ff 02 ff"
    7 26 3
#guard sample (prog ([.node (.call (ident "sin") 1) [leaf (.constant .pi)], leaf .undefined,
      .node (.derivative idX) [square (var "x"), lit 1],
      .node (.substitute [idX]) [var "x", lit 1],
      .node .root [.node (.sum [.minus]) [square (var "x"), lit 2], lit 1],
      .node .croot [add (square (var "x")) (lit 1), lit 0]].map stmt))
    "01 4b 06 ff 1b 08 03 ff 73 69 6e 01 ff 01 00 1b 02 1b 0a 01 ff 78 05 03 01 ff 78 00 02 ff 01 \
    ff 00 01 ff 01 ff 1b 0b 01 ff 01 ff 78 03 01 ff 78 00 01 ff 01 ff 1b 0c 06 02 ff 01 05 03 01 \
    ff 78 00 02 ff 01 ff 00 02 ff 01 ff 00 01 ff 01 ff 1b 0d 06 02 ff 00 05 03 01 ff 78 00 02 ff \
    01 ff 00 01 ff 01 ff 00 ff 01 ff"
    33 80 5
#guard sample (only (.node .piecewise [.node (.and 2) [.node .defined [var "x"],
      .node (.or 2) [.node .not [.node (.property .real) [var "x"]], leaf (.ctrue true)]],
      lit 1, lit 2]))
    "01 4b 01 ff 1b 09 19 02 ff 17 03 01 ff 78 1a 02 ff 18 16 01 03 01 ff 78 14 01 00 01 ff 01 ff \
    00 02 ff 01 ff"
    14 22 7
#guard sample (only (.node (.tuple 3) [leaf (.truth true), .node (.record [idA]) [lit 1],
      .node (.map [.bool false, .integer 2, .text "b"]) [lit 1, lit 3, lit 4]]))
    "01 4b 01 ff 1b 11 03 ff 0e 01 12 01 ff 01 ff 61 00 01 ff 01 ff 13 03 ff 00 00 01 00 02 ff 02 \
    01 ff 62 00 01 ff 01 ff 00 03 ff 01 ff 00 04 ff 01 ff"
    11 65 4

-- An empty block, and statements behind a `return` and an `if`.
#guard refused (prog []) && refused (prog [give (lit 1), stmt (lit 1)]) &&
  refused (prog [.node .ifThen [leaf (.ctrue true), block [stmt (lit 1)], block [stmt (lit 1)]],
    stmt (lit 1)])
-- An expression as a statement and a statement as an expression, a number as a condition of
-- `piecewise` and of `and`, and a condition as an expression.
#guard refused (prog [lit 1]) && refusedAt (letIn "x" (lit 1)) &&
  refusedAt (.node .piecewise [lit 1, lit 1, lit 1]) &&
  refusedAt (.node .piecewise [.node (.and 2) [lit 1, leaf (.ctrue true)], lit 1, lit 1]) &&
  refusedAt (leaf (.ctrue true))
-- Calls of user functions and commands inside an expression.
#guard [use "f" [], run "iter-product" [] []].all fun t =>
  keeps big (only t) && refusedAt (.node (.list 1) [t]) && refusedAt (add t (lit 1)) &&
    refusedAt (.node (.call (ident "f") 1) [t])
-- The first code outside each table, after the last one inside it.
#guard
  let small (bytes : List Byte) := (only (lit 1)).encodeBody.take 4 ++ bytes
  let condition (bytes : List Byte) := [0x4B, 0x01, 0xFF, 0x20] ++ bytes ++
    [0x01, 0xFF, 0x1B, 0x02, 0x01, 0xFF, 0x1B, 0x02]
  let tables : List (Prod (Byte -> List Byte) Byte) :=
    [(fun c => small [0x06, 0x02, 0xFF, c, 0x02, 0x02], 0x02),
      (fun c => small [0x07, 0x02, 0xFF, c, 0x02, 0x02], 0x02), (fun c => small [0x0E, c], 0x02),
      (fun c => condition [0x15, c, 0x02, 0x02], 0x06), (fun c => condition [0x16, c, 0x02], 0x09),
      (fun c => condition [0x14, c], 0x02), (fun c => small [0x01, c], 0x02),
      (fun c => [0x4B, 0x01, 0xFF, 0x1D, 0x01, 0xFF, 0x66, c, 0xFF, 0x01, 0xFF, 0x1B, 0x02], 0x02)]
  tables.all fun e => read (version :: e.1 (e.2 - 1)) != .error .invalid && bad (e.1 e.2)
#guard bad [0x4B, 0x01, 0xFF, 0x1B, 0x23] && bad [0x4B, 0x01, 0xFF, 0x1B, 0xC0] &&
  bad [0x4A, 0x01, 0xFF, 0x66, 0x02, 0xFF, 0x02, 0xFF]

-- The relations and the properties by their codes.
#guard
  let test (condition : SyntaxTree) := (prog [.node .ifThen [condition, block [stmt (lit 1)],
    block [stmt (lit 1)]]]).encodeBody.drop 4
  let relations : List Relation := [.eq, .ne, .lt, .le, .gt, .ge]
  let properties : List Property := [.complex, .real, .integer, .positive, .negative,
    .nonnegative, .nonpositive, .zero, .nonzero]
  relations.map (fun r => (test (.node (.comparison r) [lit 1, lit 1])).take 2) ==
      (List.range 6).map (fun c => [0x15, c]) &&
    properties.map (fun p => (test (.node (.property p) [lit 1])).take 2) ==
      (List.range 9).map (fun c => [0x16, c])
-- The constants `pi` and `i`, whose names have 2 bytes and 1.
#guard (only (leaf (.constant .pi))).encodeBody.drop 4 == [0x01, 0x00] &&
  (only (leaf (.constant .imagI))).encodeBody.drop 4 == [0x01, 0x01] &&
  costs (only (leaf (.constant .pi))) 4 10 2 && costs (only (leaf (.constant .imagI))) 4 9 2

-- Numbers in lowest terms whose denominator has no other prime factor than 2 and 5.
#guard [(1, 3), (2, 2), (1, 15), (1, 7), (1, 0), (0, 2)].all fun q =>
  refusedAt (leaf (.number q.1 q.2))
#guard [(0, 1), (3, 2), (1, 4), (1, 5), (1, 10), (7, 8), (1, 1250), (3, 2 ^ 20 * 5 ^ 3)].all
  fun q => keeps big (only (leaf (.number q.1 q.2)))
-- Too few operands.
#guard refusedAt (.node (.sum []) [lit 1]) && refusedAt (.node (.product []) [lit 1]) &&
  refusedAt (.node .piecewise [.node (.and 1) [leaf (.ctrue true)], lit 1, lit 1]) &&
  refusedAt (.node .piecewise [.node (.or 1) [leaf (.ctrue true)], lit 1, lit 1]) &&
  refusedAt (.node (.substitute []) [lit 1]) &&
  bad [0x4B, 0x01, 0xFF, 0x1B, 0x06, 0xFF] && bad [0x4B, 0x01, 0xFF, 0x1B, 0x07, 0xFF]
-- No element, one, and more than two.
#guard ([Shape.list 0, .tuple 0, .record [], .map [], .call (ident "f") 0,
    .usercall (ident "f") 0].all fun shape => keeps big (only (leaf shape))) &&
  keeps big (only (.node (.tuple 1) [lit 1])) &&
  keeps big (only (.node (.sum [.plus, .minus]) [lit 1, lit 2, lit 3])) &&
  keeps big (only (.node .piecewise [.node (.or 3) (List.replicate 3 (leaf (.ctrue true))), lit 1,
    lit 1]))

-- Repeated names and keys are refused, also when others stand between them, and where they are
-- read, also when a later one exceeds a limit; the order of the source is kept.
#guard refusedAt (.node (.record [idA, idB, idA]) [lit 1, lit 1, lit 1])
#guard
  let fails (limits : Limits) (body : String) :=
    DataValue.decode strict commands limits (hex body) == .error .invalid
  fails { big with maxIntegerBits := 8 } ("01 4b 01 ff 1b 13 03 ff 01 00 01 ff 01 00 01 ff " ++
      "01 00 02 02 ff 00 01 ff 01 ff 00 01 ff 01 ff 00 01 ff 01 ff") &&
    ["01 4b 01 ff 1b 12 03 ff 01 ff 78 01 ff 78", "01 4b 01 ff 1b 0b 03 ff 01 ff 78 01 ff 78",
      "01 4b 01 ff 1d 01 ff 66 00 03 ff 01 ff 78 01 ff 78",
      "01 4a 01 ff 66 00 03 ff 01 ff 78 01 ff 78", "01 4a 01 ff 66 00 02 ff 01 ff 66"].all
        fun body => fails big (body ++ " a0 b2 4e 3c ff")
#guard
  let shapes : List (Prod (Prod Shape Shape) (List SyntaxTree)) :=
    [((.record [idA, idA], .record [idB, idA]), []),
      ((.map [.text "a", .text "a"], .map [.text "b", .bool true]), []),
      ((.substitute [idA, idA], .substitute [idX, idA]), [lit 7])]
  shapes.all fun e => refusedAt (.node e.1.1 (e.2 ++ [lit 1, lit 2])) &&
    keeps big (only (.node e.1.2 (e.2 ++ [lit 1, lit 2])))
#guard
  let sum (names : List Ident) := only (.node (.record names) [lit 1, lit 1])
  keeps big (sum [idA, idB]) && keeps big (sum [idB, idA]) &&
    (sum [idA, idB]).encode != (sum [idB, idA]).encode
-- The keys of a literal cost their bytes: 1, `|z| + 4`, and those of the text; an operand of
-- a product costs 1.
#guard
  let parts (n : Nat) := List.replicate n (leaf .undefined)
  costs (only (.node (.map [.bool true, .integer 300, .text "\u00E9"]) (parts 3))) 7 59 3 &&
    costs (only (.node (.record [ident "ab", ident "c"]) (parts 2))) 6 37 3 &&
    costs (only (.node (.product [.over, .times]) (parts 3))) 7 38 3

/-! ## Names -/

/-- The names that no user function takes. -/
meta def taken : List String :=
  ("pi i undefined sin cos tan asin acos atan exp log sqrt rootn abs piecewise derivative " ++
    "substitute root croot list tuple record map not and or defined is_complex is_real " ++
    "is_integer is_positive is_negative is_nonnegative is_nonpositive is_zero is_nonzero " ++
    "true false").splitOn " "
#guard taken.length == 38 && taken.all fun name =>
  refused (.function (func name ["x"] (lit 1))) && refusedAt (use name [lit 1]) &&
    refused (prog [.node (.localfn (.mk (ident name) .delayed [])) [block [stmt (lit 1)]]])
-- The three reserved names in the other places, and one of the others there.
#guard ["pi", "i", "undefined"].all fun name =>
  [prog [letIn name (lit 1)], prog [.node (.forIn (ident name)) [lit 1, block [stmt (lit 1)]]],
    only (var name), only (.node (.derivative (ident name)) [lit 1, lit 1]),
    only (.node (.substitute [ident name]) [lit 1, lit 1]),
    .function (func "f" [name] (lit 1))].all refused
#guard [prog [letIn "list" (lit 1)],
  prog [.node (.forIn (ident "sin")) [lit 1, block [stmt (lit 1)]]], only (var "true"),
  .function (func "f" ["sin"] (lit 1)), only (.node (.record [idPi]) [lit 1]),
  only (.node (.derivative (ident "sin")) [lit 1, lit 1]),
  only (.node (.substitute [ident "sin"]) [lit 1, lit 1])].all (keeps big)
-- Calls inside an expression: the registered functions with their numbers of arguments, and
-- every other name of the list with none.
#guard
  let call (f : String) (n : Nat) := only (.node (.call (ident f) n) (List.replicate n (lit 1)))
  let one := ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs"]
  one.all (fun f => keeps big (call f 1) && refused (call f 0) && refused (call f 2)) &&
    keeps big (call "rootn" 2) && refused (call "rootn" 1) && refused (call "rootn" 3) &&
    (taken.filter fun f => !one.contains f && f != "rootn").all (fun f =>
      refused (call f 1) && refused (call f 2)) &&
    keeps big (call "f" 0) && keeps big (call "f" 3)
-- The conditions on names come after every limit.
#guard over big (prog [letIn "pi" (lit 1), stmt huge]) .integerBits
-- `true` as the condition of an `if` is a condition or an expression.
#guard
  let test (t : SyntaxTree) := prog [.node .ifThen [t, block [stmt (lit 1)], block [stmt (lit 2)]]]
  keeps big (test (leaf (.ctrue true))) && keeps big (test (leaf (.truth true))) &&
    (test (leaf (.ctrue true))).encode != (test (leaf (.truth true))).encode
#guard
  let deep := only (Nat.repeat (fun t => .node .negate [t]) 4 (lit 1))
  deep.depth strict == 6 && keeps { big with maxDepth := 6 } deep &&
    over { big with maxDepth := 5 } deep .depth

/-! ## Commands -/

meta def field (r w : String) : SyntaxTree := run "col-field" [.value, word w] [var r]
#guard sample (only (field "r" "then"))
    "01 4b 01 ff 1b 22 09 ff 63 6f 6c 2d 66 69 65 6c 64 02 ff 00 01 04 ff 74 68 65 6e 03 01 ff 72"
    6 22 3
#guard (field "r" "then").cost == Storage.mk 3 14 && (field "r" "then").depth == 2
#guard sample (only (run "iter-product" [] []))
    "01 4b 01 ff 1b 22 0c ff 69 74 65 72 2d 70 72 6f 64 75 63 74 ff"
    4 20 2
#guard sample (only (run "precision" [.value, word "nearest", .value, .value]
      [lit 40, lit 1, lit 0]))
    "01 4b 01 ff 1b 22 09 ff 70 72 65 63 69 73 69 6f 6e 04 ff 00 01 07 ff 6e 65 61 72 65 73 74 00 \
    00 00 28 ff 01 ff 00 01 ff 01 ff 00 ff 01 ff"
    8 43 3
#guard sample (only (run "col-elem" [.value, .value]
      [run "iter-collect" [.value] [var "s"], use "f" [lit 0]]))
    "01 4b 01 ff 1b 22 08 ff 63 6f 6c 2d 65 6c 65 6d 02 ff 00 00 22 0c ff 69 74 65 72 2d 63 6f 6c \
    6c 65 63 74 01 ff 00 03 01 ff 73 21 01 ff 66 01 ff 00 ff 01 ff"
    8 34 4

-- A command outside the table, a wrong number of operands, an operand of the other kind, and
-- a word that is not one of `precision`.
#guard [run "simplify" [.value] [var "x"], run "col-field" [.value] [var "r"],
  run "col-field" [.value, word "then", .value] [var "r", var "s"],
  run "col-field" [.value, .value] [var "r", var "s"], run "col-len" [word "s"] [],
  run "precision" [.value, word "closest"] [lit 40]].all refusedAt
#guard over big (prog [stmt (run "simplify" [.value] [var "x"]), stmt huge]) .integerBits
-- The name of a command is not one of a function, so a table may have a command `list`.
#guard
  let v := only (run "list" [] [])
  DataValue.decode strict [row "list" none] big v.encode == .ok v
-- An identifier, and parts of a hyphen and at least one letter, digit or underscore.
#guard ["a-1-b_c", "a1", "a-b1", "a-_b", "_x", "Ab", "a-B", "aB", "a-bC"].all validCommand
-- The spelling is checked where it is read, before the limits of what follows.
#guard
  let program (name : String) (operands : List Byte) :=
    read ([0x01, 0x4B, 0x02, 0xFF, 0x1B, 0x22] ++ encodeText name.toList ++ [0x01, 0xFF] ++
      operands ++ (stmt huge).encode)
  let one := 0x00 :: (lit 1).encode
  let words (s : String) := 0x01 :: encodeText s.toList
  ["col-len", "a-1-b", "a_"].all (fun s => program s one == .error (.resourceLimit .integerBits)) &&
    program "f" (words "a") == .error (.resourceLimit .integerBits) &&
    ["col-", "-len", "col--len", "1col", "", "a b", "a.b", "a\u00E9", "a-b.c", "a-.b", ".a", " a",
      "\u00E9a"].all (fun s => program s one == .error .invalid) &&
    program "f" (0x02 :: (lit 1).encode) == .error .invalid &&
    ["1a", "", "a-b"].all fun s => program "f" (words s) == .error .invalid
-- Words are data, and `run` is a name like others.
#guard ["true", "pi", "list"].all (fun w => keeps big (only (field "r" w))) &&
  keeps big (prog [letIn "run" (lit 1), stmt (var "run")])
-- The same bytes under a table with one row more and one with a row less.
#guard
  let more := commands ++ [row "round" (some [3]) [(1, some [ident "up", ident "down"])]]
  let less := commands.filter fun r => r.name.name != "col-field"
  let round := only (run "round" [.value, word "up", .value] [var "x", lit 8])
  let results (v : DataValue) := [commands, more, less].map fun table =>
    DataValue.decode strict table big v.encode == .ok v
  results (only (field "r" "then")) == [true, true, false] && results round == [false, true, false]
#guard DataValue.decode strict commands { big with maxNodes := 100 }
    ([0x01, 0x4B, 0x01, 0xFF, 0x1B, 0x22] ++ encodeText "iter-product".toList ++
      encodeNat (10 ^ 12)) == .error (.resourceLimit .nodes)

/-! ## User functions -/

meta def sq : Func DataValue := func "sq" ["x"] (square (var "x"))
#guard sample (.function sq)
    "01 4a 02 ff 73 71 00 01 ff 01 ff 78 05 03 01 ff 78 00 02 ff 01 ff ff"
    5 18 3
meta def zero : Func DataValue := procedure "g" [give (lit 0)]
#guard sample (.function zero)
    "01 4a 01 ff 67 01 ff 01 ff 1f 00 ff 01 ff ff"
    4 13 3
meta def plusA (a : DataValue) : Func DataValue :=
  func "h" ["x"] (add (var "x") (var "a")) [(idA, a), (ident "b", .list [str "x"])]
meta def captured : DataValue := .function (plusA halfV)
#guard sample captured
    "01 4a 01 ff 68 00 01 ff 01 ff 78 06 02 ff 00 03 01 ff 78 03 01 ff 61 02 ff 01 ff 61 17 00 01 \
    ff 02 ff 01 ff 62 45 01 ff 44 01 ff 78"
    8 39 3
#guard sample (.function (func "k" [] (lit 1) [(ident "f", captured)]))
    "01 4a 01 ff 6b 00 ff 00 01 ff 01 ff 01 ff 01 ff 66 4a 01 ff 68 00 01 ff 01 ff 78 06 02 ff 00 \
    03 01 ff 78 03 01 ff 61 02 ff 01 ff 61 17 00 01 ff 02 ff 01 ff 62 45 01 ff 44 01 ff 78"
    10 54 4
#guard sample (.function (procedure "read" [stmt (field "r" "field")]
      [(ident "r", .record [(ident "field", num 1)])]))
    "01 4a 04 ff 72 65 61 64 01 ff 01 ff 1b 22 09 ff 63 6f 6c 2d 66 69 65 6c 64 02 ff 00 01 05 ff \
    66 69 65 6c 64 03 01 ff 72 01 ff 01 ff 72 47 01 ff 05 ff 66 69 65 6c 64 17 00 01 ff 01 ff"
    8 46 4

-- Repeated parameters, a parameter with the name of the function, an empty name, and `1a`.
#guard refused (.function (func "f" ["x", "x"] (lit 1))) &&
  refused (.function (func "f" ["f"] (lit 1))) && bad (0x4A :: hex "ff 00 ff 02 ff") &&
  bad (0x4A :: hex "02 ff 31 61 00 ff 02 ff") &&
  read (0x01 :: 0x4A :: hex "02 ff 61 31 00 ff 02 ff") ==
    .ok (.function (func "a1" [] (leaf .undefined)))
-- Captures out of order and repeated; the encoder brings them into order.
#guard
  let f (names : List String) := DataValue.function
    (func "f" [] (lit 1) (names.map fun x => (ident x, yes)))
  refused (f ["b", "a"]) && refused (f ["a", "a"]) && keeps big (f ["a", "b"]) &&
    (f ["b", "a"]).encode == (f ["a", "b"]).encode
-- What the body of an immediate function does not hold, itself or in a call.
#guard [leaf (.list 0), leaf (.tuple 0), leaf (.record []), leaf (.map []), leaf (.text []),
    leaf (.truth true), use "g" [], run "iter-product" [] []].all fun t =>
  refused (.function (func "f" [] t)) &&
    refused (.function (func "f" [] (.node (.call (ident "g") 1) [t]))) &&
    keeps big (.function (procedure "f" [stmt t]))
-- Captures are part of the value.
#guard
  let other := DataValue.function (plusA (.atom (.number third)))
  other.encode != captured.encode && other.digest id != captured.digest id &&
    match read captured.encode with
    | .ok (.function f) => f.captures.map Prod.snd == [halfV, .list [str "x"]]
    | _ => false
#guard bad captured.encodeBody.dropLast && bad (captured.encodeBody ++ [0x00]) && bad [0x4A] &&
  read (version :: captured.encodeBody.take 27 ++ [0xC0]) == .error .unsupported
-- A function that the library cannot hold inside a list.
#guard refused (.list [.function (func "sin" [] (lit 1))]) &&
  refused (.list [.function (func "f" [] (var "pi"))])

-- The name of a function, a parameter and a captured name are compared with `maxInputBytes`,
-- and so are a key of a record, a key of a map and a text.
#guard
  let long := String.ofList (List.replicate 300 'a')
  [.function (func long [] (lit 1)), .function (func "f" [long] (lit 1)),
      .function (func "f" [] (lit 1) [(ident long, yes)]), .record [(ident long, yes)],
      .map [(.text long, yes)], str long].all fun v : DataValue =>
    v.checkFields strict (wireLimits { big with maxInputBytes := 256 }) == some .inputBytes &&
      v.checkFields strict (wireLimits { big with maxInputBytes := 300 }) == none

/-! ## What is checked first -/

meta def under (limits : Limits) (bytes : String) : Option Rejection :=
  rejection (DataValue.decode strict commands limits (hex bytes))
-- Every number of parts is compared, where it is read, with the nodes that are left then. When
-- 5 are left, 5 parts may follow, and the input ends there; 6 and 10^12 may not. Next to each
-- input stand the nodes that are charged before the number is read.
#guard
  let heads : List (Prod String Nat) := [("01 45", 1), ("01 46", 1), ("01 47", 1), ("01 48", 1),
    ("01 49", 1), ("01 4b", 1), ("01 4b 01 ff 1b 06", 3), ("01 4b 01 ff 1b 07", 3),
    ("01 4b 01 ff 1b 08 01 ff 66", 3), ("01 4b 01 ff 1b 09 19", 4), ("01 4b 01 ff 1b 09 1a", 4),
    ("01 4b 01 ff 1b 0b", 3), ("01 4b 01 ff 1b 10", 3), ("01 4b 01 ff 1b 11", 3),
    ("01 4b 01 ff 1b 12", 3), ("01 4b 01 ff 1b 13", 3), ("01 4b 01 ff 1b 21 01 ff 66", 3),
    ("01 4b 01 ff 1b 22 01 ff 66", 3), ("01 4a 01 ff 66 00", 0), ("01 4a 01 ff 66 00 ff 02", 2)]
  heads.all fun head =>
    let next (count : String) := under { big with maxNodes := head.2 + 5 } (head.1 ++ count)
    next " 05 ff" == some .invalid && next " 06 ff" == some (.resourceLimit .nodes) &&
      next " 73 7f a0 80 ec ff" == some (.resourceLimit .nodes)
-- A container, an iterator and a program check their depth before they charge their node.
#guard ["45", "46", "47", "48", "49", "4b"].all fun tag =>
  let next (depth : Nat) :=
    under { big with maxNodes := 0, maxDepth := depth } ("01 " ++ tag ++ " ff")
  next 0 == some (.resourceLimit .depth) && next 1 == some (.resourceLimit .nodes)
-- The level of a local function is checked after its head and before the code of its body: a
-- mode `02`, and the code `23`, which no expression has, without and with a level for the body.
#guard
  let body (depth : Nat) (rest : String) :=
    under { big with maxDepth := depth } ("01 4b 01 ff 1d 01 ff 66 " ++ rest)
  body 1 "02" == some .invalid && body 1 "00 ff 23" == some (.resourceLimit .depth) &&
    body 2 "00 ff 23" == some .invalid
/-- A function in a `map` behind a count. What stands before it costs 33 bytes and a level. -/
meta def inStage (f : String) : String := "01 49 02 ff 02 00 ff 00 01 ff 05 ff " ++ f
-- What adds a level compares it before it reads on: a block, a function as a value and in a
-- stage, and a list and a number inside a list. Each input goes on with something wrong.
#guard [("01 4b 01 ff 1d 01 ff 66 01 ff ff", 2), ("01 4a 01 ff 66 01 ff ff", 1), ("01 4a ff", 0),
    (inStage "ff", 1), ("01 45 01 ff 45 00 ff", 1), ("01 45 02 ff 17 00 01 ff 01 ff c4", 1)].all
  fun (input, depth) =>
    under { big with maxDepth := depth } input == some (.resourceLimit .depth) &&
      under { big with maxDepth := depth + 1 } input == some .invalid
-- What stands before a part is charged before the part is read. Each input ends with a wrong
-- part, which is reported when the bytes next to it are there, and with one byte less the cost: a
-- number of parts, a value, an entry, a stage, a node, a statement, a body, or a byte too many.
#guard
  let fns : List (Prod String Nat) := [("01 ff 66 00 ff 23", 9), ("01 ff 66 00 ff 02 00 ff", 18),
    ("01 ff 66 00 ff 02 01 ff 01 ff 61 c4", 19), ("01 ff 66 00 ff 02 02 ff 01 ff 61 44 ff ff", 27)]
  let rest : List (Prod String Nat) := [("01 45 00 ff", 8), ("01 46 00 ff", 8), ("01 47 00 ff", 8),
    ("01 48 00 ff", 8), ("01 49 00 ff", 8), ("01 4b 00 ff", 8), ("01 45 02 ff 44 ff c4", 16),
    ("01 46 02 ff 44 ff c4", 16), ("01 47 02 ff 01 ff 61 44 ff ff", 17),
    ("01 48 02 ff 00 00 44 ff 03", 17), ("01 49 01 ff 04 00 02 ff 45 ff 46", 16),
    ("01 49 02 ff 07 44 ff 08", 32), ("01 4b 01 ff 1b 10 02 ff 02 23", 25),
    ("01 4b 02 ff 1b 02 23", 17), ("01 47 01 ff 01 ff 61 c4", 9), ("01 48 01 ff 00 00 c4", 9),
    ("01 4b 01 ff 1d 01 ff 66 00 ff 23", 17), ("01 44 ff 00", 8), ("01 4b 01 ff 1b 02 00", 17),
    ("01 49 01 ff 02 00 ff 00 01 ff 00", 33), ("01 4a 01 ff 66 00 ff 02 ff 00", 18)]
  (rest ++ fns.map (fun f : Prod String Nat => ("01 4a " ++ f.1, f.2)) ++
      fns.map (fun f : Prod String Nat => (inStage f.1, f.2 + 33))).all fun (input, bytes) =>
    under { big with maxStorageBytes := bytes - 1 } input == some (.resourceLimit .storageBytes) &&
      under { big with maxStorageBytes := bytes } input == some .invalid
-- It is also charged before the depth of the part is compared, and a value of the first part
-- before its own depth is: here a level is missing as well.
#guard [("01 4a 01 ff 66 00 ff 02", 1, 9), ("01 4b 01 ff 1d 01 ff 66 00 ff 02", 1, 17),
    ("01 4b 01 ff 1b 10 01 ff 02", 2, 16), ("01 45 01 ff 45 ff", 1, 8),
    ("01 47 01 ff 01 ff 61 45 ff", 1, 9), ("01 45 01 ff 17 00 01 ff 01 ff", 1, 13)].all
  fun (input, depth, n) =>
    let next (bytes : Nat) := under { big with maxDepth := depth, maxStorageBytes := bytes } input
    next (n - 1) == some (.resourceLimit .storageBytes) && next n == some (.resourceLimit .depth)
/-- Behind the key `a` an entry compares its own key and then charges it. `head` ends with the
length of this key and has cost `bytes`: `Z` and `a` are refused, and `b` is a byte too much. -/
meta def comparesFirst (head : String) (bytes : Nat) : Bool :=
  let next (k : String) := under { big with maxStorageBytes := bytes } s!"{head} {k} 44 ff"
  next "5a" == some .invalid && next "61" == some .invalid &&
    next "62" == some (.resourceLimit .storageBytes)
-- The entries of a record and of a map, and the captures of a function.
#guard comparesFirst "01 47 02 ff 01 ff 61 44 ff 01 ff" 17 &&
  comparesFirst "01 48 02 ff 02 01 ff 61 44 ff 02 01 ff" 17
#guard
  let function := "01 ff 66 00 ff 02 02 ff 01 ff 61 44 ff 01 ff"
  comparesFirst ("01 4a " ++ function) 27 && comparesFirst (inStage function) 60
-- The tag of a value inside another one comes first, then its depth, then its cost: no level is
-- left for it, and one byte less than a list or an empty text costs.
#guard [("45 01 ff", 8), ("46 01 ff", 8), ("47 01 ff 01 ff 61", 9), ("48 01 ff 00 00", 9),
    ("49 01 ff 07", 8), ("49 03 ff 02 00 ff 00 01 ff 02 00 ff 00 01 ff 03 ff 01 ff 01", 58)].all
  fun (head, bytes) =>
    let next (value : String) := under { big with maxDepth := 1, maxStorageBytes := bytes + 7 }
      ("01 " ++ head ++ " " ++ value)
    next "c0" == some .unsupported && next "c4" == some .invalid &&
      next "45 ff" == some (.resourceLimit .depth) &&
      next "44 ff" == some (.resourceLimit .storageBytes)
-- So does the code of the body of a function, for which no level is left either.
#guard under { big with maxDepth := 1 } "01 4a 01 ff 66 00 ff 23" == some .invalid
-- A charge compares the nodes before the bytes.
#guard under { big with maxNodes := 0, maxStorageBytes := 7 } "01 45 ff" ==
  some (.resourceLimit .nodes)
-- The cost of a node is charged in one step after all its own data: no byte is left for what
-- comes first in them, and the last of them is wrong or right.
#guard [("06 02 ff", "02", "00", 8), ("08 01 ff 66", "00 ff", "ff", 8),
    ("0b 02 ff 01 ff 61 01 ff", "31", "62", 8), ("12 02 ff 01 ff 61 01 ff", "31", "62", 16),
    ("13 02 ff 00 00", "03", "00 01", 16), ("22 01 ff 66 01 ff 01 01 ff", "31", "61", 8)].all
  fun (head, wrong, right, bytes) =>
    let next (last : String) := under { big with maxStorageBytes := bytes }
      ("01 4b 01 ff 1b " ++ head ++ " " ++ last)
    next wrong == some .invalid && next right == some (.resourceLimit .storageBytes)
-- One operand is too few, but more than the nodes that are left is reported before.
#guard [("06", 3), ("07", 3), ("09 19", 4), ("09 1a", 4)].all fun (code, used) =>
  let next (n : Nat) := under { big with maxNodes := n } ("01 4b 01 ff 1b " ++ code ++ " 01 ff")
  next used == some (.resourceLimit .nodes) && next (used + 1) == some .invalid
-- A wrong field fails where it is read, before a later one exceeds a limit: the integer 510, of 9
-- bits, or a number of parts, one more than the nodes that are left. Next to it stands a right one.
#guard
  let count := "02 00 ff 00 01 ff"
  let stage := "02 00 00 02 ff 00 01 ff"
  let node := "00 00 02 ff 01 ff"
  let value := "17 " ++ node
  [("01 49 01 ff 04", "03", "00", "10 10 ff"), ("01 49 02 ff 00 45 ff", "01 ff", "ff", stage),
    ("01 49 01 ff 01", "01 ff", "00 ff", "00 00 02 ff 00 01 ff"),
    ("01 49 02 ff 01 00 ff 00 02 ff 00", "ff", "01 ff", stage),
    ("01 49 04 ff " ++ count ++ " " ++ count ++ " 03", "01 ff ff 00", "ff 01 ff 00", stage),
    ("01 49 02 ff " ++ count ++ " 06", "02 ff", "01 ff", "01 ff 66 00 ff " ++ node),
    ("01 45 02 ff 44 01 ff", "c3", "61", value), ("01 47 01 ff 01 ff", "31", "61", value),
    ("01 48 01 ff 02 01 ff", "c3", "61", value), ("01 4a 01 ff", "31", "66", "00 11 10 ff"),
    ("01 4a 01 ff 66", "02", "00", "11 10 ff"), ("01 4a 01 ff 66 00 01 ff 01 ff", "31", "78", node),
    ("01 4a 01 ff 66 00 ff 02 01 ff 01 ff", "31", "61", value),
    ("01 4b 01 ff 1c 01 ff", "31", "78", node), ("01 4b 01 ff 1d 01 ff 66", "02", "00", "0f 10 ff"),
    ("01 4b 01 ff 1b 08 01 ff", "31", "66", "0e 10 ff"), ("01 4b 01 ff 20 15", "06", "00", node),
    ("01 4b 01 ff 1b 10 02 ff 00 02 ff", "02 ff", "01 ff", node),
    ("01 4b 01 ff 1b 10 02 ff 0f 01 ff", "c3", "61", node),
    ("01 4b 01 ff 1b 09 19", "01 ff", "02 ff", "16 00 " ++ node),
    ("01 4b 02 ff 1d 01 ff 66 01 ff", "ff", "01 ff 1b 02", "1b " ++ node)].all
  fun (head, wrong, right, rest) =>
    let next (field : String) := under { big with maxIntegerBits := 8 } s!"{head} {field} {rest}"
    next wrong == some .invalid && (next right).any Rejection.isResourceLimit
-- In the syntax, an integer of 9 bits is compared before the next field, which is wrong here, and
-- the length of a name or a text before its bytes, which are missing.
#guard ["00 00 02 ff 00 ff", "13 02 ff 01 00 00 02 ff 03"].all fun own =>
  let next (bits : Nat) := under { big with maxIntegerBits := bits } ("01 4b 01 ff 1b " ++ own)
  next 8 == some (.resourceLimit .integerBits) && next 9 == some .invalid
#guard ["1b 03", "1b 08", "1b 0a", "1b 0b 01 ff", "1b 0f", "1b 12 01 ff", "1b 13 01 ff 02", "1b 21",
    "1b 22", "1b 22 01 ff 66 01 ff 01", "1c", "1d", "1d 01 ff 66 00 01 ff", "1e"].all fun s =>
  let next (length : String) :=
    under { big with maxInputBytes := 20 } ("01 4b 01 ff " ++ s ++ " " ++ length ++ " ff")
  next "14" == some .invalid && next "15" == some (.resourceLimit .inputBytes)
-- What the library cannot hold comes last, here a function `sin` before a reserved tag.
#guard
  let next (value : String) := under big ("01 4a 03 ff 73 69 6e 00 ff 02 01 ff 01 ff 61 " ++ value)
  next "c0" == some .unsupported && next "45 ff" == some .invalid
-- Depth before the own data, these before their cost, and the cost before the children; the
-- depth of a function before its name, and the name of a capture before its value.
#guard
  let third := "01 4b 01 ff 1b 00 01 ff 03 ff"
  under { big with maxDepth := 1 } third == some (.resourceLimit .depth) &&
    under { big with maxNodes := 3 } third == some .invalid &&
    under { big with maxStorageBytes := 15 } "01 4b 01 ff 1b 10 01 ff 23" ==
      some (.resourceLimit .storageBytes) &&
    under { big with maxDepth := 0 } "01 4a ff" == some (.resourceLimit .depth) &&
    under { big with maxStorageBytes := 15 }
      "01 4a 01 ff 68 00 ff 00 01 ff 01 ff 01 ff 03 ff 61 62 63 c4" ==
        some (.resourceLimit .storageBytes)
-- A wrong spelling fails where it is read, before the limits of what follows: `col-` before
-- 10^12 operands, and the word `1` before a word of 10^12 bytes; `col-a` and `a` are spelled.
#guard
  let limits := { big with maxNodes := 100, maxInputBytes := 100 }
  let next (head : String) := under limits ("01 4b 01 ff 1b 22 " ++ head ++ " 73 7f a0 80 ec ff")
  next "04 ff 63 6f 6c 2d" == some .invalid &&
    next "05 ff 63 6f 6c 2d 61" == some (.resourceLimit .nodes) &&
    next "01 ff 66 02 ff 01 01 ff 31 01" == some .invalid &&
    next "01 ff 66 02 ff 01 01 ff 61 01" == some (.resourceLimit .inputBytes)
-- A denominator and an integer key are compared with `maxIntegerBits`.
#guard [leaf (.number 1 1024), .node (.map [.integer 1024]) [lit 1]].all fun t =>
  over { big with maxIntegerBits := 10 } (only t) .integerBits &&
    keeps { big with maxIntegerBits := 11 } (only t)

/-! ## Random streams -/

meta def key : List UInt8 := (List.range 32).map UInt8.ofNat
meta def streamAt (counter : Nat) (path : List Nat) : DataValue :=
  .stream (.mk key (by decide) counter path)
/-- A stream with its bytes and its cost. The number of labels needs `maxDepth`. -/
meta def stream (counter : Nat) (path : List Nat) (bytes : String) (nodes size : Nat) : Bool :=
  let v := streamAt counter path
  let exact := { big with maxNodes := nodes, maxStorageBytes := size, maxDepth := path.length }
  v.encode == hex bytes && v.cost strict == Storage.mk nodes size && v.depth strict == 0 &&
    keeps exact v && over { exact with maxNodes := nodes - 1 } v .nodes &&
    over { exact with maxStorageBytes := size - 1 } v .storageBytes &&
    (path.isEmpty || over { exact with maxDepth := path.length - 1 } v .depth)
#guard stream 0 []
    "01 4d 01 00 01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f 10 11 12 13 14 15 16 17 18 19 1a 1b \
    1c 1d 1e 1f ff ff"
    1 48
#guard stream 300 [0, 7]
    "01 4d 01 00 01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f 10 11 12 13 14 15 16 17 18 19 1a 1b \
    1c 1d 1e 1f 2d 01 ff 02 ff ff 07 ff"
    1 64
#guard stream 18446744073709551615 [18446744073709551615]
    "01 4d 01 00 01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f 10 11 12 13 14 15 16 17 18 19 1a 1b \
    1c 1d 1e 1f 00 08 1c 38 46 38 1c 08 01 ff 01 ff 00 08 1c 38 46 38 1c 08 01 ff"
    1 56
#guard [streamAt 18446744073709551616 [], streamAt 0 [1, 18446744073709551616]].all fun v =>
  over big v .integerBits && over (limitsGenerous (2 ^ 80)) v .integerBits
-- All labels are charged before the first one is read: 48 bytes and 8 for the only label here.
#guard
  let v := streamAt 0 [2 ^ 64]
  over { big with maxStorageBytes := 55 } v .storageBytes &&
    over { big with maxStorageBytes := 56 } v .integerBits
-- The counter is read before that: one byte is missing here as well.
#guard over { big with maxStorageBytes := 47 } (streamAt (2 ^ 64) []) .integerBits &&
  over { big with maxStorageBytes := 47 } (streamAt 0 []) .storageBytes
#guard
  let body (algorithm : Byte) (key : List UInt8) (rest : List Byte) :=
    0x4D :: algorithm :: key.map UInt8.toNat ++ rest
  read (version :: body 0x01 key [0xFF, 0xFF]) == .ok (streamAt 0 []) &&
    [0x00, 0x02, 0xFF].all (fun a => bad (body a key [0xFF, 0xFF])) &&
    bad (body 0x01 key.dropLast [0xFF, 0xFF]) && bad (body 0x01 key [0x01, 0x00, 0xFF, 0xFF]) &&
    bad (body 0x01 key [0xFF, 0x01, 0xFF])
#guard
  let v := streamAt 0 [1, 2, 3]
  over { big with maxDepth := 2 } v .depth && keeps { big with maxDepth := 3 } v

/-! ## Stages that apply a function -/

meta def upTo (stop : Int) : Stage DataValue := .leaf (.range 0 stop 1)
meta def naturals : Stage DataValue := .leaf (.count 0 1)
meta def mapped (s : Stage DataValue) : Stage DataValue := .apply .map s sq
meta def filtered (s : Stage DataValue) : Stage DataValue := .apply .filter s sq
#guard (mapped (upTo 2)).forecast == .exact 2 && sample (.iterator (mapped (upTo 2)))
    "01 49 02 ff 01 00 ff 00 02 ff 00 01 ff 05 ff 02 ff 73 71 00 01 ff 01 ff 78 05 03 01 ff 78 00 \
    02 ff 01 ff ff"
    11 75 4
#guard (filtered (upTo 2)).forecast == .unknown && sample (.iterator (filtered (upTo 2)))
    "01 49 02 ff 01 00 ff 00 02 ff 00 01 ff 06 ff 02 ff 73 71 00 01 ff 01 ff 78 05 03 01 ff 78 00 \
    02 ff 01 ff ff"
    11 74 4
#guard (filtered naturals).forecast == .never && sample (.iterator (filtered naturals))
    "01 49 02 ff 02 00 ff 00 01 ff 06 ff 02 ff 73 71 00 01 ff 01 ff 78 05 03 01 ff 78 00 02 ff 01 \
    ff ff"
    10 67 4
#guard (mapped (filtered (upTo 2))).forecast == .unknown &&
  sample (.iterator (mapped (filtered (upTo 2))))
    "01 49 03 ff 01 00 ff 00 02 ff 00 01 ff 06 ff 02 ff 73 71 00 01 ff 01 ff 78 05 03 01 ff 78 00 \
    02 ff 01 ff ff 05 01 ff 02 ff 73 71 00 01 ff 01 ff 78 05 03 01 ff 78 00 02 ff 01 ff ff"
    17 108 5
#guard (filtered (upTo 0)).forecast == .exact 0 &&
  [upTo 0, upTo 3, naturals].map (fun s => [(zipOf (filtered (upTo 2)) s).forecast,
      (zipOf s (filtered (upTo 2))).forecast]) ==
    [[.exact 0, .exact 0], [.unknown, .unknown], [.unknown, .unknown]]

-- The source is the row before: not the stage itself, a later row, or one further back.
#guard
  let r : StageRow DataValue := .leaf (.range 0 2 1)
  let table (rows : List (StageRow DataValue)) := read (encodeTable rows)
  let map (i : Nat) : StageRow DataValue := .apply .map i sq
  table [r, map 0] == .ok (.iterator (mapped (upTo 2))) &&
    [[r, map 1], [r, map 2], [r, r, map 0], [r, map 0, map 0], [r, r, map 1], [map 0]].all
      fun rows => table rows == .error .invalid
/-- What a `map` of the row `i` fails with behind the range and the row `second`. -/
meta def mapAt (nodes depth : Nat) (second : StageRow DataValue) (i : Nat) : Option Rejection :=
  rejection (DataValue.decode strict commands { big with maxNodes := nodes, maxDepth := depth }
    (encodeTable [.leaf (.range 0 2 1), second, .apply .map i sq]))
-- A position behind the rows fails where it is read, and every other wrong one after the function.
#guard
  let table := mapAt 9 9 (.leaf (.range 0 2 1))
  table 3 == some .invalid && [0, 1, 2].all fun i => table i == some (.resourceLimit .nodes)
-- After the function the source is checked, and then the depth and the cost of the stage.
#guard [0, 1, 2].map (mapAt 14 9 (.leaf (.range 0 2 1))) ==
    [some .invalid, some (.resourceLimit .nodes), some .invalid] &&
  [0, 1, 2].map (mapAt 99 4 (.apply .map 0 sq)) ==
    [some .invalid, some (.resourceLimit .depth), some .invalid]
meta def capturing (names : List String) : Func DataValue :=
  func "f" [] (lit 1) (names.map fun x => (ident x, yes))
meta def capturingBytes (names : List String) : List Byte :=
  (DataValue.function (capturing names)).encodeBody
/-- The body of a `map` of `upTo 2` whose function has the bytes `f`. -/
meta def mapBytes (f : List Byte) : List Byte :=
  hex "49 02 ff 01 00 ff 00 02 ff 00 01 ff 05 ff" ++ f
-- Captures out of order, and a function that has its tag.
#guard read (version :: mapBytes ((capturingBytes ["a", "b"]).drop 1)) ==
    .ok (.iterator (.apply .map (upTo 2) (capturing ["a", "b"]))) &&
  bad (mapBytes ((capturingBytes ["b", "a"]).drop 1)) && bad (mapBytes (capturingBytes ["a", "b"]))
-- The encoder brings the captures of a function in a stage into order, also in the source of
-- another stage and on both sides of a `zip`.
#guard
  let stages : List (Func DataValue -> Stage DataValue) :=
    [fun f => .apply .map (upTo 2) f, fun f => .apply .map (.apply .filter naturals f) f,
      fun f => zipOf (.apply .filter naturals f) (.apply .filter (upTo 2) f)]
  stages.all fun s =>
    let v (names : List String) := DataValue.iterator (s (capturing names))
    refused (v ["b", "a"]) && keeps big (v ["a", "b"]) &&
      (v ["b", "a"]).encode == (v ["a", "b"]).encode

-- Whether a tree has no `filter`, also below another stage.
#guard
  (zipOf (mapped (upTo 2)) naturals).filterless && !(filtered naturals).filterless &&
    !(zipOf naturals (mapped (filtered (upTo 2)))).filterless && !(zipOf (filtered naturals)
      naturals).filterless

/-- The integer below 100 that a range or a count has yielded. -/
meta def yielded (v : DataValue) : Option Int :=
  ((List.range 100).map Int.ofNat).find? fun z => v == given z
/-- The function that squares these integers. -/
meta def squares : Applying := fun _ v => (yielded v).map fun z => given (z * z)
/-- A predicate from the truth value that it has for each of them. -/
meta def holds (p : Int -> Truth) : Applying := fun _ v =>
  (yielded v).map fun z => .atom (.truth (p z))
#guard
  let s := mapped (upTo 2)
  s.outcomes squares 3 == [.yields (given 0), .yields (given 1), .done] &&
    match read (DataValue.iterator (s.after squares 1)).encode with
    | .ok (.iterator t) => t.outcomes squares 2 == [.yields (given 1), .done]
    | _ => false
#guard
  let s := filtered (upTo 2)
  let decided := holds fun z => if z = 0 then .false else .true
  let undecided := holds fun z => if z = 0 then .unknown else .true
  s.outcomes decided 3 == [.skips, .yields (given 1), .done] &&
    s.outcomes (holds fun _ => .true) 3 == [.yields (given 0), .yields (given 1), .done] &&
    s.outcomes undecided 2 == [.stops, .stops] &&
    DataValue.iterator (s.after undecided 1) == .iterator s &&
    (mapped (upTo 2)).outcomes noResults 1 == [.stops] &&
    (filtered (upTo 2)).outcomes squares 1 == [.stops]
-- A `zip` stops with the side that it asks, and its state stays as it is.
#guard
  let left := zipOf (mapped (upTo 2)) naturals
  let right := zipOf naturals (mapped (upTo 2))
  left.outcomes noResults 2 == [.stops, .stops] && stepped 1 left == .iterator left &&
    right.outcomes noResults 3 == [.skips, .stops, .stops] && stepped 2 right == stepped 1 right
-- With a `filter`, an exact forecast is an upper bound only.
#guard
  let s := zipOf (filtered naturals) (upTo 3)
  s.forecast == .exact 3 && s.outcomes (holds fun _ => .false) 20 == List.replicate 20 .skips

/-! ## Stored values and entry points -/

meta section
deriving instance BEq for EncOutcome
end

/-- One value of each kind that is not an atom. -/
meta def composites : List DataValue := [str "a", .list pair, .tuple pair,
  recordSample.canonicalize, .map keySample, .iterator (mapped (upTo 2)), captured, product,
  streamAt 300 [0, 7]]
#guard (composites.map DataValue.tag) == [0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4D]

#guard composites.all fun v =>
  let stored (kind : StoredKind) := StoredValue.mk kind v
  let read (valid : Bool) (bs : List Byte) :=
    (StoredValue.decode strict commands big (fun _ => valid) bs).map fun s => (s.kind, s.payload)
  -- The first number of the payload in a longer form.
  let payload := v.encodeBody
  let long := payload.takeWhile (. != 0xFF) ++ 0x00 :: payload.dropWhile (. != 0xFF)
  [StoredKind.data, .verifiable, .expensive].all (fun kind =>
      (stored kind).encode == version :: kind.byte :: payload &&
        read true (stored kind).encode == .ok (kind, v) &&
        read true (version :: kind.byte :: long) == .error .invalid) &&
    read false (stored .verifiable).encode == .error .unverified &&
    read false (stored .data).encode == .ok (.data, v) &&
    read false (stored .expensive).encode == .ok (.expensive, v) &&
    [stored .data, stored .verifiable, stored .expensive].map StoredValue.verified ==
      [true, true, false]

/-- The outcome when the last charge needs one unit of work more than `work`. -/
meta def out {A : Type} (work : Nat) : EncOutcome A :=
  .contextFailure (Kalyx.Spec.Context.fieldExceeded .work work (.required (work + 1)))
-- Encoding compares integers, depth, nodes, bytes and the length of the output in this order.
#guard
  let v := DataValue.list [num 5]
  let encode (bits depth nodes bytes output : Nat) := rejection (v.encodeChecked strict
    (v.cost strict) { big with maxIntegerBits := bits, maxDepth := depth, maxNodes := nodes,
                               maxStorageBytes := bytes, maxOutputBytes := output })
  let fields : List LimitField := [.integerBits, .depth, .nodes, .storageBytes, .outputBytes]
  encode 3 2 2 15 10 == none && [encode 2 1 1 14 9, encode 3 1 1 14 9, encode 3 2 1 14 9,
    encode 3 2 2 14 9, encode 3 2 2 15 9] == fields.map fun f => some (Rejection.resourceLimit f)
#guard composites.all fun v =>
  let encoding : Schedule DataValue := Schedule.mk (fun _ _ => [2, 3]) (fun _ _ _ => rfl)
  let storing : Schedule StoredValue := Schedule.mk (fun _ _ => [2, 3]) (fun _ _ _ => rfl)
  let decoding : Schedule (List Byte) := Schedule.mk (fun _ bs => [bs.length]) (fun _ _ _ => rfl)
  let state (work output : Nat) := CoreState.initial
    { Kalyx.Spec.Context.Limits.default with maxWork := work, maxOutputBytes := output } false
  let x := StoredValue.mk .verifiable v
  let encode (work output : Nat) :=
    (v.encodeIn strict (v.cost strict) encoding (state work output) fun _ => quietObs).1
  let store (work output : Nat) :=
    (x.encodeIn strict (v.cost strict) storing (state work output) fun _ => quietObs).1
  let decode (work : Nat) := (DataValue.decodeIn strict commands decoding (state work 0)
    (fun _ => quietObs) v.encode).1
  let load (work : Nat) := (StoredValue.decodeIn strict commands decoding (state work 0)
    (fun _ => quietObs) (fun _ => true) x.encode).1.map fun s => (s.kind, s.payload)
  let n := v.encode.length
  encode 5 n == .value v.encode && encode 5 (n - 1) == .resourceLimit .outputBytes &&
    encode 4 n == out 4 && store 5 (n + 1) == .value x.encode &&
    store 5 n == .resourceLimit .outputBytes && store 4 (n + 1) == out 4 &&
    decode n == .value v && decode (n - 1) == out (n - 1) &&
    load (n + 1) == .value (.verifiable, v) && load n == out n
-- The state afterwards: the work of the charges that succeeded, and nothing else has changed.
#guard composites.all fun v =>
  let encoding : Schedule DataValue := Schedule.mk (fun _ _ => [2, 3]) (fun _ _ _ => rfl)
  let storing : Schedule StoredValue := Schedule.mk (fun _ _ => [2, 3]) (fun _ _ _ => rfl)
  let decoding : Schedule (List Byte) := Schedule.mk (fun _ _ => [2, 3]) (fun _ _ _ => rfl)
  let x := StoredValue.mk .verifiable v
  [(5, 5), (4, 2)].all fun (limit, used) =>
    let s := CoreState.initial { Kalyx.Spec.Context.Limits.default with maxWork := limit } false
    let states := [(v.encodeIn strict (v.cost strict) encoding s fun _ => quietObs).2,
      (x.encodeIn strict (v.cost strict) storing s fun _ => quietObs).2,
      (DataValue.decodeIn strict commands decoding s (fun _ => quietObs) v.encode).2,
      (StoredValue.decodeIn strict commands decoding s (fun _ => quietObs) (fun _ => true)
        x.encode).2]
    states.all (. == { s with work := used })

/-! ## Bounds of single fields, stage trees, and the order of the encoder -/

-- The length of a text or a name outside the syntax is compared before its bytes, which are
-- missing here: a text, the names of a record, a text key, and the names of a function.
#guard ["44", "47 01 ff", "48 01 ff 02", "4a", "4a 01 ff 66 00 01 ff",
    "4a 01 ff 66 00 ff 02 01 ff"].all fun head =>
  let next (length : String) :=
    under { big with maxInputBytes := 20 } ("01 " ++ head ++ " " ++ length ++ " ff")
  next "14" == some .invalid && next "15" == some (.resourceLimit .inputBytes)
-- An integer of 9 bits is compared before the next field, which is wrong here: in a count, in
-- a range, before a stage, and as a key, which in the last row is also out of order.
#guard ["49 01 ff 02 00 00 02 ff 02", "49 01 ff 01 00 00 02 ff 02",
    "49 01 ff 01 00 ff 00 00 02 ff 02", "49 02 ff 02 00 ff 00 00 02 ff 08",
    "48 01 ff 01 00 00 02 ff c4", "48 02 ff 02 ff 44 ff 01 00 00 02 ff"].all fun input =>
  let next (bits : Nat) := under { big with maxIntegerBits := bits } ("01 " ++ input)
  next 8 == some (.resourceLimit .integerBits) && next 9 == some .invalid
-- The counter of a stream is compared before the number of the labels is read, and a label
-- before the next one: 2^64 - 1 is allowed, 2^64 is not, and `00 ff` follows.
#guard ["", "ff 02 ff "].all fun head =>
  let next (digit : String) := rejection (read (version :: 0x4D :: 0x01 :: key.map UInt8.toNat ++
    hex (head ++ digit ++ " 08 1c 38 46 38 1c 08 01 ff 00 ff")))
  next "00" == some .invalid && next "01" == some (.resourceLimit .integerBits)
-- A number stops at the first digit beyond those that its bound can need. The digits `05 00`
-- are no number, with or without an end, but they are two, and a small bound needs only one.
#guard ["05 00 ff", "05 00"].all fun digits =>
  let count (left : Nat) := under { big with maxNodes := left + 1 } ("01 45 " ++ digits)
  let length (limit : Nat) := under { big with maxInputBytes := limit } ("01 44 " ++ digits)
  let bits (limit : Nat) := under { big with maxIntegerBits := limit } ("01 17 00 " ++ digits)
  [count 5, count 254].all (. == some (.resourceLimit .nodes)) && count 255 == some .invalid &&
    length 254 == some (.resourceLimit .inputBytes) && length 255 == some .invalid &&
    bits 7 == some (.resourceLimit .integerBits) && bits 8 == some .invalid
-- Whether the stages are one tree is checked when all are charged, and before what follows the
-- iterator is read: two ranges cost 9 nodes with it, and a reserved tag follows it in a list.
#guard
  let range := " 01 00 ff 00 02 ff 00 01 ff"
  let two := " 49 02 ff" ++ range ++ range
  let next (nodes : Nat) := under { big with maxNodes := nodes } ("01" ++ two)
  next 8 == some (.resourceLimit .nodes) && next 9 == some .invalid &&
    [two, " 49 ff"].all fun table => under big ("01 45 02 ff" ++ table ++ " c0") == some .invalid
-- The number of the sources is part of a state: a permutation of two lists, which cost 16.
#guard
  let next (bytes : Nat) :=
    under { big with maxStorageBytes := bytes } "01 49 01 ff 04 01 02 ff 45 ff 45 ff ff 00"
  next 23 == some (.resourceLimit .storageBytes) && next 24 == some .invalid
-- A value of the first part is validated, here in a frame, before its depth is compared with
-- the levels that are left.
#guard
  let v := DataValue.list [.atom (alg .algebraicConstant mpSqrt2 1)]
  over { big with maxDepth := 1, maxFrames := 0 } v .frames &&
    over { big with maxDepth := 1 } v .depth
-- Encoding compares all fields before the depth and the nodes, and no number of parts by
-- itself. Decoding compares the depth and a number of parts where it reads them.
#guard
  let first (v : DataValue) (limits : Limits) (decoded : LimitField) : Bool :=
    rejection (v.encodeChecked strict (v.cost strict) limits) ==
      some (.resourceLimit .integerBits) && over limits v decoded
  let tall := num (2 ^ 64)
  first (.list [.list [tall]]) { big with maxDepth := 1, maxIntegerBits := 64 } .depth &&
    first (.list (List.replicate 10 tall)) { big with maxNodes := 3, maxIntegerBits := 64 } .nodes
-- The fields are compared in the order of the wire.
#guard
  let limits := wireLimits { big with maxInputBytes := 4, maxIntegerBits := 64 }
  let first (vs : List DataValue) := (DataValue.list vs).checkFields strict limits
  first [str "abcde", num (2 ^ 64)] == some .inputBytes &&
    first [num (2 ^ 64), str "abcde"] == some .integerBits
/-- Whether the checked encoders of `v` and of its stored forms, which are one byte longer, end
with the encoding or with the limit `f`. -/
meta def ends (L : Limits) (held : Storage) (v : DataValue) (f : Option LimitField) : Bool :=
  let expected (out : List Byte) : Dec (List Byte) := match f with
    | some f => .error (.resourceLimit f)
    | none => .ok out
  v.encodeChecked strict held L == expected v.encode &&
    [StoredKind.data, .verifiable, .expensive].all fun k =>
      let s := StoredValue.mk k v
      s.encodeChecked strict held { L with maxOutputBytes := L.maxOutputBytes + 1 } ==
        expected s.encode
-- The encoder passes at exactly the nodes, bytes, levels and length of a value, and fails with
-- each of them one less. A stream has no levels, but the number of its labels needs two here.
#guard
  let needs : List (Prod Storage (Prod Nat Nat)) := [(.mk 1 9, 0, 5), (.mk 3 15, 2, 12),
    (.mk 3 15, 2, 12), (.mk 3 24, 2, 20), (.mk 7 62, 2, 61), (.mk 11 75, 4, 36),
    (.mk 8 39, 3, 44), (.mk 8 19, 3, 26), (.mk 1 64, 2, 43)]
  needs.length == composites.length && (composites.zip needs).all fun (v, held, depth, length) =>
    let exact := { big with maxNodes := held.nodes, maxStorageBytes := held.bytes,
                            maxDepth := depth, maxOutputBytes := length }
    ends exact held v none && ends { exact with maxNodes := held.nodes - 1 } held v (some .nodes) &&
      ends { exact with maxStorageBytes := held.bytes - 1 } held v (some .storageBytes) &&
      (depth == 0 || ends { exact with maxDepth := depth - 1 } held v (some .depth)) &&
      ends { exact with maxOutputBytes := length - 1 } held v (some .outputBytes)
-- What is compared is the cost at hand and not that of the canonical value, here 3 and 15.
#guard
  let list (nodes bytes : Nat) (held : Storage) :=
    ends { big with maxNodes := nodes, maxStorageBytes := bytes } held (.list pair)
  list 3 15 (.mk 4 15) (some .nodes) && list 3 15 (.mk 3 16) (some .storageBytes) &&
    list 2 14 (.mk 2 14) none
-- The fields are those of the canonical value: 2/4 is 1/2 there and needs 2 bits, not 3.
#guard
  let half := DataValue.atom (.number twoFourths)
  (DataValue.list [half]).encode == hex "01 45 01 ff 17 00 01 ff 02 ff" &&
    [.list [half], .record [(idA, half)], .function (func "f" [] (lit 1) [(idA, half)])].all
      fun v : DataValue =>
        let bits (n : Nat) := ends { big with maxIntegerBits := n } (v.cost strict) v
        bits 2 none && bits 1 (some .integerBits)
-- A text and a name are compared with `maxInputBytes`, but not the encoding, which is longer.
#guard [str "abcde", .record [(ident "abcde", yes)], .function (func "abcde" [] (lit 1))].all
  fun v : DataValue =>
    let input (n : Nat) := ends { big with maxInputBytes := n } (v.cost strict) v
    input 5 none && input 4 (some .inputBytes)

/-- Whether the first field of each value that exceeds its limit does so with `f`, when a text or
a name may have 4 bytes and an integer 64 bits. -/
meta def firstIs (f : LimitField) (vs : List DataValue) (depth : Nat := 4096) : Bool :=
  let limits := { big with maxInputBytes := 4, maxIntegerBits := 64, maxDepth := depth }
  vs.all fun v => v.checkFields strict (wireLimits limits) == some f
meta def text5 : DataValue := str "abcde"
meta def num65 : DataValue := num (2 ^ 64)
meta def lit65 : SyntaxTree := lit (2 ^ 64)
-- The parts of a container are compared in their order, and a name or a key before its value.
#guard firstIs .inputBytes [.tuple [text5, num65], .record [(ident "abcde", num65)],
    .record [(idB, text5), (idA, num65)], .map [(.text "abcde", num65)],
    .map [(.bool true, text5), (.integer 1, num65)]] &&
  firstIs .integerBits [.map [(.integer (2 ^ 64), text5)]]
-- A function has its names first, then its body, and then its captures like the parts of a record.
#guard
  let f := func "f" [] lit65 [(idA, text5)]
  firstIs .inputBytes [.function (func "abcde" [] lit65), .function (func "f" ["abcde"] lit65),
      .function (func "f" [] (lit 1) [(ident "abcde", num65)]),
      .function (func "f" [] (lit 1) [(idB, text5), (idA, num65)])] &&
    firstIs .integerBits [.function f, .iterator (.apply .map (upTo 2) f)]
-- A node has its own data first, also the keys of a map literal, and then its child nodes in
-- their order. The names and the texts of a program are compared as well.
#guard
  let keys (ks : List MapKey) := only (.node (.map ks) [lit 1, lit 1])
  firstIs .inputBytes [prog [letIn "abcde" lit65], only (add (var "abcde") lit65),
      keys [.text "abcde", .integer (2 ^ 64)], prog [letIn "abcde" (lit 1)],
      only (leaf (.text "abcde".toList))] &&
    firstIs .integerBits [only (add lit65 (var "abcde")), keys [.integer (2 ^ 64), .text "abcde"]]
-- A `zip` has its left side first, then its right side, and then its pending value; a `map` its
-- source and then its function; and an enumeration its sources in their order.
#guard
  let texts := Stage.leaf (.repeats text5)
  let nums65 := Stage.leaf (.repeats num65)
  firstIs .inputBytes (List.map DataValue.iterator [zipOf texts nums65,
      .zip naturals texts (some num65), .apply .map texts (func "f" [] lit65),
      .leaf (.enumeration .product [[text5], [num65]] 0 [0, 0] false)]) &&
    firstIs .integerBits [.iterator (zipOf nums65 texts)]
-- No depth is compared between the fields, neither the one of an atom nor that of syntax.
#guard firstIs .inputBytes [.list [num 5, text5]] 0 &&
  firstIs .integerBits [only lit65, .function (func "f" [] lit65)] 1
-- A text is as long as its UTF-8 bytes, which are 4 for these two characters.
#guard [3, 4].map (fun n => (str "\u00E9\u00E9").checkFields strict
  (wireLimits { big with maxInputBytes := n })) == [some .inputBytes, none]
-- A function has a spelling of its own also when it is refused.
#guard [capturing ["b", "a"], func "f" ["x", "x"] (lit 1), func "f" [] (leaf (.list 0))].all
  fun f => [.function f, .iterator (.apply .map (upTo 2) f)].all fun v : DataValue =>
    decide v.Spelled && refused v

-- `AcceptsIntegers` asks for the integers only: this parameter accepts no other payload.
open Classical in
example : Reval.AcceptsIntegers { Reval.permissive with
    accept := fun _ bs => decide (exists z, bs = integerTerm z) } :=
  fun z => decide_eq_true (Exists.intro z rfl)

end Kalyx.SpecTests.Encoding.Programs
