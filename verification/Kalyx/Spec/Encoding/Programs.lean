module

public import Kalyx.Spec.Encoding.Codec

/-!
# Stable value encoding: the syntax of programs and user functions

The compiled syntax that a user function (`0x4A`) and a program (`0x4B`) carry
(`docs/components/encoding/contract.md#composite-iterators-user-functions-and-programs`):

* `Shape`: what one node says of itself, its shape and its own data. 35 shapes have a
  code (`Shape.code`), numbered apart from the tags of values and of term nodes; a block
  of statements has none;
* `SyntaxTree`: a shape with its child nodes, and `SyntaxTree.fold`, the function on
  trees that one case for each shape gives;
* `Position`: what may stand where. `Position.admits` says which shapes a position takes,
  and `Shape.children` which positions the child nodes of a shape are;
* `Shape.legal` and `SyntaxTree.fits`: the conditions that a tree shows by itself, which
  decoding checks while it reads;
* `Shape.accepted`: the conditions on names, which decoding checks after every limit. They
  need the names with a meaning of their own (`builtinNames`), which are part of the
  format, and the commands that a program may run (`CommandTable`), a parameter of the
  specification;
* `Func`: a user function, the syntax of its definition and the values it has captured.

A tree holds no source text, no parentheses and no spaces. Which text gives which tree is
not specified here, and decoding does not ask whether some text gives the tree that it
reads.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Value (MapKey)

/-! ## Code tables -/

/-- The code of an entry of a table is its position. -/
def codeIn {E : Type} [BEq E] (table : List E) (entry : E) : Byte :=
  table.idxOf entry

/-- The entry with a code; a code behind the table fails with `invalid`. -/
def entryAt {E : Type} (table : List E) (code : Byte) : Dec E :=
  match table[code]? with
  | some entry => .ok entry
  | none => .error .invalid

/-- The relations `==`, `!=`, `<`, `<=`, `>` and `>=` of a comparison. -/
inductive Relation where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- The relations in the order of their codes, `0x00` to `0x05`. -/
def relations : List Relation :=
  [.eq, .ne, .lt, .le, .gt, .ge]

/-- The properties `P` of the predicates `is_P`. -/
inductive Property where
  | complex | real | integer | positive | negative | nonnegative | nonpositive | zero | nonzero
  deriving DecidableEq, Repr

/-- The properties in the order of their codes, `0x00` to `0x08`. -/
def properties : List Property :=
  [.complex, .real, .integer, .positive, .negative, .nonnegative, .nonpositive, .zero, .nonzero]

/-- The operators between the terms of a sum. -/
inductive SumOp where
  | plus | minus
  deriving DecidableEq, Repr

/-- The operators of a sum in the order of their codes, `0x00` and `0x01`. -/
def sumOps : List SumOp :=
  [.plus, .minus]

/-- The operators between the factors of a product. -/
inductive ProductOp where
  | times | over
  deriving DecidableEq, Repr

/-- The operators of a product in the order of their codes, `0x00` and `0x01`. -/
def productOps : List ProductOp :=
  [.times, .over]

/-- How a function was defined: `immediate` by `=` with one expression, and `delayed` by
`:=` with a block. -/
inductive FnMode where
  | immediate | delayed
  deriving DecidableEq, Repr

/-- The modes in the order of their codes, `0x00` and `0x01`. -/
def modes : List FnMode :=
  [.immediate, .delayed]

/-! ## Names -/

/-- The functions of the registry. -/
def registeredNames : List String :=
  ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs"]

/-- The number of arguments of a registered function: two for `rootn`, one for each other. -/
def registeredArity (name : String) : Nat :=
  if name = "rootn" then 2 else 1

/-- The 38 names that no user function takes: the three reserved names, the registered
functions, the special forms, the heads of collection literals, and the heads and truth
words of conditions. They are part of the format: with another list, bytes that decode
today would fail. -/
def builtinNames : List String :=
  reservedNames ++ registeredNames ++
    ["piecewise", "derivative", "substitute", "root", "croot"] ++
    ["list", "tuple", "record", "map"] ++
    ["not", "and", "or", "defined", "is_complex", "is_real", "is_integer", "is_positive",
      "is_negative", "is_nonnegative", "is_nonpositive", "is_zero", "is_nonzero", "true", "false"]

/-- Whether an identifier is none of `builtinNames`. -/
def Ident.isUser (x : Ident) : Bool :=
  !builtinNames.contains x.name

/-- Whether characters may follow the first one of a command name: each is one of an
identifier, or a hyphen with one of those behind it. -/
def commandTail : List Char -> Bool
  | [] => true
  | '-' :: c :: cs => identChar c && commandTail cs
  | c :: cs => identChar c && commandTail cs

/-- The spelling of a command name: an identifier, and then any number of parts of a
hyphen and at least one letter, digit or underscore. -/
def validCommand (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => identStart c && commandTail cs

/-- The name of a command. -/
structure CommandName where
  name : String
  valid : validCommand name = true
  deriving DecidableEq, Repr

/-- UTF-8 bytes of a command name. -/
def CommandName.bytes (c : CommandName) : List Byte :=
  utf8 c.name.toList

/-! ## The commands that a program may run -/

/-- One operand of a command as its node says it: a value, which is a child node, or a
word, which is data. -/
inductive Operand where
  | value
  | word (w : Ident)
  deriving DecidableEq, Repr

/-- What a program may write after a command: the numbers of operands, any number when
`counts` is `none`, and the positions that take a word, counted from 0, each with its
words, any identifier when they are `none`. Every other position takes a value. -/
structure CommandRow where
  name : CommandName
  counts : Option (List Nat)
  words : List (Prod Nat (Option (List Ident)))
  deriving DecidableEq, Repr

/-- The commands that a program may run. The table is a parameter: the statements hold for
each one, and a table with more commands changes no bytes. -/
abbrev CommandTable := List CommandRow

/-- Whether the position `i` of a row takes an operand. -/
def CommandRow.takes (row : CommandRow) (i : Nat) (operand : Operand) : Bool :=
  match row.words.lookup i, operand with
  | none, .value => true
  | some none, .word _ => true
  | some (some words), .word w => words.contains w
  | _, _ => false

/-- Whether a row allows a command with these operands. -/
def CommandRow.allows (row : CommandRow) (command : CommandName) (operands : List Operand) :
    Bool :=
  row.name == command && row.counts.all (fun counts => counts.contains operands.length) &&
    operands.zipIdx.all fun p => row.takes p.2 p.1

/-- Whether some row of the table allows a command with these operands. -/
def CommandTable.allows (table : CommandTable) (command : CommandName) (operands : List Operand) :
    Bool :=
  table.any fun row => row.allows command operands

/-! ## Shapes and trees -/

/-- The head of a definition: the name of the function, its mode and its parameters. -/
structure FunctionHead where
  name : Ident
  mode : FnMode
  params : List Ident
  deriving DecidableEq, Repr

/-- The name of a function and its parameters. -/
def FunctionHead.names (head : FunctionHead) : List Ident :=
  head.name :: head.params

/-- The shape of a node with its own data, everything of the node but its child nodes. The
names in `substitute`, `record` and `map` go with the child nodes in the same order, which
is that of the source, as do the operators of `sum` and `product`, which stand between the
operands. The numbers of `call` to `block` are those of the child nodes, and `commandcall`
has one child for each operand that is a value. -/
inductive Shape where
  -- Expressions that a term expression can hold.
  | number (num den : Nat)
  | constant (c : NamedConstant)
  | undefined
  | symbol (x : Ident)
  | negate
  | power
  | sum (ops : List SumOp)
  | product (ops : List ProductOp)
  | call (f : Ident) (count : Nat)
  | piecewise
  | derivative (x : Ident)
  | substitute (names : List Ident)
  | root
  | croot
  -- Literals.
  | truth (value : Bool)
  | text (chars : List Char)
  | list (count : Nat)
  | tuple (count : Nat)
  | record (names : List Ident)
  | map (keys : List MapKey)
  -- Conditions.
  | ctrue (value : Bool)
  | comparison (relation : Relation)
  | property (property : Property)
  | defined
  | not
  | and (count : Nat)
  | or (count : Nat)
  -- Statements: `expr` is an expression as a statement, `ret` is `return`, `ifThen` is `if`.
  | expr
  | letIn (x : Ident)
  | localfn (head : FunctionHead)
  | forIn (x : Ident)
  | ret
  | ifThen
  -- `call f(...)` and `run command(...)`.
  | usercall (f : Ident) (count : Nat)
  | commandcall (command : CommandName) (operands : List Operand)
  -- The statements of a program, a body or a branch.
  | block (count : Nat)
  deriving DecidableEq, Repr

/-- The code of a shape; a block has none, since its position already says what it is. -/
def Shape.code : Shape -> Option Byte
  | .number .. => some 0x00
  | .constant _ => some 0x01
  | .undefined => some 0x02
  | .symbol _ => some 0x03
  | .negate => some 0x04
  | .power => some 0x05
  | .sum _ => some 0x06
  | .product _ => some 0x07
  | .call .. => some 0x08
  | .piecewise => some 0x09
  | .derivative _ => some 0x0A
  | .substitute _ => some 0x0B
  | .root => some 0x0C
  | .croot => some 0x0D
  | .truth _ => some 0x0E
  | .text _ => some 0x0F
  | .list _ => some 0x10
  | .tuple _ => some 0x11
  | .record _ => some 0x12
  | .map _ => some 0x13
  | .ctrue _ => some 0x14
  | .comparison _ => some 0x15
  | .property _ => some 0x16
  | .defined => some 0x17
  | .not => some 0x18
  | .and _ => some 0x19
  | .or _ => some 0x1A
  | .expr => some 0x1B
  | .letIn _ => some 0x1C
  | .localfn _ => some 0x1D
  | .forIn _ => some 0x1E
  | .ret => some 0x1F
  | .ifThen => some 0x20
  | .usercall .. => some 0x21
  | .commandcall .. => some 0x22
  | .block _ => none

/-- A tree of nodes. The type also holds trees whose nodes have another number of children
than their shape asks for, or children of another kind; `SyntaxTree.fits` leaves them
out. -/
inductive SyntaxTree where
  | node (shape : Shape) (children : List SyntaxTree)
  deriving Repr

mutual
/-- The function on trees that gives a node `m shape rs`, where `rs` are the results for its
children. -/
def SyntaxTree.fold {R : Type} (m : Shape -> List R -> R) : SyntaxTree -> R
  | .node shape children => m shape (foldTrees m children)

/-- `SyntaxTree.fold` on every tree of a list. -/
def foldTrees {R : Type} (m : Shape -> List R -> R) : List SyntaxTree -> List R
  | [] => []
  | t :: ts => t.fold m :: foldTrees m ts
end

/-! ## What may stand where -/

/-- The positions of a node in a program or a function:
* `value core`: an expression inside another one, or an operand of a condition. With
  `core` it is one of a term expression, without the literals;
* `condition core`: a condition, whose operands are `value core`;
* `program`: an expression that may also be `call f(...)` or `run command(...)`. There are
  seven such positions: the value of a `let`, the source of a `for`, a statement of its own,
  the value of a `return`, the condition of an `if`, which is a `branch`, an argument of
  `call f(...)` and a value among the operands of a command;
* `branch`: the condition of an `if`, which takes what `condition false` takes and what
  `program` takes;
* `statement last`: a statement, and whether it is the last one of its block;
* `body mode`: the body of a function, `value true` or `block` by its mode, one level below
  the function;
* `block`: the statements of a program, of a body, of a `for` or of a branch. -/
inductive Position where
  | value (core : Bool)
  | condition (core : Bool)
  | program
  | branch
  | statement (last : Bool)
  | body (mode : FnMode)
  | block
  deriving DecidableEq, Repr

/-- The position itself, but for a body: that of an `=` definition is an expression with
`core`, and that of a `:=` definition a block. -/
def Position.inner : Position -> Position
  | .body .immediate => .value true
  | .body .delayed => .block
  | p => p

/-- Whether a block stands at the position. -/
def Position.takesBlock (p : Position) : Bool :=
  p.inner == .block

/-- Whether a position takes a shape with this code, where `none` is a block. A code
outside the table stands nowhere, the reserved value tags included. -/
def Position.admits (p : Position) (code : Option Byte) : Bool :=
  match p.inner, code with
  | .value core, some c => decide (c <= if core then 0x0D else 0x13)
  | .condition _, some c => decide (0x14 <= c) && decide (c <= 0x1A)
  | .program, some c => decide (c <= 0x13) || c == 0x21 || c == 0x22
  | .branch, some c => decide (c <= 0x1A) || c == 0x21 || c == 0x22
  | .statement last, some c => decide (0x1B <= c) && decide (c <= if last then 0x20 else 0x1E)
  | .block, none => true
  | _, _ => false

/-- The positions of the child nodes of a shape at the position `p`, in wire order.

Below the body of an `=` definition everything is `core`, at every depth: expressions and
conditions hand `core` on to their children. An expression at any other position is not
`core`, and neither are its children. The children of expressions and conditions are again
expressions and conditions, so a `call f(...)` or a command stands only at the seven
positions that `Position.program` lists. The condition of an `if` is a `branch`, where a
condition as well as an expression of the program may stand; the first child of `piecewise`
and the operands of `not`, `and` and `or` take conditions only. -/
def Shape.children (p : Position) (shape : Shape) : List Position :=
  let core := p.inner == .value true || p.inner == .condition true
  let value := Position.value core
  let condition := Position.condition core
  match shape with
  | .number .. | .constant _ | .undefined | .symbol _ | .truth _ | .text _ | .ctrue _ => []
  | .negate | .property _ | .defined => [value]
  | .power | .derivative _ | .root | .croot | .comparison _ => [value, value]
  | .sum ops => List.replicate (ops.length + 1) value
  | .product ops => List.replicate (ops.length + 1) value
  | .call _ count | .list count | .tuple count => List.replicate count value
  | .piecewise => [condition, value, value]
  | .substitute names => List.replicate (names.length + 1) value
  | .record names => List.replicate names.length value
  | .map keys => List.replicate keys.length value
  | .not => [condition]
  | .and count | .or count => List.replicate count condition
  | .expr | .letIn _ | .ret => [.program]
  | .localfn head => [.body head.mode]
  | .forIn _ => [.program, .block]
  | .ifThen => [.branch, .block, .block]
  | .usercall _ count => List.replicate count .program
  | .commandcall _ operands => List.replicate (operands.countP (. == .value)) .program
  | .block count => (List.range count).map fun i => .statement (i + 1 == count)

/-- The conditions on the own data of a node, which decoding checks when it has read them:
* a number is in lowest terms and a decimal, so 2 and 5 are the only prime factors of its
  denominator; a negative number is a `negate`;
* a sum, a product, `and` and `or` have at least two operands, and `substitute` at least
  one name;
* the names of a `substitute`, the names of a record and the keys of a map do not repeat.
  They stand in the order of the source;
* the parameters of a function are different from each other and from its name;
* a block has at least one statement. -/
def Shape.legal : Shape -> Bool
  | .number num den => decide (Nat.Coprime num den) && 10 ^ den.size % den == 0
  | .sum ops => !ops.isEmpty
  | .product ops => !ops.isEmpty
  | .substitute names => !names.isEmpty && decide names.Nodup
  | .record names => decide names.Nodup
  | .map keys => decide keys.Nodup
  | .and count | .or count => decide (2 <= count)
  | .localfn head => decide head.names.Nodup
  | .block count => decide (1 <= count)
  | _ => true

/-- Whether a tree can stand at a position: at every node the position takes the shape, the
own data are legal, and there is one child for each of `Shape.children`, which can stand
there. -/
def SyntaxTree.fits (p : Position) (t : SyntaxTree) : Bool :=
  t.fold (R := Position -> Bool) (fun shape children p =>
    let positions := shape.children p
    p.admits shape.code && shape.legal && positions.length == children.length &&
      (positions.zip children).all fun q => q.2 q.1) p

/-- Whether the root of a tree is a block. -/
def SyntaxTree.isBlock : SyntaxTree -> Bool
  | .node shape _ => shape.code.isNone

/-- Whether every node has as many children as its shape asks for, with a block exactly where
its shape has one. Such a tree has a spelling of its own whether or not it fits anywhere.
The number of children alone would not do: a block has no code, so its first bytes can also
be read as another shape. -/
def SyntaxTree.spelled (t : SyntaxTree) : Bool :=
  (t.fold (R := Prod Bool Bool) fun shape children =>
    (shape.code.isNone, children.all Prod.snd &&
      children.map Prod.fst == (shape.children (.value false)).map Position.takesBlock)).2

/-! ## The conditions on names -/

/-- The conditions on the names of a node, which decoding checks after every limit:
* a symbol, the variable of a `derivative`, the names of a `substitute`, the variables of
  `let` and `for`, and parameters are none of the reserved names;
* a call of a registered function has the number of arguments of the registry, and every
  other function that is called or defined has none of `builtinNames`;
* the table allows the command. Its words are data: no other condition reads them. -/
def Shape.accepted (table : CommandTable) : Shape -> Bool
  | .symbol x | .derivative x | .letIn x | .forIn x => x.isFree
  | .substitute names => names.all Ident.isFree
  | .call f count =>
    if registeredNames.contains f.name then count == registeredArity f.name else f.isUser
  | .localfn head => head.name.isUser && head.params.all Ident.isFree
  | .usercall f _ => f.isUser
  | .commandcall command operands => table.allows command operands
  | _ => true

/-- Whether every node of a tree meets `Shape.accepted`. -/
def SyntaxTree.accepted (table : CommandTable) (t : SyntaxTree) : Bool :=
  t.fold fun shape children => shape.accepted table && children.all id

/-! ## User functions -/

/-- A user function over any type `V` of the values that it has captured. A value `0x4A` and
the stages that apply a function hold one. -/
structure Func (V : Type) where
  head : FunctionHead
  body : SyntaxTree
  captures : List (Prod Ident V)
  deriving Repr

/-- The definition of a function without its captures: the node of a local function. It has
the name, the parameters and the body in common with the function, their conditions, their
bytes and their costs. -/
def Func.code {V : Type} (f : Func V) : SyntaxTree :=
  .node (.localfn f.head) [f.body]

/-- Apply a function to the captured values. -/
def Func.map {V W : Type} (g : V -> W) (f : Func V) : Func W :=
  Func.mk f.head f.body (f.captures.map fun e => (e.1, g e.2))

end Kalyx.Spec.Encoding

end
