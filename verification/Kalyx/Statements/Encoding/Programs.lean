module

public import Kalyx.Spec.Encoding.CollectionCodec
public import Kalyx.Spec.Encoding.Stepping

/-!
# Statements about programs, user functions and random streams

Registered statements of the third part of the encoding, covering
`Kalyx.Spec.Encoding.Programs`, `Kalyx.Spec.Encoding.ProgramCodec` and what the other modules
add for functions, programs and streams. The statements of
`Kalyx.Statements.Encoding.Collections` and `Kalyx.Statements.Encoding.Iterators` speak of
these values as well; the ones here say what is new.

1. `ProgramShapeTable`: every shape of the syntax with its code, its children, its conditions,
   its cost and its depth (`ENC-R04`, `ENC-R06`, `ENC-R07`).
2. `ProgramSyntaxCodec`: what may stand where, the codec of syntax, and the table of the
   commands that a program may run (`ENC-R02`, `ENC-R04` to `ENC-R07`, `ENC-R12`).
3. `UserFunctionEncoding`: the bytes, costs, conditions and captures of functions (`ENC-R02`,
   `ENC-R04`, `ENC-R06`, `ENC-R07`).
4. `RandomStreamEncoding`: the bytes, costs and limits of random streams (`ENC-R02`,
   `ENC-R04`, `ENC-R06`, `ENC-R07`).
5. `HigherOrderStages`: the stages that apply a user function, their forecasts and their
   steps (`ENC-R02`, `ENC-R05`, `ENC-R07`).
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits MapKey keyExtra storageAdd)
open Kalyx.Spec.Encoding

/-- The shapes, one row for each: the code, the positions of the children, the conditions that
decoding checks while it reads the node (`Shape.legal`), those that it checks last
(`Shape.accepted`), the cost, and what the node adds to the depth of its children
(`ENC-R04`, `ENC-R06`, `ENC-R07`):
* below the body of an `=` definition (`core`) expressions and conditions stand in expressions
  and conditions at every depth; a `call f(...)` and a command stand only as `.program`, that
  is as the value of a `let`, the source of a `for`, a statement, the value of a `return`, an
  argument of `call f(...)` or a value among the operands of a command, and as the condition
  of an `if` (`.branch`);
* a denominator has no prime factor but 2 and 5;
* the three reserved names stand in no place of a variable; `rootn` takes two arguments and
  the ten other registered functions one; no other function has a name of `builtinNames`;
* a statement adds nothing to the depth, but for a local function. -/
def ProgramShapeTable : Prop :=
  forall (T : CommandTable) (p : Position) (h : Shape) (ts : List SyntaxTree),
    let core := match p with
      | .value core | .condition core => core
      | .body .immediate => true
      | _ => false
    let value := Position.value core
    let condition := Position.condition core
    let size (names : List Ident) := (names.map fun x => x.bytes.length).sum
    let keyed : MapKey -> Nat := fun
      | .bool _ => 1
      | .integer z => z.natAbs.size + 4
      | .text s => (utf8 s.toList).length
    let words (operands : List Operand) := operands.filterMap fun
      | .value => none
      | .word w => some w
    let free (x : Ident) := Not (List.Mem x.name ["pi", "i", "undefined"])
    let user (f : Ident) := Not (List.Mem f.name builtinNames)
    let unary := ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs"]
    let row (code : Option Byte) (children : List Position) (legal accepted : Prop)
        (nodes bytes layer : Nat) :=
      h.code = code /\ h.children p = children /\ (h.legal = true <-> legal) /\
        (h.accepted T = true <-> accepted) /\
        (SyntaxTree.node h ts).cost =
          storageAdd (Storage.mk nodes bytes) (storageSum (ts.map SyntaxTree.cost)) /\
        (SyntaxTree.node h ts).depth = layer + deepest (ts.map SyntaxTree.depth)
    match h with
    | .number num den =>
      row (some 0x00) [] (Nat.gcd num den = 1 /\ exists k, Dvd.dvd den (10 ^ k)) True
        1 (num.size + den.size + 3) 1
    | .constant c => row (some 0x01) [] True True 1 (if c = .pi then 2 else 1) 1
    | .undefined => row (some 0x02) [] True True 1 9 1
    | .symbol x => row (some 0x03) [] True (free x) 1 (size [x]) 1
    | .negate => row (some 0x04) [value] True True 1 0 1
    | .power => row (some 0x05) [value, value] True True 1 0 1
    | .sum ops =>
      row (some 0x06) (List.replicate (ops.length + 1) value) (Ne ops []) True
        1 (ops.length + 1) 1
    | .product ops =>
      row (some 0x07) (List.replicate (ops.length + 1) value) (Ne ops []) True
        1 (ops.length + 1) 1
    | .call f n =>
      row (some 0x08) (List.replicate n value) True
        ((f.name = "rootn" -> n = 2) /\ (List.Mem f.name unary -> n = 1) /\
          (Not (List.Mem f.name ("rootn" :: unary)) -> user f)) 1 (size [f]) 1
    | .piecewise => row (some 0x09) [condition, value, value] True True 1 0 1
    | .derivative x => row (some 0x0A) [value, value] True (free x) 1 (size [x]) 1
    | .substitute xs =>
      row (some 0x0B) (value :: List.replicate xs.length value) (Ne xs [] /\ xs.Nodup)
        (forall x, List.Mem x xs -> free x) 1 (size xs) 1
    | .root => row (some 0x0C) [value, value] True True 1 0 1
    | .croot => row (some 0x0D) [value, value] True True 1 0 1
    | .truth _ => row (some 0x0E) [] True True 1 1 1
    | .text chars => row (some 0x0F) [] True True 1 (8 + (utf8 chars).length) 1
    | .list n => row (some 0x10) (List.replicate n value) True True 1 8 1
    | .tuple n => row (some 0x11) (List.replicate n value) True True 1 8 1
    | .record xs =>
      row (some 0x12) (List.replicate xs.length value) xs.Nodup True 1 (8 + size xs) 1
    | .map ks =>
      row (some 0x13) (List.replicate ks.length value) ks.Nodup True 1 (8 + (ks.map keyed).sum) 1
    | .ctrue _ => row (some 0x14) [] True True 1 0 1
    | .comparison _ => row (some 0x15) [value, value] True True 1 1 1
    | .property _ => row (some 0x16) [value] True True 1 1 1
    | .defined => row (some 0x17) [value] True True 1 0 1
    | .not => row (some 0x18) [condition] True True 1 0 1
    | .and n => row (some 0x19) (List.replicate n condition) (2 <= n) True 1 0 1
    | .or n => row (some 0x1A) (List.replicate n condition) (2 <= n) True 1 0 1
    | .expr => row (some 0x1B) [.program] True True 1 0 0
    | .letIn x => row (some 0x1C) [.program] True (free x) 1 (size [x]) 0
    | .localfn f =>
      row (some 0x1D) [.body f.mode] (f.name :: f.params).Nodup
        (user f.name /\ forall x, List.Mem x f.params -> free x)
        (1 + f.params.length) (8 + size (f.name :: f.params)) 1
    | .forIn x => row (some 0x1E) [.program, .block] True (free x) 1 (size [x]) 0
    | .ret => row (some 0x1F) [.program] True True 1 0 0
    | .ifThen => row (some 0x20) [.branch, .block, .block] True True 1 0 0
    | .usercall f n => row (some 0x21) (List.replicate n .program) True (user f) 1 (size [f]) 1
    | .commandcall c os =>
      row (some 0x22) (List.replicate (os.length - (words os).length) .program) True
        (T.allows c os = true) (1 + (words os).length) (c.bytes.length + size (words os)) 1
    | .block n =>
      row none ((List.range n).map fun i => .statement (i + 1 == n)) (1 <= n) True 1 0 1

/-- What may stand where, and the codec of syntax (`ENC-R02`, `ENC-R04` to `ENC-R07`,
`ENC-R12`):
* a tree can stand at a position exactly when the code of its root is one that the position
  takes, or it is a block where a block stands, its own data are legal, and it has one child
  for each position of its shape, which can stand there;
* any other code fails with `invalid`, whatever the limits are and whatever follows it;
* reading at an expression, a condition or a block gives exactly the trees that can stand
  there, keep the limits of their fields and the nesting depth, and cost no more than is
  left, from their own bytes and no others, and leaves the rest of the budget;
* a block without statements fails with `invalid`;
* reading syntax fails with nothing but `invalid` and `ResourceLimit`;
* a command is allowed when a row of the table has its name, allows the number of its
  operands, and takes a value or one of its words at each position;
* another table of commands only decides which decoded values are accepted, and never
  changes an error other than `invalid`;
* the names with a meaning of their own are the 38 that are written out here, in the five
  categories of the contract, the registered functions second, and the conditions on names are
  those of each node by itself;
* the bytes of a program mean the same under each `Reval`, and under any limits that agree in
  the five that it has;
* the code of a constant, a truth value, a relation, a property and a mode is its position in
  the list that is written out here. -/
def ProgramSyntaxCodec : Prop :=
  let codes : Position -> List Byte := fun
    | .value true | .body .immediate => List.range 0x0E
    | .value false => List.range 0x14
    | .condition _ => [0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A]
    | .program => List.range 0x14 ++ [0x21, 0x22]
    | .branch => List.range 0x1B ++ [0x21, 0x22]
    | .statement false => [0x1B, 0x1C, 0x1D, 0x1E]
    | .statement true => [0x1B, 0x1C, 0x1D, 0x1E, 0x1F, 0x20]
    | .body .delayed | .block => []
  (forall (p : Position) (h : Shape) (ts : List SyntaxTree),
    (SyntaxTree.node h ts).fits p = true <->
      (match h.code with
        | some code => List.Mem code (codes p)
        | none => p = .block \/ p = .body .delayed) /\
      h.legal = true /\ (h.children p).length = ts.length /\
      forall (i : Nat) (q : Position) (t : SyntaxTree),
        (h.children p)[i]? = some q -> ts[i]? = some t -> t.fits q = true) /\
  (forall (W : WireLimits) (d : Nat) (p : Position) (b : Storage) (code : Byte)
      (rest : List Byte),
    Ne p .block -> (forall mode, Ne p (.body mode)) -> Not (List.Mem code (codes p)) ->
    readSyntax W d p b (code :: rest) = .error .invalid) /\
  (forall (M : Reval) (W : WireLimits) (d : Nat) (p : Position) (b b' : Storage)
      (bs rest : List Byte) (t : SyntaxTree),
    (forall last, Ne p (.statement last)) -> (forall mode, Ne p (.body mode)) ->
    (readSyntax W d p b bs = .ok (t, b', rest) <->
      bs = t.encode ++ rest /\ t.fits p = true /\
        firstLimitFailure (WireField.check M W) t.fields = none /\ t.depth <= d /\
        charge t.cost b = .ok b')) /\
  (forall (W : WireLimits) (d : Nat) (b : Storage) (rest : List Byte),
    readSyntax W (d + 1) .block b (0xFF :: rest) = .error .invalid) /\
  (forall (W : WireLimits) (d : Nat) (p : Position) (b : Storage) (bs : List Byte)
      (e : Rejection),
    readSyntax W d p b bs = .error e -> e = .invalid \/ exists f, e = .resourceLimit f) /\
  (forall (T : CommandTable) (command : CommandName) (operands : List Operand),
    T.allows command operands = true <-> exists row, List.Mem row T /\ row.name = command /\
      (forall counts, row.counts = some counts -> List.Mem operands.length counts) /\
      forall (i : Nat) (operand : Operand), operands[i]? = some operand ->
        match row.words.lookup i, operand with
        | none, .value | some none, .word _ => True
        | some (some words), .word w => List.Mem w words
        | _, _ => False) /\
  (forall (M : Reval) (T T' : CommandTable) (L : Limits) (bs : List Byte),
    (forall v, DataValue.decode M T L bs = .ok v ->
      DataValue.decode M T' L bs = if v.Accepted M T' then .ok v else .error .invalid) /\
    (forall e, Ne e .invalid -> DataValue.decode M T L bs = .error e ->
      DataValue.decode M T' L bs = .error e)) /\
  (let registered := ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn",
      "abs"];
    (forall name, List.Mem name registeredNames <-> List.Mem name registered) /\
    (forall name, List.Mem name builtinNames <-> List.Mem name (["pi", "i", "undefined"] ++
      registered ++ ["piecewise", "derivative", "substitute", "root", "croot"] ++
      ["list", "tuple", "record", "map"] ++
      ["not", "and", "or", "defined", "is_complex", "is_real", "is_integer", "is_positive",
        "is_negative", "is_nonnegative", "is_nonpositive", "is_zero", "is_nonzero", "true",
        "false"])) /\
    forall (T : CommandTable) (h : Shape) (ts : List SyntaxTree),
      (SyntaxTree.node h ts).accepted T = (h.accepted T && ts.all fun t => t.accepted T)) /\
  (forall (M M' : Reval) (T : CommandTable) (L L' : Limits) (rest : List Byte),
    L.maxInputBytes = L'.maxInputBytes -> L.maxDepth = L'.maxDepth ->
    L.maxNodes = L'.maxNodes -> L.maxStorageBytes = L'.maxStorageBytes ->
    L.maxIntegerBits = L'.maxIntegerBits ->
    DataValue.decode M T L (version :: 0x4B :: rest) =
      DataValue.decode M' T L' (version :: 0x4B :: rest)) /\
  (let code {E : Type} [BEq E] (entries : List E) (entry : E) : List Byte :=
      [entries.idxOf entry];
    (forall c, (Shape.constant c).encode = code [.pi, .imagI] c) /\
    (forall b, (Shape.truth b).encode = code [false, true] b) /\
    (forall b, (Shape.ctrue b).encode = code [false, true] b) /\
    (forall r, (Shape.comparison r).encode = code [.eq, .ne, .lt, .le, .gt, .ge] r) /\
    (forall p, (Shape.property p).encode = code [.complex, .real, .integer, .positive, .negative,
      .nonnegative, .nonpositive, .zero, .nonzero] p) /\
    (forall f : FunctionHead, (Shape.localfn f).encode = encodeIdent f.name ++
      code [.immediate, .delayed] f.mode ++ encodeNat f.params.length ++
      f.params.flatMap encodeIdent))

/-- User functions (`ENC-R02`, `ENC-R04`, `ENC-R06`, `ENC-R07`):
* the encoding is the tag `0x4A`, the name, the mode (`0x00` for `=` and `0x01` for `:=`), the
  parameters, the body, and the captured names with their values;
* the cost is a container with the bytes of the name and one node for each parameter, the
  body, and for each capture the bytes of its name and its value;
* a function is well formed when the name and the parameters differ from each other, the body
  fits the mode, no captured name repeats and the captured values are well formed; canonical
  when these are and their names ascend; and the library can hold it when its name is none
  of `builtinNames`, no parameter has a reserved name, the names in its body meet their
  conditions and it can hold the captured values. Which names a function captures is free;
* decoding changes nothing but the captured values, which come back canonical and in the
  order of their names, and the encoding does not remember another order;
* a parameter that repeats an earlier one or the name of the function fails with `invalid`
  where it is read, whatever follows it;
* a captured name that is not behind all the ones before it fails with `invalid` where it is
  read, whatever follows it. -/
def UserFunctionEncoding : Prop :=
  let modeByte : FnMode -> Byte := fun
    | .immediate => 0x00
    | .delayed => 0x01
  let captured (es : List (Prod Ident DataValue)) :=
    es.flatMap fun e => encodeIdent e.1 ++ e.2.encodeBody
  (forall f : Func DataValue,
    (DataValue.function f).encodeBody = 0x4A :: encodeIdent f.head.name ++
      modeByte f.head.mode :: encodeNat f.head.params.length ++
      f.head.params.flatMap encodeIdent ++ f.body.encode ++
      encodeNat f.captures.length ++ captured f.captures) /\
  (forall (M : Reval) (f : Func DataValue),
    let names := f.head.name :: f.head.params
    (DataValue.function f).cost M =
      storageAdd (Storage.mk names.length (8 + (names.map fun x => x.bytes.length).sum))
        (storageAdd f.body.cost (storageSum (f.captures.map fun e =>
          storageAdd (keyExtra e.1.bytes.length) (e.2.cost M))))) /\
  (forall (M : Reval) (T : CommandTable) (f : Func DataValue),
    let parts (P : DataValue -> Prop) := forall e, List.Mem e f.captures -> P e.2
    ((DataValue.function f).WellFormed <->
      (f.head.name :: f.head.params).Nodup /\ f.body.fits (.body f.head.mode) = true /\
        (f.captures.map Prod.fst).Nodup /\ parts DataValue.WellFormed) /\
    ((DataValue.function f).Canonical <->
      parts DataValue.Canonical /\
        (f.captures.map Prod.fst).Pairwise fun x y =>
          Kalyx.Spec.Value.compareString x.name y.name = .lt) /\
    ((DataValue.function f).Accepted M T <->
      Not (List.Mem f.head.name.name builtinNames) /\
        (forall x, List.Mem x f.head.params -> x.isFree = true) /\ f.body.accepted T = true /\
        parts fun v => v.Accepted M T)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (f : Func DataValue) (w : DataValue),
    (DataValue.function f).WellFormed ->
    DataValue.decode M T L (DataValue.function f).encode = .ok w ->
    exists es, w = .function { f with captures := es } /\
      es.Perm (f.captures.map fun e => (e.1, e.2.canonicalize)) /\
      (es.map Prod.fst).Pairwise fun x y =>
        Kalyx.Spec.Value.compareString x.name y.name = .lt) /\
  (forall (f : Func DataValue) (es : List (Prod Ident DataValue)),
    f.captures.Perm es -> (f.captures.map Prod.fst).Nodup ->
    (DataValue.function f).encode = (DataValue.function { f with captures := es }).encode) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (f : Ident) (mode : FnMode) (n : Nat)
      (params : List Ident) (rest : List Byte),
    let bs := version :: 0x4A :: encodeIdent f ++ modeByte mode :: encodeNat n ++
      params.flatMap encodeIdent ++ rest
    Not (f :: params).Nodup -> params.length <= n -> n <= L.maxNodes -> 1 <= L.maxDepth ->
    bs.length <= L.maxInputBytes -> DataValue.decode M T L bs = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (f : Func DataValue) (x : Ident) (n : Nat)
      (rest : List Byte),
    let bs := version :: 0x4A :: f.head.encode ++ f.body.encode ++ encodeNat n ++
      captured f.captures ++ encodeIdent x ++ rest
    (DataValue.function f).Canonical -> (DataValue.function f).WellFormed ->
    (DataValue.function f).FitsBody M L -> f.captures.length < n ->
    f.code.cost.nodes + n <= L.maxNodes -> bs.length <= L.maxInputBytes ->
    (exists e, List.Mem e f.captures /\
      Ne (Kalyx.Spec.Value.compareString e.1.name x.name) .lt) ->
    DataValue.decode M T L bs = .error .invalid)

/-- Random streams (`ENC-R02`, `ENC-R04`, `ENC-R06`, `ENC-R07`):
* the encoding is the tag `0x4D`, the algorithm `0x01`, the 32 bytes of the key, the counter,
  and the labels of the path. A stream costs one node, 48 bytes and 8 for each label, has
  depth 0, and is always canonical and one that the library can hold;
* it reads back when its numbers are below `2^64` and its path has at most `maxDepth` labels,
  and otherwise fails with `IntegerBits` or `Depth`, the counter first, then the length of
  the path, and then the labels;
* the check that encoding makes reports the same limits in the same order;
* another algorithm fails with `invalid`;
* the length of the path is compared before the labels are read. -/
def RandomStreamEncoding : Prop :=
  (forall (M : Reval) (T : CommandTable) (g : StreamState),
    let v := DataValue.stream g
    v.encodeBody = 0x4D :: 0x01 :: g.key.map UInt8.toNat ++ encodeNat g.counter ++
      encodeNat g.path.length ++ g.path.flatMap encodeNat /\
    v.cost M = Storage.mk 1 (48 + 8 * g.path.length) /\ v.depth M = 0 /\
    v.WellFormed /\ v.Canonical /\ v.Accepted M T) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (g : StreamState),
    let v := DataValue.stream g
    let exceeded : Option LimitField :=
      if 2 ^ 64 <= g.counter then some .integerBits
      else if L.maxDepth < g.path.length then some .depth
      else if (g.path.any fun n => decide (2 ^ 64 <= n)) = true then some .integerBits
      else none
    v.checkFields M (wireLimits L) = exceeded /\
    (v.encode.length <= L.maxInputBytes -> 1 <= L.maxNodes ->
      48 + 8 * g.path.length <= L.maxStorageBytes ->
      DataValue.decode M T L v.encode =
        match exceeded with
        | some f => .error (.resourceLimit f)
        | none => .ok v)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (algorithm : Byte) (rest : List Byte),
    Ne algorithm 0x01 -> rest.length + 3 <= L.maxInputBytes ->
    DataValue.decode M T L (version :: 0x4D :: algorithm :: rest) = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (key : List UInt8) (counter n : Nat)
      (rest : List Byte),
    let bs := version :: 0x4D :: 0x01 :: key.map UInt8.toNat ++ encodeNat counter ++
      encodeNat n ++ rest
    key.length = 32 -> counter < 2 ^ 64 -> L.maxDepth < n -> bs.length <= L.maxInputBytes ->
    DataValue.decode M T L bs = .error (.resourceLimit .depth))

/-- The stages that apply a user function (`ENC-R02`, `ENC-R05`, `ENC-R07`). That such an
iterator goes on after decoding like the one that was encoded is in `IteratorResumption`:
* a `map` has the forecast of its source; a `filter` has it when the source gives nothing
  more or never finishes, and otherwise its state does not tell;
* a `zip` of a side whose state does not tell gives nothing more when the other side gives
  nothing more, a pending value counted, and otherwise its state does not tell;
* such an iterator is well formed, canonical or one that the library can hold exactly when its
  source and its function are;
* its rows are those of its source and one more, which names the row before it and has the
  bytes of the function without its tag;
* a step asks the source. A `map` yields the result for the value; a `filter` yields the value
  when the result is `true` and skips when it is `false`; and any other result, or none,
  stops the iterator, whose state stays as it was;
* a `zip` stops when the side that it asks stops. -/
def HigherOrderStages : Prop :=
  (forall (s : Stage DataValue) (f : Func DataValue),
    (Stage.apply .map s f).forecast = s.forecast /\
    (Stage.apply .filter s f).forecast =
      if s.forecast = .exact 0 \/ s.forecast = .never then s.forecast else .unknown) /\
  (forall (l r : Stage DataValue) (pending : Option DataValue),
    (l.forecast = .unknown -> (Stage.zip l r pending).forecast =
      if r.forecast = .exact 0 then .exact 0 else .unknown) /\
    (r.forecast = .unknown -> (Stage.zip l r pending).forecast =
      if l.forecast = .exact 0 /\ pending.isNone = true then .exact 0 else .unknown)) /\
  (forall (M : Reval) (T : CommandTable) (k : ApplyKind) (s : Stage DataValue)
      (f : Func DataValue),
    let both (P : DataValue -> Prop) :=
      P (.iterator (.apply k s f)) <-> P (.iterator s) /\ P (.function f)
    both DataValue.WellFormed /\ both DataValue.Canonical /\ both fun v => v.Accepted M T) /\
  (forall (k : ApplyKind) (s : Stage DataValue) (f : Func DataValue) (base i : Nat),
    (Stage.apply k s f).rows base = s.rows base ++ [.apply k (base + s.size - 1) f] /\
    encodeRow ((StageRow.apply k i f).map DataValue.encodeBody) =
      (match k with
        | .map => 0x05
        | .filter => 0x06) :: encodeNat i ++ (DataValue.function f).encodeBody.tail) /\
  (forall (apply : Applying) (k : ApplyKind) (s : Stage DataValue) (f : Func DataValue),
    (Stage.apply k s f).advance apply =
      match s.advance apply with
      | (.yields v, t) =>
        match k, apply f v with
        | .map, some w => (.yields w, .apply k t f)
        | .filter, some (.atom (.truth .true)) => (.yields v, .apply k t f)
        | .filter, some (.atom (.truth .false)) => (.skips, .apply k t f)
        | _, _ => (.stops, .apply k s f)
      | (outcome, t) => (outcome, .apply k t f)) /\
  (forall (apply : Applying) (l r : Stage DataValue) (v : DataValue),
    ((l.advance apply).1 = .stops -> ((Stage.zip l r none).advance apply).1 = .stops) /\
    ((r.advance apply).1 = .stops -> ((Stage.zip l r (some v)).advance apply).1 = .stops))

end Kalyx.Statements.Encoding

end
