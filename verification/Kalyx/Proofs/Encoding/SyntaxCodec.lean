module

public import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.SyntaxTrees
import Kalyx.Proofs.Encoding.Values
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: the codec of syntax, shared proof layer

How the encoding of a tree of syntax reads back, as `Reads` and `ReadsPart`: first the readers
of the own data of a node (`readShape_reads`), then the node (`readNode_reads`), then a tree at
each position (`readSyntax_reads`). The way back takes the same steps (`readShape_spells`,
`readNode_spells`, `readSyntax_spells`): whatever is read is the encoding of what it gives. Last
the state of a random stream, in both directions.
-/

namespace Kalyx.Proofs.Encoding.SyntaxCodec

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (MapKey containerOverhead keyExtra storageAdd storageZero stringCost)
open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.CompositeValues
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.SyntaxTrees

-- Every number goes through `readCapped`. Elaboration reduces the type `Reads (read bs) ..` as far
-- as it can, and this stops it from computing the digits of a number that is not known.
attribute [local irreducible] readCapped

/-! ## Lists of parts that charge nothing -/

private theorem reads_first {A B : Type} {good fits shallow : Prop} (g : A -> B)
    {r : Dec (Prod A (List Byte))} {x : A} {rest : List Byte}
    (h : Reads r good fits shallow (x, rest)) :
    Reads (r.map fun p => (g p.1, p.2)) good fits shallow (g x, rest) :=
  reads_map (A := Prod A (List Byte)) (fun p => (g p.1, p.2)) h

section Lists

variable {A : Type} {read : List Byte -> Dec (Prod A (List Byte))} {enc : A -> List Byte}
  {fits : A -> Prop}

/-- Parts that read back one by one read back in a row. -/
private theorem readList_reads (xs : List A)
    (h : forall x, x ∈ xs -> forall rest,
      Reads (read (enc x ++ rest)) True (fits x) True (x, rest)) (rest : List Byte) :
    Reads (readList read xs.length (xs.flatMap enc ++ rest)) True (forall x, x ∈ xs -> fits x) True
      (xs, rest) := by
  induction xs with
  | nil => exact reads_congr (reads_ok _) Iff.rfl (by simp) Iff.rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, List.forall_mem_cons]
    exact reads_congr (reads_bind (h x List.mem_cons_self _) fun _ _ _ =>
      reads_first (x :: .) (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))
      and_self_iff Iff.rfl and_self_iff

variable [BEq A] [LawfulBEq A]

/-- Parts that have to be new read back when none repeats and none is among `before`. -/
private theorem readFresh_reads
    (h : forall x rest, Reads (read (enc x ++ rest)) True (fits x) True (x, rest))
    (before xs : List A) (rest : List Byte) :
    Reads (readFresh read before xs.length (xs.flatMap enc ++ rest))
      (xs.Nodup /\ forall x, x ∈ xs -> Not (x ∈ before)) (forall x, x ∈ xs -> fits x) True
      (xs, rest) := by
  induction xs generalizing before with
  | nil => exact reads_congr (reads_ok _) (by simp) (by simp) Iff.rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons]
    refine reads_congr (reads_bind (h x _) fun _ _ _ => reads_bind
      (reads_need (before.contains x = false)) fun _ _ _ =>
        reads_first (x :: .) (ih (x :: before))) ?_ ?_ (by simp)
    case refine_2 => rw [List.forall_mem_cons, true_and]
    rw [List.nodup_cons, List.forall_mem_cons, Bool.eq_false_iff, Ne, List.contains_iff_mem]
    simp only [List.mem_cons, not_or, true_and]
    exact ⟨fun h => ⟨⟨fun hx => (h.2.2 x hx).1 rfl, h.2.1⟩, h.1, fun y hy => (h.2.2 y hy).2⟩,
      fun h => ⟨h.2.1, h.1.2, fun y hy => ⟨fun he => h.1.1 (he ▸ hy), h.2.2 y hy⟩⟩⟩

private theorem readDistinct_reads (nodes : Nat)
    (h : forall x rest, Reads (read (enc x ++ rest)) True (fits x) True (x, rest))
    (before xs : List A) (rest : List Byte) :
    Reads (readDistinct nodes read before (encodeNat xs.length ++ (xs.flatMap enc ++ rest)))
      (xs.Nodup /\ forall x, x ∈ xs -> Not (x ∈ before))
      (xs.length <= nodes /\ forall x, x ∈ xs -> fits x) True (xs, rest) :=
  reads_congr (reads_bind (reads_of_fitsOrLimit (readSize_fitsOrLimit .nodes nodes xs.length _))
    fun _ _ _ => readFresh_reads h before xs rest) (iff_of_eq (true_and _)) Iff.rfl (and_self_iff)

end Lists

section Tables

variable {A : Type} [BEq A] {table : List A}

private theorem readEntry_reads {x : A} (h : entryAt table (codeIn table x) = .ok x)
    (rest : List Byte) : Reads (readEnumByte (entryAt table) (codeIn table x :: rest)) True True
      True (x, rest) := by
  change Reads ((entryAt table (codeIn table x)).map fun y => (y, rest)) _ _ _ _
  rw [h]; exact reads_ok _

private theorem readOperators_reads (nodes : Nat)
    (h : forall x, entryAt table (codeIn table x) = .ok x) (ops : List A) (rest : List Byte) :
    Reads (readOperators nodes table
      (encodeNat (ops.length + 1) ++ (ops.map (codeIn table) ++ rest))) True
      (ops.length + 1 <= nodes) True (ops, rest) := by
  rw [List.map_eq_flatMap]
  exact reads_congr (reads_bind (reads_of_fitsOrLimit
    (readSize_fitsOrLimit .nodes nodes (ops.length + 1) _)) fun _ _ _ =>
      readList_reads (fits := fun _ => True) ops (fun x _ => readEntry_reads (h x)) rest)
    and_self_iff (and_iff_left fun _ _ => trivial) and_self_iff

end Tables

/-! ## The own data of a node -/

/-- The number that a shape writes of its parts, 0 when it writes none. -/
private def shapeCount : Shape -> Nat
  | .sum ops => ops.length + 1
  | .product ops => ops.length + 1
  | .call _ count | .usercall _ count | .list count | .tuple count | .and count | .or count
  | .block count => count
  | .substitute names | .record names => names.length
  | .map keys => keys.length
  | .localfn head => head.params.length
  | .commandcall _ operands => operands.length
  | _ => 0

/-- What reading the own data of a node checks itself: that no name and no key repeats.
`Shape.legal` implies it. -/
private def shapeFresh : Shape -> Prop
  | .substitute names | .record names => names.Nodup
  | .map keys => keys.Nodup
  | .localfn head => head.names.Nodup
  | _ => True

private theorem shapeFresh_of_legal {h : Shape} (hl : h.legal = true) : shapeFresh h := by
  cases h with
  | substitute names =>
    exact of_decide_eq_true (p := names.Nodup) (Bool.and_eq_true_iff.mp hl).2
  | record names => exact of_decide_eq_true (p := names.Nodup) hl
  | map keys => exact of_decide_eq_true (p := keys.Nodup) hl
  | localfn head => exact of_decide_eq_true (p := head.names.Nodup) hl
  | _ => trivial

section Shapes

variable (M : Reval) (W : WireLimits)

private theorem readName_reads (x : Ident) (rest : List Byte) :
    Reads (readName W (encodeIdent x ++ rest)) True (FieldFits M W x.wireField) True (x, rest) :=
  reads_of_fitsOrLimit (decodeIdent_fitsOrLimit .inputBytes W.maxInputBytes x rest)

private theorem readCommandName_reads (c : CommandName) (rest : List Byte) :
    Reads (readCommandName W (encodeNat c.bytes.length ++ (c.bytes ++ rest))) True
      (c.bytes.length <= W.maxInputBytes) True (c, rest) := by
  obtain ⟨s, hv⟩ := c
  rw [<- List.append_assoc]
  refine reads_congr (reads_bind (reads_of_fitsOrLimit
    (decodeText_fitsOrLimit W.maxInputBytes s.toList rest)) (good' := True) (fits' := True)
      (shallow' := True) fun _ _ _ => ?_) and_self_iff (iff_of_eq (and_true _)) and_self_iff
  simp only [String.ofList_toList, hv, dite_true]
  exact reads_ok _

private theorem readOperand_reads (o : Operand) (rest : List Byte) :
    Reads (readOperand W (o.encode ++ rest)) True (forall f, f ∈ o.fields -> FieldFits M W f) True
      (o, rest) := by
  cases o with
  | value =>
    have h : readOperand W (Operand.value.encode ++ rest) = .ok (.value, rest) := rfl
    rw [h]; exact ⟨rfl, trivial, fun _ h => absurd h List.not_mem_nil, trivial⟩
  | word w =>
    exact reads_congr (reads_first Operand.word (readName_reads M W w rest))
      Iff.rfl List.forall_mem_singleton.symm Iff.rfl

private theorem readHead_reads (nodes : Nat) (head : FunctionHead) (rest : List Byte) :
    Reads (readHead W nodes (head.encode ++ rest)) head.names.Nodup
      (head.params.length <= nodes /\ forall x, x ∈ head.names -> FieldFits M W x.wireField) True
      (head, rest) := by
  obtain ⟨name, mode, params⟩ := head
  have hm : entryAt modes (codeIn modes mode) = .ok mode := by cases mode <;> rfl
  simp only [FunctionHead.encode, List.append_assoc, List.cons_append]
  refine reads_congr (reads_bind (readName_reads M W name _) fun _ _ _ =>
    reads_bind (readEntry_reads hm _) fun _ _ _ =>
      reads_first (FunctionHead.mk name mode)
        (readDistinct_reads nodes (readName_reads M W) [name] params rest)) ?_ ?_ (by simp)
  · simp only [FunctionHead.names, List.nodup_cons, List.mem_singleton, true_and]
    exact ⟨fun h => ⟨fun hx => h.2 name hx rfl, h.1⟩, fun h => ⟨h.2, fun x hx he => h.1 (he ▸ hx)⟩⟩
  · simp only [FunctionHead.names, List.forall_mem_cons, true_and]
    exact and_left_comm

/-- How the own data of a shape read back when `nodes` nodes are left. -/
private abbrev ShapeReads (nodes : Nat) (r : Dec (Prod Shape (List Byte))) (h : Shape)
    (rest : List Byte) : Prop :=
  Reads r (shapeFresh h) (shapeCount h <= nodes /\ forall f, f ∈ h.fields -> FieldFits M W f) True
    (h, rest)

/-! A shape without data, with one name, with a number of child nodes, with both, with one byte,
and with names. -/

private theorem reads_plain (nodes : Nat) (h : Shape) (rest : List Byte) (hs : shapeFresh h)
    (hc : shapeCount h = 0) (hf : h.fields = []) :
    ShapeReads M W nodes (.ok (h, rest)) h rest :=
  ⟨rfl, hs, ⟨hc ▸ Nat.zero_le _, fun _ hm => absurd (hf ▸ hm) List.not_mem_nil⟩, trivial⟩

private theorem reads_name (nodes : Nat) (make : Ident -> Shape) (x : Ident) (rest : List Byte)
    (hs : shapeFresh (make x)) (hc : shapeCount (make x) = 0)
    (hf : (make x).fields = [x.wireField]) :
    ShapeReads M W nodes ((readName W (encodeIdent x ++ rest)).map fun p => (make p.1, p.2))
      (make x) rest := by
  rw [ShapeReads, hc, hf, List.forall_mem_singleton]
  exact reads_congr (reads_first make (readName_reads M W x rest))
    (iff_of_true trivial hs) (and_iff_right (Nat.zero_le _)).symm Iff.rfl

private theorem reads_count (nodes : Nat) (make : Nat -> Shape) (n : Nat) (rest : List Byte)
    (hs : shapeFresh (make n)) (hc : shapeCount (make n) = n) (hf : (make n).fields = []) :
    ShapeReads M W nodes ((readSize .nodes nodes (encodeNat n ++ rest)).map
      fun p => (make p.1, p.2)) (make n) rest := by
  rw [ShapeReads, hc, hf]
  exact reads_congr (reads_first make
    (reads_of_fitsOrLimit (readSize_fitsOrLimit .nodes nodes n rest))) (iff_of_true trivial hs)
      (and_iff_left fun _ h => absurd h List.not_mem_nil).symm Iff.rfl

private theorem reads_nameCount (nodes : Nat) (make : Ident -> Nat -> Shape) (x : Ident) (n : Nat)
    (rest : List Byte) (hs : shapeFresh (make x n)) (hc : shapeCount (make x n) = n)
    (hf : (make x n).fields = [x.wireField]) :
    ShapeReads M W nodes ((readName W ((encodeIdent x ++ encodeNat n) ++ rest)).bind fun p =>
      (readSize .nodes nodes p.2).map fun q => (make p.1 q.1, q.2)) (make x n) rest := by
  rw [ShapeReads, hc, hf, List.forall_mem_singleton, List.append_assoc]
  exact reads_congr (reads_bind (readName_reads M W x _) fun _ _ _ =>
    reads_first (make x)
      (reads_of_fitsOrLimit (readSize_fitsOrLimit .nodes nodes n rest)))
    (iff_of_true ⟨trivial, trivial⟩ hs) and_comm and_self_iff

private theorem reads_byte {E : Type} {dec : Byte -> Dec E} {b : Byte} {x : E} (nodes : Nat)
    (hd : dec b = .ok x) (make : E -> Shape) (rest : List Byte) (hs : shapeFresh (make x))
    (hc : shapeCount (make x) = 0) (hf : (make x).fields = []) :
    ShapeReads M W nodes ((readEnumByte dec ([b] ++ rest)).map fun p => (make p.1, p.2)) (make x)
      rest := by
  change Reads (((dec b).map fun y => (y, rest)).map _) _ _ _ _
  rw [hd]; exact reads_plain M W nodes _ rest hs hc hf

private theorem reads_names (nodes : Nat) (make : List Ident -> Shape) (names : List Ident)
    (rest : List Byte) (hs : shapeFresh (make names) <-> names.Nodup)
    (hc : shapeCount (make names) = names.length)
    (hf : (make names).fields = names.map Ident.wireField) :
    ShapeReads M W nodes ((readDistinct nodes (readName W) []
      ((encodeNat names.length ++ names.flatMap encodeIdent) ++ rest)).map
        fun p => (make p.1, p.2)) (make names) rest := by
  rw [ShapeReads, hc, hf, List.forall_mem_map, List.append_assoc]
  exact reads_congr (reads_first make
    (readDistinct_reads nodes (readName_reads M W) [] names rest))
    ((and_iff_left fun _ _ => List.not_mem_nil).trans hs.symm) Iff.rfl Iff.rfl

private theorem readShape_commandcall (nodes : Nat) (c : CommandName) (operands : List Operand)
    (rest : List Byte) :
    ShapeReads M W nodes (readShape W nodes (Shape.commandcall c operands).code
      ((Shape.commandcall c operands).encode ++ rest)) (.commandcall c operands) rest := by
  rw [Shape.encode]
  simp only [List.append_assoc]
  refine reads_congr (reads_bind (readCommandName_reads W c _) fun _ _ _ =>
    reads_bind (reads_of_fitsOrLimit (readSize_fitsOrLimit .nodes nodes operands.length _))
      fun _ _ _ => reads_first (Shape.commandcall c)
        (readList_reads operands (fun o _ => readOperand_reads M W o) rest))
    (by simp [shapeFresh]) ?_ (by simp)
  rw [Shape.fields, List.forall_mem_cons, List.forall_mem_flatMap]
  exact and_left_comm

/-- The own data of a shape read back in front of any bytes, when no name and no key repeats. A
number of parts above the nodes that are left names a limit, before anything is charged. -/
private theorem readShape_reads (nodes : Nat) (h : Shape) (rest : List Byte) :
    Reads (readShape W nodes h.code (h.encode ++ rest)) (shapeFresh h)
      (shapeCount h <= nodes /\ forall f, f ∈ h.fields -> FieldFits M W f) True (h, rest) := by
  cases h with
  | number num den =>
    rw [Shape.encode, List.append_assoc]
    refine reads_congr (reads_bind (reads_of_fitsOrLimit (readNatBits_fitsOrLimit _ num _))
      fun _ _ _ => reads_first (Shape.number num)
        (reads_of_fitsOrLimit (readNatBits_fitsOrLimit _ den rest))) and_self_iff ?_ and_self_iff
    rw [Shape.fields, List.forall_mem_cons, List.forall_mem_singleton]
    exact (and_iff_right (Nat.zero_le _)).symm
  | constant c =>
    exact reads_byte M W nodes (by cases c <;> rfl) .constant rest trivial rfl rfl
  | symbol x => exact reads_name M W nodes .symbol x rest trivial rfl rfl
  | derivative x => exact reads_name M W nodes .derivative x rest trivial rfl rfl
  | letIn x => exact reads_name M W nodes .letIn x rest trivial rfl rfl
  | forIn x => exact reads_name M W nodes .forIn x rest trivial rfl rfl
  | sum ops =>
    rw [Shape.encode, List.append_assoc]
    exact reads_congr (reads_first Shape.sum
      (readOperators_reads nodes (fun x => by cases x <;> rfl) ops rest)) Iff.rfl
      (and_iff_left fun _ h => absurd h List.not_mem_nil).symm Iff.rfl
  | product ops =>
    rw [Shape.encode, List.append_assoc]
    exact reads_congr (reads_first Shape.product
      (readOperators_reads nodes (fun x => by cases x <;> rfl) ops rest)) Iff.rfl
      (and_iff_left fun _ h => absurd h List.not_mem_nil).symm Iff.rfl
  | call f n => exact reads_nameCount M W nodes .call f n rest trivial rfl rfl
  | usercall f n => exact reads_nameCount M W nodes .usercall f n rest trivial rfl rfl
  | substitute names => exact reads_names M W nodes .substitute names rest Iff.rfl rfl rfl
  | record names => exact reads_names M W nodes .record names rest Iff.rfl rfl rfl
  | truth b => exact reads_byte M W nodes (by cases b <;> rfl) .truth rest trivial rfl rfl
  | ctrue b => exact reads_byte M W nodes (by cases b <;> rfl) .ctrue rest trivial rfl rfl
  | comparison q => exact reads_byte M W nodes (by cases q <;> rfl) .comparison rest trivial rfl rfl
  | property q => exact reads_byte M W nodes (by cases q <;> rfl) .property rest trivial rfl rfl
  | text chars =>
    refine reads_congr (reads_first Shape.text
      (reads_of_fitsOrLimit (decodeText_fitsOrLimit W.maxInputBytes chars rest))) Iff.rfl ?_ Iff.rfl
    rw [Shape.fields, List.forall_mem_singleton, <- utf8Size_eq]
    exact (and_iff_right (Nat.zero_le _)).symm
  | list n => exact reads_count M W nodes .list n rest trivial rfl rfl
  | tuple n => exact reads_count M W nodes .tuple n rest trivial rfl rfl
  | and n => exact reads_count M W nodes .and n rest trivial rfl rfl
  | or n => exact reads_count M W nodes .or n rest trivial rfl rfl
  | block n => exact reads_count M W nodes .block n rest trivial rfl rfl
  | map keys =>
    rw [Shape.encode, List.append_assoc]
    exact reads_congr (reads_first Shape.map
      (readDistinct_reads nodes (reads_mapKey M W) [] keys rest))
      (and_iff_left fun _ _ => List.not_mem_nil) (and_congr_right' List.forall_mem_flatMap.symm)
      Iff.rfl
  | localfn head =>
    exact reads_congr (reads_first Shape.localfn
      (readHead_reads M W nodes head rest)) Iff.rfl (and_congr_right' List.forall_mem_map.symm)
      Iff.rfl
  | commandcall c operands => exact readShape_commandcall M W nodes c operands rest
  | _ => exact reads_plain M W nodes _ rest trivial rfl rfl

end Shapes

/-! ## Nodes -/

private theorem operands_length (operands : List Operand) : operands.length =
    (storageSum (operands.map Operand.cost)).nodes + operands.countP (. == .value) := by
  induction operands with
  | nil => rfl
  | cons o os ih =>
    rw [List.length_cons, ih, List.map_cons, storageSum_cons, List.countP_cons]
    cases o <;> simp [Operand.cost, storageAdd, storageZero] <;> omega

/-- What a node writes of its parts is less than the nodes that the whole tree costs, so a
number that is too large for the nodes that are left names a limit that the tree exceeds. -/
private theorem shapeCount_lt (p : Position) (h : Shape) (ts : List SyntaxTree)
    (hl : (h.children p).length = ts.length) :
    shapeCount h < (SyntaxTree.node h ts).cost.nodes := by
  have hs : ts.length <= (storageSum (ts.map SyntaxTree.cost)).nodes := by
    rw [<- List.length_map (as := ts) SyntaxTree.cost]
    exact length_le_storageSum (List.forall_mem_map.mpr fun t _ => syntax_cost_pos t)
  have hn : shapeCount h < h.cost.nodes + (h.children p).length := by
    cases h with
    | commandcall c operands =>
      have := operands_length operands
      simp only [shapeCount, Shape.cost, Shape.children, storageAdd, List.length_replicate]
      omega
    | _ => first
      | (simp [shapeCount, Shape.cost, Shape.children, storageAdd, containerOverhead, keyExtra,
          stringCost, FunctionHead.names]; done)
      | (simp [shapeCount, Shape.cost, Shape.children]; omega)
  rw [cost_node]
  exact Nat.lt_of_lt_of_le hn (Nat.add_le_add_left (hl ▸ hs) _)

private theorem readCode_ok {p : Position} {c : Option Byte} (ha : p.admits c = true)
    (bs : List Byte) : readCode p (c.toList ++ bs) = .ok (c, bs) := by
  have hb := takesBlock_of_admits ha
  unfold readCode
  cases c with
  | none => rw [<- hb]; rfl
  | some c => rw [<- hb]; exact congrArg (Except.map _) (need_pos ha _)

public theorem readCode_refused {p : Position} {c : Option Byte} (hb : c.isNone = p.takesBlock)
    (ha : p.admits c = false) (bs : List Byte) :
    readCode p (c.toList ++ bs) = .error .invalid := by
  unfold readCode
  cases c with
  | none =>
    have hp : p.inner = .block := eq_of_beq hb.symm
    unfold Position.admits at ha; rw [hp] at ha; cases ha
  | some c =>
    rw [<- hb]; exact congrArg (Except.map _) (need_neg (Bool.eq_false_iff.mp ha) _)

private theorem forall_mem_zip_cons {A B : Type} (a : A) (b : B) (as : List A) (bs : List B)
    (P : A -> B -> Prop) : (forall x y, (x, y) ∈ (a :: as).zip (b :: bs) -> P x y) <->
      P a b /\ forall x y, (x, y) ∈ as.zip bs -> P x y := by
  rw [List.zip_cons_cons]
  exact ⟨fun h => ⟨h a b List.mem_cons_self, fun x y hm => h x y (List.mem_cons_of_mem _ hm)⟩,
    fun h x y hm => (List.mem_cons.mp hm).elim (fun he => by cases he; exact h.1) (h.2 x y)⟩

/-- How the encoding of a tree at a position reads back, where `shallow` says that the depth is
enough. -/
public abbrev TreeReads (M : Reval) (W : WireLimits)
    (r : Dec (Prod SyntaxTree (Prod Storage (List Byte)))) (p : Position) (t : SyntaxTree)
    (shallow : Prop) (b : Storage) (rest : List Byte) : Prop :=
  ReadsPart r (t.fits p = true) (forall f, f ∈ t.fields -> FieldFits M W f) shallow t t.cost b rest

/-- Trees that read back one by one, each at its position, read back in a row. -/
private theorem readTrees_reads {read : Position -> Reader SyntaxTree}
    {good shallow : Position -> SyntaxTree -> Prop} {checks : SyntaxTree -> Prop}
    (ps : List Position) (ts : List SyntaxTree) (hl : ps.length = ts.length)
    (h : forall q t, (q, t) ∈ ps.zip ts -> forall b rest,
      ReadsPart (read q b (t.encode ++ rest)) (good q t) (checks t) (shallow q t) t t.cost b rest)
    (b : Storage) (rest : List Byte) :
    ReadsPart (readTrees read ps b (ts.flatMap SyntaxTree.encode ++ rest))
      (forall q t, (q, t) ∈ ps.zip ts -> good q t) (forall t, t ∈ ts -> checks t)
      (forall q t, (q, t) ∈ ps.zip ts -> shallow q t) ts (storageSum (ts.map SyntaxTree.cost)) b
      rest := by
  induction ps generalizing ts b with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    exact reads_congr (readsPart_ok [] b rest) (by simp) (and_congr_left' (by simp)) (by simp)
  | cons p ps ih => cases ts with
    | nil => cases hl
    | cons t ts =>
      rw [forall_mem_zip_cons] at h ⊢
      rw [forall_mem_zip_cons, List.forall_mem_cons, List.flatMap_cons, List.append_assoc]
      exact readsPart_bind (h.1 b _) fun _ _ _ _ =>
        readsPart_map (t :: .) (ih ts (Nat.succ.inj hl) h.2 _)

/-- A node whose code does not stand at its position fails there, whatever follows. -/
private theorem readNode_refused (W : WireLimits) (read : Position -> Reader SyntaxTree)
    {p : Position} {h : Shape} {ts : List SyntaxTree}
    (hb : (SyntaxTree.node h ts).isBlock = p.takesBlock) (ha : p.admits h.code = false)
    (b : Storage) (rest : List Byte) :
    readNode W read p b ((SyntaxTree.node h ts).encode ++ rest) = .error .invalid := by
  rw [encode_node, List.append_assoc, List.append_assoc, readNode, readCode_refused hb ha]; rfl

/-- A node whose code stands at its position reads back when its children do. -/
private theorem readNode_reads (M : Reval) (W : WireLimits) {read : Position -> Reader SyntaxTree}
    {shallow : Position -> SyntaxTree -> Prop} {p : Position} {h : Shape} {ts : List SyntaxTree}
    (ha : p.admits h.code = true) (hl : (h.children p).length = ts.length)
    (hr : forall q t, (q, t) ∈ (h.children p).zip ts -> forall b rest,
      TreeReads M W (read q b (t.encode ++ rest)) q t (shallow q t) b rest)
    (b : Storage) (rest : List Byte) :
    TreeReads M W (readNode W read p b ((SyntaxTree.node h ts).encode ++ rest)) p (.node h ts)
      (forall q t, (q, t) ∈ (h.children p).zip ts -> shallow q t) b rest := by
  have hc := shapeCount_lt p h ts hl
  rw [TreeReads, fits_node, fields_node, List.forall_mem_append, List.forall_mem_flatMap,
    encode_node, List.append_assoc, List.append_assoc, readNode, readCode_ok ha, ok_bind]
  rw [cost_node] at hc ⊢
  refine reads_congr (readsPart_bind_free (readShape_reads M W b.nodes h _) fun _ _ _ =>
    readsPart_bind_free (reads_need (h.legal = true)) fun _ _ _ => readsPart_charge fun _ =>
      readsPart_map (SyntaxTree.node h) (readTrees_reads (h.children p) ts hl hr _ rest)) ?_ ?_
    (by rw [true_and, true_and])
  · exact ⟨fun hg => ⟨ha, hg.2.1, hl, hg.2.2⟩,
      fun hg => ⟨shapeFresh_of_legal hg.2.1, hg.2.1, hg.2.2.2⟩⟩
  · exact ⟨fun hf => ⟨⟨hf.1.1.2, hf.1.2.2⟩, hf.2⟩, fun hf =>
      ⟨⟨⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hc hf.2.1), hf.1.1⟩, trivial, hf.1.2⟩, hf.2⟩⟩

/-! ## Whole trees -/

private theorem deepest_le (ds : List Nat) (d : Nat) :
    deepest ds <= d <-> forall x, x ∈ ds -> x <= d := by
  induction ds with
  | nil => simp [deepest]
  | cons x ds ih =>
    rw [show deepest (x :: ds) = max x (deepest ds) from rfl, Nat.max_le, ih, List.forall_mem_cons]

/-- The depth that is left for a tree at a position: the body of a function stands one level
below the function. -/
private def depthAt (d : Nat) : Position -> SyntaxTree -> Prop
  | .body _, t => t.depth + 1 <= d
  | _, t => t.depth <= d

/-- The children of a node are within a depth when the node is, up to what it adds itself. -/
private theorem depthAt_children {p : Position} {h : Shape} {ts : List SyntaxTree}
    (hl : (h.children p).length = ts.length) (d : Nat) :
    (forall q t, (q, t) ∈ (h.children p).zip ts -> depthAt d q t) <->
      match h with
      | .localfn _ => (SyntaxTree.node h ts).depth <= d
      | _ => deepest (ts.map SyntaxTree.depth) <= d := by
  have hd (hb : forall q, q ∈ h.children p -> forall mode, Ne q (.body mode)) :
      (forall q t, (q, t) ∈ (h.children p).zip ts -> depthAt d q t) <->
        deepest (ts.map SyntaxTree.depth) <= d := by
    rw [deepest_le, List.forall_mem_map, <- forall_zip_right hl (fun t => t.depth <= d)]
    refine forall_congr' fun q => forall₂_congr fun t hm => ?_
    cases q with
    | body mode => exact absurd rfl (hb _ (List.of_mem_zip hm).1 mode)
    | _ => exact Iff.rfl
  cases h with
  | localfn head =>
    match ts, hl with
    | [t], _ =>
      simp only [Shape.children, depth_node]
      rw [forall_mem_zip_cons]
      simp [depthAt, Shape.layer, deepest, Nat.add_comm]
  | block n => exact hd (by simp [Shape.children])
  | _ => exact hd (by simp [Shape.children])

/-- How the encoding of a spelled tree reads back at a position that is not a statement. -/
private abbrev SyntaxReads (M : Reval) (W : WireLimits) (d : Nat) : Prop :=
  forall (p : Position) (t : SyntaxTree), (forall last, Ne p (.statement last)) ->
    t.spelled = true -> t.isBlock = p.takesBlock -> forall (b : Storage) (rest : List Byte),
      TreeReads M W (readSyntax W d p b (t.encode ++ rest)) p t (depthAt d p t) b rest

/-- How it reads back as a statement. -/
private abbrev StatementReads (M : Reval) (W : WireLimits) (d : Nat) : Prop :=
  forall (last : Bool) (t : SyntaxTree), t.spelled = true -> t.isBlock = false ->
    forall (b : Storage) (rest : List Byte),
      TreeReads M W (readNode W (readSyntax W d) (.statement last) b (t.encode ++ rest))
        (.statement last) t (t.depth <= d) b rest

/-- A node whose code does not stand at its position does not fit there. -/
private theorem readsPart_refused {A : Type} {r : Dec (Prod A (Prod Storage (List Byte)))}
    {good checks shallow : Prop} {a : A} {c b : Storage} {rest : List Byte}
    (hr : r = .error .invalid) (hg : Not good) :
    ReadsPart r good checks shallow a c b rest := by
  rw [ReadsPart, hr]; exact hg

/-- The children of a shape other than a block are no statements. -/
private theorem children_ne_statement {p q : Position} {h : Shape} (hb : h.code.isNone = false)
    (hq : q ∈ h.children p) (last : Bool) : Ne q (.statement last) := by
  intro he
  subst he
  cases h with
  | block => cases hb
  | _ => simp [Shape.children] at hq

private theorem statementReads {M : Reval} {W : WireLimits} {d : Nat} (hs : SyntaxReads M W d) :
    StatementReads M W d := by
  intro last t ht hb b rest
  obtain ⟨h, ts⟩ := t
  cases ha : (Position.statement last).admits h.code with
  | false =>
    exact readsPart_refused (readNode_refused W _ hb ha b rest)
      fun hg => absurd (((fits_node _ _ _).mp hg).1.symm.trans ha) Bool.noConfusion
  | true =>
    have hn := (spelled_node (.statement last) h ts).mp ht
    refine readsPart_congr (readNode_reads M W ha hn.1 (shallow := depthAt d)
      (fun q t hm => hs q t (children_ne_statement hb (List.of_mem_zip hm).1) (hn.2 q t hm).1
        (hn.2 q t hm).2) b rest) Iff.rfl Iff.rfl ((depthAt_children hn.1 d).trans ?_) rfl
    rw [depth_node]
    cases h <;> first
      | exact Iff.rfl
      | (rw [show Shape.layer _ = 0 from rfl, Nat.zero_add])
      | (cases last <;> cases ha)

/-- A tree at a position other than a statement, whose children read back one level below. -/
private theorem succReads {M : Reval} {W : WireLimits} {d : Nat}
    {read : Position -> Reader SyntaxTree} {p : Position} {h : Shape} {ts : List SyntaxTree}
    (hp : forall last, Ne p (.statement last)) (ht : (SyntaxTree.node h ts).spelled = true)
    (hb : (SyntaxTree.node h ts).isBlock = p.takesBlock)
    (hr : forall q t, q ∈ h.children p -> t.spelled = true -> t.isBlock = q.takesBlock ->
      forall b rest, TreeReads M W (read q b (t.encode ++ rest)) q t (depthAt d q t) b rest)
    (b : Storage) (rest : List Byte) :
    TreeReads M W (readNode W read p b ((SyntaxTree.node h ts).encode ++ rest)) p (.node h ts)
      ((SyntaxTree.node h ts).depth <= d + 1) b rest := by
  cases ha : p.admits h.code with
  | false =>
    exact readsPart_refused (readNode_refused W _ hb ha b rest)
      fun hg => absurd (((fits_node _ _ _).mp hg).1.symm.trans ha) Bool.noConfusion
  | true =>
    have hn := (spelled_node p h ts).mp ht
    refine readsPart_congr (readNode_reads M W ha hn.1 (shallow := depthAt d)
      (fun q t hm => hr q t (List.of_mem_zip hm).1 (hn.2 q t hm).1 (hn.2 q t hm).2) b rest)
      Iff.rfl Iff.rfl ((depthAt_children hn.1 d).trans ?_) rfl
    rw [depth_node, layer_of_admits hp ha, Nat.add_comm, Nat.add_le_add_iff_right]
    cases h with
    | localfn =>
      cases (not_admits_statement hp 0x1D (by decide) (by decide)).symm.trans ha
    | _ => exact Iff.rfl

/-- Without a level left, a tree at a position other than a statement or a body ends with the
depth when its code stands there. -/
private theorem zeroReads {M : Reval} {W : WireLimits} {p : Position} {t : SyntaxTree}
    {r : Dec (Prod SyntaxTree (Prod Storage (List Byte)))}
    (hp : forall last, Ne p (.statement last)) (hb : t.isBlock = p.takesBlock) (b : Storage)
    (rest : List Byte)
    (hr : r = (readCode p (t.encode ++ rest)).bind fun _ => .error (.resourceLimit .depth)) :
    TreeReads M W r p t (t.depth <= 0) b rest := by
  obtain ⟨h, ts⟩ := t
  rw [encode_node, List.append_assoc, List.append_assoc] at hr
  cases ha : p.admits h.code with
  | false =>
    rw [readCode_refused hb ha] at hr
    exact readsPart_refused hr
      fun hg => absurd (((fits_node _ _ _).mp hg).1.symm.trans ha) Bool.noConfusion
  | true =>
    rw [readCode_ok ha] at hr
    rw [TreeReads, ReadsPart, hr, depth_node, layer_of_admits hp ha]
    exact Or.inl ⟨rfl, by omega⟩

private theorem syntaxReads (M : Reval) (W : WireLimits) (d : Nat) : SyntaxReads M W d := by
  induction d with
  | zero =>
    intro p t hp _ hb b rest
    cases p with
    | statement last => exact absurd rfl (hp last)
    | body mode => exact Or.inl ⟨rfl, Nat.not_succ_le_zero _⟩
    | _ => exact zeroReads hp hb b rest rfl
  | succ d ih =>
    intro p t hp ht hb b rest
    cases p with
    | statement last => exact absurd rfl (hp last)
    | body mode =>
      have h := ih (Position.body mode).inner t (by cases mode <;> simp [Position.inner]) ht
        (by cases mode <;> exact hb) b rest
      rw [TreeReads, fits_inner] at h
      cases mode <;> exact readsPart_congr h Iff.rfl Iff.rfl Nat.succ_le_succ_iff.symm rfl
    | block =>
      obtain ⟨h, ts⟩ := t
      refine succReads hp ht hb (d := d) (fun q t hq ht hb => ?_) b rest
      obtain ⟨last, rfl⟩ : exists last, q = .statement last := by
        cases h with
        | block n =>
          obtain ⟨i, _, he⟩ := List.mem_map.mp hq
          exact ⟨_, he.symm⟩
        | _ => cases hb
      exact statementReads ih last t ht hb
    | _ =>
      obtain ⟨h, ts⟩ := t
      exact succReads hp ht hb (d := d) (fun q t hq => ih q t (children_ne_statement hb hq)) b rest

/-- How the encoding of a spelled tree reads back, in the three forms in which the readers use
it: at a position of its own, as the body of a function, and as a statement. -/
public theorem readSyntax_reads (M : Reval) (W : WireLimits) (d : Nat) :
    (forall (p : Position) (t : SyntaxTree), (forall last, Ne p (.statement last)) ->
      (forall mode, Ne p (.body mode)) -> t.spelled = true -> t.isBlock = p.takesBlock ->
        forall (b : Storage) (rest : List Byte),
          TreeReads M W (readSyntax W d p b (t.encode ++ rest)) p t (t.depth <= d) b rest) /\
    (forall (mode : FnMode) (t : SyntaxTree), t.spelled = true ->
      t.isBlock = (Position.body mode).takesBlock -> forall (b : Storage) (rest : List Byte),
        TreeReads M W (readSyntax W d (.body mode) b (t.encode ++ rest)) (.body mode) t
          (t.depth + 1 <= d) b rest) /\
    (forall (last : Bool) (t : SyntaxTree), t.spelled = true -> t.isBlock = false ->
      forall (b : Storage) (rest : List Byte),
        TreeReads M W (readNode W (readSyntax W d) (.statement last) b (t.encode ++ rest))
          (.statement last) t (t.depth <= d) b rest) := by
  refine ⟨fun p t hp hm ht hb b rest => ?_, fun mode t => syntaxReads M W d (.body mode) t
    (by simp), statementReads (syntaxReads M W d)⟩
  have h := syntaxReads M W d p t hp ht hb b rest
  cases p with
  | body mode => exact absurd rfl (hm mode)
  | _ => exact h

/-! ## One spelling -/

/-- Whatever `read` reads stands in front of what is left as the encoding of what it gives. -/
private abbrev Spells {A : Type} (read : List Byte -> Dec (Prod A (List Byte)))
    (enc : A -> List Byte) : Prop :=
  forall bs x rest, read bs = .ok (x, rest) -> bs = enc x ++ rest

private theorem readList_spells {A : Type} {read : List Byte -> Dec (Prod A (List Byte))}
    {enc : A -> List Byte} (h : Spells read enc) {n : Nat} {bs rest : List Byte} {xs : List A}
    (hr : readList read n bs = .ok (xs, rest)) : xs.length = n /\ bs = xs.flatMap enc ++ rest := by
  induction n generalizing bs xs with
  | zero => cases hr; exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨⟨x, bs1⟩, hx, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨ys, bs2⟩, hy, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain rfl := h _ _ _ hx
    obtain ⟨hl, rfl⟩ := ih hy
    exact ⟨congrArg Nat.succ hl, by rw [List.flatMap_cons, List.append_assoc]⟩

/-- Reading parts that have to be new reads the parts. -/
private theorem readList_of_fresh {A : Type} [BEq A] {read : List Byte -> Dec (Prod A (List Byte))}
    {before : List A} {n : Nat} {bs rest : List Byte} {xs : List A}
    (hr : readFresh read before n bs = .ok (xs, rest)) : readList read n bs = .ok (xs, rest) := by
  induction n generalizing before bs xs with
  | zero => exact hr
  | succ n ih =>
    obtain ⟨⟨x, bs1⟩, hx, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨_, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨ys, bs2⟩, hy, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    rw [readList, hx, ok_bind, ih hy]; rfl

private theorem readDistinct_spells {A : Type} [BEq A]
    {read : List Byte -> Dec (Prod A (List Byte))} {enc : A -> List Byte} (h : Spells read enc)
    (nodes : Nat) (before : List A) : Spells (readDistinct nodes read before)
      fun xs => encodeNat xs.length ++ xs.flatMap enc := by
  intro bs xs rest hr
  obtain ⟨⟨n, bs1⟩, hn, hf⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨hl, hb⟩ := readList_spells h (readList_of_fresh hf)
  dsimp only at hl hb ⊢
  rw [(readSize_sound _ _ _ _ _ hn).2, hb, hl, List.append_assoc]

private theorem readEntry_spells {A : Type} [BEq A] [LawfulBEq A] {table : List A}
    (hn : table.Nodup) : Spells (readEnumByte (entryAt table)) fun x => [codeIn table x] := by
  intro bs x rest hr
  obtain ⟨c, rfl, hc⟩ := readEnumByte_eq_ok _ _ _ _ hr
  unfold entryAt at hc
  split at hc
  · next hg =>
    cases hc
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hg
    exact congrArg (. :: rest) (hn.idxOf_getElem c hl).symm
  · cases hc

private theorem readName_spells (W : WireLimits) : Spells (readName W) encodeIdent :=
  fun _ _ _ h => (decodeIdent_sound _ _ _ _ _ h).2

private theorem readOperand_spells (W : WireLimits) : Spells (readOperand W) Operand.encode := by
  intro bs o rest hr
  unfold readOperand at hr
  split at hr
  · cases hr; rfl
  · obtain ⟨⟨w, bs1⟩, hw, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    rw [readName_spells W _ _ _ hw]; rfl
  · cases hr

private theorem readCommandName_spells (W : WireLimits) :
    Spells (readCommandName W) fun c => encodeNat c.bytes.length ++ c.bytes := by
  intro bs c rest hr
  obtain ⟨⟨chars, bs1⟩, hc, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  dsimp only at hr
  split at hr
  · cases hr
    rw [decodeText_sound _ _ _ _ hc]
    simp only [CommandName.bytes, String.toList_ofList]
    rfl
  · cases hr

private theorem readHead_spells (W : WireLimits) (nodes : Nat) :
    Spells (readHead W nodes) FunctionHead.encode := by
  intro bs head rest hr
  obtain ⟨⟨name, bs1⟩, hn, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨mode, bs2⟩, hm, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨params, bs3⟩, hp, he⟩ := (map_eq_ok_iff _ _ _).mp hr
  cases he
  dsimp only at hm hp ⊢
  rw [readName_spells W _ _ _ hn, readEntry_spells (by decide) _ _ _ hm,
    readDistinct_spells (readName_spells W) _ _ _ _ _ hp]
  simp only [FunctionHead.encode, List.append_assoc, List.cons_append, List.nil_append]

/-- The number of operands goes with the operators only when there is one. -/
private theorem readOperators_spells {A : Type} [BEq A] [LawfulBEq A] {table : List A}
    (hn : table.Nodup) {nodes : Nat} {bs rest : List Byte} {ops : List A}
    (hr : readOperators nodes table bs = .ok (ops, rest)) (hl : ops.isEmpty = false) :
    bs = encodeNat (ops.length + 1) ++ ops.map (codeIn table) ++ rest := by
  obtain ⟨⟨n, bs1⟩, hs, hm⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨hc, hb⟩ := readList_spells (readEntry_spells hn) hm
  have : 0 < ops.length := by cases ops <;> simp at hl ⊢
  dsimp only at hc hb
  rw [(readSize_sound _ _ _ _ _ hs).2, hb, show n = ops.length + 1 by omega,
    List.map_eq_flatMap, List.append_assoc]

private theorem spells_map {A : Type} {r : Dec (Prod A (List Byte))} {enc : A -> List Byte}
    {make : A -> Shape} {code : Option Byte} {bs rest : List Byte} {h : Shape}
    (hr : (r.map fun p => (make p.1, p.2)) = .ok (h, rest))
    (hs : forall x rest, r = .ok (x, rest) -> bs = enc x ++ rest)
    (hm : forall x, (make x).code = code /\ (make x).encode = enc x) :
    h.code = code /\ bs = h.encode ++ rest := by
  obtain ⟨⟨x, bs1⟩, hx, he⟩ := (map_eq_ok_iff _ _ _).mp hr
  cases he
  exact ⟨(hm x).1, by rw [(hm x).2]; exact hs x bs1 hx⟩

/-- Whatever `readShape` reads behind a code has this code and stands there as its data, when it
is legal: the numbers 0 and 1 of the operands of a sum both read as no operator. -/
private theorem readShape_spells (W : WireLimits) (nodes : Nat) (code : Option Byte)
    {bs rest : List Byte} {h : Shape} (hr : readShape W nodes code bs = .ok (h, rest))
    (hl : h.legal = true) : h.code = code /\ bs = h.encode ++ rest := by
  have size {bs rest : List Byte} {n : Nat} (hn : readSize .nodes nodes bs = .ok (n, rest)) :
      bs = encodeNat n ++ rest := (readSize_sound _ _ _ _ _ hn).2
  have byte {E : Type} {dec : Byte -> Dec E} {enc : E -> Byte}
      (hd : forall c x, dec c = .ok x -> c = enc x) {bs rest : List Byte} {x : E}
      (hx : readEnumByte dec bs = .ok (x, rest)) : bs = [enc x] ++ rest := by
    obtain ⟨c, rfl, hc⟩ := readEnumByte_eq_ok _ _ _ _ hx
    rw [hd c x hc]; rfl
  unfold readShape at hr
  split at hr
  case h_37 => cases hr
  case h_2 =>
    obtain ⟨⟨num, bs1⟩, hn, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨den, bs2⟩, hd, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    dsimp only at hd ⊢
    rw [(readNatBits_sound _ _ _ _ hn).2, (readNatBits_sound _ _ _ _ hd).2, <- List.append_assoc]
    exact ⟨rfl, rfl⟩
  case h_36 =>
    obtain ⟨⟨c, bs1⟩, hc, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨n, bs2⟩, hn, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨operands, bs3⟩, ho, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain ⟨hl, hb⟩ := readList_spells (readOperand_spells W) ho
    dsimp only at hn hl hb ⊢
    subst hl
    rw [readCommandName_spells W _ _ _ hc, size hn, hb]
    exact ⟨rfl, by simp only [Shape.encode, List.append_assoc]⟩
  all_goals first
    | (cases hr; exact ⟨rfl, rfl⟩)
    | exact spells_map hr (fun _ _ => size) fun _ => ⟨rfl, rfl⟩
    | exact spells_map hr (readName_spells W bs) fun _ => ⟨rfl, rfl⟩
    | exact spells_map hr (readDistinct_spells (readName_spells W) _ _ bs) fun _ => ⟨rfl, rfl⟩
    | exact spells_map hr (fun _ _ => byte fun _ _ => flagOfByte_eq_ok) fun _ => ⟨rfl, rfl⟩
    | exact spells_map hr (readEntry_spells (by decide) bs) fun _ => ⟨rfl, rfl⟩
    | exact spells_map hr (fun _ _ => decodeText_sound _ _ _ _) fun _ => ⟨rfl, rfl⟩
    | exact spells_map hr (readHead_spells W nodes bs) fun _ => ⟨rfl, rfl⟩
    | exact spells_map hr (fun _ _ => byte namedConstant_ofByte_sound) fun _ => ⟨rfl, rfl⟩
    | exact spells_map hr (readDistinct_spells (fun _ _ _ => decodeMapKey_sound W _ _ _) _ _ bs)
        fun _ => ⟨rfl, rfl⟩
    | (obtain ⟨⟨x, bs1⟩, hx, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
       obtain ⟨⟨n, bs2⟩, hn, he⟩ := (map_eq_ok_iff _ _ _).mp hr
       cases he
       dsimp only at hn ⊢
       rw [readName_spells W _ _ _ hx, size hn, <- List.append_assoc]
       exact ⟨rfl, rfl⟩)
    | (obtain ⟨⟨ops, bs1⟩, ho, he⟩ := (map_eq_ok_iff _ _ _).mp hr
       cases he
       exact ⟨rfl, readOperators_spells (by decide) ho (by simpa [Shape.legal] using hl)⟩)

/-- Whatever `read` reads at a position fits there and stands in front of what is left as its
encoding. -/
private abbrev TreeSpells (read : Position -> Reader SyntaxTree) (p : Position) : Prop :=
  forall b bs t b' rest, read p b bs = .ok (t, b', rest) -> t.fits p = true /\ bs = t.encode ++ rest

private theorem readTrees_spells {read : Position -> Reader SyntaxTree}
    (h : forall p, TreeSpells read p) (ps : List Position) {b b' : Storage} {bs rest : List Byte}
    {ts : List SyntaxTree} (hr : readTrees read ps b bs = .ok (ts, b', rest)) :
    ps.length = ts.length /\ (forall p t, (p, t) ∈ ps.zip ts -> t.fits p = true) /\
      bs = ts.flatMap SyntaxTree.encode ++ rest := by
  induction ps generalizing b bs ts with
  | nil => cases hr; exact ⟨rfl, fun _ _ h => absurd h List.not_mem_nil, rfl⟩
  | cons p ps ih =>
    obtain ⟨⟨t, b1, bs1⟩, ht, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨us, b2, bs2⟩, hu, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain ⟨hf, rfl⟩ := h p _ _ _ _ _ ht
    obtain ⟨hl, hfs, hb⟩ := ih hu
    dsimp only at hb ⊢
    exact ⟨congrArg Nat.succ hl, (forall_mem_zip_cons _ _ _ _ _).mpr ⟨hf, hfs⟩,
      by rw [hb, List.flatMap_cons, List.append_assoc]⟩

private theorem readCode_spells {p : Position} {bs rest : List Byte} {c : Option Byte}
    (hr : readCode p bs = .ok (c, rest)) : p.admits c = true /\ bs = c.toList ++ rest := by
  unfold readCode at hr
  split at hr
  · next hb =>
    cases hr
    unfold Position.admits; rw [eq_of_beq hb]; exact ⟨rfl, rfl⟩
  · cases bs with
    | nil => cases hr
    | cons code bs =>
      obtain ⟨_, ha, he⟩ := (map_eq_ok_iff _ _ _).mp hr
      cases he
      exact ⟨(need_eq_ok_iff _ _ _).mp ha, rfl⟩

private theorem readNode_spells (W : WireLimits) {read : Position -> Reader SyntaxTree}
    (h : forall p, TreeSpells read p) (p : Position) : TreeSpells (readNode W read) p := by
  intro b bs t b' rest hr
  obtain ⟨⟨c, bs1⟩, hc, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨s, bs2⟩, hs, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨_, hl, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨b1, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨ts, b2, bs3⟩, ht, he⟩ := (map_eq_ok_iff _ _ _).mp hr
  cases he
  have hl := (need_eq_ok_iff _ _ _).mp hl
  obtain ⟨ha, rfl⟩ := readCode_spells hc
  obtain ⟨rfl, hb⟩ := readShape_spells W _ _ hs hl
  obtain ⟨hn, hf, hb'⟩ := readTrees_spells h _ ht
  dsimp only at hb hb' ⊢
  exact ⟨(fits_node _ _ _).mpr ⟨ha, hl, hn, hf⟩,
    by rw [encode_node, hb, hb', List.append_assoc, List.append_assoc]⟩

/-- Whatever `readSyntax` reads fits at its position and stands in front of what is left as its
encoding. What it charges, and which limits hold, follow from `readSyntax_reads`. -/
public theorem readSyntax_spells (W : WireLimits) (d : Nat) (p : Position) {b b' : Storage}
    {bs rest : List Byte} {t : SyntaxTree} (hr : readSyntax W d p b bs = .ok (t, b', rest)) :
    t.fits p = true /\ bs = t.encode ++ rest := by
  suffices h : forall p, TreeSpells (readSyntax W d) p from h p _ _ _ _ _ hr
  clear hr
  induction d with
  | zero =>
    intro p b bs t b' rest hr
    cases p with
    | body | block => cases hr
    | _ => obtain ⟨_, _, hr⟩ := (bind_eq_ok_iff (readCode _ bs) _ _).mp hr; cases hr
  | succ d ih =>
    intro p b bs t b' rest hr
    cases p with
    | body mode => rw [<- fits_inner]; exact ih _ _ _ _ _ _ hr
    | block => exact readNode_spells W (readNode_spells W ih) .block _ _ _ _ _ hr
    | _ => exact readNode_spells W ih _ _ _ _ _ _ hr

/-- Reading syntax looks at two of the limits. -/
public theorem readSyntax_congr {W W' : WireLimits} (hi : W.maxInputBytes = W'.maxInputBytes)
    (hb : W.maxIntegerBits = W'.maxIntegerBits) (d : Nat) (p : Position) :
    readSyntax W d p = readSyntax W' d p := by
  have shape (nodes : Nat) (c : Option Byte) (bs : List Byte) :
      readShape W nodes c bs = readShape W' nodes c bs := by
    unfold readShape readName readCommandName readOperand readHead decodeMapKey readName
    rw [hi, hb]
  have node (read : Position -> Reader SyntaxTree) (p : Position) :
      readNode W read p = readNode W' read p := by
    unfold readNode; simp only [shape]
  induction d generalizing p with
  | zero => cases p <;> rfl
  | succ d ih =>
    have ih : readSyntax W d = readSyntax W' d := funext ih
    cases p <;> simp only [readSyntax, ih, node, funext (node _)]

/-! ## Random streams -/

private theorem readSize_need (field : Kalyx.Spec.Fields.LimitField) (limit n : Nat)
    (rest : List Byte) : readSize field limit (encodeNat n ++ rest) =
      (need (n <= limit) (.resourceLimit field)).map fun _ => (n, rest) := by
  rw [readSize_encodeNat, need]; split <;> rfl

private theorem readCounter_need (W : WireLimits) (n : Nat) (rest : List Byte) :
    readCounter W (encodeNat n ++ rest) =
      (need (n <= W.iterations) (.resourceLimit .integerBits)).map fun _ => (n, rest) :=
  readSize_need .integerBits W.iterations n rest

private theorem readCounters_encode (W : WireLimits) (ns : List Nat) (rest : List Byte) :
    readList (readCounter W) ns.length (ns.flatMap encodeNat ++ rest) =
      (need (forall n, n ∈ ns -> n <= W.iterations) (.resourceLimit .integerBits)).map
        fun _ => (ns, rest) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have hc := List.forall_mem_cons (p := fun m => m <= W.iterations) (a := n) (l := ns)
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, readList, readCounter_need]
    by_cases hn : n <= W.iterations
    · rw [need_pos hn]
      change (readList _ _ _).map _ = _
      rw [ih]
      by_cases hs : forall n, n ∈ ns -> n <= W.iterations
      · rw [need_pos hs, need_pos (hc.mpr ⟨hn, hs⟩)]; rfl
      · rw [need_neg hs, need_neg fun h => hs (hc.mp h).2]; rfl
    · rw [need_neg hn, need_neg fun h => hn (hc.mp h).1]; rfl

/-- What reading the state of a stream checks, in this order. -/
public theorem readStream_encode (W : WireLimits) (g : StreamState) (b : Storage)
    (rest : List Byte) : readStream W b (g.encode ++ rest) =
      (need (g.counter <= W.iterations) (.resourceLimit .integerBits)).bind fun _ =>
        (need (g.path.length <= W.maxDepth) (.resourceLimit .depth)).bind fun _ =>
          (charge (Storage.mk 1 (48 + 8 * g.path.length)) b).bind fun b1 =>
            (need (forall n, n ∈ g.path -> n <= W.iterations) (.resourceLimit .integerBits)).map
              fun _ => (g, b1, rest) := by
  obtain ⟨key, hk, counter, path⟩ := g
  have hb := readBytes_append (key.map UInt8.toNat)
    (encodeNat counter ++ (encodeNat path.length ++ (path.flatMap encodeNat ++ rest)))
    fun b hb => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; exact x.toNat_lt
  rw [show (key.map UInt8.toNat).length = 32 from (List.length_map _).trans hk] at hb
  have he : (key.map UInt8.toNat).map UInt8.ofNat = key := by simp [Function.comp_def]
  rw [StreamState.encode]
  simp only [List.cons_append, List.append_assoc, readStream]
  rw [need_pos trivial, ok_bind, hb, ok_bind, readCounter_need]
  cases need (counter <= W.iterations) (.resourceLimit .integerBits) with
  | error => rfl
  | ok =>
    change (readSize _ _ _).bind _ = _
    rw [readSize_need]
    cases need (path.length <= W.maxDepth) (.resourceLimit .depth) with
    | error => rfl
    | ok =>
      change (charge _ _).bind _ = (charge _ _).bind _
      refine congrArg (Except.bind _) (funext fun b1 => ?_)
      dsimp only
      rw [readCounters_encode]
      cases need (forall n, n ∈ path -> n <= W.iterations) (.resourceLimit .integerBits) with
      | error => rfl
      | ok => exact (dite_eq_left (by rw [he, hk])).trans (by simp only [he]; rfl)

/-- The state of a stream reads back in front of any bytes. Too many labels name the depth, but
are one of the limits here: the depth of a stream is 0. -/
public theorem readStream_reads (M : Reval) (W : WireLimits) (g : StreamState) (b : Storage)
    (rest : List Byte) : ReadsPart (readStream W b (g.encode ++ rest)) True
      (forall f, f ∈ (DataValue.stream g).fields -> FieldFits M W f) True g
      (Storage.mk 1 (48 + 8 * g.path.length)) b rest := by
  have limit (P : Prop) [Decidable P] (field) : Reads (need P (.resourceLimit field)) True P True
      () := reads_of_fitsOrLimit ⟨fun h => need_pos h _, fun h => ⟨field, need_neg h _⟩⟩
  rw [readStream_encode, fields_stream, List.forall_mem_cons, List.forall_mem_cons,
    List.forall_mem_map]
  exact reads_congr (reads_bind (limit _ _) fun _ _ _ => reads_bind (limit _ _) fun _ _ _ =>
    reads_bind (reads_of_fitsOrLimit (charge_fitsOrLimit _ b)) fun _ _ _ =>
      reads_map (fun _ => (g, storageSub b _, rest)) (limit _ _)) (by simp)
    ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, h.2.2.1⟩, fun h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩⟩ (by simp)

/-- Whatever `readStream` reads stands in front of what is left as its encoding. -/
public theorem readStream_spells (W : WireLimits) {b b' : Storage} {bs rest : List Byte}
    {g : StreamState} (hr : readStream W b bs = .ok (g, b', rest)) : bs = g.encode ++ rest := by
  cases bs with
  | nil => cases hr
  | cons a bs =>
    obtain ⟨_, ha, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨key, bs1⟩, hk, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨counter, bs2⟩, hc, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨n, bs3⟩, hn, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨b1, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨path, bs4⟩, hp, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨hk, _, hlt⟩ := readBytes_sound _ _ _ _ hk
    obtain ⟨hl, hb⟩ := readList_spells (fun _ _ _ h => (readSize_sound _ _ _ _ _ h).2) hp
    have he : (key.map UInt8.ofNat).map UInt8.toNat = key := by
      rw [List.map_map]
      exact (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hlt x hx)).trans (List.map_id _)
    dsimp only at hc hn hl hb hr
    split at hr
    · cases hr
      rw [(need_eq_ok_iff _ _ _).mp ha, hk, (readSize_sound _ _ _ _ _ hc).2,
        (readSize_sound _ _ _ _ _ hn).2, hb, StreamState.encode]
      dsimp only
      rw [he, hl]
      simp only [List.cons_append, List.append_assoc]
    · cases hr

end Kalyx.Proofs.Encoding.SyntaxCodec
