module

public import Kalyx.Statements.Encoding.Programs
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.Monotonicity
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.SyntaxCodec
import Kalyx.Proofs.Encoding.SyntaxTrees
import Kalyx.Proofs.Encoding.Values
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: programs, user functions and streams

The theorems of the registered statements of `Kalyx.Statements.Encoding.Programs`, whose types
are exactly those statements:
* `programShapeTable`: one row for each shape, each from `shape_row`;
* `programSyntaxCodec`: from the codec of syntax in `Kalyx.Proofs.Encoding.SyntaxCodec`, and
  `only_syntax`, which goes through the readers once more for the errors that they give;
* `userFunctionEncoding`: with `readFresh_repeat` and `readEntries_unordered`, by which a name
  that may not stand where it is read ends the reading, whatever follows it;
* `randomStreamEncoding`: from what `readStream_encode` says of the order of the checks;
* `higherOrderStages`: from the definitions, and from what `on_apply` says of conditions.
-/

namespace Kalyx.Proofs.Encoding.Programs

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value
  (Limits MapKey containerOverhead keyExtra storageAdd storageZero stringCost)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.Monotonicity
open Kalyx.Proofs.Encoding.SyntaxTrees
open Kalyx.Proofs.Encoding.SyntaxCodec
open Kalyx.Proofs.Encoding.CompositeValues
open Kalyx.Proofs.Encoding.CompositeRoundTrip

-- See `Kalyx.Proofs.Encoding.SyntaxCodec`.
attribute [local irreducible] readCapped

/-! ## The table of the shapes -/

private theorem isFree_iff (x : Ident) :
    x.isFree = true <-> Not (List.Mem x.name ["pi", "i", "undefined"]) := by
  rw [Ident.isFree, Bool.not_eq_true', Bool.eq_false_iff, Ne, List.contains_iff_mem]; rfl

private theorem isUser_iff (x : Ident) :
    x.isUser = true <-> Not (List.Mem x.name builtinNames) := by
  rw [Ident.isUser, Bool.not_eq_true', Bool.eq_false_iff, Ne, List.contains_iff_mem]; rfl

/-- The condition on a call, name by name. -/
private theorem accepted_call (T : CommandTable) (f : Ident) (n : Nat) :
    let unary := ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs"]
    (Shape.call f n).accepted T = true <-> (f.name = "rootn" -> n = 2) /\
      (List.Mem f.name unary -> n = 1) /\
        (Not (List.Mem f.name ("rootn" :: unary)) -> Not (List.Mem f.name builtinNames)) := by
  intro unary
  have hp : registeredNames.Perm ("rootn" :: unary) := by decide
  have hm : registeredNames.contains f.name = true <-> List.Mem f.name ("rootn" :: unary) :=
    List.contains_iff_mem.trans hp.mem_iff
  rw [Shape.accepted]
  by_cases hr : f.name = "rootn"
  · have hu : Not (List.Mem f.name unary) := by rw [hr]; exact (by decide : Not ("rootn" ∈ unary))
    rw [ite_eq_left (hm.mpr (hr ▸ List.mem_cons_self)), registeredArity, ite_eq_left hr, beq_iff_eq]
    exact ⟨fun h => ⟨fun _ => h, fun h => absurd h hu, fun h => absurd (hr ▸ List.mem_cons_self) h⟩,
      fun h => h.1 hr⟩
  · by_cases hu : List.Mem f.name unary
    · rw [ite_eq_left (hm.mpr (List.mem_cons_of_mem _ hu)), registeredArity, ite_eq_right hr,
        beq_iff_eq]
      exact ⟨fun h => ⟨fun h => absurd h hr, fun _ => h,
        fun h => absurd (List.mem_cons_of_mem _ hu) h⟩, fun h => h.2.1 hu⟩
    · have hn : Not (List.Mem f.name ("rootn" :: unary)) :=
        fun h => (List.mem_cons.mp h).elim hr hu
      rw [ite_eq_right (mt hm.mp hn), isUser_iff]
      exact ⟨fun h => ⟨fun h => absurd h hr, fun h => absurd h hu, fun _ => h⟩, fun h => h.2.2 hn⟩

/-- The words among the operands of a command. -/
private abbrev commandWords (operands : List Operand) : List Ident :=
  operands.filterMap fun
    | .value => none
    | .word w => some w

private theorem countP_value (operands : List Operand) : operands.countP (. == .value) =
    operands.length - (commandWords operands).length := by
  have h : operands.countP (. == .value) + (commandWords operands).length = operands.length := by
    induction operands with
    | nil => rfl
    | cons o os ih => cases o <;> simp [commandWords] at ih ⊢ <;> omega
  omega

private theorem cost_operands (operands : List Operand) :
    storageSum (operands.map Operand.cost) = Storage.mk (commandWords operands).length
      ((commandWords operands).map fun x => x.bytes.length).sum := by
  induction operands with
  | nil => rfl
  | cons o os ih =>
    rw [List.map_cons, storageSum_cons, ih]
    cases o <;> simp [commandWords, Operand.cost, storageAdd, storageZero, Nat.add_comm]

/-- One row of the table. -/
private theorem shape_row {T : CommandTable} {p : Position} {h : Shape} {code : Option Byte}
    {children : List Position} {legal accepted : Prop} {nodes bytes layer : Nat}
    (ts : List SyntaxTree) (hc : h.code = code) (hp : h.children p = children)
    (hl : h.legal = true <-> legal) (ha : h.accepted T = true <-> accepted)
    (hs : h.cost = Storage.mk nodes bytes) (hd : h.layer = layer) :
    h.code = code /\ h.children p = children /\ (h.legal = true <-> legal) /\
      (h.accepted T = true <-> accepted) /\
      (SyntaxTree.node h ts).cost =
        storageAdd (Storage.mk nodes bytes) (storageSum (ts.map SyntaxTree.cost)) /\
      (SyntaxTree.node h ts).depth = layer + deepest (ts.map SyntaxTree.depth) :=
  ⟨hc, hp, hl, ha, hs ▸ cost_node h ts, hd ▸ depth_node h ts⟩

/-- Proves `ProgramShapeTable`. -/
public theorem programShapeTable : ProgramShapeTable := by
  intro T p h ts core value condition size keyed words free user unary row
  have hcore : (p.inner == .value true || p.inner == .condition true) = core := by
    cases p with
    | value c | condition c => cases c <;> rfl
    | body mode => cases mode <;> rfl
    | _ => rfl
  have yes : true = true <-> True := iff_of_true rfl trivial
  cases h with
  | number num den =>
    refine shape_row ts rfl rfl ?_ yes rfl rfl
    rw [Shape.legal, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, decimal_iff]
  | constant c => exact shape_row ts rfl rfl yes yes (by cases c <;> rfl) rfl
  | undefined | truth | ctrue => exact shape_row ts rfl rfl yes yes rfl rfl
  | symbol x => exact shape_row ts rfl rfl yes (isFree_iff x) rfl rfl
  | text chars =>
    exact shape_row ts rfl rfl yes yes (congrArg (fun n => Storage.mk 1 (8 + n)) (utf8Size_eq _))
      rfl
  | expr | ret | ifThen => exact shape_row ts rfl rfl yes yes rfl rfl
  | negate | power | piecewise | root | croot | comparison | property | defined | not | list
  | tuple =>
    exact shape_row ts rfl (by simp only [Shape.children, hcore]; rfl) yes yes rfl rfl
  | letIn x | forIn x => exact shape_row ts rfl rfl yes (isFree_iff x) rfl rfl
  | derivative x =>
    exact shape_row ts rfl (by simp only [Shape.children, hcore]; rfl) yes (isFree_iff x) rfl rfl
  | sum ops | product ops =>
    exact shape_row ts rfl (by simp only [Shape.children, hcore]; rfl)
      (by cases ops <;> simp [Shape.legal]) yes rfl rfl
  | call f n =>
    exact shape_row ts rfl (by simp only [Shape.children, hcore]; rfl) yes (accepted_call T f n)
      rfl rfl
  | usercall f n => exact shape_row ts rfl rfl yes (isUser_iff f) rfl rfl
  | and n | or n =>
    exact shape_row ts rfl (by simp only [Shape.children, hcore]; rfl) decide_eq_true_iff yes rfl
      rfl
  | block n => exact shape_row ts rfl rfl decide_eq_true_iff yes rfl rfl
  | record xs =>
    exact shape_row ts rfl (by simp only [Shape.children, hcore]; rfl) decide_eq_true_iff yes rfl
      rfl
  | substitute xs =>
    refine shape_row ts rfl (by simp only [Shape.children, hcore]; rfl) ?_ ?_ rfl rfl
    · rw [Shape.legal, Bool.and_eq_true, decide_eq_true_iff]; cases xs <;> simp
    · exact List.all_eq_true.trans (forall₂_congr fun x _ => isFree_iff x)
  | map ks =>
    refine shape_row ts rfl (by simp only [Shape.children, hcore]; rfl) decide_eq_true_iff yes
      (congrArg (fun f => Storage.mk 1 (8 + (ks.map f).sum)) (funext fun k => ?_)) rfl
    cases k with
    | text s => exact utf8Size_eq _
    | _ => rfl
  | localfn f =>
    refine shape_row ts rfl rfl decide_eq_true_iff ?_ ?_ rfl
    · rw [Shape.accepted, Bool.and_eq_true, isUser_iff, List.all_eq_true]
      exact and_congr_right' (forall₂_congr fun x _ => isFree_iff x)
    · exact congrArg (fun n => Storage.mk n _) (Nat.add_comm _ _)
  | commandcall c os =>
    refine shape_row ts rfl (congrArg (List.replicate . Position.program) (countP_value os)) yes
      Iff.rfl ?_ rfl
    rw [Shape.cost, cost_operands]; rfl

/-! ## How reading syntax fails -/

/-- A reader fails with nothing but `invalid` and the name of a limit. -/
private abbrev OnlyLimits {A : Type} (r : Dec A) : Prop :=
  forall e, r = .error e -> e = .invalid \/ exists f, e = .resourceLimit f

section OnlyLimits

variable {A B : Type}

private theorem only_ok (a : A) : OnlyLimits (.ok a) := fun _ h => by cases h

private theorem only_invalid : OnlyLimits (A := A) (.error .invalid) :=
  fun _ h => .inl (by cases h; rfl)

private theorem only_limit (f : LimitField) : OnlyLimits (A := A) (.error (.resourceLimit f)) :=
  fun _ h => .inr ⟨f, by cases h; rfl⟩

private theorem only_bind {r : Dec A} {k : A -> Dec B} (h : OnlyLimits r)
    (hk : forall a, OnlyLimits (k a)) : OnlyLimits (r.bind k) := by
  cases r with
  | error e => intro e' he; cases he; exact h e rfl
  | ok a => exact hk a

private theorem only_map {r : Dec A} (g : A -> B) (h : OnlyLimits r) : OnlyLimits (r.map g) := by
  cases r with
  | error e => intro e' he; cases he; exact h e rfl
  | ok a => exact only_ok _

private theorem only_need (P : Prop) [Decidable P] : OnlyLimits (need P .invalid) := by
  unfold need; split; exact only_ok _; exact only_invalid

private theorem only_need_limit (P : Prop) [Decidable P] (f : LimitField) :
    OnlyLimits (need P (.resourceLimit f)) := by
  unfold need; split; exact only_ok _; exact only_limit f

private theorem only_charge (c b : Storage) : OnlyLimits (charge c b) := by
  unfold charge
  split; exact only_limit _
  split; exact only_limit _; exact only_ok _

private theorem only_capped (f : LimitField) (cap : Nat) (bs : List Byte) :
    OnlyLimits (readCapped (.resourceLimit f) cap bs) := by
  intro e h
  have hn := readCapped_never_unv_uns f cap bs
  cases e with
  | invalid => exact .inl rfl
  | resourceLimit f => exact .inr ⟨f, rfl⟩
  | unverified => exact absurd h hn.1
  | unsupported => exact absurd h hn.2

private theorem only_size (f : LimitField) (limit : Nat) (bs : List Byte) :
    OnlyLimits (readSize f limit bs) :=
  only_bind (only_capped _ _ _) fun _ => only_bind (only_need_limit _ _) fun _ => only_ok _

private theorem only_natBits (B : Nat) (bs : List Byte) : OnlyLimits (readNatBits B bs) :=
  only_bind (only_capped _ _ _) fun _ => only_bind (only_need_limit _ _) fun _ => only_ok _

private theorem only_int (B : Nat) (nonzero : Bool) (bs : List Byte) :
    OnlyLimits (decodeInt B nonzero bs) := by
  cases bs with
  | nil => exact only_invalid
  | cons s bs =>
    exact only_bind (only_need _) fun _ => only_bind (only_natBits _ _) fun _ =>
      only_bind (only_need _) fun _ => only_bind (only_need _) fun _ => only_ok _

private theorem only_byte {dec : Byte -> Dec A} (h : forall b, OnlyLimits (dec b))
    (bs : List Byte) : OnlyLimits (readEnumByte dec bs) := by
  cases bs with
  | nil => exact only_invalid
  | cons b bs => exact only_map _ (h b)

private theorem only_entry (table : List A) (b : Byte) : OnlyLimits (entryAt table b) := by
  unfold entryAt; split; exact only_ok _; exact only_invalid

private theorem only_flag (b : Byte) : OnlyLimits (flagOfByte b) := by
  unfold flagOfByte; split <;> first | exact only_ok _ | exact only_invalid

private theorem only_constant (b : Byte) : OnlyLimits (NamedConstant.ofByte b) := by
  unfold NamedConstant.ofByte; split <;> first | exact only_ok _ | exact only_invalid

private theorem only_bytes (n : Nat) (bs : List Byte) : OnlyLimits (readBytes n bs) := by
  induction n generalizing bs with
  | zero => exact only_ok _
  | succ n ih => cases bs with
    | nil => exact only_invalid
    | cons b bs => rw [readBytes]; split; exact only_map _ (ih bs); exact only_invalid

private theorem only_text (limit : Nat) (bs : List Byte) : OnlyLimits (decodeText limit bs) :=
  only_bind (only_size _ _ _) fun _ => only_bind (only_bytes _ _) fun _ => by
    split; exact only_invalid; exact only_ok _

private theorem only_name (W : WireLimits) (bs : List Byte) : OnlyLimits (readName W bs) :=
  only_bind (only_size _ _ _) fun _ => only_bind (only_need _) fun _ =>
    only_bind (only_bytes _ _) fun _ => by
      split
      · exact only_invalid
      · split; exact only_ok _; exact only_invalid

private theorem only_mapKey (W : WireLimits) (bs : List Byte) :
    OnlyLimits (decodeMapKey W bs) := by
  unfold decodeMapKey
  split
  · exact only_map _ (only_byte only_flag _)
  · exact only_map _ (only_int _ _ _)
  · exact only_map _ (only_text _ _)
  · exact only_invalid

private theorem only_list {read : List Byte -> Dec (Prod A (List Byte))}
    (h : forall bs, OnlyLimits (read bs)) (n : Nat) (bs : List Byte) :
    OnlyLimits (readList read n bs) := by
  induction n generalizing bs with
  | zero => exact only_ok _
  | succ n ih => exact only_bind (h bs) fun _ => only_map _ (ih _)

private theorem only_distinct [BEq A] {read : List Byte -> Dec (Prod A (List Byte))}
    (h : forall bs, OnlyLimits (read bs)) (nodes : Nat) (before : List A) (bs : List Byte) :
    OnlyLimits (readDistinct nodes read before bs) := by
  refine only_bind (only_size _ _ _) fun p => ?_
  obtain ⟨n, bs⟩ := p
  dsimp only
  induction n generalizing before bs with
  | zero => exact only_ok _
  | succ n ih =>
    exact only_bind (h bs) fun _ => only_bind (only_need _) fun _ => only_map _ (ih _ _)

private theorem only_operand (W : WireLimits) (bs : List Byte) :
    OnlyLimits (readOperand W bs) := by
  unfold readOperand
  split
  · exact only_ok _
  · exact only_map _ (only_name W _)
  · exact only_invalid

private theorem only_command (W : WireLimits) (bs : List Byte) :
    OnlyLimits (readCommandName W bs) :=
  only_bind (only_text _ _) fun _ => by split; exact only_ok _; exact only_invalid

private theorem only_shape (W : WireLimits) (nodes : Nat) (code : Option Byte) (bs : List Byte) :
    OnlyLimits (readShape W nodes code bs) := by
  unfold readShape
  split <;> repeat' first
    | exact only_ok _
    | exact only_invalid
    | exact only_size _ _ _
    | exact only_natBits _ _
    | exact only_name W _
    | exact only_text _ _
    | exact only_command W _
    | exact only_byte only_flag _
    | exact only_byte only_constant _
    | exact only_byte (only_entry _) _
    | exact only_distinct (only_name W) _ _ _
    | exact only_distinct (only_mapKey W) _ _ _
    | exact only_list (only_operand W) _ _
    | exact only_list (only_byte (only_entry _)) _ _
    | refine only_map _ ?_
    | refine only_bind ?_ fun _ => ?_

private theorem only_code (p : Position) (bs : List Byte) : OnlyLimits (readCode p bs) := by
  unfold readCode
  split
  · exact only_ok _
  · split; exact only_invalid; exact only_map _ (only_need _)

private theorem only_node (W : WireLimits) {read : Position -> Reader SyntaxTree}
    (h : forall p b bs, OnlyLimits (read p b bs)) (p : Position) (b : Storage) (bs : List Byte) :
    OnlyLimits (readNode W read p b bs) := by
  have trees (ps : List Position) (b : Storage) (bs : List Byte) :
      OnlyLimits (readTrees read ps b bs) := by
    induction ps generalizing b bs with
    | nil => exact only_ok _
    | cons p ps ih => exact only_bind (h p b bs) fun _ => only_map _ (ih _ _)
  exact only_bind (only_code p bs) fun _ => only_bind (only_shape W _ _ _) fun _ =>
    only_bind (only_need _) fun _ => only_bind (only_charge _ _) fun _ => only_map _ (trees _ _ _)

private theorem only_syntax (W : WireLimits) (d : Nat) (p : Position) (b : Storage)
    (bs : List Byte) : OnlyLimits (readSyntax W d p b bs) := by
  induction d generalizing p b bs with
  | zero =>
    cases p with
    | body | block => exact only_limit _
    | _ => exact only_bind (only_code _ bs) fun _ => only_limit _
  | succ d ih =>
    cases p with
    | body => exact ih _ _ _
    | block => exact only_node W (only_node W ih) _ _ _
    | _ => exact only_node W ih _ _ _

end OnlyLimits

/-! ## The codec of syntax -/

private theorem readSyntax_refused (W : WireLimits) (d : Nat) {p : Position} (b : Storage)
    {code : Byte} (rest : List Byte) (hb : Ne p .block) (hm : forall mode, Ne p (.body mode))
    (hc : p.admits (some code) = false) :
    readSyntax W d p b (code :: rest) = .error .invalid := by
  have h (hp : false = p.takesBlock) (k : Prod (Option Byte) (List Byte) -> Dec
      (Prod SyntaxTree (Prod Storage (List Byte)))) :
      (readCode p (code :: rest)).bind k = .error .invalid :=
    congrArg (Except.bind . k) (readCode_refused (c := some code) hp hc rest)
  cases p with
  | block => exact absurd rfl hb
  | body mode => exact absurd rfl (hm mode)
  | _ => cases d <;> exact h rfl _

private theorem readSyntax_iff (M : Reval) (W : WireLimits) (d : Nat) (p : Position)
    (b b' : Storage) (bs rest : List Byte) (t : SyntaxTree)
    (hp : forall last, Ne p (.statement last)) (hm : forall mode, Ne p (.body mode)) :
    readSyntax W d p b bs = .ok (t, b', rest) <->
      bs = t.encode ++ rest /\ t.fits p = true /\
        firstLimitFailure (WireField.check M W) t.fields = none /\ t.depth <= d /\
          charge t.cost b = .ok b' := by
  have hf : firstLimitFailure (WireField.check M W) t.fields = none <->
      forall f, f ∈ t.fields -> FieldFits M W f := by
    refine (firstLimitFailure_eq_none_iff _ _).trans (forall₂_congr fun f hf => ?_)
    cases f with
    | atom a => exact absurd hf (syntax_no_atom t a)
    | _ => exact exceeds_eq_none_iff _ _ _
  have hr (ht : t.fits p = true) := (readSyntax_reads M W d).1 p t hp hm (spelled_of_fits ht).1
    (spelled_of_fits ht).2 b rest
  rw [hf, charge_ok_iff]
  constructor
  · intro h
    obtain ⟨ht, rfl⟩ := readSyntax_spells W d p h
    obtain ⟨he, _, hc, hd⟩ := reads_of_eq_ok (hr ht) h
    exact ⟨rfl, ht, hc.1, hd, hc.2, congrArg (fun q => q.2.1) he⟩
  · rintro ⟨rfl, ht, hc, hd, hb, rfl⟩
    exact reads_eq_ok (hr ht) ht ⟨hc, hb⟩ hd

private theorem readSyntax_empty (W : WireLimits) (d : Nat) (b : Storage) (rest : List Byte) :
    readSyntax W (d + 1) .block b (0xFF :: rest) = .error .invalid := by
  have h0 : encodeNat 0 = [0xFF] := by simp [encodeNat, sentinel]
  have h : readSize .nodes b.nodes (0xFF :: rest) = .ok (0, rest) := by
    have h := readSize_encodeNat .nodes b.nodes 0 rest
    rwa [h0, ite_eq_left (Nat.zero_le _)] at h
  change ((readSize .nodes b.nodes (0xFF :: rest)).map _).bind _ = _
  rw [h]; rfl

/-! ## The commands and the names -/

private theorem decode_table (M : Reval) (T T' : CommandTable) (L : Limits) (bs : List Byte) :
    (forall v, DataValue.decode M T L bs = .ok v ->
      DataValue.decode M T' L bs = if v.Accepted M T' then .ok v else .error .invalid) /\
    (forall e, Ne e .invalid -> DataValue.decode M T L bs = .error e ->
      DataValue.decode M T' L bs = .error e) := by
  obtain ⟨r, hr⟩ : exists r : Dec DataValue, forall T, DataValue.decode M T L bs =
      r.bind fun v => (need (v.Accepted M T) .invalid).bind fun _ => .ok v := by
    match bs with
    | [] | [_] => exact ⟨.error .invalid, fun _ => rfl⟩
    | v :: tag :: rest =>
      simp only [DataValue.decode, DataValue.decodeBody]
      cases ReservedSlot.ofTag? tag with
      | some s =>
        exact ⟨(need (v = version) .invalid).bind fun _ => .error .unsupported,
          fun T => by rw [dec_bind_assoc]; rfl⟩
      | none =>
        refine ⟨(need (v = version) .invalid).bind fun _ =>
          (need (isDataTag tag = true) .invalid).bind fun _ =>
            (need (rest.length + 2 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
              (DataValue.decodeAt M (wireLimits L) L.maxDepth (Storage.mk L.maxNodes
                L.maxStorageBytes) (tag :: rest)).bind fun p =>
                  (need (p.2.2 = []) .invalid).bind fun _ => .ok p.1, fun T => ?_⟩
        simp only [dec_bind_assoc]; rfl
  rw [hr T, hr T']
  cases r with
  | error e => exact ⟨fun v h => (by cases h), fun e' _ h => by cases h; rfl⟩
  | ok v =>
    refine ⟨fun w h => ?_, fun e he h => ?_⟩
    · rw [ok_bind] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok_iff _ _ _).mp h
      cases h
      rw [ok_bind, need]; split <;> rfl
    · rw [ok_bind, need] at h
      split at h <;> cases h
      exact absurd rfl he

private theorem decode_program_congr (M M' : Reval) (T : CommandTable) (L L' : Limits)
    (rest : List Byte) (hi : L.maxInputBytes = L'.maxInputBytes) (hd : L.maxDepth = L'.maxDepth)
    (hn : L.maxNodes = L'.maxNodes) (hs : L.maxStorageBytes = L'.maxStorageBytes)
    (hb : L.maxIntegerBits = L'.maxIntegerBits) :
    DataValue.decode M T L (version :: 0x4B :: rest) =
      DataValue.decode M' T L' (version :: 0x4B :: rest) := by
  have accepted (M : Reval) (t : SyntaxTree) :
      (DataValue.program t).Accepted M T <-> t.accepted T = true :=
    (accepted_iff M T _).trans ((on_program _ t).trans (and_iff_left (onAtoms_syntax _ t)))
  have read (M : Reval) (W : WireLimits) (d : Nat) (b : Storage) :
      DataValue.decodeAt M W (d + 1) b (0x4B :: rest) = (charge containerOverhead b).bind fun b0 =>
        (readSyntax W (d + 1) .block b0 rest).map fun p => (.program p.1, p.2) := rfl
  rw [decode_cons M T L (tag := 0x4B) rfl, decode_cons M' T L' (tag := 0x4B) rfl, hi]
  refine congrArg _ (funext fun _ => ?_)
  unfold DataValue.decodeBody
  rw [hd, hn, hs]
  cases L'.maxDepth with
  | zero => rfl
  | succ d =>
    rw [read, read, readSyntax_congr (W := wireLimits L) (W' := wireLimits L') hi hb,
      dec_bind_assoc, dec_bind_assoc]
    refine congrArg _ (funext fun b0 => ?_)
    cases readSyntax (wireLimits L') (d + 1) .block b0 rest with
    | error e => rfl
    | ok p =>
      change (need (p.2.2 = []) .invalid).bind _ = (need (p.2.2 = []) .invalid).bind _
      refine congrArg _ (funext fun _ => ?_)
      change (need ((DataValue.program p.1).Accepted M T) .invalid).bind _ =
        (need ((DataValue.program p.1).Accepted M' T) .invalid).bind _
      simp only [need, accepted]

/-- Proves `ProgramSyntaxCodec`. -/
public theorem programSyntaxCodec : ProgramSyntaxCodec := by
  unfold ProgramSyntaxCodec
  intro codes
  have hcodes (p : Position) (c : Byte) : p.admits (some c) = true <-> List.Mem c (codes p) := by
    change _ <-> c ∈ codes p
    dsimp only [Byte] at c
    cases p with
    | value core => cases core <;> simp [codes, Position.admits, Position.inner, Byte] <;> omega
    | body mode => cases mode <;> simp [codes, Position.admits, Position.inner, Byte]; omega
    | statement last => cases last <;> simp [codes, Position.admits, Position.inner, Byte] <;> omega
    | block => simp [codes, Position.admits, Position.inner, Byte]
    | _ => simp [codes, Position.admits, Position.inner, Byte]; omega
  refine ⟨fun p h ts => ?_, fun W d p b code rest hb hm hc => readSyntax_refused W d b rest hb hm
      (Bool.eq_false_iff.mpr (mt (hcodes p code).mp hc)),
    fun M W d p b b' bs rest t hp hm => readSyntax_iff M W d p b b' bs rest t hp hm,
    readSyntax_empty, only_syntax, fun T command operands => ?_, decode_table,
    ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, accepted_node⟩, decode_program_congr, ?_⟩
  · rw [fits_node]
    refine and_congr ?_ (and_congr_right' (and_congr_right' ?_))
    · cases h.code with
      | some code => exact hcodes p code
      | none =>
        cases p with
        | body mode => cases mode <;> simp [Position.admits, Position.inner]
        | _ => simp [Position.admits, Position.inner]
    · simp only [List.mem_iff_getElem?, List.getElem?_zip_eq_some]
      exact ⟨fun hf i q t hq ht => hf q t ⟨i, hq, ht⟩, fun hf q t ⟨i, hq, ht⟩ => hf i q t hq ht⟩
  · rw [CommandTable.allows, List.any_eq_true]
    refine exists_congr fun row => and_congr_right' ?_
    rw [CommandRow.allows, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, Option.all_eq_true,
      and_assoc]
    refine and_congr_right' (and_congr (forall₂_congr fun counts _ => List.contains_iff_mem) ?_)
    simp only [List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?]
    rw [forall_comm]
    refine forall₃_congr fun i operand _ => ?_
    unfold CommandRow.takes
    generalize row.words.lookup i = words
    rcases words with _ | _ | words <;> cases operand <;> simp
    exact Iff.rfl
  · refine ⟨fun c => ?_, fun b => ?_, fun b => ?_, fun r => ?_, fun p => ?_, fun f => ?_⟩
    · cases c <;> rfl
    · cases b <;> rfl
    · cases b <;> rfl
    · cases r <;> rfl
    · cases p <;> rfl
    · simp only [Shape.encode, FunctionHead.encode, List.append_assoc, List.cons_append,
        List.nil_append]
      rfl

/-! ## User functions -/

/-- Decoding reads the body, looks for bytes behind it, and asks last whether the library can
hold the value. -/
private theorem decode_body (M : Reval) (T : CommandTable) (L : Limits) {tag : Byte}
    (ht : isDataTag tag = true) {bs : List Byte} (hl : bs.length + 2 <= L.maxInputBytes) :
    DataValue.decode M T L (version :: tag :: bs) =
      (DataValue.decodeAt M (wireLimits L) L.maxDepth (Storage.mk L.maxNodes L.maxStorageBytes)
        (tag :: bs)).bind fun p => (need (p.2.2 = []) .invalid).bind fun _ =>
          (need (p.1.Accepted M T) .invalid).bind fun _ => .ok p.1 := by
  rw [decode_cons M T L ht, need_pos hl]; rfl

private theorem readName_ok (W : WireLimits) {x : Ident} (h : x.bytes.length <= W.maxInputBytes)
    (rest : List Byte) : readName W (encodeIdent x ++ rest) = .ok (x, rest) :=
  (decodeIdent_fitsOrLimit .inputBytes W.maxInputBytes x rest).1 h

/-- A name that repeats an earlier one ends the reading of names, whatever follows it. -/
private theorem readFresh_repeat (W : WireLimits) (xs before : List Ident) (n : Nat)
    (rest : List Byte) (hx : forall x, x ∈ xs -> x.bytes.length <= W.maxInputBytes)
    (hn : xs.length <= n) (h : Not (xs.Nodup /\ forall x, x ∈ xs -> Not (x ∈ before))) :
    readFresh (readName W) before n (xs.flatMap encodeIdent ++ rest) = .error .invalid := by
  induction xs generalizing before n with
  | nil => exact absurd ⟨List.nodup_nil, fun _ hx => absurd hx List.not_mem_nil⟩ h
  | cons x xs ih =>
    obtain ⟨n, rfl⟩ : exists m, n = m + 1 := ⟨n - 1, by rw [List.length_cons] at hn; omega⟩
    rw [List.forall_mem_cons] at hx h
    rw [List.flatMap_cons, List.append_assoc, readFresh, readName_ok W hx.1, ok_bind]
    by_cases hb : before.contains x = false
    · rw [need_pos hb, ok_bind, ih (x :: before) n hx.2 (Nat.le_of_succ_le_succ hn)]
      · rfl
      · refine fun hs => h ⟨List.nodup_cons.mpr ⟨fun hm => hs.2 x hm List.mem_cons_self, hs.1⟩,
          fun hm => ?_, fun y hy hm => hs.2 y hy (List.mem_cons_of_mem _ hm)⟩
        exact Bool.false_ne_true (hb.symm.trans (List.contains_iff_mem.mpr hm))
    · rw [need_neg hb]; rfl

/-- The head of a function is read before anything is charged. -/
private theorem decodeAt_head (M : Reval) (W : WireLimits) (d : Nat) (b : Storage)
    {bs : List Byte} {e : Rejection} (h : readHead W b.nodes bs = .error e) :
    DataValue.decodeAt M W (d + 1) b (0x4A :: bs) = .error e := by
  have hs : readShape W b.nodes (some 0x1D) bs = .error e := congrArg (Except.map _) h
  change readFunction W _ (d + 1) b bs = _
  rw [readFunction, readNode, show readCode (.statement false) (0x1D :: bs) = .ok (some 0x1D, bs)
    from rfl, ok_bind, hs]
  rfl

/-- Entries that have been read do not hide a name that is not behind all of them. -/
private theorem readEntries_unordered (W : WireLimits) (read : Reader DataValue) {x : Ident}
    {b' : Storage} {rest rest' : List Byte} (hx : readName W rest = .ok (x, rest'))
    (es : List (Prod Ident DataValue)) (before : Option Ident) (n : Nat) (hn : es.length < n)
    (b : Storage) (bs : List Byte)
    (h : readEntries (readName W) Ident.ltDec (fun x => x.bytes.length) read before es.length b bs =
      .ok (es, b', rest))
    (hl : exists y, (before = some y \/ exists e, e ∈ es /\ e.1 = y) /\ Not (y.ltDec x = true)) :
    readEntries (readName W) Ident.ltDec (fun x => x.bytes.length) read before n b bs =
      .error .invalid := by
  obtain ⟨n, rfl⟩ : exists m, n = m + 1 := ⟨n - 1, by omega⟩
  induction es generalizing before n b bs with
  | nil =>
    obtain ⟨y, rfl | ⟨_, he, _⟩, hl⟩ := hl
    · cases h
      rw [readEntries, hx, ok_bind, need_neg (by simpa using hl)]; rfl
    · cases he
  | cons e es ih =>
    obtain ⟨n, rfl⟩ : exists m, n = m + 1 := ⟨n - 1, by rw [List.length_cons] at hn; omega⟩
    obtain ⟨⟨k, bs1⟩, hk, h⟩ := (bind_eq_ok_iff _ _ _).mp h
    obtain ⟨_, ho, h⟩ := (bind_eq_ok_iff _ _ _).mp h
    obtain ⟨b1, hc, h⟩ := (bind_eq_ok_iff _ _ _).mp h
    obtain ⟨⟨v, b2, bs2⟩, hv, h⟩ := (bind_eq_ok_iff _ _ _).mp h
    obtain ⟨⟨fs, b3, bs3⟩, hf, he⟩ := (map_eq_ok_iff _ _ _).mp h
    cases he
    rw [readEntries, hk, ok_bind, ho, ok_bind, hc, ok_bind, hv, ok_bind,
      ih (before := some k) (n := n) (hn := Nat.lt_of_succ_lt_succ hn) (h := hf) (hl := ?_)]
    · rfl
    · obtain ⟨y, rfl | ⟨e, he, rfl⟩, hl⟩ := hl
      · have hy : y.ltDec k = true := by simpa using (need_eq_ok_iff _ _ _).mp ho
        exact ⟨k, .inl rfl, fun hk => hl (ident_ltDec_trans _ _ _ hy hk)⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨k, .inl rfl, hl⟩
        · exact ⟨e.1, .inr ⟨e, he, rfl⟩, hl⟩

private theorem fits_code (f : Func DataValue) : f.code.fits (.statement false) = true <->
    (f.head.name :: f.head.params).Nodup /\ f.body.fits (.body f.head.mode) = true := by
  rw [Func.code, fits_node]
  simp [Shape.code, Shape.legal, Shape.children, FunctionHead.names, Position.admits,
    Position.inner]

/-- A parameter that repeats an earlier one or the name of the function ends the decoding. -/
private theorem decode_repeated (M : Reval) (T : CommandTable) (L : Limits) (f : Ident)
    (mode : FnMode) (n : Nat) (params : List Ident) (rest : List Byte)
    (hr : Not (f :: params).Nodup) (hp : params.length <= n) (hn : n <= L.maxNodes)
    (hd : 1 <= L.maxDepth) (hl : (version :: 0x4A :: (encodeIdent f ++ codeIn modes mode ::
      (encodeNat n ++ (params.flatMap encodeIdent ++ rest)))).length <= L.maxInputBytes) :
    DataValue.decode M T L (version :: 0x4A :: (encodeIdent f ++ codeIn modes mode ::
      (encodeNat n ++ (params.flatMap encodeIdent ++ rest)))) = .error .invalid := by
  have hx (x : Ident) (hx : x ∈ f :: params) : x.bytes.length <= L.maxInputBytes := by
    simp only [List.length_cons, List.length_append] at hl
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [encodeIdent, List.length_append] at hl; omega
    · obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hx
      simp only [List.flatMap_append, List.flatMap_cons, encodeIdent, List.length_append] at hl
      omega
  have hm (bs : List Byte) : readEnumByte (entryAt modes) (codeIn modes mode :: bs) =
      .ok (mode, bs) := by cases mode <;> rfl
  obtain ⟨d, hd⟩ : exists d, L.maxDepth = d + 1 := ⟨L.maxDepth - 1, by omega⟩
  have hh : readHead (wireLimits L) L.maxNodes (encodeIdent f ++ codeIn modes mode ::
      (encodeNat n ++ (params.flatMap encodeIdent ++ rest))) = .error .invalid := by
    rw [readHead, readName_ok _ (hx f List.mem_cons_self), ok_bind, hm, ok_bind, readDistinct,
      (readSize_fitsOrLimit .nodes L.maxNodes n _).1 hn, ok_bind, readFresh_repeat _ params [f] n
        rest (fun x h => hx x (List.mem_cons_of_mem _ h)) hp fun h => hr (List.nodup_cons.mpr
          ⟨fun hm => h.2 f hm List.mem_cons_self, h.1⟩)]
    rfl
  rw [decode_body M T L (tag := 0x4A) rfl hl, hd,
    decodeAt_head M _ d (Storage.mk L.maxNodes L.maxStorageBytes) hh]
  rfl

/-- A captured name that is not behind all the ones before it ends the decoding. -/
private theorem decode_unorderedCapture (M : Reval) (T : CommandTable) (L : Limits)
    (f : Func DataValue) (x : Ident) (n : Nat) (rest : List Byte)
    (hc : (DataValue.function f).Canonical) (hw : (DataValue.function f).WellFormed)
    (hf : (DataValue.function f).FitsBody M L) (hlen : f.captures.length < n)
    (hn : f.code.cost.nodes + n <= L.maxNodes)
    (hl : (version :: 0x4A :: (f.head.encode ++ (f.body.encode ++ (encodeNat n ++
      (f.captures.flatMap (fun e => encodeIdent e.1 ++ e.2.encodeBody) ++
        (encodeIdent x ++ rest)))))).length <= L.maxInputBytes)
    (hx : exists e, List.Mem e f.captures /\
      Ne (Kalyx.Spec.Value.compareString e.1.name x.name) .lt) :
    DataValue.decode M T L (version :: 0x4A :: (f.head.encode ++ (f.body.encode ++ (encodeNat n ++
      (f.captures.flatMap (fun e => encodeIdent e.1 ++ e.2.encodeBody) ++
        (encodeIdent x ++ rest)))))) = .error .invalid := by
  rw [decode_body M T L (tag := 0x4A) rfl hl]
  have hxl : x.bytes.length <= L.maxInputBytes := by
    simp only [List.length_cons, List.length_append, encodeIdent] at hl; omega
  obtain ⟨hp, hg⟩ := (canonical_wellFormed_iff _).mp ⟨hc, hw⟩
  obtain ⟨hk, hd, hb⟩ := (fitsBody_iff M L _).mp hf
  have hp := (on_function _ f).mp hp
  have hg := (good_function f).mp hg
  have hk := (on_function _ f).mp hk
  have hd := (depth_function M f _).mp hd
  rw [cost_function] at hb
  obtain ⟨d, hm⟩ : exists d, L.maxDepth = d + 1 := ⟨L.maxDepth - 1, by omega⟩
  rw [hm] at hd ⊢
  have hbc := budgetLe_trans (budgetLe_add_left _ _) hb
  have hcode (tail : List Byte) := reads_eq_ok ((readSyntax_reads M (wireLimits L) (d + 1)).2.2
    false f.code (spelled_of_fits hg.2.1).1 (spelled_of_fits hg.2.1).2 _ tail) hg.2.1
      ⟨hk.2.2.1, hbc⟩ (by rw [depth_code]; exact hd.1)
  have hes := reads_eq_ok (readEntries_reads (M := M) (W := wireLimits L) (d := d)
    (encKey := encodeIdent) (readKey := readName (wireLimits L)) (lt := Ident.ltDec)
    (bytes := fun x => x.bytes.length)
    (fun x rest => reads_of_fitsOrLimit (decodeIdent_fitsOrLimit .inputBytes _ x rest)) f.captures
    (fun e he => decodeAt_encodeBody M _ e.2 (hp.2.2.2 e he).2 d
      (Nat.le_trans (Nat.le_succ d) (Nat.le_of_eq hm.symm))) none _ (encodeIdent x ++ rest))
    ⟨(goesOn_iff ident_ltDec_trans _ _).mpr ⟨nofun, hg.1⟩, hg.2.2⟩
    ⟨hk.2.2.2, (budgetLe_sub_iff hbc).mpr hb⟩
    (fun e he => Nat.le_of_succ_le_succ (hd.2.2 e he))
  obtain ⟨e, he, hlt⟩ := hx
  simp only [encode_code, List.cons_append, List.append_assoc] at hcode
  have hread : DataValue.decodeAt M (wireLimits L) (d + 1) (Storage.mk L.maxNodes
      L.maxStorageBytes) (0x4A :: (f.head.encode ++ (f.body.encode ++ (encodeNat n ++
        (f.captures.flatMap (fun e => encodeIdent e.1 ++ e.2.encodeBody) ++
          (encodeIdent x ++ rest)))))) = .error .invalid := by
    change readFunction _ _ _ _ _ = _
    rw [readFunction, hcode, ok_bind]
    change (readSize .nodes (L.maxNodes - f.code.cost.nodes) _).bind _ = _
    rw [(readSize_fitsOrLimit .nodes _ n _).1 (by omega), ok_bind,
      readEntries_unordered _ _ (readName_ok _ hxl rest) f.captures none n hlen _ _ hes
        ⟨_, .inr ⟨e, he, rfl⟩, mt (ident_ltDec_iff _ _).mp hlt⟩]
    rfl
  rw [hread]; rfl

/-- Proves `UserFunctionEncoding`. -/
public theorem userFunctionEncoding : UserFunctionEncoding := by
  unfold UserFunctionEncoding
  intro modeByte captured
  have hmode (m : FnMode) : modeByte m = codeIn modes m := by cases m <;> rfl
  have canonical (M : Reval) (f : Func DataValue) : (DataValue.function f).Canonical <->
      (forall e, List.Mem e f.captures -> e.2.Canonical) /\
        (f.captures.map Prod.fst).Pairwise fun x y =>
          Kalyx.Spec.Value.compareString x.name y.name = .lt := by
    refine (canonical_iff _).trans ((on_function _ f).trans ?_)
    exact ⟨fun h => ⟨fun e he => (canonical_iff _).mpr (h.2.2.2 e he).2,
        (of_decide_eq_true h.1).imp fun h => (ident_ltDec_iff _ _).mp h⟩,
      fun h => ⟨decide_eq_true (h.2.imp fun h => (ident_ltDec_iff _ _).mpr h), rfl,
        onAtoms_syntax _ _, fun e he => ⟨trivial, (canonical_iff _).mp (h.1 e he)⟩⟩⟩
  refine ⟨fun f => ?_, fun M f => ?_, fun M T f => ⟨?_, canonical M f, ?_⟩,
    fun M T L f w hw h => ?_, encode_function_perm,
    fun M T L f mode n params rest => ?_, fun M T L f x n rest => ?_⟩
  · rw [encodeBody_function, functionBytes_eq, FunctionHead.encode, hmode]
    simp only [List.cons_append, List.append_assoc, captured]
  · rw [cost_function, Func.code, cost_node, storageAdd_assoc]
    exact congrArg (fun c => storageAdd _ (storageAdd c _)) (storageAdd_zero_right _)
  · refine (wellFormed_iff _).trans ((on_function _ f).trans ?_)
    exact ⟨fun h => ⟨((fits_code f).mp h.2.1).1, ((fits_code f).mp h.2.1).2,
        of_decide_eq_true h.1, fun e he => (wellFormed_iff _).mpr (h.2.2.2 e he).2⟩,
      fun h => ⟨decide_eq_true h.2.2.1, (fits_code f).mpr ⟨h.1, h.2.1⟩, fun _ _ => trivial,
        fun e he => ⟨trivial, (wellFormed_iff _).mp (h.2.2.2 e he)⟩⟩⟩
  · refine (accepted_iff M T _).trans ((on_function _ f).trans ?_)
    have hc : f.code.accepted T = true <-> Not (List.Mem f.head.name.name builtinNames) /\
        (forall x, List.Mem x f.head.params -> x.isFree = true) /\ f.body.accepted T = true := by
      rw [Func.code, accepted_node, Bool.and_eq_true, Shape.accepted, Bool.and_eq_true, isUser_iff,
        List.all_eq_true, and_assoc]
      exact and_congr_right' (and_congr_right' (by simp))
    exact ⟨fun h => ⟨(hc.mp h.2.1).1, (hc.mp h.2.1).2.1, (hc.mp h.2.1).2.2,
        fun e he => (accepted_iff M T _).mpr (h.2.2.2 e he).2⟩,
      fun h => ⟨rfl, hc.mpr ⟨h.1, h.2.1, h.2.2.1⟩, onAtoms_syntax _ _,
        fun e he => ⟨trivial, (accepted_iff M T _).mp (h.2.2.2 e he)⟩⟩⟩
  · obtain ⟨hcw, hww, _, _, he⟩ := (compositeRoundTripAndSoundness.2.2.2.2.2 M T L _ w).mp h
    have hs := (compositeInjectivityAndDigests.1 _ w hw hww).mp he
    rw [DataValue.Same, canonicalize_eq_self hcw, canonicalize_function] at hs
    subst hs
    exact ⟨_, rfl, List.mergeSort_perm _ _, ((canonical M _).mp hcw).2⟩
  · intro bs hr hp hn hd hl
    have hbs : bs = version :: 0x4A :: (encodeIdent f ++ codeIn modes mode :: (encodeNat n ++
        (params.flatMap encodeIdent ++ rest))) := by
      simp only [bs, hmode, List.cons_append, List.append_assoc]
    rw [hbs] at hl ⊢
    exact decode_repeated M T L f mode n params rest hr hp hn hd hl
  · intro bs hc hw hf hlen hn hl hx
    have hbs : bs = version :: 0x4A :: (f.head.encode ++ (f.body.encode ++ (encodeNat n ++
        (captured f.captures ++ (encodeIdent x ++ rest))))) := by
      simp only [bs, List.cons_append, List.append_assoc]
    rw [hbs] at hl ⊢
    exact decode_unorderedCapture M T L f x n rest hc hw hf hlen hn hl hx

/-! ## Random streams -/

private theorem decodeAt_stream (M : Reval) (W : WireLimits) (d : Nat) (b : Storage)
    (bs : List Byte) : DataValue.decodeAt M W d b (0x4D :: bs) =
      (readStream W b bs).map fun p => (.stream p.1, p.2) := by
  cases d <;> rfl

/-- Proves `RandomStreamEncoding`. -/
public theorem randomStreamEncoding : RandomStreamEncoding := by
  have on (C : Cond) (g : StreamState) (h : forall n, C.field (.counter n))
      (hl : C.field (.labels g.path.length)) : C.On (.stream g) :=
    (on_stream C g).mpr ⟨h _, hl, fun _ _ => h _⟩
  have canonical (g : StreamState) : (DataValue.stream g).Canonical :=
    (canonical_iff _).mpr (on _ g (fun _ => trivial) trivial)
  have accepted (M : Reval) (T : CommandTable) (g : StreamState) :
      (DataValue.stream g).Accepted M T :=
    (accepted_iff M T _).mpr (on _ g (fun _ => trivial) trivial)
  refine ⟨fun M T g => ⟨encodeBody_stream g, cost_stream M g, depth_stream M g,
      (wellFormed_iff _).mpr (on _ g (fun _ => trivial) trivial), canonical g, accepted M T g⟩,
    fun M T L g => ?_, fun M T L algorithm rest ha hl => ?_,
    fun M T L key counter n rest => ?_⟩
  · intro v exceeded
    have counter (n : Nat) : WireField.check M (wireLimits L) (.counter n) =
        if 2 ^ 64 <= n then some .integerBits else none := by
      simp only [WireField.check, exceeds, wireLimits]
      exact if_congr (by omega) rfl rfl
    have labels (ns : List Nat) : firstLimitFailure (WireField.check M (wireLimits L))
        (ns.map .counter) =
          if (ns.any fun n => decide (2 ^ 64 <= n)) = true then some .integerBits else none := by
      induction ns with
      | nil => rfl
      | cons n ns ih =>
        rw [List.map_cons, firstLimitFailure, counter, ih, List.any_cons]
        by_cases h : 2 ^ 64 <= n <;> simp only [h, ite_true, ite_false, decide_true, decide_false,
          Bool.true_or, Bool.false_or]
    have hc : g.counter <= (wireLimits L).iterations <-> Not (2 ^ 64 <= g.counter) := by
      simp only [wireLimits]; omega
    have hp : (forall n, n ∈ g.path -> n <= (wireLimits L).iterations) <->
        Not ((g.path.any fun n => decide (2 ^ 64 <= n)) = true) := by
      simp only [wireLimits, List.any_eq_true, decide_eq_true_iff, not_exists, not_and]
      exact forall₂_congr fun n _ => by omega
    have hr (b : Storage) (hb : BudgetLe (Storage.mk 1 (48 + 8 * g.path.length)) b) :
        readStream (wireLimits L) b g.encode =
          match (generalizing := false) exceeded with
          | some f => .error (.resourceLimit f)
          | none => .ok (g, storageSub b (Storage.mk 1 (48 + 8 * g.path.length)), []) := by
      rw [<- List.append_nil g.encode, readStream_encode, charge_of_le hb]
      by_cases h1 : 2 ^ 64 <= g.counter
      · rw [need_neg (mt hc.mp (not_not_intro h1)), show exceeded = _ from ite_eq_left h1]; rfl
      rw [need_pos (hc.mpr h1), ok_bind]
      by_cases h2 : L.maxDepth < g.path.length
      · rw [need_neg (P := g.path.length <= (wireLimits L).maxDepth) (Nat.not_le.mpr h2),
          show exceeded = _ from (ite_eq_right h1).trans (ite_eq_left h2)]; rfl
      rw [need_pos (P := g.path.length <= (wireLimits L).maxDepth) (Nat.not_lt.mp h2), ok_bind,
        ok_bind]
      by_cases h3 : (g.path.any fun n => decide (2 ^ 64 <= n)) = true
      · rw [need_neg (mt hp.mp (not_not_intro h3)), show exceeded = _ from
          (ite_eq_right h1).trans ((ite_eq_right h2).trans (ite_eq_left h3))]; rfl
      · rw [need_pos (hp.mpr h3), show exceeded = _ from
          (ite_eq_right h1).trans ((ite_eq_right h2).trans (ite_eq_right h3))]; rfl
    refine ⟨?_, fun hl hn hb => ?_⟩
    · rw [DataValue.checkFields, fields_stream, firstLimitFailure, firstLimitFailure, labels,
        counter]
      by_cases h1 : 2 ^ 64 <= g.counter <;> by_cases h2 : L.maxDepth < g.path.length <;>
        simp only [h1, h2, exceeded, WireField.check, exceeds, wireLimits, ite_true, ite_false]
    · rw [show v.encode = version :: 0x4D :: g.encode from
        (encode_of_canonical (canonical g)).trans (congrArg _ (encodeBody_stream g))] at hl ⊢
      rw [decode_body M T L (tag := 0x4D) rfl hl, decodeAt_stream, hr _ ⟨hn, hb⟩]
      clear_value exceeded
      cases exceeded with
      | some f => rfl
      | none =>
        change (Except.ok (DataValue.stream g, _, [])).bind _ = _
        rw [ok_bind, need_pos rfl, ok_bind, need_pos (accepted M T g)]; rfl
  · rw [decode_body M T L (tag := 0x4D) rfl (bs := algorithm :: rest) hl, decodeAt_stream,
      readStream, need_neg (P := algorithm = streamAlgorithm) ha]; rfl
  · intro bs hk hc hn hl
    have hbs : bs = version :: 0x4D :: 0x01 :: (key.map UInt8.toNat ++ (encodeNat counter ++
        (encodeNat n ++ rest))) := by simp only [bs, List.cons_append, List.append_assoc]
    have hb := readBytes_append (key.map UInt8.toNat) (encodeNat counter ++ (encodeNat n ++ rest))
      fun b hb => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; exact x.toNat_lt
    rw [List.length_map, hk] at hb
    rw [hbs] at hl ⊢
    rw [decode_body M T L (tag := 0x4D) rfl hl, decodeAt_stream,
      readStream, need_pos (show (0x01 : Byte) = streamAlgorithm from rfl), ok_bind, hb, ok_bind,
      readCounter, (readSize_fitsOrLimit .integerBits (wireLimits L).iterations counter _).1
        (Nat.le_pred_of_lt hc), ok_bind,
      readSize_encodeNat .depth (wireLimits L).maxDepth n rest,
      ite_eq_right (c := n <= (wireLimits L).maxDepth) (Nat.not_le.mpr hn)]
    rfl

/-- Proves `HigherOrderStages`. -/
public theorem higherOrderStages : HigherOrderStages := by
  refine ⟨fun s f => ⟨rfl, ?_⟩, fun l r p => ⟨fun h => ?_, fun h => ?_⟩, fun M T k s f =>
    ⟨?_, ?_, ?_⟩, fun k s f base i => ⟨rfl, ?_⟩, fun apply k s f => rfl, fun apply l r v =>
      ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [Stage.forecast]
    cases s.forecast with
    | exact n => cases n <;> rfl
    | never | unknown => rfl
  · simp only [Stage.forecast, h]
    cases p <;> cases r.forecast with
    | exact n => cases n <;> rfl
    | never | unknown => rfl
  · simp only [Stage.forecast, h]
    cases p <;> cases l.forecast with
    | exact n => cases n <;> rfl
    | never | unknown => rfl
  · dsimp only; rw [wellFormed_iff, wellFormed_iff, wellFormed_iff]; exact on_apply _ k s f
  · dsimp only; rw [canonical_iff, canonical_iff, canonical_iff]; exact on_apply _ k s f
  · dsimp only; rw [accepted_iff, accepted_iff, accepted_iff]; exact on_apply _ k s f
  · rw [encodeBody_function]; cases k <;> exact rowBytes_apply _ i f
  · simp only [Stage.advance]; split <;> simp_all
  · simp only [Stage.advance]; split <;> simp_all

end Kalyx.Proofs.Encoding.Programs
