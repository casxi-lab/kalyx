module

public import Kalyx.Spec.Encoding.CollectionCodec
public import Kalyx.Spec.Encoding.Stepping

/-!
# Statements about iterators: the stage table and going on after decoding

Registered statements of the second and the third part of the encoding about iterators,
covering `Kalyx.Spec.Encoding.Stages` and `Kalyx.Spec.Encoding.Stepping`:

1. `IteratorCanonicalStages`: a tree of stages has one table and a table at most one tree,
   and which tables, states and stage tags are refused (`ENC-R02`, `ENC-R04`, `ENC-R06`).
2. `IteratorResumption`: a decoded iterator goes on exactly like the one that was
   encoded, from any state and for any number of steps (`ENC-R05`).
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Value (Limits)
open Kalyx.Spec.Encoding

/-- The table of stages and the legal states (`ENC-R02`, `ENC-R04`, `ENC-R06`):
* the table of a tree reads back as that tree, and only the table of a tree reads as it.
  Each stage has one row, each row but the last is named by one other, a `zip` stands right
  behind its right child, whose rows stand right behind its left child, and a `map` or a
  `filter` right behind its source;
* the legal positions of an enumeration are the lists of `tuples`, each once and in
  ascending order, for a product, a permutation and a combination alike;
* every other table of readable rows fails with `invalid` once the limits are large
  enough: a table without rows, with rows that nothing names, or with a child that is
  shared, exchanged, missing or behind its parent. The positions of children are free
  here, and so is the state of every stage but for the number of positions of an
  enumeration, which is not written;
* the wire form of a value with an illegal stage or with syntax that does not fit anywhere
  inside fails with `invalid`. Illegal are a cursor behind the end of its list, a step 0, a
  product with `k`, a permutation or a combination of no or several sources or with `k = 0`,
  positions that the enumeration does not give, and `done` before the last positions;
* a stage tag other than the eight fails with `invalid`;
* the source of a cursor and the first source of an enumeration of each kind fail at their
  tag unless it is the one of a list, whatever follows it and whatever the limits leave
  for the source: a reserved tag with `unsupported`, every other one with `invalid`. -/
def IteratorCanonicalStages : Prop :=
  (forall (V : Type) (s : Stage V), stageOfRows (s.rows 0) = some s) /\
  (forall (V : Type) (rows : List (StageRow V)) (s : Stage V),
    stageOfRows rows = some s -> rows = s.rows 0) /\
  (forall (V : Type) (s : Stage V),
    (s.rows 0).length = s.size /\
    (forall (i l r : Nat) (p : Option V),
      (s.rows 0)[i]? = some (.zip l r p) -> l < r /\ r + 1 = i) /\
    (forall (i j : Nat) (k : ApplyKind) (f : Func V),
      (s.rows 0)[i]? = some (.apply k j f) -> j + 1 = i) /\
    (forall i, i + 1 < s.size -> (s.rows 0).countP (StageRow.names i) = 1)) /\
  (forall (kind : EnumKind) (lengths : List Nat),
    (forall ps, kind.admits lengths [] ps = true <-> List.Mem ps (kind.tuples lengths [])) /\
    (kind.tuples lengths []).Pairwise fun ps qs => ps < qs) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (rows : List (StageRow DataValue)),
    (forall row, List.Mem row rows ->
      (match row with
        | .leaf s => s.spelled = true
        | .zip .. | .apply .. => True) /\
      forall v, List.Mem v (row.held .list .function) ->
        v.Canonical /\ v.WellFormed /\ v.FitsBody M L) ->
    stageOfRows rows = none ->
    exists L', LimitsLe L L' /\ DataValue.decode M T L' (encodeTable rows) = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue),
    (forall a, List.Mem a v.atoms -> a.Canonical) -> v.Spelled -> v.Fits M L ->
    Not v.WellFormed ->
    DataValue.decode M T L (version :: v.encodeBody) = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (n : Nat) (t : Byte) (rest : List Byte),
    let input (row : List Byte) := version :: 0x49 :: encodeNat (n + 1) ++ row
    n + 2 <= L.maxNodes -> 8 <= L.maxStorageBytes -> 1 <= L.maxDepth ->
    (Not (List.Mem t [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07]) ->
      (input (t :: rest)).length <= L.maxInputBytes ->
      DataValue.decode M T L (input (t :: rest)) = .error .invalid) /\
    (Ne t 0x45 ->
      let refused (row : List Byte) := (input row).length <= L.maxInputBytes ->
        DataValue.decode M T L (input row) =
          .error (if (ReservedSlot.ofTag? t).isSome then .unsupported else .invalid)
      refused (0x00 :: t :: rest) /\
      forall (kind : EnumKind) (m : Nat), m + 2 <= L.maxNodes ->
        refused (0x04 :: kind.byte :: encodeNat (m + 1) ++ t :: rest)))

/-- Going on after decoding (`ENC-R05`). Let `s` be a well-formed tree of stages, taken
through any number `n` of steps, so that a `zip` may hold a pending value and any stage may
be done or have stopped. What user functions give is any `apply` with the `ApplyLaws`:
* when `s` is canonical and `M` accepts the integers that ranges and counts yield
  (`Reval.AcceptsIntegers`), the state encodes, decodes to an equal state as soon as it fits
  the limits, and for every number `m` of further steps the decoded iterator yields, skips,
  stops and ends exactly as the original one does, and stands in the same state afterwards.
  Counts and repeating stages, which never end, are included. Without the premise a `zip` may
  wait with an integer that `M` refuses, and its state would not decode;
* when `s` is not canonical, the same holds of the canonical forms of the yielded values, once
  the state decodes;
* a step keeps a tree well formed and canonical, and holdable under the same premise, and what
  it yields is so as well, so nothing that an iterator reaches is outside the encoding but for
  the limits;
* an iterator that is done or that stops keeps its state, so it stays so, for any `apply`. -/
def IteratorResumption : Prop :=
  (forall (M : Reval) (T : CommandTable) (apply : Applying), ApplyLaws M T apply ->
    (M.AcceptsIntegers -> forall (L : Limits) (s : Stage DataValue) (n : Nat),
      (DataValue.iterator s).Canonical -> (DataValue.iterator s).WellFormed ->
      (DataValue.iterator s).Accepted M T -> (DataValue.iterator (s.after apply n)).Fits M L ->
      exists t,
        DataValue.decode M T L (DataValue.iterator (s.after apply n)).encode = .ok (.iterator t) /\
        forall m, t.outcomes apply m = (s.outcomes apply (n + m)).drop n /\
          t.after apply m = s.after apply (n + m)) /\
    (forall (L : Limits) (s : Stage DataValue) (n : Nat) (w : DataValue),
      (DataValue.iterator s).WellFormed ->
      DataValue.decode M T L (DataValue.iterator (s.after apply n)).encode = .ok w ->
      exists t, w = .iterator t /\ forall m,
        t.outcomes apply m =
          ((s.outcomes apply (n + m)).drop n).map (StepOutcome.map DataValue.canonicalize)) /\
    (forall s : Stage DataValue,
      let kept (P : DataValue -> Prop) := P (.iterator s) ->
        P (.iterator (s.advance apply).2) /\ forall v, (s.advance apply).1 = .yields v -> P v
      kept DataValue.WellFormed /\ kept DataValue.Canonical /\
        (M.AcceptsIntegers -> kept fun v => v.Accepted M T))) /\
  (forall (apply : Applying) (s : Stage DataValue),
    (s.advance apply).1 = .done \/ (s.advance apply).1 = .stops -> (s.advance apply).2 = s)

end Kalyx.Statements.Encoding

end
