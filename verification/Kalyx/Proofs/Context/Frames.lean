module

public import Kalyx.Statements.Context.Frames
import Kalyx.Proofs.Context.Core
import Mathlib.Util.CountHeartbeats

/-!
# Request context frame table: proofs

One theorem for each registered statement of `Kalyx.Statements.Context.Frames`,
whose type is exactly that statement. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Context.Frames

open Kalyx.Spec.Context Kalyx.Statements.Context
open Kalyx.Proofs.Context.Core

/-! ## Private helpers for core operations lifted to `FullState` -/

private theorem poll_fields (s : CoreState) (amount : Nat) (r : Bool) :
    (CoreState.poll s amount r).limits = s.limits /\
    (CoreState.poll s amount r).work = s.work /\
    (CoreState.poll s amount r).output = s.output /\
    (CoreState.poll s amount r).hasDeadline = s.hasDeadline /\
    (CoreState.poll s amount r).framesTotal = s.framesTotal /\
    (CoreState.poll s amount r).temporaries = s.temporaries := by
  unfold CoreState.poll; split; simp; split <;> simp

private theorem poll_valid (s : CoreState) (amount : Nat) (r : Bool) (h : s.Valid) :
    (CoreState.poll s amount r).Valid := by
  have pf := poll_fields s amount r
  have hcr : (CoreState.poll s amount r).credit < pollWindow := by
    unfold CoreState.poll; split
    { split <;> simp [pollWindow] }
    { split; { dsimp; have := h.2.2.2.1; omega }; exact h.2.2.2.1 }
  exact And.intro (by rw [pf.1]; exact h.1)
    (And.intro (by rw [pf.2.1, pf.1]; exact h.2.1)
      (And.intro (by rw [pf.2.2.1, pf.1]; exact h.2.2.1)
        (And.intro hcr (And.intro (by rw [pf.2.2.2.2.1, pf.2.2.2.2.2, pf.1]; exact h.2.2.2.2.1)
          (by rw [pf.2.2.2.2.1, pf.2.2.2.2.2, pf.1]; exact h.2.2.2.2.2)))))

private theorem admit_poll (s : CoreState) (amount : Nat) (r : Bool)
    (frames cost : Storage) (scope : LimitScope) :
    CoreState.admit (CoreState.poll s amount r) frames cost scope =
      CoreState.admit s frames cost scope := by
  have pf := poll_fields s amount r
  unfold CoreState.admit; rw [pf.2.2.2.2.2, pf.1]

private theorem fit_within_spec (a b c allowed n : Nat)
    (h : CoreState.fit a b c allowed = .within n) :
    n = a + b + c /\ a + b + c <= counterMax /\ a + b + c <= allowed := by
  unfold CoreState.fit at h
  by_cases h1 : a + b + c > counterMax
  { simp [h1] at h }
  { by_cases h2 : a + b + c > allowed
    { simp [h1, h2] at h }
    { simp only [h1, h2, ite_false, Fit.within.injEq] at h
      exact And.intro h.symm (And.intro (by omega) (by omega)) } }

private theorem admit_ok_spec (s : CoreState) (frames cost total : Storage)
    (scope : LimitScope) (h : CoreState.admit s frames cost scope = .ok total) :
    total.nodes = frames.nodes + s.temporaries.nodes + cost.nodes /\
    total.bytes = frames.bytes + s.temporaries.bytes + cost.bytes /\
    total.nodes <= s.limits.maxNodes /\ total.bytes <= s.limits.maxStorageBytes := by
  unfold CoreState.admit at h
  cases hf1 : CoreState.fit frames.nodes s.temporaries.nodes cost.nodes s.limits.maxNodes with
  | over _ => rw [hf1] at h; cases h
  | within n =>
    rw [hf1] at h
    cases hf2 : CoreState.fit frames.bytes s.temporaries.bytes cost.bytes s.limits.maxStorageBytes with
    | over _ => rw [hf2] at h; cases h
    | within b =>
      rw [hf2] at h; injection h with heq; rw [<- heq]
      have h1 := fit_within_spec _ _ _ _ _ hf1
      have h2 := fit_within_spec _ _ _ _ _ hf2
      exact And.intro h1.1 (And.intro h2.1
        (And.intro (by rw [h1.1]; exact h1.2.2) (by rw [h2.1]; exact h2.2.2)))

private theorem admit_error_scopeValid (s : CoreState) (frames cost : Storage)
    (scope : LimitScope) (err : Failure)
    (h : CoreState.admit s frames cost scope = .error err) : err.ScopeValid := by
  unfold CoreState.admit at h
  cases hf1 : CoreState.fit frames.nodes s.temporaries.nodes cost.nodes s.limits.maxNodes with
  | over _ =>
    rw [hf1] at h; injection h with heq; rw [<- heq]; simp [retainedExceeded, Failure.ScopeValid]
  | within _ =>
    rw [hf1] at h
    cases hf2 : CoreState.fit frames.bytes s.temporaries.bytes cost.bytes s.limits.maxStorageBytes with
    | over _ =>
      rw [hf2] at h; injection h with heq; rw [<- heq]; simp [retainedExceeded, Failure.ScopeValid]
    | within _ => rw [hf2] at h; cases h

private theorem admitWork_error_spec (s : CoreState) (amount : Nat) (r : Bool)
    (err : Failure) (s' : CoreState)
    (h : CoreState.admitWork s amount r = (.error err, s')) :
    s'.work = s.work /\ s'.framesTotal = s.framesTotal /\ s'.limits = s.limits /\
    err.ScopeValid /\ (s.Valid -> s'.Valid) := by
  unfold CoreState.admitWork at h
  by_cases h1 : s.work + amount <= counterMax && s.work + amount <= s.limits.maxWork
  { simp [h1] at h }
  { by_cases h2 : s.hasDeadline && r
    { simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq,
        Except.error.injEq] at h
      rw [<- h.1, <- h.2]
      exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro trivial
        (fun hv => And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1
          (And.intro hv.2.2.2.1 (And.intro hv.2.2.2.2.1 hv.2.2.2.2.2)))))))) }
    { simp only [h1, h2, Bool.false_eq_true, ite_false, Prod.mk.injEq, Except.error.injEq] at h
      rw [<- h.1, <- h.2]
      exact And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro (by simp [fieldExceeded, Failure.ScopeValid]) id))) } }

private theorem admitWork_ok_spec (s : CoreState) (amount : Nat) (r : Bool)
    (newWork : Nat) (s' : CoreState)
    (h : CoreState.admitWork s amount r = (.ok newWork, s')) :
    newWork = s.work + amount /\ s' = s /\
    s.work + amount <= counterMax /\ s.work + amount <= s.limits.maxWork := by
  unfold CoreState.admitWork at h
  by_cases h1 : s.work + amount <= counterMax && s.work + amount <= s.limits.maxWork
  { simp only [h1, ite_true, Prod.mk.injEq, Except.ok.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact And.intro h.1.symm (And.intro h.2.symm (And.intro h1.1 h1.2)) }
  { by_cases h2 : s.hasDeadline && r <;> simp [h1, h2] at h }

/-- Splits the common 1-unit charge prefix shared by `enterFrame` and `setFrameCost`
into either a charge failure or a passing work check. -/
private theorem charge_one_split (s : FullState) (o : Observations) :
    (exists err c',
      CoreState.charge s.core 1 o = (some err, c') /\
      FullState.enterFrame s o = (.error err, { s with core := c' }) /\
      (forall f cost, FullState.setFrameCost s f cost o = (some err, { s with core := c' })) /\
      c'.work = s.core.work /\ c'.framesTotal = s.core.framesTotal /\ c'.limits = s.core.limits /\
      err.ScopeValid /\ (s.core.Valid -> c'.Valid)) \/
    (o.cancelled = false /\
      ((CoreState.poll s.core 1 o.firstReading).hasDeadline &&
        (CoreState.poll s.core 1 o.firstReading).expired) = false /\
      CoreState.admitWork (CoreState.poll s.core 1 o.firstReading) 1 o.secondReading =
        (.ok (s.core.work + 1), CoreState.poll s.core 1 o.firstReading) /\
      CoreState.charge s.core 1 o =
        (none, { CoreState.poll s.core 1 o.firstReading with work := s.core.work + 1 }) /\
      s.core.work + 1 <= counterMax /\ s.core.work + 1 <= s.core.limits.maxWork) := by
  by_cases hc : o.cancelled
  { left
    exact Exists.intro .cancelled (Exists.intro s.core
      (And.intro (by simp [CoreState.charge, hc])
        (And.intro (by simp [FullState.enterFrame, hc])
          (And.intro (fun f cost => by simp [FullState.setFrameCost, hc])
            (And.intro rfl (And.intro rfl (And.intro rfl (And.intro trivial id)))))))) }
  { have hcf : o.cancelled = false := Bool.eq_false_iff.mpr hc
    have pf := poll_fields s.core 1 o.firstReading
    by_cases he : (CoreState.poll s.core 1 o.firstReading).hasDeadline &&
        (CoreState.poll s.core 1 o.firstReading).expired
    { left
      refine Exists.intro .deadlineExceeded (Exists.intro (CoreState.poll s.core 1 o.firstReading)
        (And.intro (by simp [CoreState.charge, hcf, he])
          (And.intro (by simp [FullState.enterFrame, hcf, he])
            (And.intro (fun f cost => by simp [FullState.setFrameCost, hcf, he])
              (And.intro pf.2.1 (And.intro pf.2.2.2.2.1 (And.intro pf.1
                (And.intro trivial (poll_valid s.core 1 o.firstReading))))))))) }
    { have hef : ((CoreState.poll s.core 1 o.firstReading).hasDeadline &&
          (CoreState.poll s.core 1 o.firstReading).expired) = false := Bool.eq_false_iff.mpr he
      cases haw : CoreState.admitWork (CoreState.poll s.core 1 o.firstReading) 1 o.secondReading with
      | mk res p' =>
        cases res with
        | error err =>
          left
          have hs := admitWork_error_spec _ _ _ _ _ haw
          exact Exists.intro err (Exists.intro p'
            (And.intro (by unfold CoreState.charge; simp [hcf, hef, haw])
              (And.intro (by unfold FullState.enterFrame; simp [hcf, hef, haw])
                (And.intro (fun f cost => by unfold FullState.setFrameCost; simp [hcf, hef, haw])
                  (And.intro (Eq.trans hs.1 pf.2.1)
                    (And.intro (Eq.trans hs.2.1 pf.2.2.2.2.1)
                      (And.intro (Eq.trans hs.2.2.1 pf.1)
                        (And.intro hs.2.2.2.1
                          (fun hv => hs.2.2.2.2 (poll_valid s.core 1 o.firstReading hv))))))))))
        | ok nw =>
          right
          have hok := admitWork_ok_spec _ _ _ _ _ haw
          rw [pf.2.1, pf.1] at hok
          refine And.intro hcf (And.intro hef (And.intro (by rw [hok.1, hok.2.1])
            (And.intro (by unfold CoreState.charge; simp [hcf, hef, haw, hok.1, hok.2.1])
              (And.intro hok.2.2.1 hok.2.2.2)))) } }

private theorem charge_fields (s : CoreState) (amount : Nat) (o : Observations) :
    (CoreState.charge s amount o).2.limits = s.limits /\
    (CoreState.charge s amount o).2.framesTotal = s.framesTotal /\
    s.work <= (CoreState.charge s amount o).2.work := by
  unfold CoreState.charge
  by_cases hc : o.cancelled
  { simp [hc] }
  { simp only [hc, Bool.false_eq_true, ite_false]
    have pf := poll_fields s amount o.firstReading
    by_cases he : (CoreState.poll s amount o.firstReading).hasDeadline &&
        (CoreState.poll s amount o.firstReading).expired
    { simp [he, pf.1, pf.2.2.2.2.1, pf.2.1] }
    { simp only [he, Bool.false_eq_true, ite_false]
      cases haw : CoreState.admitWork (CoreState.poll s amount o.firstReading) amount o.secondReading with
      | mk res p' =>
        cases res with
        | error _ =>
          have hs := admitWork_error_spec _ _ _ _ _ haw
          exact And.intro (Eq.trans hs.2.2.1 pf.1)
            (And.intro (Eq.trans hs.2.1 pf.2.2.2.2.1) (by rw [hs.1, pf.2.1]; exact Nat.le_refl _))
        | ok _ =>
          have hs := admitWork_ok_spec _ _ _ _ _ haw
          rw [hs.2.1, hs.1, pf.2.1]
          exact And.intro pf.1 (And.intro pf.2.2.2.2.1 (Nat.le_add_right _ _)) } }

private theorem reserve_fields (s : CoreState) (cost : Storage) :
    (CoreState.reserve s cost).2.limits = s.limits /\
    (CoreState.reserve s cost).2.framesTotal = s.framesTotal /\
    (CoreState.reserve s cost).2.work = s.work := by
  unfold CoreState.reserve
  by_cases hz : cost == Storage.zero
  { simp [hz] }
  { simp only [hz, Bool.false_eq_true, ite_false]
    cases CoreState.admit s s.framesTotal cost .temporary <;> simp }

/-! ## Private helpers for frame lists, sums and `openedSince` -/

private theorem frameNodes_append (a b : List FrameEntry) :
    frameNodes (a ++ b) = frameNodes a + frameNodes b := by
  simp [frameNodes, List.map_append, List.sum_append]

private theorem frameBytes_append (a b : List FrameEntry) :
    frameBytes (a ++ b) = frameBytes a + frameBytes b := by
  simp [frameBytes, List.map_append, List.sum_append]

private theorem frameSum_take_le (fs : List FrameEntry) (k : Nat) :
    frameNodes (fs.take k) <= frameNodes fs /\ frameBytes (fs.take k) <= frameBytes fs := by
  have hn := congrArg frameNodes (List.take_append_drop k fs)
  have hb := congrArg frameBytes (List.take_append_drop k fs)
  rw [frameNodes_append] at hn; rw [frameBytes_append] at hb
  exact And.intro (by omega) (by omega)

private theorem frameSum_set (fs : List FrameEntry) (i : Nat) (old e : FrameEntry)
    (h : fs[i]? = some old) :
    old.cost.nodes <= frameNodes fs /\
    frameNodes (fs.set i e) = frameNodes fs - old.cost.nodes + e.cost.nodes /\
    old.cost.bytes <= frameBytes fs /\
    frameBytes (fs.set i e) = frameBytes fs - old.cost.bytes + e.cost.bytes := by
  induction fs generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [h]
      simp only [List.set_cons_zero, frameNodes, frameBytes, List.map_cons, List.sum_cons]; omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have hih := ih k h
      simp only [List.set_cons_succ, frameNodes, frameBytes, List.map_cons, List.sum_cons]
      simp only [frameNodes, frameBytes] at hih; omega

private theorem map_gen_set (fs : List FrameEntry) (i : Nat) (old : FrameEntry) (c : Storage)
    (h : fs[i]? = some old) :
    (fs.set i { cost := c, generation := old.generation }).map FrameEntry.generation =
      fs.map FrameEntry.generation := by
  induction fs generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [h]; simp
    | succ k => simp only [List.getElem?_cons_succ] at h; simp only [List.set_cons_succ, List.map_cons, ih k h]

private theorem foldl_satSub (ds : List FrameEntry) (acc : Storage) :
    ds.foldl (fun a e => a.satSub e.cost) acc =
      { nodes := acc.nodes - frameNodes ds, bytes := acc.bytes - frameBytes ds } := by
  induction ds generalizing acc with
  | nil => cases acc; simp [frameNodes, frameBytes]
  | cons hd tl ih =>
    rw [List.foldl_cons, ih]
    simp only [Storage.satSub, frameNodes, frameBytes, List.map_cons, List.sum_cons, Nat.sub_sub]

private theorem withoutFrames_framesSum (fs : List FrameEntry) (k : Nat) :
    FullState.withoutFrames fs k (framesSum fs) = framesSum (fs.take k) := by
  unfold FullState.withoutFrames framesSum; rw [foldl_satSub]
  have hn := congrArg frameNodes (List.take_append_drop k fs)
  have hb := congrArg frameBytes (List.take_append_drop k fs)
  rw [frameNodes_append] at hn; rw [frameBytes_append] at hb
  simp only [<- hn, <- hb, Nat.add_sub_cancel]

private theorem frameCost_some_spec (s : FullState) (f : Frame) (old : Storage)
    (h : s.frameCost f = some old) :
    f.index < s.frames.length /\
    s.frames[f.index]? = some { cost := old, generation := f.generation } /\
    List.Mem { cost := old, generation := f.generation } s.frames := by
  unfold FullState.frameCost at h
  cases hg : s.frames[f.index]? with
  | none => simp [hg] at h
  | some entry =>
    rw [hg] at h
    by_cases heq : entry.generation == f.generation
    { simp only [heq, ite_true, Option.some.injEq] at h
      have hgen : entry.generation = f.generation := beq_iff_eq.mp heq
      have hent : entry = { cost := old, generation := f.generation } := by
        cases entry; dsimp at h hgen; rw [h, hgen]
      have hg' : s.frames[f.index]? = some { cost := old, generation := f.generation } := by
        rw [hg, hent]
      have hlt : f.index < s.frames.length := by
        cases Nat.lt_or_ge f.index s.frames.length with
        | inl h1 => exact h1
        | inr h2 => rw [List.getElem?_eq_none h2] at hg'; cases hg'
      exact And.intro hlt (And.intro (congrArg some hent) (List.mem_of_getElem? hg')) }
    { simp [heq] at h }

private theorem openedSinceAux_le (fs : List FrameEntry) (g k : Nat) :
    FullState.openedSinceAux fs g k <= k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    unfold FullState.openedSinceAux
    cases fs[j]? with
    | none => exact Nat.le_trans ih (Nat.le_succ j)
    | some e =>
      by_cases h : e.generation < g
      { simp [h] }
      { simp only [h, ite_false]; exact Nat.le_trans ih (Nat.le_succ j) }

private theorem openedSinceAux_eq_succ (fs : List FrameEntry) (g k j : Nat)
    (h : FullState.openedSinceAux fs g k = j + 1) :
    exists e, fs[j]? = some e /\ e.generation < g := by
  induction k with
  | zero => simp [FullState.openedSinceAux] at h
  | succ m ih =>
    unfold FullState.openedSinceAux at h
    cases hg : fs[m]? with
    | none => rw [hg] at h; exact ih h
    | some e =>
      rw [hg] at h
      by_cases hlt : e.generation < g
      { simp only [hlt, ite_true, Nat.add_right_cancel_iff] at h
        rw [<- h]; exact Exists.intro e (And.intro hg hlt) }
      { simp only [hlt, ite_false] at h; exact ih h }

private theorem openedSince_idempotent (fs : List FrameEntry) (count g : Nat) :
    FullState.openedSince (fs.take (FullState.openedSince fs count g)) count g =
      FullState.openedSince fs count g := by
  unfold FullState.openedSince
  have hle := openedSinceAux_le fs g (min count fs.length)
  rw [List.length_take_of_le (Nat.le_trans hle (Nat.min_le_right _ _)),
    Nat.min_eq_right (Nat.le_trans hle (Nat.min_le_left _ _))]
  cases hr : FullState.openedSinceAux fs g (min count fs.length) with
  | zero => rfl
  | succ j =>
    cases openedSinceAux_eq_succ fs g (min count fs.length) j hr with
    | intro e he =>
      have htake : (fs.take (j + 1))[j]? = some e := by
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self j), he.1]
      unfold FullState.openedSinceAux; simp [htake, he.2]

private theorem takeWhile_props {A : Type} (p : A -> Bool) (l : List A) :
    (l.takeWhile p).length <= l.length /\
    l.take (l.takeWhile p).length = l.takeWhile p /\
    (forall x, List.Mem x (l.takeWhile p) -> p x = true) /\
    (forall hlt : (l.takeWhile p).length < l.length, p l[(l.takeWhile p).length] = false) := by
  induction l with
  | nil =>
    exact And.intro (Nat.le_refl 0)
      (And.intro rfl (And.intro (fun _ h => by cases h) (fun h => by cases h)))
  | cons hd tl ih =>
    cases hp : p hd with
    | false =>
      simp [List.takeWhile, hp]; exact fun _ h => by cases h
    | true =>
      simp only [List.takeWhile, hp, List.length_cons, List.take_succ_cons]
      refine And.intro (Nat.succ_le_succ ih.1) (And.intro (congrArg (List.cons hd) ih.2.1)
        (And.intro ?_ (fun hlt => by
          simp only [List.getElem_cons_succ]
          exact ih.2.2.2 (Nat.lt_of_succ_lt_succ hlt))))
      intro x hx
      cases hx with
      | head => exact hp
      | tail _ htl => exact ih.2.2.1 x htl

private theorem openedSinceAux_eq_takeWhile_length (fs : List FrameEntry) (g k : Nat)
    (hp : (fs.map FrameEntry.generation).Pairwise (fun a b => a < b))
    (hlo : (fs.takeWhile (fun e => decide (e.generation < g))).length <= k)
    (hhi : k <= fs.length) :
    FullState.openedSinceAux fs g k =
      (fs.takeWhile (fun e => decide (e.generation < g))).length := by
  have htw := takeWhile_props (fun e : FrameEntry => decide (e.generation < g)) fs
  induction k with
  | zero => unfold FullState.openedSinceAux; omega
  | succ j ih =>
    have hjl : j < fs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hhi
    unfold FullState.openedSinceAux
    cases Nat.eq_or_lt_of_le hlo with
    | inl heq =>
      have hjtw : j < (fs.takeWhile (fun e => decide (e.generation < g))).length := by omega
      have hget : (fs.takeWhile (fun e => decide (e.generation < g)))[j]? = fs[j]? := by
        rw [<- htw.2.1, List.getElem?_take_of_lt hjtw]
      have hx : fs[j]? = some fs[j] := List.getElem?_eq_getElem hjl
      rw [hx] at hget
      have hlt : fs[j].generation < g :=
        of_decide_eq_true (htw.2.2.1 fs[j] (List.mem_of_getElem? hget))
      rw [hx]; simp only [hlt, ite_true]; exact heq.symm
    | inr hlt =>
      have htwj : (fs.takeWhile (fun e => decide (e.generation < g))).length <= j := by omega
      have htwl : (fs.takeWhile (fun e => decide (e.generation < g))).length < fs.length :=
        Nat.lt_of_le_of_lt htwj hjl
      have hbd := htw.2.2.2 htwl
      simp only [decide_eq_false_iff_not] at hbd
      have hle_gen : fs[(fs.takeWhile (fun e => decide (e.generation < g))).length].generation <=
          fs[j].generation := by
        cases Nat.eq_or_lt_of_le htwj with
        | inl h => simp only [h]; exact Nat.le_refl _
        | inr h =>
          have hlt' := List.pairwise_iff_getElem.mp hp
            (fs.takeWhile (fun e => decide (e.generation < g))).length j
            (by simp [htwl]) (by simp [hjl]) h
          simp only [List.getElem_map] at hlt'; exact Nat.le_of_lt hlt'
      have hnotlt : Not (fs[j].generation < g) := by omega
      rw [List.getElem?_eq_getElem hjl]; simp only [hnotlt, ite_false]
      exact ih htwj (Nat.le_of_lt hjl)

private theorem takeWhile_append_split (a b : List FrameEntry) (g : Nat)
    (ha : forall e, List.Mem e a -> e.generation < g)
    (hb : forall e, List.Mem e b -> g <= e.generation) :
    (a ++ b).takeWhile (fun e => decide (e.generation < g)) = a := by
  induction a with
  | nil =>
    cases b with
    | nil => rfl
    | cons hd tl =>
      have hge : g <= hd.generation := hb hd (List.Mem.head tl)
      have hnf : decide (hd.generation < g) = false := by simp; omega
      simp [hnf]
  | cons hd tl ih =>
    have ht : decide (hd.generation < g) = true := decide_eq_true (ha hd (List.Mem.head tl))
    simp only [List.cons_append, List.takeWhile, ht]
    exact congrArg (List.cons hd) (ih (fun e he => ha e (List.Mem.tail hd he)))

private theorem restore_valid_consistent (s : FullState) (m : Mark)
    (hv : s.Valid) (hmc : s.MarkConsistent m) :
    (s.restore m).frames = s.frames.takeWhile (fun e => decide (e.generation < m.generation)) /\
    (forall e, List.Mem e (s.restore m).frames -> e.generation < m.generation) /\
    (forall f : Frame, m.generation <= f.generation -> (s.restore m).frameCost f = none) /\
    (s.restore m).core.framesTotal = framesSum (s.restore m).frames := by
  have htw := takeWhile_props (fun e : FrameEntry => decide (e.generation < m.generation)) s.frames
  have hidx : FullState.openedSince s.frames m.frames m.generation =
      (s.frames.takeWhile (fun e => decide (e.generation < m.generation))).length :=
    openedSinceAux_eq_takeWhile_length s.frames m.generation (min m.frames s.frames.length)
      hv.2.2.2.1 (Nat.le_min.mpr (And.intro hmc htw.1)) (Nat.min_le_right _ _)
  have hframes : (s.restore m).frames =
      s.frames.takeWhile (fun e => decide (e.generation < m.generation)) := by
    unfold FullState.restore; dsimp only; rw [hidx]; exact htw.2.1
  have hmem : forall e, List.Mem e (s.restore m).frames -> e.generation < m.generation := by
    intro e he; rw [hframes] at he; exact of_decide_eq_true (htw.2.2.1 e he)
  refine And.intro hframes (And.intro hmem (And.intro ?_ ?_))
  { intro f hge; unfold FullState.frameCost
    cases hg : (s.restore m).frames[f.index]? with
    | none => rfl
    | some entry =>
      have hlt := hmem entry (List.mem_of_getElem? hg)
      simp [beq_false_of_ne (by omega : Not (entry.generation = f.generation))] }
  { unfold FullState.restore; dsimp only; rw [hv.2.1]
    exact withoutFrames_framesSum s.frames (FullState.openedSince s.frames m.frames m.generation) }

private theorem lift_valid (s : FullState) (c' : CoreState) (hv : s.Valid)
    (hcv : c'.Valid) (hft : c'.framesTotal = s.core.framesTotal)
    (hw : s.core.work <= c'.work) (hl : c'.limits = s.core.limits) :
    ({ s with core := c' }).Valid :=
  And.intro hcv (And.intro (by rw [hft]; exact hv.2.1)
    (And.intro (Nat.le_trans hv.2.2.1 hw) (And.intro hv.2.2.2.1
      (And.intro hv.2.2.2.2.1 (by rw [hl]; exact hv.2.2.2.2.2)))))

private theorem take_valid (s : FullState) (k : Nat) (temps' : Storage) (hv : s.Valid)
    (htn : temps'.nodes <= s.core.temporaries.nodes)
    (htb : temps'.bytes <= s.core.temporaries.bytes) :
    ({ s with
      core := { s.core with
        framesTotal := FullState.withoutFrames s.frames k s.core.framesTotal
        temporaries := temps' }
      frames := s.frames.take k }).Valid := by
  have hwf : FullState.withoutFrames s.frames k s.core.framesTotal = framesSum (s.frames.take k) := by
    rw [hv.2.1]; exact withoutFrames_framesSum s.frames k
  have hle := frameSum_take_le s.frames k
  have hftn : (framesSum (s.frames.take k)).nodes <= s.core.framesTotal.nodes := by
    rw [hv.2.1]; exact hle.1
  have hftb : (framesSum (s.frames.take k)).bytes <= s.core.framesTotal.bytes := by
    rw [hv.2.1]; exact hle.2
  have hcv : ({ s.core with
      framesTotal := FullState.withoutFrames s.frames k s.core.framesTotal
      temporaries := temps' }).Valid := by
    rw [hwf]; have h1 := hv.1.2.2.2.2.1; have h2 := hv.1.2.2.2.2.2
    dsimp only [framesSum] at hftn hftb
    exact And.intro hv.1.1 (And.intro hv.1.2.1 (And.intro hv.1.2.2.1
      (And.intro hv.1.2.2.2.1 (And.intro (by dsimp [framesSum]; omega)
        (by dsimp [framesSum]; omega)))))
  have hpw : ((s.frames.take k).map FrameEntry.generation).Pairwise (fun a b => a < b) := by
    rw [List.map_take]; exact hv.2.2.2.1.sublist (List.take_sublist _ _)
  exact And.intro hcv (And.intro hwf (And.intro hv.2.2.1 (And.intro hpw
    (And.intro (fun e he => hv.2.2.2.2.1 e (List.mem_of_mem_take (l := s.frames) he))
      (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) hv.2.2.2.2.2)))))

/-! ## Registered theorems -/

/-- Proves `FrameEnterAndLimits`. -/
public theorem frameEnterAndLimits : FrameEnterAndLimits := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  { intro s o hc; simp [FullState.enterFrame, hc] }
  { intro s o err s' h
    cases charge_one_split s o with
    | inl hf =>
      cases hf with | intro e he => cases he with | intro c' hc =>
        rw [hc.2.1] at h; simp only [Prod.mk.injEq, Except.error.injEq] at h
        rw [<- h.1, <- h.2]
        exact And.intro hc.2.2.2.1 (And.intro rfl (And.intro rfl hc.2.2.2.2.2.2.1))
    | inr hok =>
      have pf := poll_fields s.core 1 o.firstReading
      unfold FullState.enterFrame at h
      simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, pf.1] at h
      by_cases hge : s.frames.length >= s.core.limits.maxFrames
      { simp only [hge, ite_true, Prod.mk.injEq, Except.error.injEq] at h
        rw [<- h.1, <- h.2]
        exact And.intro pf.2.1 (And.intro rfl (And.intro rfl
          (by simp [fieldExceeded, Failure.ScopeValid]))) }
      { simp [hge] at h } }
  { intro s o
    cases charge_one_split s o with
    | inl hf =>
      cases hf with | intro e he => cases he with | intro c' hc =>
        simp [hc.1, hc.2.1, Except.isOk, Except.toBool]
    | inr hok =>
      have pf := poll_fields s.core 1 o.firstReading
      unfold FullState.enterFrame
      simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, hok.2.2.2.1, pf.1]
      by_cases hge : s.frames.length >= s.core.limits.maxFrames
      { simp [hge, Except.isOk, Except.toBool] }
      { simp [hge, Except.isOk, Except.toBool]; omega } }
  { intro s o hchg hge
    cases charge_one_split s o with
    | inl hf =>
      cases hf with | intro e he => cases he with | intro c' hc => rw [hc.1] at hchg; cases hchg
    | inr hok =>
      have pf := poll_fields s.core 1 o.firstReading
      unfold FullState.enterFrame
      simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, pf.1]
      have hge' : s.frames.length >= s.core.limits.maxFrames := hge
      simp only [hge', ite_true] }
  { intro s o f s' h
    cases charge_one_split s o with
    | inl hf =>
      cases hf with | intro e he => cases he with | intro c' hc => rw [hc.2.1] at h; cases h
    | inr hok =>
      have pf := poll_fields s.core 1 o.firstReading
      unfold FullState.enterFrame at h
      simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, pf.1] at h
      by_cases hge : s.frames.length >= s.core.limits.maxFrames
      { simp [hge] at h }
      { simp only [hge, ite_false, Prod.mk.injEq, Except.ok.injEq] at h
        rw [<- h.1, <- h.2]
        refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl
          (And.intro (by simp [FullState.openFrames]) (And.intro ?_ ?_))))))
        { intro hv; exact Nat.min_eq_left (by have := hv.2.2.1; have := hok.2.2.2.2.1; omega) }
        { simp only [FullState.openFrames, List.length_append, List.length_singleton]; omega }
        { unfold FullState.frameCost; simp } } }

/-- Proves `FrameCostAndStaleTokens`. -/
public theorem frameCostAndStaleTokens : FrameCostAndStaleTokens := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  { intro s f cost o hc; simp [FullState.setFrameCost, hc] }
  { intro s f cost o err s' h
    cases charge_one_split s o with
    | inl hf =>
      cases hf with | intro e he => cases he with | intro c' hc =>
        rw [hc.2.2.1 f cost] at h; simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [<- h.1, <- h.2]
        exact And.intro hc.2.2.2.1 (And.intro rfl (And.intro hc.2.2.2.2.1 hc.2.2.2.2.2.2.1))
    | inr hok =>
      have pf := poll_fields s.core 1 o.firstReading
      unfold FullState.setFrameCost at h
      simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1] at h
      cases hfc : s.frameCost f with
      | none => simp [hfc] at h
      | some old =>
        rw [hfc] at h
        cases had : CoreState.admit (CoreState.poll s.core 1 o.firstReading)
            ((CoreState.poll s.core 1 o.firstReading).framesTotal.satSub old) cost .frame with
        | ok _ => simp [had] at h
        | error e =>
          simp only [had, Prod.mk.injEq, Option.some.injEq] at h
          rw [<- h.1, <- h.2]
          exact And.intro pf.2.1 (And.intro rfl (And.intro pf.2.2.2.2.1
            (admit_error_scopeValid _ _ _ _ e had))) }
  { intro s f cost o hchg hfc
    cases charge_one_split s o with
    | inl hf =>
      cases hf with | intro e he => cases he with | intro c' hc => rw [hc.1] at hchg; cases hchg
    | inr hok =>
      unfold FullState.setFrameCost
      simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, hfc, hok.2.2.2.1] }
  { intro s f old cost o hchg hfc
    cases charge_one_split s o with
    | inl hf =>
      cases hf with | intro e he => cases he with | intro c' hc => rw [hc.1] at hchg; cases hchg
    | inr hok =>
      have pf := poll_fields s.core 1 o.firstReading
      have had_eq : CoreState.admit (CoreState.poll s.core 1 o.firstReading)
          ((CoreState.poll s.core 1 o.firstReading).framesTotal.satSub old) cost .frame =
          CoreState.admit s.core (s.core.framesTotal.satSub old) cost .frame := by
        rw [pf.2.2.2.2.1, admit_poll]
      refine And.intro ?_ (And.intro ?_ ?_)
      { unfold FullState.setFrameCost
        simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, hfc, had_eq]
        cases CoreState.admit s.core (s.core.framesTotal.satSub old) cost .frame <;>
          simp [Except.isOk, Except.toBool] }
      { intro err herr
        unfold FullState.setFrameCost
        simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, hfc, had_eq, herr] }
      { intro s' hset
        unfold FullState.setFrameCost at hset
        simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, hfc, had_eq] at hset
        cases had : CoreState.admit s.core (s.core.framesTotal.satSub old) cost .frame with
        | error _ => simp [had] at hset
        | ok total =>
          simp only [had, Prod.mk.injEq] at hset
          have hspec := admit_ok_spec _ _ _ _ _ had
          have hfcs := frameCost_some_spec s f old hfc
          rw [<- hset.2]
          refine And.intro rfl (And.intro ?_ (And.intro List.length_set (And.intro ?_ ?_)))
          { unfold FullState.frameCost; simp [List.getElem?_set_self hfcs.1] }
          { intro j hj
            exact List.getElem?_set_ne (by intro heq; subst heq; simp at hj) }
          { intro hv
            have hfs := frameSum_set s.frames f.index { cost := old, generation := f.generation }
              { cost := cost, generation := f.generation } hfcs.2.1
            simp only [Storage.satSub, pf.2.2.2.2.2, framesSum]
            rw [hspec.1, hspec.2.1, hv.2.1]
            simp only [framesSum, Storage.satSub]
            have h1 := hfs.1; have h2 := hfs.2.1; have h3 := hfs.2.2.1; have h4 := hfs.2.2.2
            dsimp only at h1 h2 h3 h4; congr 1 <;> omega } } }

/-- Proves `FrameLeaveAndTruncation`. -/
public theorem frameLeaveAndTruncation : FrameLeaveAndTruncation := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  { intro s f; unfold FullState.leaveFrame
    cases s.frames[f.index]? with
    | none => simp
    | some entry => by_cases heq : entry.generation == f.generation <;> simp [heq] }
  { intro s f hfc
    unfold FullState.frameCost at hfc; unfold FullState.leaveFrame
    cases hg : s.frames[f.index]? with
    | none => rfl
    | some entry =>
      rw [hg] at hfc
      by_cases heq : entry.generation == f.generation
      { simp [heq] at hfc }
      { simp [heq] } }
  { intro s f old hfc
    have hfcs := frameCost_some_spec s f old hfc
    have hlv : s.leaveFrame f =
        { s with
          core := { s.core with framesTotal := FullState.withoutFrames s.frames f.index s.core.framesTotal }
          frames := s.frames.take f.index } := by
      unfold FullState.leaveFrame; simp [hfcs.2.1]
    rw [hlv]
    refine And.intro rfl (And.intro ?_ ?_)
    { unfold FullState.frameCost
      rw [List.getElem?_eq_none (List.length_take_le f.index s.frames)] }
    { intro hv; rw [hv.2.1]; exact withoutFrames_framesSum s.frames f.index } }
  { intro s f f' old o s2 hv hfc hent
    have hfcs := frameCost_some_spec s f old hfc
    have hlt_gen : f.generation < s.entered :=
      hv.2.2.2.2.1 { cost := old, generation := f.generation } hfcs.2.2
    have hlv_frames : (s.leaveFrame f).frames = s.frames.take f.index := by
      unfold FullState.leaveFrame; simp [hfcs.2.1]
    have hlv_ent : (s.leaveFrame f).entered = s.entered := by
      unfold FullState.leaveFrame; simp [hfcs.2.1]
    have he := frameEnterAndLimits.2.2.2.2 (s.leaveFrame f) o f' s2 hent
    refine And.intro (by rw [he.1, hlv_ent]; exact hlt_gen) ?_
    have hlen : (s.frames.take f.index).length = f.index :=
      List.length_take_of_le (Nat.le_of_lt hfcs.1)
    have hs2f : s2.frames = s.frames.take f.index ++ [{ cost := Storage.zero, generation := s.entered }] := by
      rw [he.2.2.2.2.1, hlv_frames, hlv_ent]
    unfold FullState.frameCost; rw [hs2f]
    have hget : (s.frames.take f.index ++ [{ cost := Storage.zero, generation := s.entered }])[f.index]? =
        some { cost := Storage.zero, generation := s.entered } := by
      rw [<- hlen]; simp
    rw [hget]; simp [beq_false_of_ne (by omega : Not (s.entered = f.generation))] }

/-- Proves `MarkAndRestoreSemantics`. -/
public theorem markAndRestoreSemantics : MarkAndRestoreSemantics := by
  refine And.intro ?_ (And.intro restore_valid_consistent ?_)
  { intro s m
    refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_)))))))
    unfold FullState.restore; dsimp only
    rw [openedSince_idempotent s.frames m.frames m.generation]
    have htake : (s.frames.take (FullState.openedSince s.frames m.frames m.generation)).take
        (FullState.openedSince s.frames m.frames m.generation) =
        s.frames.take (FullState.openedSince s.frames m.frames m.generation) := by
      rw [List.take_take, Nat.min_self]
    have hwf : FullState.withoutFrames
        (s.frames.take (FullState.openedSince s.frames m.frames m.generation))
        (FullState.openedSince s.frames m.frames m.generation)
        (FullState.withoutFrames s.frames (FullState.openedSince s.frames m.frames m.generation)
          s.core.framesTotal) =
        FullState.withoutFrames s.frames (FullState.openedSince s.frames m.frames m.generation)
          s.core.framesTotal := by
      unfold FullState.withoutFrames
      rw [List.drop_eq_nil_of_le (List.length_take_le _ _)]; rfl
    have hlow : Storage.lower (Storage.lower s.core.temporaries m.temporaries) m.temporaries =
        Storage.lower s.core.temporaries m.temporaries := by
      simp [Storage.lower, Nat.min_assoc]
    rw [htake, hwf, hlow] }
  { intro s0 s1 extra hv0 hv1; dsimp only; intro hframes hextra htn htb
    have htw : s1.frames.takeWhile (fun e => decide (e.generation < s0.mark.generation)) = s0.frames := by
      rw [hframes]; exact takeWhile_append_split s0.frames extra s0.mark.generation hv0.2.2.2.2.1 hextra
    have h15b := restore_valid_consistent s1 s0.mark hv1
      (by unfold FullState.MarkConsistent; rw [htw]; exact Nat.le_refl _)
    have hrf : (s1.restore s0.mark).frames = s0.frames := by rw [h15b.1, htw]
    have hrt : (s1.restore s0.mark).core.temporaries = s0.core.temporaries := by
      cases ht0 : s0.core.temporaries with
      | mk n0 b0 =>
        simp only [FullState.mark, ht0] at htn htb
        simp only [FullState.restore, FullState.mark, Storage.lower, ht0]
        rw [Nat.min_eq_right htn, Nat.min_eq_right htb]
    have hrft : (s1.restore s0.mark).core.framesTotal = s0.core.framesTotal := by
      rw [h15b.2.2.2, hrf, hv0.2.1]
    refine And.intro hrf (And.intro (congrArg List.length hrf) (And.intro hrft (And.intro hrt ?_)))
    unfold CoreState.retained; rw [hrft, hrt] }

/-- Proves `FrameInvariantsPreserved`. -/
public theorem frameInvariantsPreserved : FrameInvariantsPreserved := by
  refine And.intro ?_ ?_
  { intro limits hasDeadline hb
    exact And.intro (coreInvariantsPreserved.1 limits hasDeadline hb)
      (And.intro rfl (And.intro (Nat.zero_le _)
        (And.intro List.Pairwise.nil (And.intro (fun _ h => by cases h) (Nat.zero_le _))))) }
  { intro s amount o cost r f m hv
    have hcv := coreInvariantsPreserved.2 s.core amount o cost r hv.1
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
    { exact lift_valid s _ hv hcv.1 rfl (Nat.le_refl _) rfl }
    { exact lift_valid s _ hv hcv.2.1 rfl (Nat.le_refl _) rfl }
    { have hcf := charge_fields s.core amount o
      exact lift_valid s _ hv hcv.2.2.1 hcf.2.1 hcf.2.2 hcf.1 }
    { have hof := outputAccounting.2.2.2 s.core amount o
      have how : s.core.work <= (CoreState.chargeOutput s.core amount o).2.work := by
        cases outputAccounting.1 s.core amount o with
        | inl h => rw [h.2.2.1]; exact Nat.le_add_right _ _
        | inr h => cases h with | intro _ hf => rw [hf.2.2]; exact Nat.le_refl _
      exact lift_valid s _ hv hcv.2.2.2.1 hof.2.1 how hof.1 }
    { have hrf := reserve_fields s.core cost
      exact lift_valid s _ hv hcv.2.2.2.2.1 hrf.2.1 (by rw [hrf.2.2]; exact Nat.le_refl _) hrf.1 }
    { exact lift_valid s _ hv hcv.2.2.2.2.2 rfl (Nat.le_refl _) rfl }
    { cases charge_one_split s o with
      | inl hf =>
        cases hf with | intro e he => cases he with | intro c' hc =>
          rw [hc.2.1]
          exact lift_valid s c' hv (hc.2.2.2.2.2.2.2 hv.1) hc.2.2.2.2.1
            (by rw [hc.2.2.2.1]; exact Nat.le_refl _) hc.2.2.2.2.2.1
      | inr hok =>
        have hpv := poll_valid s.core 1 o.firstReading hv.1
        have pf := poll_fields s.core 1 o.firstReading
        unfold FullState.enterFrame
        simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1, pf.1]
        by_cases hge : s.frames.length >= s.core.limits.maxFrames
        { simp only [hge, ite_true]
          exact lift_valid s _ hv hpv pf.2.2.2.2.1 (by rw [pf.2.1]; exact Nat.le_refl _) pf.1 }
        { simp only [hge, ite_false]
          have hcore_v : ({ CoreState.poll s.core 1 o.firstReading with
              limits := s.core.limits, work := s.core.work + 1 }).Valid :=
            And.intro hv.1.1 (And.intro hok.2.2.2.2.2
              (And.intro (by rw [pf.2.2.1]; exact hv.1.2.2.1) (And.intro hpv.2.2.2.1
                (And.intro (by rw [pf.2.2.2.2.1, pf.2.2.2.2.2]; exact hv.1.2.2.2.2.1)
                  (by rw [pf.2.2.2.2.1, pf.2.2.2.2.2]; exact hv.1.2.2.2.2.2)))))
          have hsum : (CoreState.poll s.core 1 o.firstReading).framesTotal =
              framesSum (s.frames ++ [{ cost := Storage.zero, generation := s.entered }]) := by
            rw [pf.2.2.2.2.1, hv.2.1]; simp [framesSum, frameNodes, frameBytes, Storage.zero]
          have hpw : ((s.frames ++ [({ cost := Storage.zero, generation := s.entered } : FrameEntry)]).map
              FrameEntry.generation).Pairwise (fun a b => a < b) := by
            rw [List.map_append, List.pairwise_append]
            refine And.intro hv.2.2.2.1 (And.intro (List.pairwise_singleton _ _) ?_)
            intro a ha b hb
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            rw [hb]; rw [List.mem_map] at ha
            cases ha with | intro e he => rw [<- he.2]; exact hv.2.2.2.2.1 e he.1
          have hall : forall e, List.Mem e (s.frames ++ [{ cost := Storage.zero, generation := s.entered }]) ->
              e.generation < min (s.entered + 1) counterMax := by
            rw [Nat.min_eq_left (by have := hv.2.2.1; have := hok.2.2.2.2.1; omega)]
            intro e he
            cases List.mem_append.mp he with
            | inl h1 => have := hv.2.2.2.2.1 e h1; omega
            | inr h2 => rw [List.mem_singleton.mp h2]; exact Nat.lt_succ_self _
          exact And.intro hcore_v (And.intro hsum
            (And.intro (Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_right hv.2.2.1 1))
              (And.intro hpw (And.intro hall (by simp; omega))))) } }
    { cases charge_one_split s o with
      | inl hf =>
        cases hf with | intro e he => cases he with | intro c' hc =>
          rw [hc.2.2.1 f cost]
          exact lift_valid s c' hv (hc.2.2.2.2.2.2.2 hv.1) hc.2.2.2.2.1
            (by rw [hc.2.2.2.1]; exact Nat.le_refl _) hc.2.2.2.2.2.1
      | inr hok =>
        have hpv := poll_valid s.core 1 o.firstReading hv.1
        have pf := poll_fields s.core 1 o.firstReading
        unfold FullState.setFrameCost
        simp only [hok.1, hok.2.1, Bool.false_eq_true, ite_false, hok.2.2.1]
        cases hfc : s.frameCost f with
        | none =>
          dsimp only
          have hcore_v : ({ CoreState.poll s.core 1 o.firstReading with work := s.core.work + 1 }).Valid :=
            And.intro hpv.1 (And.intro (by rw [pf.1]; exact hok.2.2.2.2.2)
              (And.intro hpv.2.2.1 (And.intro hpv.2.2.2.1 (And.intro hpv.2.2.2.2.1 hpv.2.2.2.2.2))))
          exact lift_valid s _ hv hcore_v pf.2.2.2.2.1 (Nat.le_add_right _ _) pf.1
        | some old =>
          dsimp only
          cases had : CoreState.admit (CoreState.poll s.core 1 o.firstReading)
              ((CoreState.poll s.core 1 o.firstReading).framesTotal.satSub old) cost .frame with
          | error _ =>
            dsimp only
            exact lift_valid s _ hv hpv pf.2.2.2.2.1 (by rw [pf.2.1]; exact Nat.le_refl _) pf.1
          | ok total =>
            dsimp only
            have had_s := admit_ok_spec _ _ _ _ _ had
            have hfcs := frameCost_some_spec s f old hfc
            have hcore_v : ({ CoreState.poll s.core 1 o.firstReading with
                work := s.core.work + 1
                framesTotal := total.satSub (CoreState.poll s.core 1 o.firstReading).temporaries }).Valid :=
              And.intro hpv.1 (And.intro (by rw [pf.1]; exact hok.2.2.2.2.2)
                (And.intro hpv.2.2.1 (And.intro hpv.2.2.2.1
                  (And.intro (by dsimp [Storage.satSub]; omega) (by dsimp [Storage.satSub]; omega)))))
            have hsum : total.satSub (CoreState.poll s.core 1 o.firstReading).temporaries =
                framesSum (s.frames.set f.index { cost := cost, generation := f.generation }) := by
              have hfs := frameSum_set s.frames f.index { cost := old, generation := f.generation }
                { cost := cost, generation := f.generation } hfcs.2.1
              simp only [Storage.satSub, framesSum]
              rw [had_s.1, had_s.2.1, pf.2.2.2.2.1, hv.2.1]
              simp only [framesSum, Storage.satSub]
              have h1 := hfs.1; have h2 := hfs.2.1; have h3 := hfs.2.2.1; have h4 := hfs.2.2.2
              dsimp only at h1 h2 h3 h4; congr 1 <;> omega
            have hmg := map_gen_set s.frames f.index { cost := old, generation := f.generation } cost hfcs.2.1
            have hall : forall e, List.Mem e (s.frames.set f.index { cost := cost, generation := f.generation }) ->
                e.generation < s.entered := by
              intro e he
              have hgen_mem : List.Mem e.generation ((s.frames.set f.index
                  { cost := cost, generation := f.generation }).map FrameEntry.generation) :=
                List.mem_map_of_mem he
              rw [hmg] at hgen_mem
              cases List.mem_map.mp hgen_mem with | intro e0 he0 => rw [<- he0.2]; exact hv.2.2.2.2.1 e0 he0.1
            exact And.intro hcore_v (And.intro hsum
              (And.intro (by dsimp only; have := hv.2.2.1; omega)
                (And.intro (by rw [hmg]; exact hv.2.2.2.1)
                  (And.intro hall (by dsimp only; rw [List.length_set, pf.1]; exact hv.2.2.2.2.2))))) }
    { unfold FullState.leaveFrame
      cases s.frames[f.index]? with
      | none => exact hv
      | some entry =>
        by_cases heq : entry.generation == f.generation
        { simp only [heq, ite_true]
          exact take_valid s f.index s.core.temporaries hv (Nat.le_refl _) (Nat.le_refl _) }
        { simp [heq, hv] } }
    { unfold FullState.restore; dsimp only
      exact take_valid s _ (Storage.lower s.core.temporaries m.temporaries) hv
        (Nat.min_le_left _ _) (Nat.min_le_left _ _) } }

end Kalyx.Proofs.Context.Frames
