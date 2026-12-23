module

public import Kalyx.Statements.Binary64.Interval
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.EndpointReadings
import Kalyx.Proofs.Binary64.ExtendedIntervals
import Kalyx.Proofs.Binary64.ExtendedReals
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Interval
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: proofs for stored intervals

Proves `IntervalRepresentation`, `IntervalInclusion` and `IntervalEndpoints` of
`Kalyx.Statements.Binary64.Interval`. Each operation on patterns is read as the
operation on extended endpoints with the directed roundings of binary64
(`IntervalEndpoints`), and a sum also in the one-step corner, as an interval
around the exact endpoints. Inclusion then is that of the exact operations, and a
result satisfies the representation invariant because it encloses a real.
-/

namespace Kalyx.Proofs.Binary64.IntervalBits

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.EndpointReadings
open Kalyx.Proofs.Binary64.ExtendedIntervals
open Kalyx.Proofs.Binary64.ExtendedReals
open Kalyx.Proofs.Binary64.Format

/-! ## The representation -/

private theorem endpoints_denote {l u : BitVec 64} {X : XInterval}
    (h : (IntervalBits.mk l u).Denotes X) : (intervalEndpoints l u).Denotes X := by
  unfold IntervalBits.Denotes intervalEndpoints
  rw [positiveZeroBits_reading, positiveZeroBits_reading]
  exact h

private theorem denotes_unique {I : IntervalBits} {X Y : XInterval} (hX : I.Denotes X)
    (hY : I.Denotes Y) : X = Y := by
  have h1 := Option.some.inj (hX.1.symm.trans hY.1)
  have h2 := Option.some.inj (hX.2.symm.trans hY.2)
  cases X
  cases Y
  simp_all

private theorem contains_iff {I : IntervalBits} {X : XInterval} (h : I.Denotes X) (x : Real) :
    I.Contains x <-> X.Contains x := by
  refine Iff.intro (fun hc => ?_) (fun hc => Exists.intro X (And.intro h hc))
  match hc with
  | Exists.intro Y hY => rw [denotes_unique h hY.1]; exact hY.2

private theorem isValid_iff (I : IntervalBits) :
    I.isValid = true <-> (exists X : XInterval, I.Denotes X /\ X.Valid) /\
      Ne I.lower (zeroBits true) /\ Ne I.upper (zeroBits true) := by
  unfold IntervalBits.isValid
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, not_nan_iff]
  constructor
  . intro h
    match h.1.1.1.1.1 with
    | And.intro (Exists.intro u hu) (Exists.intro v hv) =>
      have h1 := h.1.1.1.1.2
      have h2 := h.1.1.1.2
      have h3 := h.1.1.2
      rw [lessBits_eq hv hu, decide_eq_false_iff_not, not_lt] at h1
      rw [Ne, eq_infBits_iff hu] at h2
      rw [Ne, eq_infBits_iff hv] at h3
      exact And.intro (Exists.intro (XInterval.mk u v) (And.intro (And.intro hu hv)
        (And.intro h1 (And.intro h2 h3)))) (And.intro h.1.2 h.2)
  . intro h
    match h.1 with
    | Exists.intro X hX =>
      refine And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
        (Exists.intro _ hX.1.1) (Exists.intro _ hX.1.2)) ?_) ?_) ?_) h.2.1) h.2.2
      . rw [lessBits_eq hX.1.2 hX.1.1, decide_eq_false_iff_not, not_lt]
        exact hX.2.1
      . rw [Ne, eq_infBits_iff hX.1.1]
        exact hX.2.2.1
      . rw [Ne, eq_infBits_iff hX.1.2]
        exact hX.2.2.2

/-- Normalized endpoints that enclose a real satisfy the invariant. -/
private theorem endpoints_valid {l u : BitVec 64} {X : XInterval} {x : Real}
    (h : (intervalEndpoints l u).Denotes X) (hx : X.Contains x) :
    (intervalEndpoints l u).isValid = true :=
  (isValid_iff _).2 (And.intro (Exists.intro X (And.intro h ((valid_iff X).2 (Exists.intro x hx))))
    (And.intro (positiveZeroBits_ne l) (positiveZeroBits_ne u)))

/-- An infinite pattern with a given sign bit, in the readings. -/
private theorem infinite_sign {a : BitVec 64} {u : EReal} (ha : (ofBits a).toEReal = some u) :
    (isInfiniteBits a && !signBit a) = (open Classical in decide (u = Top.top)) /\
      (isInfiniteBits a && signBit a) = (open Classical in decide (u = Bot.bot)) := by
  have h : forall s : Bool, u = (if s then (Bot.bot : EReal) else Top.top) ->
      isInfiniteBits a = true /\ signBit a = s := by
    intro s hs
    rw [(eq_infBits_iff ha s).2 hs]
    cases s <;> decide
  rw [isInfiniteBits_eq ha]
  by_cases h1 : u = Top.top
  . have h2 := h false h1
    simp [h1, h2.2]
  . by_cases h2 : u = Bot.bot
    . have h3 := h true h2
      simp [h2, h3.2]
    . simp [h1, h2]

/-- The four branches of the constructor, in the readings of the two patterns. -/
private theorem newInterval_eq {l u : BitVec 64} {x y : EReal} (hl : (ofBits l).toEReal = some x)
    (hu : (ofBits u).toEReal = some y) :
    newInterval l u = (open Classical in
      if y < x then .error .invalidInterval
      else if x = Top.top \/ y = Bot.bot then .error .outsideDomain
      else .ok (intervalEndpoints l u)) := by
  unfold newInterval
  rw [(not_nan_iff l).2 (Exists.intro x hl), (not_nan_iff u).2 (Exists.intro y hu),
    lessBits_eq hu hl, (infinite_sign hl).1, (infinite_sign hu).2]
  simp

private theorem newInterval_nan {l u : BitVec 64} (h : ofBits l = .nan \/ ofBits u = .nan) :
    newInterval l u = .error .outsideDomain := by
  unfold newInterval
  rcases h with h | h <;> simp [(isNanBits_iff _).2 h]

private theorem newInterval_outcomes (l u : BitVec 64) :
    (newInterval l u = .error .outsideDomain <->
      ofBits l = .nan \/ ofBits u = .nan \/
      ((ofBits l).le (ofBits u) /\ (ofBits l = .inf false \/ ofBits u = .inf true))) /\
    (newInterval l u = .error .invalidInterval <-> (ofBits u).lt (ofBits l)) /\
    Ne (newInterval l u) (.error .divisionByZero) /\
    ((ofBits l).le (ofBits u) -> Ne (ofBits l) (.inf false) -> Ne (ofBits u) (.inf true) ->
      newInterval l u = .ok (intervalEndpoints l u)) := by
  by_cases h : ofBits l = .nan \/ ofBits u = .nan
  . rw [newInterval_nan h]
    rcases h with h | h <;> simp [h, Fp.lt, Fp.le, Fp.toEReal]
  . have h1 := not_or.1 h
    match Option.isSome_iff_exists.1 (toEReal_isSome h1.1),
      Option.isSome_iff_exists.1 (toEReal_isSome h1.2) with
    | Exists.intro x hl, Exists.intro y hu =>
      have hinf : forall (a : BitVec 64) (w : EReal) (s : Bool), (ofBits a).toEReal = some w ->
          (ofBits a = .inf s <-> w = if s then (Bot.bot : EReal) else Top.top) := by
        intro a w s ha
        rw [<- eq_infBits_iff ha]
        have h2 : ofBits (infBits s) = .inf s := (ofBits_inf_iff _ s).2 (by cases s <;> decide)
        refine Iff.intro (fun h3 => ofBits_injective_of_ne_nan (h3.trans h2.symm) (by simp [h2]))
          fun h3 => by rw [h3, h2]
      have hle : (ofBits l).le (ofBits u) <-> x <= y := by simp [Fp.le, hl, hu]
      have hlt : (ofBits u).lt (ofBits l) <-> y < x := by simp [Fp.lt, hl, hu]
      have hx : ofBits l = .inf false <-> x = Top.top := hinf l x false hl
      have hy : ofBits u = .inf true <-> y = Bot.bot := hinf u y true hu
      rw [newInterval_eq hl hu, hle, hlt, Ne, Ne, Ne, hx, hy]
      by_cases h2 : y < x
      . simp [h2, h1.1, h1.2]
      . by_cases h3 : x = Top.top \/ y = Bot.bot
        . simp only [h2, h3, ite_true, ite_false]
          exact And.intro (by simp [not_lt.1 h2]) (And.intro (by simp) (And.intro (by simp)
            fun _ h4 h5 => absurd h3 (not_or.2 (And.intro h4 h5))))
        . simp [h2, h3, h1.1, h1.2]

private theorem newInterval_ok {l u : BitVec 64} {I : IntervalBits} (h : newInterval l u = .ok I) :
    I.isValid = true /\ (forall x : Real, I.Contains x <-> (IntervalBits.mk l u).Contains x) := by
  by_cases h1 : ofBits l = .nan \/ ofBits u = .nan
  . rw [newInterval_nan h1] at h
    simp at h
  . match Option.isSome_iff_exists.1 (toEReal_isSome (not_or.1 h1).1),
      Option.isSome_iff_exists.1 (toEReal_isSome (not_or.1 h1).2) with
    | Exists.intro x hl, Exists.intro y hu =>
      rw [newInterval_eq hl hu] at h
      split_ifs at h with h2 h3
      cases h
      have h4 : (IntervalBits.mk l u).Denotes (XInterval.mk x y) := And.intro hl hu
      have h5 : (XInterval.mk x y).Valid :=
        And.intro (not_lt.1 h2) (And.intro (not_or.1 h3).1 (not_or.1 h3).2)
      match (valid_iff _).1 h5 with
      | Exists.intro r hr =>
        exact And.intro (endpoints_valid (endpoints_denote h4) hr) fun x =>
          (contains_iff (endpoints_denote h4) x).trans (contains_iff h4 x).symm

private theorem newInterval_self {I : IntervalBits} (h : I.isValid = true) :
    newInterval I.lower I.upper = .ok I := by
  have h1 := (isValid_iff I).1 h
  match h1.1 with
  | Exists.intro X hX =>
    rw [newInterval_eq hX.1.1 hX.1.2, ite_eq_right (not_lt.2 hX.2.1), ite_eq_right
      (not_or.2 hX.2.2)]
    simp only [intervalEndpoints, positiveZeroBits_self h1.2.1, positiveZeroBits_self h1.2.2]

/-! ## Operations as those on extended endpoints -/

variable {P : Primitives} {I J : IntervalBits} {X Y : XInterval}

private theorem negate_denotes (h : I.Denotes X) : (intervalNegate I).Denotes X.neg :=
  endpoints_denote (And.intro (negateBits_reading h.2) (negateBits_reading h.1))

private theorem isZero_eq (h : I.Denotes X) : intervalIsZero I = X.isZero := by
  have h0 := zeroBits_reading false
  have heq : forall (a : BitVec 64) (u : EReal), (ofBits a).toEReal = some u ->
      equalBits a (zeroBits false) = (open Classical in decide (u = 0)) := by
    intro a u ha
    rw [Bool.eq_iff_iff, equalBits_iff, decide_eq_true_iff, ha, h0]
    simp [eq_comm]
  unfold intervalIsZero XInterval.isZero
  rw [lessBits_eq h0 h.1, lessBits_eq h.2 h0, heq _ _ h.1, heq _ _ h.2]
  simp

/-- The selection of the lower and the upper result of two products. -/
private theorem min_max_encloses {r s : Prod (BitVec 64) (BitVec 64)} {u v : EReal}
    (hr : Encloses r u) (hs : Encloses s v) :
    (ofBits (minimumBits r.1 s.1)).toEReal =
        some (XInterval.rd binary64 binary64.directed (min u v)) /\
      (ofBits (maximumBits r.2 s.2)).toEReal =
        some (XInterval.ru binary64 binary64.directed (max u v)) := by
  unfold minimumBits maximumBits
  rw [lessBits_eq hr.1 hs.1, lessBits_eq hr.2 hs.2, (rd_mono binary64).map_min,
    (ru_mono binary64).map_max]
  constructor
  . by_cases h : XInterval.rd binary64 binary64.directed u <
        XInterval.rd binary64 binary64.directed v
    . simp [h, hr.1, h.le]
    . simp [h, hs.1, not_lt.1 h]
  . by_cases h : XInterval.ru binary64 binary64.directed u <
        XInterval.ru binary64 binary64.directed v
    . simp [h, hs.2, h.le]
    . simp [h, hr.2, not_lt.1 h]

private theorem mul_denotes (hP : P.Refines) (hI : I.Denotes X) (hJ : J.Denotes Y)
    (hX : X.lo <= X.hi) (hY : Y.lo <= Y.hi) :
    (P.intervalMul I J).Denotes (XInterval.mul binary64 binary64.directed X Y) := by
  have h0 := zeroBits_reading false
  have hac := endpointProduct_encloses hP hI.1 hJ.1
  have had := endpointProduct_encloses hP hI.1 hJ.2
  have hbc := endpointProduct_encloses hP hI.2 hJ.1
  have hbd := endpointProduct_encloses hP hI.2 hJ.2
  have h1 := min_max_encloses had hbc
  have h2 := min_max_encloses hac hbd
  unfold XInterval.mul
  rw [<- mulSelected_eq hX hY]
  unfold Primitives.intervalMul XInterval.mulSelected
  simp only [lessBits_eq hI.1 h0, lessBits_eq h0 hI.2, lessBits_eq hJ.1 h0, lessBits_eq h0 hJ.2,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  split_ifs
  . exact endpoints_denote (And.intro hac.1 hbd.2)
  . exact endpoints_denote (And.intro hbc.1 had.2)
  . exact endpoints_denote (And.intro hbc.1 hbd.2)
  . exact endpoints_denote (And.intro had.1 hbc.2)
  . exact endpoints_denote (And.intro hbd.1 hac.2)
  . exact endpoints_denote (And.intro had.1 hac.2)
  . exact endpoints_denote (And.intro had.1 hbd.2)
  . exact endpoints_denote (And.intro hbc.1 hac.2)
  . exact endpoints_denote (And.intro h1.1 h2.2)

private theorem one_finite : Ne (1 : EReal) Top.top /\ Ne (1 : EReal) Bot.bot :=
  And.intro (EReal.coe_ne_top 1) (EReal.coe_ne_bot 1)

private theorem endpoints_ne_zero (hY : Y.lo <= Y.hi) (h : 0 < Y.lo \/ Y.hi < 0) :
    Ne Y.lo 0 /\ Ne Y.hi 0 := by
  rcases h with h | h
  . exact And.intro h.ne' (h.trans_le hY).ne'
  . exact And.intro (hY.trans_lt h).ne h.ne

private theorem recip_agrees (hP : P.Refines) (hJ : J.Denotes Y) (hY : Y.lo <= Y.hi) :
    (P.intervalRecip J).Agrees IntervalBits.Denotes
      (XInterval.recip binary64 binary64.directed Y) := by
  unfold Primitives.intervalRecip XInterval.recip
  rw [isZero_eq hJ]
  cases hz : Y.isZero with
  | zero => rfl
  | undecided _ => trivial
  | nonzero =>
    have h1 := endpoints_ne_zero hY ((isZero_nonzero_iff Y).1 hz)
    have h3 := directedDiv_encloses hP one_reading hJ.2 h1.2 (Or.inl one_finite)
    have h4 := directedDiv_encloses hP one_reading hJ.1 h1.1 (Or.inl one_finite)
    rw [one_div] at h3 h4
    exact endpoints_denote (And.intro h3.1 h4.2)

/-- The quotient by a divisor above zero, with the endpoints that the signs of the
dividend select. -/
private theorem div_positive_denotes (hP : P.Refines) (hI : I.Denotes X) (hJ : J.Denotes Y)
    (hX : X.Valid) (hY : Y.Valid) (h : 0 < Y.lo) :
    (intervalEndpoints
      (if !lessBits I.lower (zeroBits false) then (P.directedDiv I.lower J.upper).1
        else (P.directedDiv I.lower J.lower).1)
      (if !lessBits (zeroBits false) I.upper then (P.directedDiv I.upper J.upper).2
        else (P.directedDiv I.upper J.lower).2)).Denotes
      (XInterval.outward binary64 binary64.directed (XInterval.divSelectedPositive X Y)) := by
  have h0 := zeroBits_reading false
  have hY0 := endpoints_ne_zero hY.1 (Or.inl h)
  have hlo : (Ne Y.lo Top.top) /\ Ne Y.lo Bot.bot :=
    And.intro hY.2.1 (ne_bot_of_le_ne_bot EReal.zero_ne_bot h.le)
  simp only [lessBits_eq hI.1 h0, lessBits_eq h0 hI.2, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, XInterval.divSelectedPositive]
  refine endpoints_denote (And.intro ?_ ?_)
  . by_cases h1 : 0 <= X.lo
    . have h2 := directedDiv_encloses hP hI.1 hJ.2 hY0.2
        (Or.inl (And.intro hX.2.1 (ne_bot_of_le_ne_bot EReal.zero_ne_bot h1)))
      simp only [h1, ite_true]
      exact h2.1
    . have h2 := directedDiv_encloses hP hI.1 hJ.1 hY0.1 (Or.inr hlo)
      simp only [h1, ite_false]
      exact h2.1
  . by_cases h1 : X.hi <= 0
    . have h2 := directedDiv_encloses hP hI.2 hJ.2 hY0.2
        (Or.inl (And.intro (ne_top_of_le_ne_top EReal.zero_ne_top h1) hX.2.2))
      simp only [h1, ite_true]
      exact h2.2
    . have h2 := directedDiv_encloses hP hI.2 hJ.1 hY0.1 (Or.inr hlo)
      simp only [h1, ite_false]
      exact h2.2

private theorem div_agrees (hP : P.Refines) (hI : I.Denotes X) (hJ : J.Denotes Y) (hX : X.Valid)
    (hY : Y.Valid) :
    (P.intervalDiv I J).Agrees IntervalBits.Denotes
      (XInterval.div binary64 binary64.directed X Y) := by
  unfold Primitives.intervalDiv XInterval.div
  rw [isZero_eq hJ]
  cases hz : Y.isZero with
  | zero => rfl
  | undecided _ => trivial
  | nonzero =>
    have h1 := (isZero_nonzero_iff Y).1 hz
    simp only [IntervalOutcome.Agrees, <- divSelected_eq hX.1 hY.1 h1, XInterval.divSelected,
      lessBits_eq hJ.2 (zeroBits_reading false), decide_eq_true_eq]
    by_cases h2 : Y.hi < 0 <;> simp only [h2, ite_true, ite_false]
    . exact div_positive_denotes hP (negate_denotes hI) (negate_denotes hJ) ((neg_valid X).2 hX)
        ((neg_valid Y).2 hY) (EReal.neg_pos.2 h2)
    . exact div_positive_denotes hP hI hJ hX hY (h1.resolve_right h2)

private theorem sqrt_agrees (hP : P.Refines) (hI : I.Denotes X)
    (h1 : Ne I.lower (zeroBits true)) (h2 : Ne I.upper (zeroBits true)) :
    (P.intervalSqrt I).Agrees IntervalBits.Denotes
      (XInterval.sqrt binary64 binary64.directed X) := by
  have h0 := zeroBits_reading false
  unfold Primitives.intervalSqrt XInterval.sqrt
  simp only [lessBits_eq hI.2 h0, lessBits_eq hI.1 h0, decide_eq_true_eq]
  split_ifs with h3 h4
  . rfl
  . trivial
  . exact endpoints_denote (And.intro (directedSqrt_encloses hP hI.1 (not_lt.1 h4) h1).1
      (directedSqrt_encloses hP hI.2 (not_lt.1 h3) h2).2)

/-- A sum of intervals: it lies around the exact sum of the endpoints, and an
endpoint outside the one-step corner is the directed rounding. -/
private theorem add_reading (hP : P.Refines) (hT : binary64.TwoSumExact) (hI : I.Denotes X)
    (hJ : J.Denotes Y) (hX : X.Valid) (hY : Y.Valid) :
    exists Z : XInterval, (P.intervalAdd I J).Denotes Z /\
      Z.lo <= X.lo + Y.lo /\ X.hi + Y.hi <= Z.hi /\
      (P.sumCorner I.lower J.lower = false ->
        Z.lo = (XInterval.add binary64 binary64.directed X Y).lo) /\
      (P.sumCorner I.upper J.upper = false ->
        Z.hi = (XInterval.add binary64 binary64.directed X Y).hi) := by
  have h1 := directedAdd_reading hP hT hI.1 hJ.1 (Or.inl (And.intro hX.2.1 hY.2.1))
  have h2 := directedAdd_reading hP hT hI.2 hJ.2 (Or.inr (And.intro hX.2.2 hY.2.2))
  match h1.2, h2.2 with
  | Exists.intro s (Exists.intro _ hs), Exists.intro _ (Exists.intro t ht) =>
    refine Exists.intro (XInterval.mk s t) (And.intro
      (endpoints_denote (And.intro hs.1 ht.2.1)) (And.intro hs.2.2.1 (And.intro ht.2.2.2
      (And.intro (fun hc => ?_) (fun hc => ?_)))))
    . exact Option.some.inj (hs.1.symm.trans (h1.1 hc).1)
    . exact Option.some.inj (ht.2.1.symm.trans (h2.1 hc).2)

/-- A difference is the sum with the negated interval. -/
private theorem sub_eq (P : Primitives) (I J : IntervalBits) :
    P.intervalSub I J =
      P.intervalAdd I (IntervalBits.mk (negateBits J.upper) (negateBits J.lower)) := rfl

private theorem negated_denotes (h : J.Denotes Y) :
    (IntervalBits.mk (negateBits J.upper) (negateBits J.lower)).Denotes Y.neg :=
  And.intro (negateBits_reading h.2) (negateBits_reading h.1)

/-! ## The statements -/

/-- What a sum or a difference encloses, with its representation. -/
private theorem add_encloses (hP : P.Refines) (hT : binary64.TwoSumExact) (hI : I.Denotes X)
    (hJ : J.Denotes Y) {x y : Real} (hx : X.Contains x) (hy : Y.Contains y) :
    (P.intervalAdd I J).isValid = true /\ (P.intervalAdd I J).Contains (x + y) := by
  match add_reading hP hT hI hJ ((valid_iff X).2 (Exists.intro x hx))
    ((valid_iff Y).2 (Exists.intro y hy)) with
  | Exists.intro Z hZ =>
    have h1 := add_contains hx hy
    have h2 : Z.Contains (x + y) :=
      And.intro (hZ.2.1.trans h1.1) (h1.2.trans hZ.2.2.1)
    exact And.intro (endpoints_valid hZ.1 h2) ((contains_iff hZ.1 _).2 h2)

/-- What the operations return: endpoints whose zeros are normalized. -/
private def Normalized (K : IntervalBits) : Prop :=
  exists l u : BitVec 64, K = intervalEndpoints l u

private theorem normalized_endpoints (l u : BitVec 64) : Normalized (intervalEndpoints l u) :=
  Exists.intro l (Exists.intro u rfl)

private theorem normalized_ite {c : Prop} [Decidable c] {K L : IntervalBits} (hK : Normalized K)
    (hL : Normalized L) : Normalized (if c then K else L) := by
  split_ifs <;> assumption

/-- Normalized endpoints that read as an interval around `x`. -/
private theorem encloses_of_denotes {K : IntervalBits} {Z : XInterval} {x : Real}
    (hK : Normalized K) (h : K.Denotes Z)
    (hx : Z.Contains x) : K.isValid = true /\ K.Contains x := by
  match hK with
  | Exists.intro l (Exists.intro u hlu) =>
    rw [hlu] at h
    rw [hlu]
    exact And.intro (endpoints_valid h hx) ((contains_iff h x).2 hx)

private theorem agrees_value {o : IntervalOutcome IntervalBits} {o' : IntervalOutcome XInterval}
    {K : IntervalBits} (h : o.Agrees IntervalBits.Denotes o') (hK : o = .value K) :
    exists Z : XInterval, o' = .value Z /\ K.Denotes Z := by
  rw [hK] at h
  cases o' with
  | value Z => exact Exists.intro Z (And.intro rfl h)
  | _ => exact absurd h id

private theorem agrees_fault {o : IntervalOutcome IntervalBits} {o' : IntervalOutcome XInterval}
    {k : ScalarFault} (h : o.Agrees IntervalBits.Denotes o') (hk : o = .fault k) :
    o' = .fault k := by
  rw [hk] at h
  cases o' with
  | fault l => exact congrArg _ (Eq.symm h)
  | _ => exact absurd h id

/-- The operations on patterns return normalized endpoints. -/
private theorem operations_normalized (P : Primitives) (I J : IntervalBits) :
    Normalized (P.intervalMul I J) /\
    (forall K : IntervalBits, P.intervalRecip J = .value K -> Normalized K) /\
    (forall K : IntervalBits, P.intervalDiv I J = .value K -> Normalized K) /\
    (forall K : IntervalBits, P.intervalSqrt I = .value K -> Normalized K) := by
  refine And.intro ?_ (And.intro (fun K h => ?_) (And.intro (fun K h => ?_) (fun K h => ?_)))
  . unfold Primitives.intervalMul
    dsimp only
    repeat' apply normalized_ite
    all_goals exact normalized_endpoints _ _
  . unfold Primitives.intervalRecip at h
    cases hz : intervalIsZero J <;> simp only [hz, reduceCtorEq, IntervalOutcome.value.injEq] at h
    exact h ▸ normalized_endpoints _ _
  . unfold Primitives.intervalDiv at h
    cases hz : intervalIsZero J <;> simp only [hz, reduceCtorEq, IntervalOutcome.value.injEq] at h
    exact h ▸ normalized_endpoints _ _
  . unfold Primitives.intervalSqrt at h
    dsimp only at h
    split_ifs at h
    exact IntervalOutcome.value.inj h ▸ normalized_endpoints _ _

/-- Every operation on stored operands encloses the exact result and satisfies the
representation invariant. -/
private theorem operations_enclose (hP : P.Refines) (hI : I.isValid = true)
    {x y : Real} (hx : I.Contains x) (hy : J.Contains y) :
    (binary64.TwoSumExact ->
      ((P.intervalAdd I J).isValid = true /\ (P.intervalAdd I J).Contains (x + y)) /\
      ((P.intervalSub I J).isValid = true /\ (P.intervalSub I J).Contains (x - y))) /\
    ((P.intervalMul I J).isValid = true /\ (P.intervalMul I J).Contains (x * y)) /\
    (forall K : IntervalBits, P.intervalRecip J = .value K ->
      Ne y 0 /\ K.isValid = true /\ K.Contains (1 / y)) /\
    (forall K : IntervalBits, P.intervalDiv I J = .value K ->
      Ne y 0 /\ K.isValid = true /\ K.Contains (x / y)) /\
    (forall K : IntervalBits, P.intervalSqrt I = .value K ->
      0 <= x /\ K.isValid = true /\ K.Contains (Real.sqrt x)) := by
  match hx, hy with
  | Exists.intro X (And.intro hdX hcX), Exists.intro Y (And.intro hdY hcY) =>
    have hX := (valid_iff X).2 (Exists.intro x hcX)
    have hY := (valid_iff Y).2 (Exists.intro y hcY)
    have h := Interval.extendedIntervalOperations.2.2.2.2.2.1 binary64 binary64.directed
      (directed_outward binary64) X Y x y hcX hcY
    have hn := operations_normalized P I J
    have hz := ((isValid_iff I).1 hI).2
    refine And.intro (fun hT => And.intro (add_encloses hP hT hdX hdY hcX hcY) ?_)
      (And.intro (encloses_of_denotes hn.1 (mul_denotes hP hdX hdY hX.1 hY.1) h.2.2.1)
      (And.intro (fun K hK => ?_) (And.intro (fun K hK => ?_) (fun K hK => ?_))))
    . rw [sub_eq, sub_eq_add_neg]
      exact add_encloses hP hT hdX (negated_denotes hdY) hcX ((neg_contains Y y).2 hcY)
    . match agrees_value (recip_agrees hP hdY hY.1) hK with
      | Exists.intro Z hZ =>
        have h1 := h.2.2.2.1 Z hZ.1
        exact And.intro h1.1 (encloses_of_denotes (hn.2.1 K hK) hZ.2 h1.2)
    . match agrees_value (div_agrees hP hdX hdY hX hY) hK with
      | Exists.intro Z hZ =>
        have h1 := h.2.2.2.2.1 Z hZ.1
        exact And.intro h1.1 (encloses_of_denotes (hn.2.2.1 K hK) hZ.2 h1.2)
    . match agrees_value (sqrt_agrees hP hdX hz.1 hz.2) hK with
      | Exists.intro Z hZ =>
        have h1 := h.2.2.2.2.2 Z hZ.1
        exact And.intro h1.1 (encloses_of_denotes (hn.2.2.2 K hK) hZ.2 h1.2)

/-- Proves `IntervalRepresentation`. -/
public theorem intervalRepresentation : IntervalRepresentation := by
  have hne : forall I : IntervalBits, I.isValid = true -> exists x : Real, I.Contains x := by
    intro I h
    match ((isValid_iff I).1 h).1 with
    | Exists.intro X hX =>
      match (valid_iff X).1 hX.2 with
      | Exists.intro x hx => exact Exists.intro x (Exists.intro X (And.intro hX.1 hx))
  refine And.intro (fun I => And.intro (isValid_iff I) (hne I)) (And.intro newInterval_outcomes
    (And.intro (fun l u I => newInterval_ok) (And.intro (fun I => newInterval_self)
    (And.intro (fun I hI => ?_) (fun P hP I J hI hJ => ?_)))))
  . match hne I hI with
    | Exists.intro x (Exists.intro X hX) =>
      exact endpoints_valid (negate_denotes hX.1) ((neg_contains X x).2 hX.2)
  . match hne I hI, hne J hJ with
    | Exists.intro x hx, Exists.intro y hy =>
      have h := operations_enclose hP hI hx hy
      exact And.intro (fun hT => And.intro (h.1 hT).1.1 (h.1 hT).2.1) (And.intro h.2.1.1
        (And.intro (fun K hK => (h.2.2.1 K hK).2.1) (And.intro (fun K hK => (h.2.2.2.1 K hK).2.1)
        (fun K hK => (h.2.2.2.2 K hK).2.1))))

/-- Proves `IntervalInclusion`. -/
public theorem intervalInclusion : IntervalInclusion := by
  constructor
  . intro I x hI hx
    match hx with
    | Exists.intro X (And.intro hdX hcX) =>
      have h1 := isZero_valid ((valid_iff X).2 (Exists.intro x hcX))
      rw [isZero_eq hdX]
      exact And.intro ((contains_iff (negate_denotes hdX) _).2 ((neg_contains X x).2 hcX))
        (And.intro (fun h => (h1.2.1.1 h x).1 hcX) fun h h0 => h1.1.1 h (h0 ▸ hcX))
  . intro P hP I J x y hI _ hx hy
    have h := operations_enclose hP hI hx hy
    refine And.intro (fun hT => And.intro (h.1 hT).1.2 (h.1 hT).2.2) (And.intro h.2.1.2
      (And.intro (fun K hK => And.intro (h.2.2.1 K hK).1 (h.2.2.1 K hK).2.2)
      (And.intro (fun K hK => And.intro (h.2.2.2.1 K hK).1 (h.2.2.2.1 K hK).2.2)
      (And.intro (fun K hK => And.intro (h.2.2.2.2 K hK).1 (h.2.2.2.2 K hK).2.2)
      (And.intro (fun k hk => ?_) (fun k hk => ?_))))))
    . match hx, hy with
      | Exists.intro X (And.intro hdX hcX), Exists.intro Y (And.intro hdY hcY) =>
        have hX := (valid_iff X).2 (Exists.intro x hcX)
        have hY := (valid_iff Y).2 (Exists.intro y hcY)
        have h1 : exists Z : XInterval,
            XInterval.div binary64 binary64.directed Z Y = .fault k := by
          rcases hk with hk | hk
          . have h2 := agrees_fault (recip_agrees hP hdY hY.1) hk
            rw [recip_eq_div _ _ hY.1] at h2
            exact Exists.intro _ h2
          . exact Exists.intro X (agrees_fault (div_agrees hP hdX hdY hX hY) hk)
        match h1 with
        | Exists.intro Z hZ =>
          unfold XInterval.div at hZ
          cases hz : Y.isZero <;> simp only [hz, reduceCtorEq, IntervalOutcome.fault.injEq] at hZ
          exact And.intro hZ.symm (((isZero_valid hY).2.1.1 hz y).1 hcY)
    . match hx with
      | Exists.intro X (And.intro hdX hcX) =>
        have hz := ((isValid_iff I).1 hI).2
        have h1 := agrees_fault (sqrt_agrees hP hdX hz.1 hz.2) hk
        unfold XInterval.sqrt at h1
        split_ifs at h1 with h2
        exact And.intro (IntervalOutcome.fault.inj h1).symm
          (EReal.coe_neg'.1 (hcX.2.trans_lt h2))

/-- Proves `IntervalEndpoints`. -/
public theorem intervalEndpoints : IntervalEndpoints := by
  have hval : forall (I : IntervalBits) (X : XInterval), I.isValid = true -> I.Denotes X ->
      X.Valid := by
    intro I X hI hX
    match ((isValid_iff I).1 hI).1 with
    | Exists.intro Y hY => exact denotes_unique hY.1 hX ▸ hY.2
  refine And.intro (fun I X _ hX => And.intro (negate_denotes hX) (isZero_eq hX)) ?_
  intro P hP I J X Y hI hJ hdX hdY
  have hX := hval I X hI hdX
  have hY := hval J Y hJ hdY
  have hz := ((isValid_iff I).1 hI).2
  refine And.intro (mul_denotes hP hdX hdY hX.1 hY.1) (And.intro (recip_agrees hP hdY hY.1)
    (And.intro (div_agrees hP hdX hdY hX hY) (And.intro (sqrt_agrees hP hdX hz.1 hz.2)
    fun hT => ?_)))
  match add_reading hP hT hdX hdY hX hY,
    add_reading hP hT hdX (negated_denotes hdY) hX ((neg_valid Y).2 hY) with
  | Exists.intro Z hZ, Exists.intro W hW =>
    rw [sub_eq_add_neg_interval, sub_eq]
    exact And.intro (fun hc => (hZ.2.2.2.1 hc) ▸ hZ.1.1) (And.intro
      (fun hc => (hZ.2.2.2.2 hc) ▸ hZ.1.2) (And.intro (fun hc => (hW.2.2.2.1 hc) ▸ hW.1.1)
      (fun hc => (hW.2.2.2.2 hc) ▸ hW.1.2)))

end Kalyx.Proofs.Binary64.IntervalBits
