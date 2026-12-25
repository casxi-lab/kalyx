module

public import Kalyx.Statements.Binary64Interval.Outcomes
import Kalyx.Proofs.Binary64Interval.BitFunctions
import Kalyx.Proofs.Binary64Interval.Endpoints
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, reciprocals, quotients and square roots: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.Outcomes`, whose type is exactly that statement.

Each theorem unfolds the operation of the code and proves its outcomes one at a time:
the fault, no decision, and the value with its two endpoints. What the specification
gives in each case is a lemma about patterns, and the lemmas on `Result` hold for any
functions in the place of those that the code calls.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Outcomes

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Interval
open Kalyx.Proofs.Binary64Interval.BitFunctions
open Kalyx.Proofs.Binary64Interval.Endpoints

/-! ## Reciprocals -/

/-- Proves `IntervalReciprocalRefines`. -/
public theorem intervalReciprocalRefines : IntervalReciprocalRefines := by
  intro P hP hT J
  unfold binary64.interval.Binary64Interval.reciprocal
  refine spec_bind (intervalIsZeroRefines J) fun zt hzt => ?_
  cases zt with
  | Zero =>
    have h : P.intervalRecip (intervalOf J) = .fault .divisionByZero := by
      unfold Primitives.intervalRecip
      rw [<- hzt]
      rfl
    rw [h]
    exact spec_fault .divisionByZero hT (error_new_returns _) fun e he => he
  | Nonzero =>
    have h : P.intervalRecip (intervalOf J) = .value (intervalEndpoints
        (P.directedDiv 0x3ff0000000000000#64 (bitsOf J.upper)).1
        (P.directedDiv 0x3ff0000000000000#64 (bitsOf J.lower)).2) := by
      unfold Primitives.intervalRecip
      rw [<- hzt]
      rfl
    have one : bitsOf binary64.interval.ONE = 0x3ff0000000000000#64 := by
      unfold binary64.interval.ONE
      rfl
    rw [h]
    refine spec_bind (hP binary64.interval.ONE J.upper) ?_
    rintro ⟨l, _⟩ hl
    rw [uncurry_apply_pair]
    refine spec_bind (hP binary64.interval.ONE J.lower) ?_
    rintro ⟨_, u⟩ hu
    rw [uncurry_apply_pair]
    rw [one] at hl hu
    exact spec_bind (endpointsRefines l u) fun K hK => (spec_ok _).2
      (sameData_of_endpoints hK (Prod.mk.inj hl).1 (Prod.mk.inj hu).2)
  | Undecided r =>
    have h : P.intervalRecip (intervalOf J) = .undecided := by
      unfold Primitives.intervalRecip
      rw [<- hzt]
      rfl
    rw [h]
    exact (spec_ok _).2 trivial

/-! ## Quotients -/

/-- The endpoints of the quotient of `A` by `B`, once the code has negated both for a
divisor below zero. The tests are those of the code, and those of the specification
are their negations. -/
private def positiveQuotient (P : Primitives) (A B : IntervalBits) : IntervalBits :=
  intervalEndpoints
    (if lessBits A.lower (zeroBits false) then (P.directedDiv A.lower B.lower).1
      else (P.directedDiv A.lower B.upper).1)
    (if lessBits (zeroBits false) A.upper then (P.directedDiv A.upper B.lower).2
      else (P.directedDiv A.upper B.upper).2)

/-- What the specification gives for a divisor without zero. -/
private theorem intervalDiv_nonzero (P : Primitives) {I J : IntervalBits}
    (h : intervalIsZero J = .nonzero) :
    P.intervalDiv I J = .value (positiveQuotient P
      (if lessBits J.upper (zeroBits false) then intervalNegate I else I)
      (if lessBits J.upper (zeroBits false) then intervalNegate J else J)) := by
  unfold Primitives.intervalDiv positiveQuotient
  rw [h]
  dsimp only
  generalize (if lessBits J.upper (zeroBits false) then intervalNegate I else I) = A
  generalize (if lessBits J.upper (zeroBits false) then intervalNegate J else J) = B
  -- Only the tests differ. `rfl` would unfold the quotients to compare the branches.
  cases lessBits A.lower (zeroBits false) <;> cases lessBits (zeroBits false) A.upper <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]

/-- The lower result of the one of two calls that the test `b` selects. -/
private theorem spec_select_lower {b c : Bool} {f g : Result (Prod Datum Datum)}
    {s t : Prod (BitVec 64) (BitVec 64)} (h : b = c) (hf : spec f (SamePair s))
    (hg : spec g (SamePair t)) :
    spec (if b then Std.bind f (uncurry fun l _ => ok l) else Std.bind g (uncurry fun l _ => ok l))
      fun r => ofBits (bitsOf r) = ofBits (if c then s.1 else t.1) := by
  refine spec_branch h (fun hc => ?_) (fun hc => ?_)
  . refine spec_bind hf ?_
    rintro ⟨l, _⟩ hl
    rw [uncurry_apply_pair, hc]
    exact (spec_ok _).2 (Prod.mk.inj hl).1
  . refine spec_bind hg ?_
    rintro ⟨l, _⟩ hl
    rw [uncurry_apply_pair, hc]
    exact (spec_ok _).2 (Prod.mk.inj hl).1

/-- The upper result of the one of two calls that the test `b` selects. -/
private theorem spec_select_upper {b c : Bool} {f g : Result (Prod Datum Datum)}
    {s t : Prod (BitVec 64) (BitVec 64)} (h : b = c) (hf : spec f (SamePair s))
    (hg : spec g (SamePair t)) :
    spec (if b then Std.bind f (uncurry fun _ u => ok u) else Std.bind g (uncurry fun _ u => ok u))
      fun r => ofBits (bitsOf r) = ofBits (if c then s.2 else t.2) := by
  refine spec_branch h (fun hc => ?_) (fun hc => ?_)
  . refine spec_bind hf ?_
    rintro ⟨_, u⟩ hu
    rw [uncurry_apply_pair, hc]
    exact (spec_ok _).2 (Prod.mk.inj hu).2
  . refine spec_bind hg ?_
    rintro ⟨_, u⟩ hu
    rw [uncurry_apply_pair, hc]
    exact (spec_ok _).2 (Prod.mk.inj hu).2

/-- Proves `IntervalDivideRefines`. -/
public theorem intervalDivideRefines : IntervalDivideRefines := by
  intro P hP hT I J
  have hz : bitsOf binary64.interval.ZERO = zeroBits false := by
    unfold binary64.interval.ZERO
    rfl
  have below (a : Datum) : spec (binary64.less a binary64.interval.ZERO) fun r =>
      r = lessBits (bitsOf a) (zeroBits false) := by
    rw [<- hz]
    exact lessRefines a binary64.interval.ZERO
  have above (a : Datum) : spec (binary64.less binary64.interval.ZERO a) fun r =>
      r = lessBits (zeroBits false) (bitsOf a) := by
    rw [<- hz]
    exact lessRefines binary64.interval.ZERO a
  unfold binary64.interval.Binary64Interval.divide
  refine spec_bind (intervalIsZeroRefines J) fun zt hzt => ?_
  cases zt with
  | Zero =>
    have h : P.intervalDiv (intervalOf I) (intervalOf J) = .fault .divisionByZero := by
      unfold Primitives.intervalDiv
      rw [<- hzt]
      rfl
    rw [h]
    exact spec_fault .divisionByZero hT (error_new_returns _) fun e he => he
  | Nonzero =>
    rw [intervalDiv_nonzero P hzt.symm]
    refine spec_bind (below J.upper) fun b1 h1 => ?_
    -- Both operands are negated for a divisor below zero.
    refine spec_bind (Pₘ := fun r : Prod Stored Stored =>
      (if lessBits (intervalOf J).upper (zeroBits false) then intervalNegate (intervalOf I)
        else intervalOf I) = intervalOf r.1 /\
      (if lessBits (intervalOf J).upper (zeroBits false) then intervalNegate (intervalOf J)
        else intervalOf J) = intervalOf r.2) ?_ ?_
    . refine spec_branch h1 (fun hc => ?_) (fun hc => ?_)
      . change lessBits (intervalOf J).upper (zeroBits false) = true at hc
        rw [hc]
        exact spec_bind (intervalNegateRefines I) fun A hA =>
          spec_bind (intervalNegateRefines J) fun B hB => (spec_ok _).2 (And.intro hA.symm hB.symm)
      . change lessBits (intervalOf J).upper (zeroBits false) = false at hc
        rw [hc]
        exact (spec_ok _).2 (And.intro rfl rfl)
    rintro ⟨A, B⟩ hAB
    simp only [uncurry_apply_pair]
    rw [hAB.1, hAB.2]
    -- The signs of the dividend select the divisor of each endpoint.
    refine spec_bind (below A.lower) fun b2 h2 => ?_
    refine spec_bind (spec_select_lower h2 (hP A.lower B.lower) (hP A.lower B.upper))
      fun l hl => ?_
    refine spec_bind (above A.upper) fun b3 h3 => ?_
    refine spec_bind (spec_select_upper h3 (hP A.upper B.lower) (hP A.upper B.upper))
      fun u hu => ?_
    exact spec_bind (endpointsRefines l u) fun K hK =>
      (spec_ok _).2 (sameData_of_endpoints hK hl hu)
  | Undecided r =>
    have h : P.intervalDiv (intervalOf I) (intervalOf J) = .undecided := by
      unfold Primitives.intervalDiv
      rw [<- hzt]
      rfl
    rw [h]
    exact (spec_ok _).2 trivial

/-! ## Square roots -/

/-- Proves `IntervalSqrtRefines`. -/
public theorem intervalSqrtRefines : IntervalSqrtRefines := by
  intro P hP hT I
  have hz : bitsOf binary64.interval.ZERO = zeroBits false := by
    unfold binary64.interval.ZERO
    rfl
  unfold binary64.interval.Binary64Interval.sqrt
  refine spec_bind (lessRefines I.upper binary64.interval.ZERO) fun b1 h1 => ?_
  rw [hz] at h1
  refine spec_branch h1 (fun hu => ?_) (fun hu => ?_)
  . -- The upper endpoint is below zero: a fault.
    have h : P.intervalSqrt (intervalOf I) = .fault .outsideDomain := by
      simp [Primitives.intervalSqrt, intervalOf, hu]
    rw [h]
    exact spec_fault .outsideDomain hT (error_new_returns _) fun e he => he
  refine spec_bind (lessRefines I.lower binary64.interval.ZERO) fun b2 h2 => ?_
  rw [hz] at h2
  refine spec_branch h2 (fun hl => ?_) (fun hl => ?_)
  . -- Only the lower endpoint is below zero: no decision.
    have h : P.intervalSqrt (intervalOf I) = .undecided := by
      simp [Primitives.intervalSqrt, intervalOf, hu, hl]
    rw [h]
    exact (spec_ok _).2 trivial
  . have h : P.intervalSqrt (intervalOf I) = .value (intervalEndpoints
        (P.directedSqrt (bitsOf I.lower)).1 (P.directedSqrt (bitsOf I.upper)).2) := by
      simp [Primitives.intervalSqrt, intervalOf, hu, hl]
    rw [h]
    refine spec_bind (hP I.lower) ?_
    rintro ⟨l, _⟩ ha
    rw [uncurry_apply_pair]
    refine spec_bind (hP I.upper) ?_
    rintro ⟨_, u⟩ hb
    rw [uncurry_apply_pair]
    exact spec_bind (endpointsRefines l u) fun K hK => (spec_ok _).2
      (sameData_of_endpoints hK (Prod.mk.inj ha).1 (Prod.mk.inj hb).2)

end Kalyx.Proofs.Binary64Interval.Outcomes
