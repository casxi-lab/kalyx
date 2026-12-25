module

public import Kalyx.Statements.Binary64Interval.Endpoints
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64Interval.BitFunctions
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, endpoints, constructor and zero test: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.Endpoints`, whose type is exactly that statement.

The first sections are for the other proof modules of this target too. They hold
- the step from a test of the code to its two branches;
- what a stored endpoint and the selected one of two endpoints keep of the datum of
  a pattern: a directed result is known by its datum alone, and a NaN datum has many
  patterns, while the data of a valid interval have one pattern each;
- the three calls that report a fault, and `Error::new`.

Each registered theorem unfolds the function that it is about, takes its calls in
their order and closes the branches one at a time.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Endpoints

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Interval
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64Interval.BitFunctions

/-! ## Branches -/

/-- A test `b` of the code whose value is the test `c` of the specification: each
branch is proved under what `c` is there. -/
public theorem spec_branch {A : Type} {b c : Bool} {x y : Result A} {p : A -> Prop} (h : b = c)
    (ht : c = true -> spec x p) (hf : c = false -> spec y p) :
    spec (if b then x else y) p := by
  subst h
  cases b with
  | true => rw [ite_eq_left rfl]; exact ht rfl
  | false => rw [ite_eq_right Bool.false_ne_true]; exact hf rfl

/-! ## Data of patterns -/

/-- The two results `r` of the code encode the data of the two patterns `s`. -/
public abbrev SamePair (s : Prod (BitVec 64) (BitVec 64)) (r : Prod Datum Datum) : Prop :=
  (ofBits (bitsOf r.1), ofBits (bitsOf r.2)) = (ofBits s.1, ofBits s.2)

/-- Patterns of one datum are stored as patterns of one datum. -/
public theorem positiveZeroBits_data {v w : BitVec 64} (h : ofBits v = ofBits w) :
    ofBits (positiveZeroBits v) = ofBits (positiveZeroBits w) := by
  have hz : isZeroBits v = isZeroBits w := by
    rw [Bool.eq_iff_iff, isZeroBits_iff, isZeroBits_iff, h]
  unfold positiveZeroBits
  rw [hz]
  cases isZeroBits w with
  | true => rfl
  | false => simpa only [Bool.false_eq_true, ite_false] using h

/-- The comparison sees only the data of its operands. -/
public theorem lessBits_data {v v' w w' : BitVec 64} (hv : ofBits v = ofBits v')
    (hw : ofBits w = ofBits w') : lessBits v w = lessBits v' w' := by
  rw [Bool.eq_iff_iff, lessBits_iff, lessBits_iff, hv, hw]

/-- The lesser of two endpoints is known by its datum when they are. -/
public theorem minimumBits_data {v v' w w' : BitVec 64} (hv : ofBits v = ofBits v')
    (hw : ofBits w = ofBits w') : ofBits (minimumBits v w) = ofBits (minimumBits v' w') := by
  unfold minimumBits
  rw [lessBits_data hv hw]
  cases lessBits v' w' with
  | true => simpa only [ite_true] using hv
  | false => simpa only [Bool.false_eq_true, ite_false] using hw

/-- The greater of two endpoints is known by its datum when they are. -/
public theorem maximumBits_data {v v' w w' : BitVec 64} (hv : ofBits v = ofBits v')
    (hw : ofBits w = ofBits w') : ofBits (maximumBits v w) = ofBits (maximumBits v' w') := by
  unfold maximumBits
  rw [lessBits_data hv hw]
  cases lessBits v' w' with
  | true => simpa only [ite_true] using hw
  | false => simpa only [Bool.false_eq_true, ite_false] using hv

/-- An interval built from two endpoints of the code encodes the data of the one
built from patterns with the same data. -/
public theorem sameData_of_endpoints {K : Stored} {a b v w : BitVec 64}
    (hK : intervalOf K = intervalEndpoints a b) (ha : ofBits a = ofBits v)
    (hb : ofBits b = ofBits w) : SameData K (intervalEndpoints v w) :=
  And.intro
    ((congrArg (fun L => ofBits (IntervalBits.lower L)) hK).trans (positiveZeroBits_data ha))
    ((congrArg (fun L => ofBits (IntervalBits.upper L)) hK).trans (positiveZeroBits_data hb))

/-- A stored interval with the data of a valid one is that interval, to the bit. -/
public theorem stored_eq {K : Stored} {L : IntervalBits} (h : SameData K L)
    (hL : L.isValid = true) : intervalOf K = L := by
  have number : forall {w : BitVec 64}, isNanBits w = false -> Ne (ofBits w) .nan := by
    intro w hw hc
    rw [(isNanBits_iff w).2 hc] at hw
    cases hw
  unfold IntervalBits.isValid at hL
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
  have h1 := ofBits_injective_of_ne_nan h.1 (number hL.1.1.1.1.1.1)
  have h2 := ofBits_injective_of_ne_nan h.2 (number hL.1.1.1.1.1.2)
  exact congrArg₂ IntervalBits.mk h1 h2

/-! ## Faults -/

/-- `Error::new` without a span returns for every kind and every message: an error of
that kind, without a span and without a cause frame. -/
public theorem error_new_returns (kind : error.FaultKind) (message : String) :
    spec (error.Error.new (core.convert.IntoFrom (core.convert.FromSame String)) kind none message)
      fun e => e.cause = .Fault kind /\ e.span = none /\ e.frames.val = [] := by
  unfold error.Error.new
  change spec (Std.bind (ok message) _) _
  rw [bind_ok, lift, bind_ok]
  exact (spec_ok _).2 (And.intro rfl (And.intro rfl (by rw [Array.val_to_slice]; rfl)))

/-- The calls that report the fault `k`: the message, the error and the value that
holds it. -/
public theorem spec_fault {A : Type} (k : ScalarFault) {text : Str -> Result String}
    {make : String -> Result Failure} {wrap : Failure -> A} {p : A -> Prop} {message : Str}
    (ht : Returns text) (hm : forall s, spec (make s) (Reports k))
    (h : forall e, Reports k e -> p (wrap e)) :
    spec (Std.bind (text message) fun s => Std.bind (make s) fun e => ok (wrap e)) p :=
  spec_bind (ht message) fun s _ => spec_bind (hm s) fun e he => (spec_ok _).2 (h e he)

/-! ## Endpoints -/

/-- Proves `PositiveZeroRefines`. -/
public theorem positiveZeroRefines : PositiveZeroRefines := by
  intro a
  unfold binary64.interval.positive_zero
  refine spec_bind (isZeroRefines a) fun b hb => spec_branch hb (fun h => ?_) (fun h => ?_)
  . -- A zero of either sign is stored as `+0`.
    refine (spec_ok _).2 ?_
    rw [positiveZeroBits, h, ite_eq_left rfl]
    unfold binary64.interval.ZERO
    rfl
  . refine (spec_ok _).2 ?_
    rw [positiveZeroBits, h, ite_eq_right Bool.false_ne_true]

/-- Proves `MinimumRefines`. -/
public theorem minimumRefines : MinimumRefines := by
  intro a b
  unfold binary64.interval.minimum
  refine spec_bind (lessRefines a b) fun c hc => spec_branch hc (fun h => ?_) (fun h => ?_)
  . refine (spec_ok _).2 ?_
    rw [minimumBits, h, ite_eq_left rfl]
  . refine (spec_ok _).2 ?_
    rw [minimumBits, h, ite_eq_right Bool.false_ne_true]

/-- Proves `MaximumRefines`. -/
public theorem maximumRefines : MaximumRefines := by
  intro a b
  unfold binary64.interval.maximum
  refine spec_bind (lessRefines a b) fun c hc => spec_branch hc (fun h => ?_) (fun h => ?_)
  . refine (spec_ok _).2 ?_
    rw [maximumBits, h, ite_eq_left rfl]
  . refine (spec_ok _).2 ?_
    rw [maximumBits, h, ite_eq_right Bool.false_ne_true]

/-- Proves `ProductRefines`. -/
public theorem productRefines : ProductRefines := by
  intro P hP a b
  -- The two ends of a path through the tests: `+0` twice, or the directed product.
  have zeros (h : P.endpointProduct (bitsOf a) (bitsOf b) = (zeroBits false, zeroBits false)) :
      spec (ok (binary64.interval.ZERO, binary64.interval.ZERO))
        (SamePair (P.endpointProduct (bitsOf a) (bitsOf b))) := by
    have hz : bitsOf binary64.interval.ZERO = zeroBits false := by
      unfold binary64.interval.ZERO
      rfl
    rw [h]
    refine (spec_ok _).2 ?_
    change (ofBits (bitsOf binary64.interval.ZERO), ofBits (bitsOf binary64.interval.ZERO)) = _
    rw [hz]
  have directed (h : P.endpointProduct (bitsOf a) (bitsOf b) =
        P.directedMul (bitsOf a) (bitsOf b)) :
      spec (binary64.directed.mul a b) (SamePair (P.endpointProduct (bitsOf a) (bitsOf b))) := by
    rw [h]
    exact hP a b
  change spec _ (SamePair (P.endpointProduct (bitsOf a) (bitsOf b)))
  unfold binary64.interval.product
  refine spec_bind (isZeroRefines a) fun b1 h1 => spec_branch h1 (fun ha => ?_) (fun ha => ?_)
  . refine spec_bind (isInfiniteRefines b) fun b2 h2 => spec_branch h2 (fun hb => ?_)
      (fun hb => ?_)
    . -- Zero times an infinity.
      exact zeros (by simp [Primitives.endpointProduct, ha, hb])
    refine spec_bind (isInfiniteRefines a) fun b3 h3 => spec_branch h3 (fun hc => ?_)
      (fun hc => ?_)
    . refine spec_bind (isZeroRefines b) fun b4 h4 => spec_branch h4 (fun hd => ?_)
        (fun hd => ?_)
      . exact zeros (by simp [Primitives.endpointProduct, hc, hd])
      . exact directed (by simp [Primitives.endpointProduct, hb, hd])
    . exact directed (by simp [Primitives.endpointProduct, hb, hc])
  . refine spec_bind (isInfiniteRefines a) fun b2 h2 => spec_branch h2 (fun hc => ?_)
      (fun hc => ?_)
    . refine spec_bind (isZeroRefines b) fun b3 h3 => spec_branch h3 (fun hd => ?_)
        (fun hd => ?_)
      . -- An infinity times zero.
        exact zeros (by simp [Primitives.endpointProduct, hc, hd])
      . exact directed (by simp [Primitives.endpointProduct, ha, hd])
    . exact directed (by simp [Primitives.endpointProduct, ha, hc])

/-- Proves `EndpointsRefines`. -/
public theorem endpointsRefines : EndpointsRefines := by
  intro lower upper
  unfold binary64.interval.Binary64Interval.endpoints
  refine spec_bind (positiveZeroRefines lower) fun l hl => ?_
  refine spec_bind (positiveZeroRefines upper) fun u hu => ?_
  refine (spec_ok _).2 ?_
  change IntervalBits.mk (bitsOf l) (bitsOf u) = _
  rw [hl, hu]
  rfl

/-! ## Construction and access -/

/-- Proves `NewRefines`. -/
public theorem newRefines : NewRefines := by
  intro hT lower upper
  -- The two ends of a path through the tests: a fault, or the stored endpoints.
  have fault {e : Failure} (k : ScalarFault) (he : Reports k e)
      (h : newInterval (bitsOf lower) (bitsOf upper) = .error k) :
      Constructs (.Err e) (newInterval (bitsOf lower) (bitsOf upper)) := by
    rw [h]
    exact he
  have stored (h : newInterval (bitsOf lower) (bitsOf upper) =
        .ok (intervalEndpoints (bitsOf lower) (bitsOf upper))) :
      spec (Std.bind (binary64.interval.Binary64Interval.endpoints lower upper) fun bi =>
          ok (core.result.Result.Ok bi))
        fun r => Constructs r (newInterval (bitsOf lower) (bitsOf upper)) := by
    rw [h]
    exact spec_bind (endpointsRefines lower upper) fun K hK => (spec_ok _).2 hK
  unfold binary64.interval.Binary64Interval.new
  refine spec_bind (isNanRefines lower) fun b1 h1 => spec_branch h1 (fun nl => ?_) (fun nl => ?_)
  . exact spec_fault .outsideDomain hT (error_new_returns _) fun e he =>
      fault _ he (by simp [newInterval, nl])
  refine spec_bind (isNanRefines upper) fun b2 h2 => spec_branch h2 (fun nu => ?_) (fun nu => ?_)
  . exact spec_fault .outsideDomain hT (error_new_returns _) fun e he =>
      fault _ he (by simp [newInterval, nu])
  refine spec_bind (lessRefines upper lower) fun b3 h3 => spec_branch h3 (fun hr => ?_)
    (fun hr => ?_)
  . -- A reversed pair.
    exact spec_fault .invalidInterval hT (error_new_returns _) fun e he =>
      fault _ he (by simp [newInterval, nl, nu, hr])
  refine spec_bind (isInfiniteRefines lower) fun b4 h4 => spec_branch h4 (fun il => ?_)
    (fun il => ?_)
  . refine spec_bind (signBitRefines lower) fun b5 h5 => spec_branch h5 (fun sl => ?_)
      (fun sl => ?_)
    . refine spec_bind (isInfiniteRefines upper) fun b6 h6 => spec_branch h6 (fun iu => ?_)
        (fun iu => ?_)
      . refine spec_bind (signBitRefines upper) fun b7 h7 => spec_branch h7 (fun su => ?_)
          (fun su => ?_)
        . -- The upper endpoint is `-inf`.
          exact spec_fault .outsideDomain hT (error_new_returns _) fun e he =>
            fault _ he (by simp [newInterval, nl, nu, hr, iu, su])
        . exact stored (by simp [newInterval, nl, nu, hr, sl, su])
      . exact stored (by simp [newInterval, nl, nu, hr, sl, iu])
    . -- The lower endpoint is `+inf`.
      exact spec_fault .outsideDomain hT (error_new_returns _) fun e he =>
        fault _ he (by simp [newInterval, nl, nu, hr, il, sl])
  . refine spec_bind (isInfiniteRefines upper) fun b5 h5 => spec_branch h5 (fun iu => ?_)
      (fun iu => ?_)
    . refine spec_bind (signBitRefines upper) fun b6 h6 => spec_branch h6 (fun su => ?_)
        (fun su => ?_)
      . -- The upper endpoint is `-inf`.
        exact spec_fault .outsideDomain hT (error_new_returns _) fun e he =>
          fault _ he (by simp [newInterval, nl, nu, hr, iu, su])
      . exact stored (by simp [newInterval, nl, nu, hr, il, su])
    . exact stored (by simp [newInterval, nl, nu, hr, il, iu])

/-- Proves `LowerRefines`. -/
public theorem lowerRefines : LowerRefines := by
  intro I
  unfold binary64.interval.Binary64Interval.impl.lower
  exact (spec_ok _).2 rfl

/-- Proves `UpperRefines`. -/
public theorem upperRefines : UpperRefines := by
  intro I
  unfold binary64.interval.Binary64Interval.impl.upper
  exact (spec_ok _).2 rfl

/-! ## Zero test and negation -/

/-- Proves `IntervalIsZeroRefines`. -/
public theorem intervalIsZeroRefines : IntervalIsZeroRefines := by
  intro I
  have hz : bitsOf binary64.interval.ZERO = zeroBits false := by
    unfold binary64.interval.ZERO
    rfl
  unfold binary64.interval.Binary64Interval.is_zero
  refine spec_bind (lessRefines binary64.interval.ZERO I.lower) fun b1 h1 => ?_
  rw [hz] at h1
  refine spec_branch h1 (fun hl => ?_) (fun hl => ?_)
  . -- The lower endpoint is above zero.
    refine (spec_ok _).2 ?_
    simp [answerOf, intervalIsZero, intervalOf, hl]
  refine spec_bind (lessRefines I.upper binary64.interval.ZERO) fun b2 h2 => ?_
  rw [hz] at h2
  refine spec_branch h2 (fun hu => ?_) (fun hu => ?_)
  . -- The upper endpoint is below zero.
    refine (spec_ok _).2 ?_
    simp [answerOf, intervalIsZero, intervalOf, hu]
  refine spec_bind (equalRefines I.lower binary64.interval.ZERO) fun b3 h3 => ?_
  rw [hz] at h3
  refine spec_branch h3 (fun el => ?_) (fun el => ?_)
  . refine spec_bind (equalRefines I.upper binary64.interval.ZERO) fun b4 h4 => ?_
    rw [hz] at h4
    refine spec_branch h4 (fun eu => ?_) (fun eu => ?_)
    . -- Both endpoints are zeros.
      refine (spec_ok _).2 ?_
      simp [answerOf, intervalIsZero, intervalOf, hl, hu, el, eu]
    . refine (spec_ok _).2 ?_
      simp [answerOf, intervalIsZero, intervalOf, hl, hu, eu]
  . refine (spec_ok _).2 ?_
    simp [answerOf, intervalIsZero, intervalOf, hl, hu, el]

/-- Proves `IntervalNegateRefines`. -/
public theorem intervalNegateRefines : IntervalNegateRefines := by
  intro I
  unfold binary64.interval.Binary64Interval.negate
  refine spec_bind (negateRefines I.upper) fun l hl => ?_
  refine spec_bind (negateRefines I.lower) fun u hu => ?_
  refine spec_mono (endpointsRefines l u) fun K hK => ?_
  rw [hK, hl, hu]
  rfl

end Kalyx.Proofs.Binary64Interval.Endpoints
