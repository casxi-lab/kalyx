module

public import Kalyx.Statements.Binary64DoubleDouble.Construction
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64DoubleDouble.BitFunctions
import Mathlib.Util.CountHeartbeats

/-!
# Double-double numbers, constructors, parts and negation: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Construction`, whose type is exactly that
statement.

The first section is for the proofs about the operations too. Its lemmas speak of any
computation and of patterns, not of a function of the code. They give
- the step from a test of the code to its two branches, and from a computation that may
  give no number to the rest of the code;
- the bits of a result of a cut function, of which only the datum is known, after the
  check `finite`: an infinity and a NaN do not pass it, and two finite patterns of one
  datum are equal.

Each registered theorem unfolds the function that it is about, takes its calls in
their order and closes the branches one at a time. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Construction

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64DoubleDouble
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64DoubleDouble.BitFunctions

/-! ## Steps of the code -/

/-- A test `b` of the code whose value is the test `c` of the specification: each
branch is proved under what `c` is there. -/
public theorem spec_branch {A : Type} {b c : Bool} {x y : Result A} {p : A -> Prop} (h : b = c)
    (ht : c = true -> spec x p) (hf : c = false -> spec y p) :
    spec (if b then x else y) p := by
  subst h
  cases b with
  | true => rw [ite_eq_left rfl]; exact ht rfl
  | false => rw [ite_eq_right Bool.false_ne_true]; exact hf rfl

/-- A computation that may give no number, and the rest `k` of the code, which answers
`None` in that case: together they compute what the specification binds in the same
order. -/
public theorem spec_option {A B C D : Type} {read : A -> B} {out : C -> D}
    {m : Result (Option A)} {k : Option A -> Result (Option C)} {e : Option B}
    {g : B -> Option D} (hm : spec m fun r => r.map read = e) (hnone : k none = ok none)
    (hsome : forall v : A, spec (k (some v)) fun r => r.map out = g (read v)) :
    spec (Std.bind m k) fun r => r.map out = e.bind g := by
  refine spec_bind hm fun o ho => ?_
  subst ho
  cases o with
  | none =>
    rw [hnone]
    exact (spec_ok _).2 rfl
  | some v => exact hsome v

/-- Patterns of one datum pass the check `finite` alike, and what passes is the same
pattern. -/
public theorem finiteBits_data {v w : BitVec 64} (h : ofBits v = ofBits w) :
    finiteBits v = finiteBits w := by
  have hf : isFiniteBits v = isFiniteBits w := by
    rw [Bool.eq_iff_iff, isFiniteBits_iff, isFiniteBits_iff, h]
  unfold finiteBits
  rw [hf]
  cases hw : isFiniteBits w with
  | true =>
    rw [ofBits_injective_of_ne_nan h fun hc => by
      rw [isFiniteBits_iff, hc] at hw
      cases hw]
  | false => rfl

/-- What the check `finite` gives on a result of the code, said of the pattern of the
specification with the same datum. -/
public theorem spec_checked {m : Result (Option Datum)} {v w : BitVec 64}
    (h : spec m fun r => r.map bitsOf = finiteBits v) (hd : ofBits v = ofBits w) :
    spec m fun r => r.map bitsOf = finiteBits w := by
  rwa [<- finiteBits_data hd]

/-- The two results of the cut TwoSum have the data of `P.twoSum`. -/
private theorem twoSum_data {P : Primitives} (hP : P.Refines) {v w x y : BitVec 64}
    (h : (ofBits v, ofBits w) = binary64.twoSum (ofBits x) (ofBits y)) :
    ofBits v = ofBits (P.twoSum x y).1 /\ ofBits w = ofBits (P.twoSum x y).2 :=
  have hr := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 x y
  And.intro ((congrArg Prod.fst h).trans hr.1.symm) ((congrArg Prod.snd h).trans hr.2.1.symm)

/-- `ddNormalize` as two checks in the order of the code. -/
private theorem ddNormalize_eq_bind (P : Primitives) (v w : BitVec 64) :
    P.ddNormalize v w = (finiteBits (P.twoSum v w).1).bind fun x =>
      (finiteBits (P.twoSum v w).2).bind fun y =>
        some (DoubleDoubleBits.mk x (canonicalLow y)) := by
  unfold Primitives.ddNormalize finiteBits
  cases h1 : isFiniteBits (P.twoSum v w).1 <;> cases h2 : isFiniteBits (P.twoSum v w).2 <;>
    simp [h1, h2]

/-! ## Checks and normalization -/

/-- Proves `FiniteRefines`. -/
public theorem finiteRefines : FiniteRefines := by
  intro a
  unfold binary64.double_double.finite
  refine spec_bind (isFiniteRefines a) fun b hb => spec_branch hb (fun h => ?_) (fun h => ?_)
  . refine (spec_ok _).2 ?_
    rw [finiteBits, h, ite_eq_left rfl, Option.map_some]
  . refine (spec_ok _).2 ?_
    rw [finiteBits, h, ite_eq_right Bool.false_ne_true, Option.map_none]

/-- Proves `NormalizeRefines`. -/
public theorem normalizeRefines : NormalizeRefines := by
  intro P hP hsum h l
  unfold binary64.double_double.normalize
  rw [ddNormalize_eq_bind]
  refine spec_bind (hsum h l) ?_
  rintro ⟨s, e⟩ hr
  simp only [uncurry_apply_pair]
  have hd := twoSum_data hP hr
  refine spec_option (spec_checked (finiteRefines s) hd.1) rfl fun x => ?_
  refine spec_option (spec_checked (finiteRefines e) hd.2) rfl fun y => ?_
  refine spec_bind (isZeroRefines y) fun b hb => spec_branch hb (fun h0 => ?_) (fun h0 => ?_)
  . -- A zero low part of either sign is stored as `+0`.
    have hz : bitsOf binary64.double_double.ZERO = zeroBits false := by
      unfold binary64.double_double.ZERO
      rfl
    refine (spec_ok _).2 ?_
    rw [canonicalLow, h0, ite_eq_left rfl, <- hz]
    rfl
  . refine (spec_ok _).2 ?_
    rw [canonicalLow, h0, ite_eq_right Bool.false_ne_true]
    rfl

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

/-- Proves `NonfiniteInputRefines`. -/
public theorem nonfiniteInputRefines : NonfiniteInputRefines := by
  intro ht
  unfold binary64.double_double.nonfinite_input
  exact spec_bind (ht _) fun s _ => error_new_returns .OutsideDomain s

/-! ## Construction -/

/-- Proves `FromBinary64Refines`. -/
public theorem fromBinary64Refines : FromBinary64Refines := by
  intro ht a
  have hz : bitsOf binary64.double_double.ZERO = zeroBits false := by
    unfold binary64.double_double.ZERO
    rfl
  unfold binary64.double_double.DoubleDouble.from_binary64
  refine spec_bind (isFiniteRefines a) fun b hb => spec_branch hb (fun h => ?_) (fun h => ?_)
  . refine (spec_ok _).2 ?_
    rw [ddFromBinary64, h, ite_eq_left rfl]
    exact congrArg (DoubleDoubleBits.mk (bitsOf a)) hz
  . refine spec_bind (nonfiniteInputRefines ht) fun e he => (spec_ok _).2 ?_
    rw [ddFromBinary64, h, ite_eq_right Bool.false_ne_true]
    exact he

/-- Proves `FromPartsRefines`. -/
public theorem fromPartsRefines : FromPartsRefines := by
  intro P hP hsum ht h l
  unfold binary64.double_double.DoubleDouble.from_parts
  refine spec_bind (isFiniteRefines h) fun b hb => spec_branch hb (fun h1 => ?_) (fun h1 => ?_)
  . refine spec_bind (isFiniteRefines l) fun c hc => spec_branch hc (fun h2 => ?_) (fun h2 => ?_)
    . refine spec_bind (normalizeRefines P hP hsum h l) fun o ho => (spec_ok _).2 ?_
      rw [Primitives.ddFromParts, h1, h2, Bool.and_self, ite_eq_left rfl]
      exact ho
    . -- The low part is not finite.
      refine spec_bind (nonfiniteInputRefines ht) fun e he => (spec_ok _).2 ?_
      rw [Primitives.ddFromParts, h2, Bool.and_false, ite_eq_right Bool.false_ne_true]
      exact he
  . -- The high part is not finite.
    refine spec_bind (nonfiniteInputRefines ht) fun e he => (spec_ok _).2 ?_
    rw [Primitives.ddFromParts, h1, Bool.false_and, ite_eq_right Bool.false_ne_true]
    exact he

/-! ## Access and negation -/

/-- Proves `HighRefines`. -/
public theorem highRefines : HighRefines := by
  intro d
  unfold binary64.double_double.DoubleDouble.high
  exact (spec_ok _).2 rfl

/-- Proves `LowRefines`. -/
public theorem lowRefines : LowRefines := by
  intro d
  unfold binary64.double_double.DoubleDouble.low
  exact (spec_ok _).2 rfl

/-- Proves `DoubleDoubleNegateRefines`. -/
public theorem doubleDoubleNegateRefines : DoubleDoubleNegateRefines := by
  intro d
  have hz : bitsOf binary64.double_double.ZERO = zeroBits false := by
    unfold binary64.double_double.ZERO
    rfl
  unfold binary64.double_double.DoubleDouble.negate
  refine spec_bind (negateRefines d.hi) fun u hu => ?_
  refine spec_bind (isZeroRefines d.lo) fun b hb => spec_branch hb (fun h => ?_) (fun h => ?_)
  . -- A zero low part stays `+0`.
    refine (spec_ok _).2 ?_
    change DoubleDoubleBits.mk (bitsOf u) (bitsOf binary64.double_double.ZERO) =
      DoubleDoubleBits.mk (negateBits (bitsOf d.hi))
        (if isZeroBits (bitsOf d.lo) then zeroBits false else negateBits (bitsOf d.lo))
    rw [h, ite_eq_left rfl, hu, hz]
  . refine spec_bind (negateRefines d.lo) fun v hv => (spec_ok _).2 ?_
    change DoubleDoubleBits.mk (bitsOf u) (bitsOf v) =
      DoubleDoubleBits.mk (negateBits (bitsOf d.hi))
        (if isZeroBits (bitsOf d.lo) then zeroBits false else negateBits (bitsOf d.lo))
    rw [h, ite_eq_right Bool.false_ne_true, hu, hv]

end Kalyx.Proofs.Binary64DoubleDouble.Construction
