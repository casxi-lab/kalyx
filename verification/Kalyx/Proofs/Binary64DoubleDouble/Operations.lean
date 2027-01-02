module

public import Kalyx.Statements.Binary64DoubleDouble.Operations
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64DoubleDouble.Construction
import Mathlib.Util.CountHeartbeats

/-!
# Double-double numbers, sums, differences and products: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Operations`, whose type is exactly that
statement.

`addRefines` and `multiplyRefines` unfold their function and walk through it beside the
algorithm of the specification, one call after another with its operands. After its check
a result either is no number, and then both answer `None`, or has the same bits on both
sides, on which the next step computes. `subtractRefines` unfolds its function too, and
takes the negation and the addition by their theorems. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Operations

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64DoubleDouble
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64DoubleDouble.Construction

/-- Proves `AddRefines`. -/
public theorem addRefines : AddRefines := by
  intro P hP hadd hsum a b
  unfold binary64.double_double.DoubleDouble.add Primitives.ddAdd
  -- `s`, the sum of the high parts, and `t`, that of the low parts.
  refine spec_option (normalizeRefines P hP hsum a.hi b.hi) rfl fun s => ?_
  refine spec_option (normalizeRefines P hP hsum a.lo b.lo) rfl fun t => ?_
  -- `c`, the rounded sum of the error of `s` and the high part of `t`.
  refine spec_bind (hadd s.lo t.hi) fun x hx => ?_
  refine spec_option (spec_checked (finiteRefines x) hx) rfl fun c => ?_
  refine spec_option (normalizeRefines P hP hsum s.hi c) rfl fun v => ?_
  -- `w`, the rounded sum of the two remaining errors.
  refine spec_bind (hadd t.lo v.lo) fun y hy => ?_
  refine spec_option (spec_checked (finiteRefines y) hy) rfl fun w => ?_
  exact normalizeRefines P hP hsum v.hi w

/-- The two results of the cut TwoProduct have the data of `P.twoProduct`. -/
private theorem twoProduct_data {P : Primitives} (hP : P.Refines) {v w x y : BitVec 64}
    (h : (ofBits v, ofBits w) = binary64.twoProduct (ofBits x) (ofBits y)) :
    ofBits v = ofBits (P.twoProduct x y).1 /\ ofBits w = ofBits (P.twoProduct x y).2 :=
  have hr := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 x y
  And.intro ((congrArg Prod.fst h).trans hr.2.2.1.symm)
    ((congrArg Prod.snd h).trans hr.2.2.2.symm)

/-- Proves `MultiplyRefines`. -/
public theorem multiplyRefines : MultiplyRefines := by
  intro P hP hadd hmul hfma hsum hprod a b
  unfold binary64.double_double.DoubleDouble.multiply Primitives.ddMul
  -- The rounded product `ch` of the high parts and its error `cl1`.
  refine spec_bind (hprod a.hi b.hi) ?_
  rintro ⟨p, e⟩ hr
  simp only [uncurry_apply_pair]
  have hd := twoProduct_data hP hr
  refine spec_option (spec_checked (finiteRefines p) hd.1) rfl fun ch => ?_
  refine spec_option (spec_checked (finiteRefines e) hd.2) rfl fun cl1 => ?_
  -- The three smaller products, gathered with one rounding each.
  refine spec_bind (hmul a.lo b.lo) fun x hx => ?_
  refine spec_option (spec_checked (finiteRefines x) hx) rfl fun tl0 => ?_
  refine spec_bind (hfma a.hi b.lo tl0) fun y hy => ?_
  refine spec_option (spec_checked (finiteRefines y) hy) rfl fun tl1 => ?_
  refine spec_bind (hfma a.lo b.hi tl1) fun z hz => ?_
  refine spec_option (spec_checked (finiteRefines z) hz) rfl fun cl2 => ?_
  refine spec_bind (hadd cl1 cl2) fun w hw => ?_
  refine spec_option (spec_checked (finiteRefines w) hw) rfl fun cl3 => ?_
  exact normalizeRefines P hP hsum ch cl3

/-- Proves `SubtractRefines`. -/
public theorem subtractRefines : SubtractRefines := by
  intro P hP hadd hsum a b
  unfold binary64.double_double.DoubleDouble.subtract Primitives.ddSub
  refine spec_bind (doubleDoubleNegateRefines b) fun d hd => ?_
  have h := addRefines P hP hadd hsum a d
  rwa [hd] at h

end Kalyx.Proofs.Binary64DoubleDouble.Operations
