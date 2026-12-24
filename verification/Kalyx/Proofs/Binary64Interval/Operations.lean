module

public import Kalyx.Statements.Binary64Interval.Operations
import Kalyx.Proofs.Binary64Interval.BitFunctions
import Kalyx.Proofs.Binary64Interval.Endpoints
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, sums, differences and products: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.Operations`, whose type is exactly that statement.

Each theorem unfolds the operation of the code and follows its calls. For the product,
`selectedProducts` writes the choice of the endpoints as the code makes it: its tests
are those of the code in their order, which is not the order of the specification.
`intervalMul_eq` joins the two and speaks of patterns alone. The lemmas on `Result`
hold for any functions in the place of those that the code calls.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Operations

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Interval
open Kalyx.Proofs.Binary64Interval.BitFunctions
open Kalyx.Proofs.Binary64Interval.Endpoints

/-! ## Sums and differences -/

/-- Proves `IntervalAddRefines`. -/
public theorem intervalAddRefines : IntervalAddRefines := by
  intro P hP I J
  unfold binary64.interval.Binary64Interval.add
  -- The lower result of the sum of the lower endpoints.
  refine spec_bind (hP I.lower J.lower) ?_
  rintro ⟨l, _⟩ hl
  rw [uncurry_apply_pair]
  -- The upper result of the sum of the upper endpoints.
  refine spec_bind (hP I.upper J.upper) ?_
  rintro ⟨_, u⟩ hu
  rw [uncurry_apply_pair]
  exact spec_mono (endpointsRefines l u) fun K hK =>
    sameData_of_endpoints hK (Prod.mk.inj hl).1 (Prod.mk.inj hu).2

/-- Proves `IntervalSubtractRefines`. -/
public theorem intervalSubtractRefines : IntervalSubtractRefines := by
  intro P hP I J
  unfold binary64.interval.Binary64Interval.subtract
  -- The lower result of the lower endpoint minus the opposite one.
  refine spec_bind (hP I.lower J.upper) ?_
  rintro ⟨l, _⟩ hl
  rw [uncurry_apply_pair]
  -- The upper result of the upper endpoint minus the opposite one.
  refine spec_bind (hP I.upper J.lower) ?_
  rintro ⟨_, u⟩ hu
  rw [uncurry_apply_pair]
  exact spec_mono (endpointsRefines l u) fun K hK =>
    sameData_of_endpoints hK (Prod.mk.inj hl).1 (Prod.mk.inj hu).2

/-! ## Products -/

/-- The endpoints of the product of `[a, b]` and `[c, d]` before their zeros are
normalized, selected by the tests of the code in the order of the code. -/
private def selectedProducts (P : Primitives) (a b c d : BitVec 64) :
    Prod (BitVec 64) (BitVec 64) :=
  if lessBits a (zeroBits false) then
    if lessBits (zeroBits false) b then
      if lessBits c (zeroBits false) then
        if lessBits (zeroBits false) d then
          (minimumBits (P.endpointProduct a d).1 (P.endpointProduct b c).1,
            maximumBits (P.endpointProduct a c).2 (P.endpointProduct b d).2)
        else ((P.endpointProduct b c).1, (P.endpointProduct a c).2)
      else ((P.endpointProduct a d).1, (P.endpointProduct b d).2)
    else if lessBits c (zeroBits false) then
      if lessBits (zeroBits false) d then ((P.endpointProduct a d).1, (P.endpointProduct a c).2)
      else ((P.endpointProduct b d).1, (P.endpointProduct a c).2)
    else ((P.endpointProduct a d).1, (P.endpointProduct b c).2)
  else if lessBits c (zeroBits false) then
    if lessBits (zeroBits false) d then ((P.endpointProduct b c).1, (P.endpointProduct b d).2)
    else ((P.endpointProduct b c).1, (P.endpointProduct a d).2)
  else ((P.endpointProduct a c).1, (P.endpointProduct b d).2)

/-- The specification selects the same endpoints. -/
private theorem intervalMul_eq (P : Primitives) (a b c d : BitVec 64) :
    P.intervalMul (IntervalBits.mk a b) (IntervalBits.mk c d) =
      intervalEndpoints (selectedProducts P a b c d).1 (selectedProducts P a b c d).2 := by
  unfold Primitives.intervalMul selectedProducts
  dsimp only
  cases lessBits a (zeroBits false) <;> cases lessBits (zeroBits false) b <;>
    cases lessBits c (zeroBits false) <;> cases lessBits (zeroBits false) d <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]

/-- A test `b` of the code whose value is the test `c` of the specification: each
branch gives the pair that the specification has there. -/
private theorem spec_select {b c : Bool} {x y : Result (Prod Datum Datum)}
    {s t : Prod (BitVec 64) (BitVec 64)} (h : b = c) (hx : spec x (SamePair s))
    (hy : spec y (SamePair t)) :
    spec (if b then x else y) (SamePair (if c then s else t)) :=
  spec_branch h (fun hc => by rw [hc]; exact hx) (fun hc => by rw [hc]; exact hy)

/-- The lower result of one call and the upper result of the next. -/
private theorem spec_outer {f g : Result (Prod Datum Datum)}
    {s t : Prod (BitVec 64) (BitVec 64)} (hf : spec f (SamePair s)) (hg : spec g (SamePair t)) :
    spec (Std.bind f (uncurry fun l _ => Std.bind g (uncurry fun _ u => ok (l, u))))
      (SamePair (s.1, t.2)) := by
  refine spec_bind hf ?_
  rintro ⟨l, _⟩ hl
  rw [uncurry_apply_pair]
  refine spec_bind hg ?_
  rintro ⟨_, u⟩ hu
  rw [uncurry_apply_pair]
  exact (spec_ok _).2 (Prod.ext (Prod.mk.inj hl).1 (Prod.mk.inj hu).2)

/-- The lesser of the lower results of two calls and the greater of the upper results
of two more. -/
private theorem spec_extremes {f1 f2 g1 g2 : Result (Prod Datum Datum)}
    {least greatest : Datum -> Datum -> Result Datum} {s1 s2 t1 t2 : Prod (BitVec 64) (BitVec 64)}
    (h1 : spec f1 (SamePair s1)) (h2 : spec f2 (SamePair s2))
    (hl : forall a b, spec (least a b) fun r => bitsOf r = minimumBits (bitsOf a) (bitsOf b))
    (h3 : spec g1 (SamePair t1)) (h4 : spec g2 (SamePair t2))
    (hg : forall a b, spec (greatest a b) fun r => bitsOf r = maximumBits (bitsOf a) (bitsOf b)) :
    spec (Std.bind f1 (uncurry fun a _ => Std.bind f2 (uncurry fun b _ =>
        Std.bind (least a b) fun l =>
          Std.bind g1 (uncurry fun _ c => Std.bind g2 (uncurry fun _ d =>
            Std.bind (greatest c d) fun u => ok (l, u))))))
      (SamePair (minimumBits s1.1 s2.1, maximumBits t1.2 t2.2)) := by
  refine spec_bind h1 ?_
  rintro ⟨a, _⟩ ha
  rw [uncurry_apply_pair]
  refine spec_bind h2 ?_
  rintro ⟨b, _⟩ hb
  rw [uncurry_apply_pair]
  refine spec_bind (hl a b) fun l hl => ?_
  refine spec_bind h3 ?_
  rintro ⟨_, c⟩ hc
  rw [uncurry_apply_pair]
  refine spec_bind h4 ?_
  rintro ⟨_, d⟩ hd
  rw [uncurry_apply_pair]
  refine spec_bind (hg c d) fun u hu => (spec_ok _).2 (Prod.ext ?_ ?_)
  . exact (congrArg ofBits hl).trans (minimumBits_data (Prod.mk.inj ha).1 (Prod.mk.inj hb).1)
  . exact (congrArg ofBits hu).trans (maximumBits_data (Prod.mk.inj hc).2 (Prod.mk.inj hd).2)

/-- Proves `IntervalMultiplyRefines`. -/
public theorem intervalMultiplyRefines : IntervalMultiplyRefines := by
  intro P hP I J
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
  have product (a b : Datum) : spec (binary64.interval.product a b)
      (SamePair (P.endpointProduct (bitsOf a) (bitsOf b))) := productRefines P hP a b
  unfold binary64.interval.Binary64Interval.multiply
  refine spec_bind (below I.lower) fun b1 h1 => ?_
  refine spec_bind (Pₘ := SamePair
    (selectedProducts P (bitsOf I.lower) (bitsOf I.upper) (bitsOf J.lower) (bitsOf J.upper))) ?_ ?_
  . unfold selectedProducts
    refine spec_select h1 ?_ ?_
    . refine spec_bind (above I.upper) fun b2 h2 => spec_select h2 ?_ ?_
      . -- The lower endpoint of `I` is below zero and the upper one above it.
        refine spec_bind (below J.lower) fun b3 h3 => spec_select h3 ?_ ?_
        . refine spec_bind (above J.upper) fun b4 h4 => spec_select h4 ?_ ?_
          . exact spec_extremes (product I.lower J.upper) (product I.upper J.lower) minimumRefines
              (product I.lower J.lower) (product I.upper J.upper) maximumRefines
          . exact spec_outer (product I.upper J.lower) (product I.lower J.lower)
        . exact spec_outer (product I.lower J.upper) (product I.upper J.upper)
      . -- The upper endpoint of `I` is not above zero.
        refine spec_bind (below J.lower) fun b3 h3 => spec_select h3 ?_ ?_
        . refine spec_bind (above J.upper) fun b4 h4 => spec_select h4 ?_ ?_
          . exact spec_outer (product I.lower J.upper) (product I.lower J.lower)
          . exact spec_outer (product I.upper J.upper) (product I.lower J.lower)
        . exact spec_outer (product I.lower J.upper) (product I.upper J.lower)
    . -- The lower endpoint of `I` is not below zero.
      refine spec_bind (below J.lower) fun b2 h2 => spec_select h2 ?_ ?_
      . refine spec_bind (above J.upper) fun b3 h3 => spec_select h3 ?_ ?_
        . exact spec_outer (product I.upper J.lower) (product I.upper J.upper)
        . exact spec_outer (product I.upper J.lower) (product I.lower J.upper)
      . exact spec_outer (product I.lower J.lower) (product I.upper J.upper)
  . rintro ⟨l, u⟩ h
    simp only [uncurry_apply_pair]
    refine spec_mono (endpointsRefines l u) fun K hK => ?_
    change SameData K (P.intervalMul (IntervalBits.mk (bitsOf I.lower) (bitsOf I.upper))
      (IntervalBits.mk (bitsOf J.lower) (bitsOf J.upper)))
    rw [intervalMul_eq]
    exact sameData_of_endpoints hK (Prod.mk.inj h).1 (Prod.mk.inj h).2

end Kalyx.Proofs.Binary64Interval.Operations
