module

public import Kalyx.Statements.Binary64.EftRefinement
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.ConcreteRoundings
import Kalyx.Proofs.Binary64.TwoSumExact
import Kalyx.Proofs.Binary64.TwoProductExact
import Mathlib.Util.CountHeartbeats

/-!
# Error-free transformations: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64.EftRefinement`, whose type is exactly that statement.

`twoSumRefines` and `twoProductRefines` follow the generated code call by call:
each step names the operands of its call, so an edit of the source that changes
an operand or an operation fails at that step. The exactness theorems compose
them with the proofs of `Kalyx.Proofs.Binary64.TwoSumExact` and
`Kalyx.Proofs.Binary64.TwoProductExact` about every format. This module does not
import the proofs about the integer code: an error in one of the two then leaves
the other to be checked. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64.EftRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Eft
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Statements.Binary64.EftCode
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.ConcreteRoundings
open Kalyx.Proofs.Binary64.TwoSumExact
open Kalyx.Proofs.Binary64.TwoProductExact

/-! ## The premises -/

/-- A small natural number is representable. -/
private theorem nat_mem {n : Nat} (h : n <= 4) : binary64.repr (n : Real) := by
  have := int_mem binary64 n (by rw [abs_of_nonneg (by omega)]; norm_num [binary64]; omega)
  exact_mod_cast this

/-- Data with different values are different. -/
private theorem ne_of_values {a b : Fp binary64} {x y : Real} (ha : a.toReal = some x)
    (hb : b.toReal = some y) (h : Ne x y) : Ne a b := by
  rintro rfl
  exact h (Option.some.inj (ha.symm.trans hb))

/-- Proves `PremisesSatisfiable`. -/
public theorem premisesSatisfiable : PremisesSatisfiable := by
  constructor
  . obtain ⟨P, hP⟩ := primitiveRefinementBoundary.1
    exact ⟨P, fun a b => ok (patternOf (P.add (bitsOf a) (bitsOf b))),
      fun a b => ok (patternOf (P.sub (bitsOf a) (bitsOf b))),
      fun a b => ok (patternOf (P.mul (bitsOf a) (bitsOf b))),
      fun a b c => ok (patternOf (P.fma (bitsOf a) (bitsOf b) (bitsOf c))), hP,
      fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl,
      fun _ _ => (spec_ok _).2 rfl, fun _ _ _ => (spec_ok _).2 rfl⟩
  . intro P hP
    have h1 := ofBits_one_toReal
    have h2 : (ofBits 0x4000000000000000#64).toReal = some 2 := by
      simpa using pow_reading (w := 0x4000000000000000#64) (k := 1) (by decide)
    let one := patternOf 0x3ff0000000000000#64
    let two := patternOf 0x4000000000000000#64
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun add mul hadd hmul h => ?_⟩
    . have hs := add_toReal binary64 .nearestEven h1 h1
        (by exact_mod_cast nat_mem (n := 2) (by decide))
      have hr := (spec_ok _).1 (h one one)
      exact ne_of_values h1 hs (by norm_num) (hr.trans (hP.1 _ _))
    . have hs := sub_toReal binary64 .nearestEven h1 h1
        (by rw [sub_self]; exact zero_mem binary64)
      have hr := (spec_ok _).1 (h one one)
      exact ne_of_values h1 hs (by norm_num) (hr.trans (hP.2.1 _ _))
    . have hs := mul_toReal binary64 .nearestEven h2 h2
        (by exact_mod_cast nat_mem (n := 4) (by decide))
      have hr := (spec_ok _).1 (h two two)
      exact ne_of_values h2 hs (by norm_num) (hr.trans (hP.2.2.1 _ _))
    . have hs := fma_toReal binary64 .nearestEven h1 h1 h1
        (by exact_mod_cast nat_mem (n := 2) (by decide))
      have hr := (spec_ok _).1 (h one one one)
      exact ne_of_values h1 hs (by norm_num) (hr.trans (hP.2.2.2.2.2 _ _ _))
    . have hsplit : forall a c : Datum, spec (do let p <- mul a a; add p c) fun r =>
          datumOf r = binary64.add .nearestEven
            (binary64.mul .nearestEven (datumOf a) (datumOf a)) (datumOf c) := by
        intro a c
        apply spec_bind (hmul a a)
        intro p hp
        refine spec_mono (hadd p c) fun r hr => ?_
        have hp : ofBits (bitsOf p) = _ := hp
        rw [hr, hP.1, hp, hP.2.2.1]
        rfl
      let a := patternOf 0x3ff0000000000001#64
      let c := patternOf 0xbff0000000000002#64
      obtain ⟨r, hr1, hr2⟩ := spec_exists (spec_and (hsplit a c) (h a a c))
      exact split_fma (hr1.symm.trans (hr2.trans (hP.2.2.2.2.2 _ _ _)))

/-! ## The transformations -/

/-- `negate` returns the negated datum, NaN included. -/
private theorem negate_datum (a : Datum) :
    spec (binary64.negate a) fun r => datumOf r = (datumOf a).neg := by
  unfold binary64.negate
  simp only [lift, bind_ok]
  refine (spec_ok _).2 ?_
  have h : (a.bits ^^^ binary64.SIGN).bv = negateBits a.bits.bv := by
    unfold binary64.SIGN
    exact UScalar.bv_xor _ _
  exact (congrArg ofBits h).trans (ofBits_neg _)

/-- Proves `TwoSumRefines`. -/
public theorem twoSumRefines : TwoSumRefines := by
  intro P hP hadd hsub a b
  have sum : forall {u v r : Datum}, datumOf r = ofBits (P.add (bitsOf u) (bitsOf v)) ->
      datumOf r = binary64.add .nearestEven (datumOf u) (datumOf v) := fun h => h.trans (hP.1 _ _)
  have difference : forall {u v r : Datum}, datumOf r = ofBits (P.sub (bitsOf u) (bitsOf v)) ->
      datumOf r = binary64.sub .nearestEven (datumOf u) (datumOf v) :=
    fun h => h.trans (hP.2.1 _ _)
  unfold binary64.error_free.two_sum
  apply spec_bind (hadd a b)
  intro s hs
  apply spec_bind (hsub s a)
  intro b_virtual hb_virtual
  apply spec_bind (hsub s b_virtual)
  intro a_virtual ha_virtual
  apply spec_bind (hsub a a_virtual)
  intro a_error ha_error
  apply spec_bind (hsub b b_virtual)
  intro b_error hb_error
  apply spec_bind (hadd a_error b_error)
  intro e he
  refine (spec_ok _).2 ?_
  unfold Format.twoSum
  simp only
  rw [<- sum hs, <- difference hb_virtual, <- difference ha_virtual, <- difference ha_error,
    <- difference hb_error, <- sum he]

/-- Proves `TwoProductRefines`. -/
public theorem twoProductRefines : TwoProductRefines := by
  intro P hP hmul hfma a b
  unfold binary64.error_free.two_product
  apply spec_bind (hmul a b)
  intro p hp
  apply spec_bind (negate_datum p)
  intro n hn
  apply spec_bind (hfma a b n)
  intro e he
  refine (spec_ok _).2 ?_
  have h1 : datumOf p = binary64.mul .nearestEven (datumOf a) (datumOf b) :=
    hp.trans (hP.2.2.1 _ _)
  have h2 : datumOf e = binary64.fma .nearestEven (datumOf a) (datumOf b) (datumOf n) :=
    he.trans (hP.2.2.2.2.2 _ _ _)
  unfold Format.twoProduct
  simp only
  rw [h2, hn, h1]

/-! ## Exactness -/

/-- Proves `TwoSumExactHolds`. -/
public theorem twoSumExactHolds : TwoSumExactHolds := by
  refine ⟨twoSum_exact, fun P hP hadd hsub a b x y ha hb => ?_⟩
  refine spec_mono (twoSumRefines P hP hadd hsub a b) fun r hr s e hs he => ?_
  refine twoSum_exact binary64 (datumOf a) (datumOf b) x y s e ha hb ?_ ?_
  . rwa [<- hr]
  . rwa [<- hr]

/-- Proves `TwoProductExactHolds`. -/
public theorem twoProductExactHolds : TwoProductExactHolds := by
  refine ⟨twoProduct_exact, fun P hP hmul hfma a b x y ha hb hxy => ?_⟩
  refine spec_mono (twoProductRefines P hP hmul hfma a b) fun r hr s e hs he => ?_
  refine twoProduct_exact binary64 (datumOf a) (datumOf b) x y s e ha hb hxy ?_ ?_
  . rwa [<- hr]
  . rwa [<- hr]

end Kalyx.Proofs.Binary64.EftRefinement
