module

public import Kalyx.Statements.Binary64.NormalizeRefinement
import Kalyx.Proofs.Binary64.Normalize
import Kalyx.Proofs.Binary64.WordOperations
import Mathlib.Util.CountHeartbeats

/-!
# Positive finite normalization: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64.NormalizeRefinement`, whose type is exactly that statement.

`normalizePositiveRefines` follows the code. On a normal pattern it reads off the
two results. On a subnormal one, the loop of the code continues `shiftLoop` of the
specification from its current significand and exponent, with one step of the bound
left for each unit of the exponent above `-1074`; the bound of 52 steps suffices
because the significand times two to the number of steps left never falls below
`2 ^ 52`. The postcondition of the contract is then that of `normalizePositive`,
proved in `Kalyx.Proofs.Binary64.Normalize`.
-/

namespace Kalyx.Proofs.Binary64.NormalizeRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
open KalyxGen.Binary64Normalization
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Statements.Binary64.NormalizeCode
open Kalyx.Proofs.Binary64.WordOperations

/-! ## The constants of the code and the packed mantissa -/

private theorem fraction_val (x : U64) :
    (x &&& binary64.normalize.FRACTION).val = x.val % 2 ^ 52 :=
  and_low_val x binary64.normalize.FRACTION (k := 52)
    (by unfold binary64.normalize.FRACTION; rfl)

private theorem pack_bits (x : U64) :
    U64.bv (binary64.normalize.ONE.bits ||| (x &&& binary64.normalize.FRACTION)) =
      oneBits ||| (x.bv &&& fracMask) := by
  unfold binary64.normalize.ONE binary64.normalize.FRACTION
  rfl

/-- Packing the masked word packs its fraction field. -/
private theorem pack_normal (x : U64) :
    U64.bv (binary64.normalize.ONE.bits ||| (x &&& binary64.normalize.FRACTION)) =
      packMantissa (x.val % 2 ^ 52) := by
  rw [pack_bits]
  unfold packMantissa fracMask
  exact congrArg (fun w => oneBits ||| w) (ofNat_mod_and_mask x.bv).symm

/-- Packing the masked word packs its value. -/
private theorem pack_significand (x : U64) :
    U64.bv (binary64.normalize.ONE.bits ||| (x &&& binary64.normalize.FRACTION)) =
      packMantissa x.val := by
  rw [pack_bits, packMantissa, ofNat_val]

/-! ## The function -/

/-- Proves `NormalizePositiveRefines`. -/
public theorem normalizePositiveRefines : NormalizePositiveRefines := by
  intro a ha
  -- The postcondition is that of the specification; the results remain.
  suffices h : spec (binary64.normalize.normalize_positive a) fun r =>
      resultOf r = normalizePositive (bitsOf a) by
    refine WP.spec_mono h fun r hr => And.intro hr ?_
    have post := Normalize.positiveNormalization.2.2.2.2.2 (bitsOf a) ha
    rw [<- hr] at post
    exact And.intro post.2.2.1 (And.intro post.2.2.2.1 post.2.2.2.2.1)
  have hrange : 0 < a.bits.val /\ a.bits.val < 2047 * 2 ^ 52 := by
    unfold isPositiveFiniteBits infMag at ha
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ha
    exact ha
  unfold binary64.normalize.normalize_positive normalizePositive
  apply WP.spec_bind (shiftRight_52_spec a.bits)
  intro field hfield
  have hdiv : (bitsOf a).toNat / 2 ^ 52 = field.val := hfield.symm
  have hmod : (bitsOf a).toNat % 2 ^ 52 = a.bits.val % 2 ^ 52 := rfl
  simp only [lift, bind_ok, ne_zero_eq_val, hdiv, hmod, bne_iff_ne]
  by_cases h0 : field.val = 0
  . -- A subnormal pattern: the loop of the code computes `shiftLoop`.
    rw [ite_eq_right (not_not_intro h0), ite_eq_right (not_not_intro h0)]
    have hfraction := fraction_val a.bits
    have hloop : spec (binary64.normalize.normalize_positive_loop
        (a.bits &&& binary64.normalize.FRACTION) (-1022)#i32) fun r =>
        (r.1.val, r.2.val) = shiftLoop 52 (a.bits.val % 2 ^ 52) (-1022) := by
      unfold binary64.normalize.normalize_positive_loop
      apply loop.spec_decr_nat (measure := fun p => (p.2.val + 1074).toNat)
        (inv := fun p => p.1.val < 2 ^ 53 /\ -1074 <= p.2.val /\ p.2.val <= 0 /\
          2 ^ 52 <= p.1.val * 2 ^ (p.2.val + 1074).toNat /\
          shiftLoop (p.2.val + 1074).toNat p.1.val p.2.val =
            shiftLoop 52 (a.bits.val % 2 ^ 52) (-1022))
      . intro p hp
        obtain ⟨s, e⟩ := p
        obtain ⟨hs, he, he0, hreach, hrun⟩ := hp
        dsimp only at hs he he0 hreach hrun
        unfold binary64.normalize.normalize_positive_loop.body
        -- The loop ends at the significand `2 ^ 52`.
        apply WP.spec_bind one_shiftLeft_52_spec
        intro cutoff hcutoff
        by_cases hlt : s.val < 2 ^ 52
        . rw [ite_eq_left (by rw [UScalar.lt_equiv, hcutoff]; exact hlt)]
          obtain ⟨k, hk⟩ : exists k, (e.val + 1074).toNat = k + 1 := by
            refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
            rw [h, Nat.pow_zero, Nat.mul_one] at hreach
            omega
          -- One round doubles the significand and lowers the exponent by one.
          apply WP.spec_bind (shiftLeft_1_spec s (by omega))
          intro s1 hs1
          have hone : (1#i32).val = 1 := rfl
          apply WP.spec_bind (i32_sub_spec e 1#i32 (by omega) (by omega))
          intro e1 he1
          refine (spec_ok _).2 ?_
          dsimp only
          have hk1 : (e1.val + 1074).toNat = k := by omega
          rw [hk, shiftLoop, ite_eq_left hlt] at hrun
          rw [hk] at hreach
          rw [hk1, hk, hs1, he1, hone]
          refine And.intro (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
            (And.intro ?_ hrun)))) (by omega)
          calc 2 ^ 52 <= s.val * 2 ^ (k + 1) := hreach
            _ = 2 * s.val * 2 ^ k := by ring
        . rw [ite_eq_right (by rw [UScalar.lt_equiv, hcutoff]; exact hlt)]
          refine (spec_ok _).2 ?_
          dsimp only
          rw [<- hrun]
          cases (e.val + 1074).toNat with
          | zero => rfl
          | succ k => rw [shiftLoop, ite_eq_right hlt]
      . have hstart : ((-1022)#i32).val = -1022 := rfl
        have hsteps : ((-1022 : Int) + 1074).toNat = 52 := rfl
        dsimp only
        rw [hfraction, hstart, hsteps]
        refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
          (And.intro (Nat.le_mul_of_pos_left _ (by omega)) rfl)))
    apply WP.spec_bind hloop
    intro r hr
    obtain ⟨s, e⟩ := r
    unfold binary64.Binary64.from_bits
    simp only [bind_ok]
    refine (spec_ok _).2 ?_
    rw [<- hr]
    refine Prod.ext ?_ rfl
    simp only [resultOf, bitsOf]
    rw [pack_significand]
  . -- A normal pattern: both results are read off.
    rw [ite_eq_left h0, ite_eq_left h0]
    unfold binary64.Binary64.from_bits
    rw [bind_ok]
    have hcast := hcast_i32_val field (by omega)
    have hbias : (1023#i32).val = 1023 := rfl
    apply WP.spec_bind (i32_sub_spec (UScalar.hcast .I32 field) 1023#i32 (by omega) (by omega))
    intro e he
    refine (spec_ok _).2 (Prod.ext ?_ ?_)
    . simp only [resultOf, bitsOf]
      rw [pack_normal]
    . simp only [resultOf]
      rw [he, hcast, hbias]

/-! ## Vectors -/

/-- Proves `NormalizationVectorWitnesses`. -/
public theorem normalizationVectorWitnesses : NormalizationVectorWitnesses := by
  have hvectors : forall v, List.Mem v normalizationVectors ->
      isPositiveFiniteBits v.1 = true /\ normalizePositive v.1 = v.2 := by
    change forall v, v ∈ normalizationVectors -> _
    decide
  intro v hv
  refine WP.spec_mono (normalizePositiveRefines (patternOf v.1) (hvectors v hv).1) fun r hr => ?_
  exact hr.1.trans (hvectors v hv).2

end Kalyx.Proofs.Binary64.NormalizeRefinement
