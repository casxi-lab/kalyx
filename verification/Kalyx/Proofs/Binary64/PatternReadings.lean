module

public import Kalyx.Spec.Binary64.Bits
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.DirectedRounding
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: patterns read as reals

Helper module of the proofs about directed rounding, intervals and double-double
numbers; it registers nothing. The reading of a pattern is the real value
`(ofBits w).toReal` of its datum. The premises about the fields of a concrete
pattern are decidable, so `by decide` proves them.
-/

namespace Kalyx.Proofs.Binary64.PatternReadings

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.DirectedRounding

/-- The reading of a normal pattern with a clear sign bit. The premise is
decidable for a concrete pattern. -/
public theorem normal_reading {w : BitVec 64} {e f : Nat}
    (h : signBit w = false /\ expField w = e /\ fracField w = f /\ Ne e 0 /\ e < 2047) :
    (ofBits w).toReal = some (((2 ^ 52 + f : Nat) : Real) * (2 : Real) ^ ((e : Int) - 1075)) := by
  obtain ⟨hs, rfl, rfl, h0, h1⟩ := h
  rw [ofBits_toReal w h1, hs]
  simp only [fieldValue, ite_eq_right (fun hc => absurd hc h0)]
  rfl

/-- A normal pattern with a clear sign bit and a zero fraction reads as a power
of two. -/
public theorem pow_reading {w : BitVec 64} {k : Int}
    (h : signBit w = false /\ fracField w = 0 /\ Ne (expField w) 0 /\ expField w < 2047 /\
      (expField w : Int) - 1023 = k) :
    (ofBits w).toReal = some ((2 : Real) ^ k) := by
  obtain ⟨hs, hf, h0, h1, rfl⟩ := h
  rw [normal_reading ⟨hs, rfl, hf, h0, h1⟩,
    show (expField w : Int) - 1023 = 52 + ((expField w : Int) - 1075) by ring, two_zpow_add]
  norm_num

/-- The pattern with the other sign bit reads as the negated value. -/
public theorem neg_reading {v w : BitVec 64} {x : Real} (h : (ofBits v).toReal = some x)
    (hw : w = negateBits v) : (ofBits w).toReal = some (-x) := by
  rw [hw, ofBits_neg]
  exact toReal_neg h

/-- The least positive pattern reads as `2 ^ -1074`. -/
public theorem least_reading :
    (ofBits 0x0000000000000001#64).toReal = some ((2 : Real) ^ (-1074 : Int)) := by
  rw [ofBits_toReal _ (by decide), show signBit 0x0000000000000001#64 = false by decide,
    show expField 0x0000000000000001#64 = 0 by decide,
    show fracField 0x0000000000000001#64 = 1 by decide]
  simp [fieldValue]

/-- `+0` reads as zero. -/
public theorem zero_reading : (ofBits (zeroBits false)).toReal = some 0 := by
  rw [ofBits_zeroBits]
  rfl

/-- A nonzero value has one pattern. -/
public theorem eq_of_reading {v w : BitVec 64} {x : Real} (hv : (ofBits v).toReal = some x)
    (hw : (ofBits w).toReal = some x) (h0 : Ne x 0) : v = w :=
  ofBits_injective_of_ne_nan (eq_of_toReal hv hw h0) (ne_nan_of_toReal hw)

/-- A finite pattern has a reading. -/
public theorem reading_of_finite {w : BitVec 64} (h : isFiniteBits w = true) :
    exists x : Real, (ofBits w).toReal = some x :=
  Option.isSome_iff_exists.1 ((isFiniteBits_iff w).1 h)

/-- A pattern with a reading is finite. -/
public theorem finite_of_reading {w : BitVec 64} {x : Real} (h : (ofBits w).toReal = some x) :
    isFiniteBits w = true :=
  (isFiniteBits_iff w).2 (by rw [h]; rfl)

/-- A pattern with a reading is a zero exactly when the reading is zero. -/
public theorem isZeroBits_of_reading {w : BitVec 64} {x : Real} (h : (ofBits w).toReal = some x) :
    isZeroBits w = true <-> x = 0 := by
  rw [isZeroBits_iff]
  constructor
  . rintro ⟨s, hs⟩
    rw [hs] at h
    exact (Option.some.inj h).symm
  . rintro rfl
    exact zero_of_toReal h

end Kalyx.Proofs.Binary64.PatternReadings
