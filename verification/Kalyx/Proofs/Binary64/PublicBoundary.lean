module

public import Kalyx.Statements.Binary64.PublicBoundary
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: proofs for the public scalar boundary

Proves `PublicScalarBoundary` of `Kalyx.Statements.Binary64.PublicBoundary`.
-/

namespace Kalyx.Proofs.Binary64.PublicBoundary

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits

private theorem toReal_none_iff {F : Format} (a : Fp F) :
    a.toReal = none <-> a = .nan \/ exists n : Bool, a = .inf n := by
  cases a <;> simp [Fp.toReal]

private theorem publicInput_ok_iff (F : Format) (a : Fp F) (x : Real) :
    F.publicInput a = .ok x <-> a.toReal = some x := by
  unfold Format.publicInput
  cases a.toReal <;> simp

private theorem publicInput_error_iff (F : Format) (a : Fp F) (k : ScalarFault) :
    F.publicInput a = .error k <-> k = .outsideDomain /\ a.toReal = none := by
  unfold Format.publicInput
  cases a.toReal <;> simp [eq_comm]

private theorem publicApply_error_iff (F : Format) (op : Fp F -> Fp F -> Fp F) (a b : Fp F)
    (k : ScalarFault) :
    F.publicApply op a b = .error k <->
      k = .outsideDomain /\ (a.toReal = none \/ b.toReal = none) := by
  unfold Format.publicApply Format.publicInput
  cases a.toReal <;> cases b.toReal <;> simp [eq_comm]

/-- A pattern fails the finiteness test of the constructors exactly where its
datum has no real value. -/
private theorem isFiniteBits_eq (w : BitVec 64) :
    isFiniteBits w = (ofBits w).toReal.isSome := by
  rw [Bool.eq_iff_iff]
  exact isFiniteBits_iff w

private theorem ddFromBinary64_error_iff (w : BitVec 64) (k : ScalarFault) :
    ddFromBinary64 w = .error k <-> binary64.publicInput (ofBits w) = .error k := by
  unfold ddFromBinary64 Format.publicInput
  rw [isFiniteBits_eq]
  cases (ofBits w).toReal <;> simp

private theorem ddFromParts_error_iff (P : Primitives) (h l : BitVec 64) (k : ScalarFault) :
    P.ddFromParts h l = .error k <->
      binary64.publicInput (ofBits h) = .error k \/ binary64.publicInput (ofBits l) = .error k := by
  unfold Primitives.ddFromParts Format.publicInput
  rw [isFiniteBits_eq, isFiniteBits_eq]
  cases (ofBits h).toReal <;> cases (ofBits l).toReal <;> simp

/-- Proves `PublicScalarBoundary`. -/
public theorem publicScalarBoundary : PublicScalarBoundary := by
  refine And.intro publicInput_ok_iff (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ddFromBinary64_error_iff ddFromParts_error_iff))))
  . intro F a k
    rw [publicInput_error_iff, toReal_none_iff]
  . intro F a x
    have hv : F.publicResult a = .value x <-> a.toReal = some x := by
      unfold Format.publicResult
      cases a.toReal <;> simp
    refine And.intro hv (And.intro (fun h => toReal_mem (hv.1 h)) ?_)
    rw [<- toReal_none_iff]
    unfold Format.publicResult
    cases a.toReal <;> simp
  . intro F op a b
    refine And.intro (publicApply_error_iff F op a b) (And.intro ?_ ?_)
    . intro x y ha hb
      unfold Format.publicApply Format.publicInput
      rw [ha, hb]
    . intro op' h
      unfold Format.publicApply Format.publicInput
      cases ha : a.toReal with
      | none => rfl
      | some x =>
        cases hb : b.toReal with
        | none => rfl
        | some y => simp only [h a b x y ha hb]

end Kalyx.Proofs.Binary64.PublicBoundary
