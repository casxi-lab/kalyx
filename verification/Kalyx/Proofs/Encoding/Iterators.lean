module

public import Kalyx.Statements.Encoding.Iterators
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Monotonicity
import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.StageTables
import Kalyx.Proofs.Encoding.Stepping
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: iterators, planned proofs

One theorem for each registered statement of `Kalyx.Statements.Encoding.Iterators`, and lemmas
for them.

The theorems are planned: their proofs are `sorry` until a proof pull request proves them,
and `verification/statements.json` registers them as `planned`.
-/

namespace Kalyx.Proofs.Encoding.Iterators

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits containerOverhead storageAdd storageZero)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Monotonicity
open Kalyx.Proofs.Encoding.CompositeValues
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.StageTables
open Kalyx.Proofs.Encoding.Stepping
open Kalyx.Proofs.Encoding.CompositeRoundTrip

/-! ## The rows of a whole input -/

private theorem readSource_tag (read : Reader DataValue) (b : Storage) {t : Byte} (ht : Ne t 0x45)
    (rest : List Byte) : readSource read b (t :: rest) =
      .error (if (ReservedSlot.ofTag? t).isSome then .unsupported else .invalid) := by
  rw [readSource]
  cases ReservedSlot.ofTag? t with
  | some _ => rfl
  | none => rw [need_neg ht]; rfl

private theorem readRow_enumeration (W : WireLimits) (read : Reader DataValue) (b : Storage)
    {t : Byte} (ht : Ne t 0x45) (kind : EnumKind) {m : Nat} (hm : m + 1 <= b.nodes)
    (rest : List Byte) :
    readRow W read 0 b (0x04 :: kind.byte :: encodeNat (m + 1) ++ t :: rest) =
      .error (if (ReservedSlot.ofTag? t).isSome then .unsupported else .invalid) := by
  have hk (bs : List Byte) : readEnumByte EnumKind.ofByte (kind.byte :: bs) = .ok (kind, bs) := by
    cases kind <;> rfl
  have he : readEnumeration read b (kind.byte :: (encodeNat (m + 1) ++ t :: rest)) =
      .error (if (ReservedSlot.ofTag? t).isSome then .unsupported else .invalid) := by
    simp only [readEnumeration, hk, ok_bind, readSize_encodeNat, ite_eq_left hm, readMany,
      readSource_tag read b ht]
    rfl
  change (readEnumeration read b (kind.byte :: (encodeNat (m + 1) ++ t :: rest))).map _ = _
  rw [he]
  rfl

/-! ## Tables that are not those of a tree -/

private theorem exists_bound {A : Type} (f : A -> Nat) (xs : List A) :
    exists n, forall x, x ∈ xs -> f x <= n := by
  induction xs with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨max (f x) n, List.forall_mem_cons.mpr
      ⟨Nat.le_max_left _ _, fun y hy => Nat.le_trans (h y hy) (Nat.le_max_right _ _)⟩⟩

private theorem exists_larger (L : Limits) (n : Nat) : exists L' : Limits, LimitsLe L L' /\
    n <= L'.maxInputBytes /\ n <= L'.maxNodes /\ n <= L'.maxStorageBytes /\
      n <= L'.maxIntegerBits /\ exists d, L'.maxDepth = d + 1 /\ n <= d :=
  ⟨{ maxWork := L.maxWork
     maxInputBytes := L.maxInputBytes + n
     maxOutputBytes := L.maxOutputBytes
     maxDepth := L.maxDepth + n + 1
     maxNodes := L.maxNodes + n
     maxStorageBytes := L.maxStorageBytes + n
     maxIntegerBits := L.maxIntegerBits + n
     maxExponent := L.maxExponent
     maxFrames := L.maxFrames },
    ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_add_right _ (n + 1), Nat.le_add_right _ _,
      Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _⟩,
    Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _,
    _, rfl, Nat.le_add_left _ _⟩

/-- Proves `IteratorCanonicalStages`. -/
public theorem iteratorCanonicalStages : IteratorCanonicalStages := by
  sorry

/-! ## Going on after decoding -/

/-- Proves `IteratorResumption`. -/
public theorem iteratorResumption : IteratorResumption := by
  sorry

end Kalyx.Proofs.Encoding.Iterators
