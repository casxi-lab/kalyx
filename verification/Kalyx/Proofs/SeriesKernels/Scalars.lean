module

public import Aeneas
import all Aeneas.Std.Scalar.Ops.Add
import all Aeneas.Std.Scalar.SaturatingOps
import Mathlib.Util.CountHeartbeats

/-!
# Machine integers and results in the proofs of the elementary kernels

Facts about the integers of Aeneas and about its `Result`, which the proofs of
`Kalyx.Proofs.SeriesKernels` share: the casts, the sums and the negations of the
code at the values that they take there, and what follows if a sequence of calls
returned normally. Nothing here names the extracted code.
-/

namespace Kalyx.Proofs.SeriesKernels.Scalars

open Aeneas Aeneas.Std Result

/-! ## Results -/

/-- A computation that meets a postcondition returns a value that meets it. -/
public theorem ok_of_spec {A : Type} {m : Result A} {p : A → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis _ _ => simp at h
  | div => simp at h

/-- If a sequence of calls returned, its first call returned. -/
public theorem ok_of_bind {A B : Type} {m : Result A} {f : A → Result B} {y : B}
    (h : Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis _ _ => simp at h
  | div => simp at h

/-! ## Sums, negations and the remainder -/

/-- The `u32` after one that is not the largest. -/
public theorem u32_succ (x : U32) (h : x.val + 1 < 2 ^ 32) :
    ∃ y : U32, x + 1#u32 = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨y, hy, hv⟩ := ok_of_spec (U32.add_spec (x := x) (y := 1#u32) (by scalar_tac))
  exact ⟨y, hy, by simpa using hv⟩

/-- After the largest `u32`, the sum fails. -/
public theorem u32_succ_overflow (x : U32) (h : x.val + 1 = 2 ^ 32) :
    x + 1#u32 = fail .integerOverflow := by
  change UScalar.add x 1#u32 = fail .integerOverflow
  unfold UScalar.add UScalar.tryMk
  have hnone : UScalar.tryMkOpt .U32 (x.val + (1#u32 : U32).val) = none := by
    have hq := UScalar.tryMkOpt_eq .U32 (x.val + (1#u32 : U32).val)
    cases ho : UScalar.tryMkOpt .U32 (x.val + (1#u32 : U32).val) with
    | none => rfl
    | some z =>
      rw [ho] at hq
      have hib := hq.2
      have h1 : (1#u32 : U32).val = 1 := by rfl
      simp only [UScalar.inBounds, UScalarTy.U32_numBits_eq, h1] at hib
      omega
  rw [hnone]
  rfl

/-- The negation of an `i64` above the least one is exact. -/
public theorem neg_ok (x : I64) (h : -2 ^ 63 < x.val) :
    ∃ r : I64, (-. x) = ok r ∧ r.val = -x.val := by
  refine ok_of_spec (HNeg.hNeg.step x ?_)
  rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]
  omega

/-- `s + 1`, saturating, is exact for the absolute value of an `i64`. -/
public theorem saturating_succ (s : U64) (h : s.val ≤ 2 ^ 63) :
    (core.num.U64.saturating_add s 1#u64).val = s.val + 1 := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  simp only [UScalar.max, UScalarTy.U64_numBits_eq]
  have h1 : (1#u64 : U64).bv.toNat = 1 := by rfl
  have h2 : s.bv.toNat = s.val := rfl
  rw [h1, h2]
  omega

/-- The test of the code for an odd index. -/
public theorem usize_odd (i : Usize) :
    ∃ m : Usize, i % 2#usize = ok m ∧ (m = 1#usize ↔ i.val % 2 = 1) := by
  obtain ⟨m, hm, hv⟩ := ok_of_spec (Usize.rem_spec i (y := 2#usize) (by simp))
  have hv' : m.val = i.val % 2 := by simpa using hv
  refine ⟨m, hm, ?_⟩
  rw [← hv']
  constructor
  · rintro rfl
    simp
  · intro h
    scalar_tac

/-! ## Casts and the width of `usize` -/

/-- A `usize` holds every `u32`. -/
public theorem u32_max_le_usize : (2 : Nat) ^ 32 - 1 ≤ 2 ^ System.Platform.numBits - 1 := by
  cases System.Platform.numBits_eq <;> simp [*]

/-- Two `u64` of one value are equal. -/
public theorem u64_ext {a b : U64} (h : a.val = b.val) : a = b :=
  UScalar.eq_of_val_eq h

/-- A `u64` holds every `usize`. -/
public theorem usize_lt (i : Usize) : i.val < 2 ^ 64 := by
  have := i.hBounds
  have h : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    apply Nat.pow_le_pow_right (by decide)
    cases System.Platform.numBits_eq <;> simp [*]
  omega

/-- A `usize` as a `u64`. -/
public theorem cast_usize (i : Usize) : (UScalar.cast .U64 i : U64).val = i.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simpa using usize_lt i)

/-- The largest `usize`, as a `u64`. -/
public theorem cast_usize_max :
    (UScalar.cast .U64 core.num.Usize.MAX : U64).val = 2 ^ System.Platform.numBits - 1 := by
  have h : (core.num.Usize.MAX : Usize).val = 2 ^ System.Platform.numBits - 1 := by
    simp [core.num.Usize.MAX, Usize.max, Usize.numBits]
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _
    (by cases System.Platform.numBits_eq <;> simp [*]), h]

/-- A `u64` that a `usize` holds, as a `usize`. -/
public theorem cast_u64_usize (s : U64) (h : s.val ≤ 2 ^ System.Platform.numBits - 1) :
    (UScalar.cast .Usize s : Usize).val = s.val := by
  have h0 : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  refine UScalar.cast_val_mod_pow_of_inBounds_eq _ _ ?_
  rw [UScalarTy.Usize_numBits_eq]
  omega

/-- A `u64` as a `usize`, cut off if need be, is not greater. -/
public theorem cast_u64_usize_le (s : U64) : (UScalar.cast .Usize s : Usize).val ≤ s.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_le _ _

/-- A `u32` as an `i64`. -/
public theorem hcast_u32 (bits : U32) : (UScalar.hcast .I64 bits : I64).val = bits.val := by
  have h : bits.val < 2 ^ 32 := by scalar_tac
  simp only [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- A `u64` that an `i64` holds, as an `i64`. -/
public theorem hcast_u64 (x : U64) (h : x.val ≤ 2 ^ 63 - 1) :
    (UScalar.hcast .I64 x : I64).val = x.val := by
  simp only [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- The largest `i64`, as a `u64`. -/
public theorem cast_i64_max : (IScalar.hcast .U64 core.num.I64.MAX : U64).val = 2 ^ 63 - 1 := by
  simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
  have h : (core.num.I64.MAX : I64).val = 2 ^ 63 - 1 := by simp [core.num.I64.MAX, I64.rMax]
  rw [h]
  omega

/-- The exponent of the stop threshold, as the code computes it. -/
public theorem stop_exponent (bits : U32) :
    ∃ i e : I64, (-. (UScalar.hcast .I64 bits : I64)) = ok i ∧ i - 4#i64 = ok e ∧
      e.val = -(bits.val : Int) - 4 := by
  have hb : bits.val < 2 ^ 32 := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := neg_ok (UScalar.hcast .I64 bits) (by rw [hcast_u32]; omega)
  rw [hcast_u32] at hiv
  obtain ⟨e, he, hev⟩ := ok_of_spec (I64.sub_spec (x := i) (y := 4#i64)
    (by rw [hiv]; scalar_tac) (by rw [hiv]; scalar_tac))
  exact ⟨i, e, hi, he, by rw [hev, hiv]; simp⟩

end Kalyx.Proofs.SeriesKernels.Scalars
