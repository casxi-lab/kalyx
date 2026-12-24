module

public import Mathlib.Data.Nat.Size
public import Kalyx.Spec.Enclosures.Series
import Kalyx.Proofs.Enclosures.Series
import Mathlib.Util.CountHeartbeats

/-!
# Real numbers in the proofs of the elementary kernels

What the proofs about the kernels need of real and rational numbers: the size of a
fraction for the refinement of `floor_log2`, and all of it for the proof that the
kernels enclose the true values. The bounds of the remainders and the identities of
the reductions are taken from
`Kalyx.Proofs.Enclosures.Series.elementarySeriesContracts`, and stated for the
numbers that the code holds, which are rational, and in the order of its operations.
The rest is proved here directly: the steps of the series, the ranges of the reduced
arguments, the arctangent of a negative argument, Machin's formula and the size of a
fraction. Nothing here names the extracted code.

- The remainders: a tail bound that is at least the multiple of the next term by
  `tailMultiplier` bounds the remainder on the side, or on both sides, that
  `Remainder.lower` names.
- The steps: how one term of a series and one partial sum follow from the ones
  before them.
- The reductions: halving and squaring, the inverse, the powers of two and
  `log 2`, the three ranges of the arctangent, and Machin's formula.
- The size of a fraction, from the bit lengths of its two parts, for the binary
  logarithm.
-/

namespace Kalyx.Proofs.SeriesKernels.RealBounds

open Kalyx.Spec.Enclosures
open Kalyx.Proofs.Enclosures.Series (elementarySeriesContracts)

/-! ## Rational bounds as real ones -/

private theorem real_nonneg {v : ℚ} (h : 0 ≤ v) : (0 : ℝ) ≤ v :=
  Rat.cast_nonneg.mpr h

private theorem real_le_half {v : ℚ} (h : v ≤ 1 / 2) : (v : ℝ) ≤ 1 / 2 := by
  have h1 : (v : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr h
  rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h1

private theorem real_third : ((1 / 3 : ℚ) : ℝ) = 1 / 3 := by
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

/-! ## The remainders of the three series -/

/-- After the terms up to `n`, the rest of the exponential series at `v` in `[0, 1/2]`
lies between 0 and a bound that is at least twice the next term. -/
public theorem exp_remainder {v t : ℚ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) {n : ℕ}
    (ht : (tailMultiplier .expSeries : ℝ) * expSeriesTerm v (n + 1) ≤ t) :
    (Remainder.nonnegative.lower t : ℝ) ≤
        Real.exp v - (Finset.range (n + 1)).sum (expSeriesTerm v) ∧
      Real.exp v - (Finset.range (n + 1)).sum (expSeriesTerm v) ≤ t := by
  obtain ⟨-, hseries, -⟩ := elementarySeriesContracts
  obtain ⟨hl, hu⟩ := hseries (v : ℝ) (real_nonneg h0) (real_le_half h1) n
  refine ⟨?_, hu.trans ht⟩
  change ((0 : ℚ) : ℝ) ≤ _
  rwa [Rat.cast_zero]

/-- After `n` terms, the rest of the logarithm series at `v` in `[0, 1/3]` lies between
0 and a bound that is at least three times half the next term. The partial sum is
halved and doubled, as the code does it. -/
public theorem log_remainder {v t : ℚ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 3) {n : ℕ}
    (ht : (tailMultiplier .logSeries : ℝ) * (logSeriesTerm v n / 2) ≤ t) :
    (Remainder.nonnegative.lower t : ℝ) ≤ Real.log (1 + v) - Real.log (1 - v) -
        (Finset.range n).sum (logSeriesTerm v) / 2 * 2 ∧
      Real.log (1 + v) - Real.log (1 - v) -
        (Finset.range n).sum (logSeriesTerm v) / 2 * 2 ≤ t := by
  obtain ⟨-, -, -, -, hseries, -⟩ := elementarySeriesContracts
  have h1' : (v : ℝ) ≤ 1 / 3 := by
    rw [← real_third]
    exact Rat.cast_le.mpr h1
  obtain ⟨hl, hu⟩ := hseries (v : ℝ) (real_nonneg h0) h1' n
  have whole : ∀ s : ℝ, s / 2 * 2 = s := fun s => by ring
  have half : logSeriesTerm v n / 2 = (v : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
    unfold logSeriesTerm
    ring
  rw [half] at ht
  rw [whole]
  refine ⟨?_, hu.trans ht⟩
  change ((0 : ℚ) : ℝ) ≤ _
  rwa [Rat.cast_zero]

/-- After `n` terms, the rest of the arctangent series at `v` in `[0, 1/2]` is, on
either side of 0, at most a bound that is at least twice the next term. -/
public theorem atan_remainder {v t : ℚ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) {n : ℕ}
    (ht : (tailMultiplier .atanSeries : ℝ) * atanSeriesTerm v n ≤ t) :
    (Remainder.symmetric.lower t : ℝ) ≤ Real.arctan v -
        (Finset.range n).sum (fun k => (-1 : ℝ) ^ k * atanSeriesTerm v k) ∧
      Real.arctan v -
        (Finset.range n).sum (fun k => (-1 : ℝ) ^ k * atanSeriesTerm v k) ≤ t := by
  obtain ⟨-, -, -, -, -, -, -, hseries, -⟩ := elementarySeriesContracts
  have h := ((hseries (v : ℝ) (real_nonneg h0) (real_le_half h1)).2.2 n).trans ht
  refine ⟨?_, (abs_le.mp h).2⟩
  change ((-t : ℚ) : ℝ) ≤ _
  rw [Rat.cast_neg]
  exact (abs_le.mp h).1

/-! ## One step of a series -/

/-- The exponential series starts at 1. -/
public theorem exp_term_zero (x : ℝ) : expSeriesTerm x 0 = 1 := by
  simp [expSeriesTerm]

/-- The next term of the exponential series: the term times `x`, over `n + 1`. -/
public theorem exp_term_succ (x : ℝ) (n : ℕ) :
    expSeriesTerm x n * x / (((n + 1 : ℕ) : ℚ) : ℝ) = expSeriesTerm x (n + 1) := by
  unfold expSeriesTerm
  rw [Rat.cast_natCast, Nat.factorial_succ, pow_succ, Nat.cast_mul, div_mul_eq_mul_div,
    div_div, mul_comm (Nat.factorial n : ℝ)]

/-- A term of the logarithm series, halved: the power over `2 * n + 1`. -/
public theorem log_term_half (x : ℝ) (n : ℕ) :
    x ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℚ) : ℝ) = logSeriesTerm x n / 2 := by
  unfold logSeriesTerm
  rw [Rat.cast_natCast]
  push_cast
  ring

/-- A term of the arctangent series without its sign: the power over `2 * n + 1`. -/
public theorem atan_term (x : ℝ) (n : ℕ) :
    x ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℚ) : ℝ) = atanSeriesTerm x n := by
  unfold atanSeriesTerm
  rw [Rat.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- The next odd power. -/
public theorem odd_power_succ (x : ℝ) (n : ℕ) :
    x ^ (2 * n + 1) * x ^ 2 = x ^ (2 * (n + 1) + 1) := by
  ring

/-- The next partial sum of the logarithm series, halved. -/
public theorem log_sum_succ (x : ℝ) (n : ℕ) :
    (Finset.range n).sum (logSeriesTerm x) / 2 + logSeriesTerm x n / 2 =
      (Finset.range (n + 1)).sum (logSeriesTerm x) / 2 := by
  rw [Finset.sum_range_succ, add_div]

/-- The next partial sum of the arctangent series: a difference at an odd step, a sum
at an even one. -/
public theorem atan_sum_succ (x : ℝ) (n : ℕ) :
    (n % 2 = 1 →
      (Finset.range n).sum (fun k => (-1 : ℝ) ^ k * atanSeriesTerm x k) - atanSeriesTerm x n =
        (Finset.range (n + 1)).sum (fun k => (-1 : ℝ) ^ k * atanSeriesTerm x k)) ∧
    (¬ n % 2 = 1 →
      (Finset.range n).sum (fun k => (-1 : ℝ) ^ k * atanSeriesTerm x k) + atanSeriesTerm x n =
        (Finset.range (n + 1)).sum (fun k => (-1 : ℝ) ^ k * atanSeriesTerm x k)) := by
  constructor
  · intro h
    have hn : (-1 : ℝ) ^ n = -1 := (Nat.odd_iff.mpr h).neg_one_pow
    rw [Finset.sum_range_succ, hn]
    ring
  · intro h
    have hn : (-1 : ℝ) ^ n = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
    rw [Finset.sum_range_succ, hn]
    ring

/-! ## The reductions of the exponential -/

/-- `s` squares undo `s` halvings of the argument. -/
public theorem exp_of_halved (v : ℚ) (s : ℕ) :
    Real.exp ((v / 2 ^ s : ℚ) : ℝ) ^ 2 ^ s = Real.exp v := by
  obtain ⟨-, -, hsquares, -⟩ := elementarySeriesContracts
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  exact hsquares (v : ℝ) s

/-- The inverse of the exponential of the absolute value of a negative argument. -/
public theorem exp_of_negative {v : ℚ} (h : v < 0) :
    1 / Real.exp ((|v| : ℚ) : ℝ) = Real.exp v := by
  obtain ⟨-, -, -, hinverse, -⟩ := elementarySeriesContracts
  rw [abs_of_neg h, ← hinverse, Rat.cast_neg, neg_neg]

/-! ## The reductions of the logarithm -/

/-- For the exponent `e` of the binary logarithm of `v`, the argument
`z = (m - 1) / (m + 1)` of the series, with `m = v / 2 ^ e` in `[1, 2)`, lies in
`[0, 1/3]`, and the logarithm is that of `m`, which the series at `z` gives, plus `e`
times `log 2`, which the series at 1/3 gives. -/
public theorem log_reduced {v z : ℚ} {e : ℤ} (h0 : (2 : ℚ) ^ e ≤ v)
    (h1 : v < (2 : ℚ) ^ (e + 1)) (hz : z = (v / 2 ^ e - 1) / (v / 2 ^ e + 1)) :
    (0 ≤ z ∧ z ≤ 1 / 3) ∧
      Real.log (1 + z) - Real.log (1 - z) +
        (Real.log (1 + ((1 / 3 : ℚ) : ℝ)) - Real.log (1 - ((1 / 3 : ℚ) : ℝ))) * (e : ℝ) =
          Real.log v := by
  have power : (0 : ℚ) < 2 ^ e := by positivity
  have low : 1 ≤ v / 2 ^ e := (one_le_div power).mpr h0
  have high : v / 2 ^ e < 2 := by
    rw [zpow_add_one₀ two_ne_zero, mul_comm] at h1
    exact (div_lt_iff₀ power).mpr h1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hz]
    exact div_nonneg (by linarith) (by linarith)
  · rw [hz, div_le_iff₀ (by linarith)]
    linarith
  · obtain ⟨-, -, -, -, -, hreduce, hshift, -⟩ := elementarySeriesContracts
    have hlog := (hreduce ((v / 2 ^ e : ℚ) : ℝ) (by exact_mod_cast low)
      (by exact_mod_cast high)).2.2
    have hcast : (z : ℝ) =
        (((v / 2 ^ e : ℚ) : ℝ) - 1) / (((v / 2 ^ e : ℚ) : ℝ) + 1) := by
      rw [hz, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    rw [hcast, ← hlog, real_third, Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat,
      mul_comm _ (e : ℝ)]
    exact hshift (v : ℝ) e (Rat.cast_pos.mpr (power.trans_le h0))

/-! ## The reductions of the arctangent, and pi -/

/-- The arctangent is odd. -/
public theorem atan_of_negative {v : ℚ} (h : v < 0) :
    -Real.arctan ((|v| : ℚ) : ℝ) = Real.arctan v := by
  rw [abs_of_neg h, Rat.cast_neg, Real.arctan_neg, neg_neg]

/-- Between 1/2 and 1 the argument `(v - 1) / (v + 1)` is small, and its arctangent is
that of `v` less a quarter of pi. -/
public theorem atan_unit_reduced {v : ℚ} (h0 : 1 / 2 < v) (h1 : v ≤ 1) :
    |(v - 1) / (v + 1)| ≤ 1 / 2 ∧
      machinPi / 4 + Real.arctan (((v - 1) / (v + 1) : ℚ) : ℝ) = Real.arctan v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hquarter, -, hpi⟩ := elementarySeriesContracts
  have positive : 0 < v + 1 := by linarith
  constructor
  · rw [abs_le, le_div_iff₀ positive, div_le_iff₀ positive]
    constructor <;> linarith
  · have hv : (0 : ℝ) < v := Rat.cast_pos.mpr (by linarith)
    rw [hpi, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    exact (hquarter (v : ℝ) hv).symm

/-- Above 1 the inverse of the argument lies in `[0, 1]`, and the arctangent is half of
pi less that of the inverse. -/
public theorem atan_inverse_reduced {v : ℚ} (h : 1 < v) :
    (0 ≤ 1 / v ∧ 1 / v ≤ 1) ∧
      machinPi / 2 - Real.arctan ((1 / v : ℚ) : ℝ) = Real.arctan v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hinverse, -, -, hpi⟩ := elementarySeriesContracts
  have positive : 0 < v := by linarith
  refine ⟨⟨one_div_nonneg.mpr positive.le, (div_le_one positive).mpr h.le⟩, ?_⟩
  rw [hpi, Rat.cast_div, Rat.cast_one]
  exact (hinverse (v : ℝ) (Rat.cast_pos.mpr positive)).symm

/-- Machin's formula in the order of the code. -/
public theorem machin_sum :
    Real.arctan ((1 / 5 : ℚ) : ℝ) * 16 - Real.arctan ((1 / 239 : ℚ) : ℝ) * 4 = machinPi := by
  unfold machinPi
  rw [Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_ofNat]
  ring

/-! ## The size of a fraction -/

/-- A positive fraction is within a factor 2 of the power of two of the difference `g`
of the two bit lengths. -/
public theorem fraction_bounds {n d g : ℤ} (hn : 0 < n) (hd : 0 < d)
    (hg : g = (Nat.size n.natAbs : ℤ) - Nat.size d.natAbs) :
    (2 : ℚ) ^ (g - 1) ≤ (n : ℚ) / d ∧ (n : ℚ) / d < (2 : ℚ) ^ (g + 1) := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have size : ∀ m : ℤ, 0 < m → (2 : ℚ) ^ ((Nat.size m.natAbs : ℤ) - 1) ≤ m ∧
      (m : ℚ) < 2 ^ (Nat.size m.natAbs : ℤ) := by
    intro m hm
    have h1 : 0 < Nat.size m.natAbs := Nat.size_pos.mpr (Int.natAbs_pos.mpr hm.ne')
    have h2 : m.natAbs < 2 ^ Nat.size m.natAbs := Nat.lt_size_self _
    have h3 : 2 ^ (Nat.size m.natAbs - 1) ≤ m.natAbs := Nat.lt_size.mp (by omega)
    have h4 : ((m.natAbs : ℕ) : ℚ) = m := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm.le]
    constructor
    · rw [show (Nat.size m.natAbs : ℤ) - 1 = ((Nat.size m.natAbs - 1 : ℕ) : ℤ) by omega,
        zpow_natCast, ← h4]
      exact_mod_cast h3
    · rw [zpow_natCast, ← h4]
      exact_mod_cast h2
  obtain ⟨n1, n2⟩ := size n hn
  obtain ⟨d1, d2⟩ := size d hd
  constructor
  · rw [le_div_iff₀ hd']
    calc (2 : ℚ) ^ (g - 1) * d ≤ 2 ^ (g - 1) * 2 ^ (Nat.size d.natAbs : ℤ) := by gcongr
      _ = 2 ^ ((Nat.size n.natAbs : ℤ) - 1) := by
        rw [← zpow_add₀ two_ne_zero]
        congr 1
        omega
      _ ≤ n := n1
  · rw [div_lt_iff₀ hd']
    calc (n : ℚ) < 2 ^ (Nat.size n.natAbs : ℤ) := n2
      _ = 2 ^ (g + 1) * 2 ^ ((Nat.size d.natAbs : ℤ) - 1) := by
        rw [← zpow_add₀ two_ne_zero]
        congr 1
        omega
      _ ≤ 2 ^ (g + 1) * d := by gcongr

end Kalyx.Proofs.SeriesKernels.RealBounds
