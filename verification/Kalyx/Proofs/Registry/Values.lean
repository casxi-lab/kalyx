module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Roots
import Kalyx.Proofs.Registry.Symmetries
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the principal ranges and the special values

Proves `PrincipalRanges` and `PointValues` of `Kalyx.Statements.Registry.Items`,
record by record.

* A principal range holds when the value of a record at `u` is `w` exactly for
  the `w` of the range that the inverse function takes to `u`, and the inverse
  function is defined on the range (`range_of`). For the three records on the
  reals this is the real inverse function (`real_range`), for `log` the strip of
  the logarithm, and for the roots `root_eq_iff`.
* The values at the quarter turns are those at 0, `π/2`, `π` and `3 π/2`, since
  the periods of `Symmetries` divide `2 π` (`turns_of`).
* A root of a rational is a rational `s` when `s` has the power and is in the
  principal range, so when `s ≥ 0` or the degree is 1 (`rational_mem_range`).
-/

namespace Kalyx.Proofs.Registry.Values

open Kalyx.Spec.Registry Kalyx.Statements.Registry

/-! ## Principal ranges -/

/-- The set of the values follows from the characterization of a value, when
the inverse function is defined on the range. -/
private theorem range_of {key : Key} {x : PrincipalRange}
    (h : ∀ n : ℕ, 1 ≤ n → ∀ u w, key.fn n u = some w ↔
      w ∈ x.values ((key.degree n).getD n) ∧ key.inverse n w = some u)
    (hi : ∀ n : ℕ, 1 ≤ n → ∀ w ∈ x.values ((key.degree n).getD n), (key.inverse n w).isSome) :
    x.Holds key := by
  refine Or.inr fun n hn => ⟨Set.ext fun w => ⟨fun hw => ?_, ?_⟩, h n hn⟩
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hi n hn w hw)
    exact ⟨u, (h n hn u w).2 ⟨hw, hu⟩⟩
  · rintro ⟨u, hu⟩
    exact ((h n hn u w).1 hu).1

/-- The characterization for a function that is the real function `g` on the
reals with `P`, from a real function `s` that is its inverse on those with `Q`. -/
private theorem real_range {f h : ℂ → Option ℂ} (P Q : ℝ → Prop) (g s : ℝ → ℝ)
    (hf : ∀ u v, f u = some v ↔ (u.im = 0 ∧ P u.re) ∧ v = ((g u.re : ℝ) : ℂ))
    (hs : ∀ x : ℝ, Q x → h x = some ((s x : ℝ) : ℂ)) (h1 : ∀ x, P x → Q (g x) ∧ s (g x) = x)
    (h2 : ∀ x, Q x → P (s x) ∧ g (s x) = x) (u w : ℂ) :
    f u = some w ↔ (w.im = 0 ∧ Q w.re) ∧ h w = some u := by
  rw [hf]
  constructor
  · rintro ⟨⟨hi, hp⟩, rfl⟩
    obtain ⟨hq, he⟩ := h1 u.re hp
    refine ⟨⟨Complex.ofReal_im _, hq⟩, ?_⟩
    rw [hs _ hq, he]
    exact congrArg some (Complex.ext rfl hi.symm)
  · rintro ⟨⟨hi, hq⟩, hw⟩
    obtain ⟨hp, he⟩ := h2 w.re hq
    have hr : w = (w.re : ℂ) := Complex.ext rfl hi
    rw [hr, hs _ hq, Option.some_inj] at hw
    subst hw
    exact ⟨⟨Complex.ofReal_im _, hp⟩, hr.trans (congrArg Complex.ofReal he.symm)⟩

private theorem asin_range : PrincipalRange.closedHalfPi.Holds .asin :=
  range_of (fun n _ => real_range (fun x => -1 ≤ x ∧ x ≤ 1)
      (fun x => -(Real.pi / 2) ≤ x ∧ x ≤ Real.pi / 2) Real.arcsin Real.sin
      (fun _ _ => (represents_asin n).eq_some_iff.trans (and_congr isSome_asin Iff.rfl))
      (fun x _ => congrArg some (Complex.ofReal_sin x).symm)
      (fun x hx => ⟨Real.arcsin_mem_Icc x, Real.sin_arcsin hx.1 hx.2⟩)
      fun x hx => ⟨⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩, Real.arcsin_sin hx.1 hx.2⟩)
    fun _ _ _ _ => rfl

private theorem acos_range : PrincipalRange.zeroToPi.Holds .acos :=
  range_of (fun n _ => real_range (fun x => -1 ≤ x ∧ x ≤ 1) (fun x => 0 ≤ x ∧ x ≤ Real.pi)
      Real.arccos Real.cos
      (fun _ _ => (represents_acos n).eq_some_iff.trans (and_congr isSome_acos Iff.rfl))
      (fun x _ => congrArg some (Complex.ofReal_cos x).symm)
      (fun x hx => ⟨⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩, Real.cos_arccos hx.1 hx.2⟩)
      fun x hx => ⟨⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩, Real.arccos_cos hx.1 hx.2⟩)
    fun _ _ _ _ => rfl

private theorem value_tan_ofReal {x : ℝ} (h1 : -(Real.pi / 2) < x) (h2 : x < Real.pi / 2) :
    value .tan [(x : ℂ)] = some ((Real.tan x : ℝ) : ℂ) := by
  have hc : Complex.cos x ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.2 (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
  rw [value_tan hc, Complex.ofReal_tan]

private theorem atan_range : PrincipalRange.openHalfPi.Holds .atan := by
  refine range_of (fun n _ => real_range (fun _ => True)
      (fun x => -(Real.pi / 2) < x ∧ x < Real.pi / 2) Real.arctan Real.tan
      (fun _ _ => (represents_atan n).eq_some_iff.trans
        (and_congr (isSome_atan.trans (and_iff_left trivial).symm) Iff.rfl))
      (fun x hx => value_tan_ofReal hx.1 hx.2)
      (fun x _ => ⟨⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩,
        Real.tan_arctan x⟩)
      fun x hx => ⟨trivial, Real.arctan_tan hx.1 hx.2⟩) ?_
  rintro _ _ w ⟨hi, h1, h2⟩
  have hr : w = (w.re : ℂ) := Complex.ext rfl hi
  have h := value_tan_ofReal h1 h2
  rw [← hr] at h
  exact Option.isSome_iff_exists.2 ⟨_, h⟩

private theorem log_range : PrincipalRange.logarithmStrip.Holds .log := by
  refine range_of (fun n _ u w => (represents_log n).eq_some_iff.trans ⟨?_, ?_⟩)
    fun _ _ _ _ => rfl
  · rintro ⟨h, rfl⟩
    exact ⟨⟨Complex.neg_pi_lt_log_im u, Complex.log_im_le_pi u⟩,
      congrArg some (Complex.exp_log (isSome_log.1 h))⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    have h3 : Complex.exp w = u := Option.some_injective _ h
    subst h3
    exact ⟨isSome_log.2 (Complex.exp_ne_zero w), (Complex.log_exp h1 h2).symm⟩

private theorem rootn_eq_some_iff {d : ℕ} (hd : 1 ≤ d) {u w : ℂ} :
    Key.rootn.fn d u = some w ↔ w ∈ PrincipalRange.rootArgument.values d ∧ w ^ d = u := by
  rw [fn_rootn, value_rootn hd, Option.some_inj]
  exact root_eq_iff hd

private theorem rootn_range : PrincipalRange.rootArgument.Holds .rootn :=
  range_of (fun _ hn _ _ => (rootn_eq_some_iff hn).trans (and_congr Iff.rfl Option.some_inj.symm))
    fun _ _ _ _ => rfl

private theorem sqrt_range : PrincipalRange.rootArgument.Holds .sqrt := by
  refine range_of (fun _ _ _ _ => ?_) fun _ _ _ _ => rfl
  rw [fn_sqrt_eq_rootn]
  exact (rootn_eq_some_iff (d := 2) one_le_two).trans (and_congr Iff.rfl Option.some_inj.symm)

/-- Proves `PrincipalRanges`. -/
public theorem principalRanges : PrincipalRanges := by
  refine ⟨fun key => by cases key <;> decide +kernel, fun key => ?_⟩
  cases key with
  | asin => exact asin_range
  | acos => exact acos_range
  | atan => exact atan_range
  | log => exact log_range
  | sqrt => exact sqrt_range
  | rootn => exact rootn_range
  | sin | cos | tan | exp | abs => exact Or.inl rfl

/-! ## Values at points -/

private theorem point {key : Key} {p v : ℂ} {x : PointValue}
    (h : ∀ n : ℕ, 1 ≤ n → key.fn n p = some v) (hx : x.number p = some v) : x.Holds key p :=
  Or.inr fun n hn => ⟨Option.isSome_iff_exists.2 ⟨v, h n hn⟩, (h n hn).trans hx.symm⟩

private theorem noValue {key : Key} {p : ℂ} : PointValue.noValue.Holds key p := Or.inl rfl

private theorem asin_points : value .asin [0] = some 0 ∧
    value .asin [1] = some ((Real.pi : ℂ) / 2) ∧
      value .asin [-1] = some (-((Real.pi : ℂ) / 2)) := by
  have h0 := value_asin_ofReal (x := 0) (by norm_num) (by norm_num)
  have h1 := value_asin_ofReal (x := 1) (by norm_num) (by norm_num)
  have h2 := value_asin_ofReal (x := -1) (by norm_num) (by norm_num)
  rw [Real.arcsin_zero] at h0
  rw [Real.arcsin_one] at h1
  rw [Real.arcsin_neg_one] at h2
  push_cast at h0 h1 h2
  exact ⟨h0, h1, h2⟩

private theorem acos_points : value .acos [0] = some ((Real.pi : ℂ) / 2) ∧
    value .acos [1] = some 0 ∧ value .acos [-1] = some (Real.pi : ℂ) := by
  have h0 := value_acos_ofReal (x := 0) (by norm_num) (by norm_num)
  have h1 := value_acos_ofReal (x := 1) (by norm_num) (by norm_num)
  have h2 := value_acos_ofReal (x := -1) (by norm_num) (by norm_num)
  rw [Real.arccos_zero] at h0
  rw [Real.arccos_one] at h1
  rw [Real.arccos_neg_one] at h2
  push_cast at h0 h1 h2
  exact ⟨h0, h1, h2⟩

private theorem atan_points : value .atan [0] = some 0 ∧
    value .atan [1] = some ((Real.pi : ℂ) / 4) ∧
      value .atan [-1] = some (-((Real.pi : ℂ) / 4)) := by
  have h0 := value_atan_ofReal 0
  have h1 := value_atan_ofReal 1
  have h2 := value_atan_ofReal (-1)
  rw [Real.arctan_zero] at h0
  rw [Real.arctan_one] at h1
  rw [Real.arctan_neg, Real.arctan_one] at h2
  push_cast at h0 h1 h2
  exact ⟨h0, h1, h2⟩

private theorem tan_eq_zero_of {u : ℂ} (hs : Complex.sin u = 0) (hc : Complex.cos u ≠ 0) :
    value .tan [u] = some 0 := by
  rw [value_tan hc, Complex.tan_eq_sin_div_cos, hs, zero_div]

private theorem tan_zero : value .tan [0] = some 0 :=
  tan_eq_zero_of Complex.sin_zero (Complex.cos_zero.trans_ne one_ne_zero)

private theorem rootn_points {n : ℕ} (hn : 1 ≤ n) :
    Key.rootn.fn n 0 = some 0 ∧ Key.rootn.fn n 1 = some 1 :=
  ⟨(value_rootn hn 0).trans (congrArg some (root_zero hn)),
    (value_rootn hn 1).trans (congrArg some (root_one _))⟩

private theorem sqrt_points (n : ℕ) : Key.sqrt.fn n 0 = some 0 ∧ Key.sqrt.fn n 1 = some 1 := by
  rw [fn_sqrt_eq_rootn]
  exact rootn_points one_le_two

/-! ## Quarter turns -/

/-- What an entry of a quarter-turn table states of a value. -/
private def Entry (x : QuarterValue) (v : Option ℂ) : Prop :=
  match x with
  | .noQuarterTurns => False
  | .zero => v = some 0
  | .one => v = some 1
  | .minusOne => v = some (-1)
  | .undefined => v = none

private theorem mem_of_entry {x : QuarterValue} {v : Option ℂ} (h : Entry x v) :
    v ∈ [none, some 0, some 1, some (-1)] := by
  cases x with
  | noQuarterTurns => exact False.elim h
  | zero =>
    rw [(h : v = some 0)]
    simp
  | one =>
    rw [(h : v = some 1)]
    simp
  | minusOne =>
    rw [(h : v = some (-1))]
    simp
  | undefined =>
    rw [(h : v = none)]
    simp

/-- The label holds at a remainder `r` when the entry holds at `r π/2`. -/
private theorem holdsAt_of {key : Key} {r : ℤ} {x : QuarterValue} {a : ℂ}
    (hp : ∀ (n : ℕ) (u : ℂ) (j : ℤ), 1 ≤ n → key.fn n (u + j * (2 * Real.pi)) = key.fn n u)
    (ha : (r : ℂ) * (Real.pi / 2) = a) (h : ∀ n, Entry x (key.fn n a)) : x.HoldsAt key r := by
  intro n hn j
  have hj := h n
  have he : ((4 : ℂ) * j + r) * (Real.pi / 2) = a + j * (2 * Real.pi) := by
    rw [← ha]
    ring
  rw [← hp n a j hn, ← he] at hj
  cases x <;> exact hj

/-- The family and the table of a record with the period `2 π`, from its values
at 0, `π/2`, `π` and `3 π/2`. -/
private theorem turns_of {key : Key} {t : QuarterTable}
    (hp : ∀ (n : ℕ) (u : ℂ) (j : ℤ), 1 ≤ n → key.fn n (u + j * (2 * Real.pi)) = key.fn n u)
    (h0 : ∀ n, Entry t.turn0 (key.fn n 0)) (h1 : ∀ n, Entry t.turn1 (key.fn n (Real.pi / 2)))
    (h2 : ∀ n, Entry t.turn2 (key.fn n Real.pi))
    (h3 : ∀ n, Entry t.turn3 (key.fn n (Real.pi / 2 + Real.pi))) :
    Family.quarterTurns.Holds key ∧ t.Holds key := by
  have a0 : ((0 : ℤ) : ℂ) * (Real.pi / 2) = 0 := by rw [Int.cast_zero, zero_mul]
  have a1 : ((1 : ℤ) : ℂ) * (Real.pi / 2) = Real.pi / 2 := by rw [Int.cast_one, one_mul]
  have a2 : ((2 : ℤ) : ℂ) * (Real.pi / 2) = Real.pi := by
    rw [Int.cast_ofNat]
    ring
  have a3 : ((3 : ℤ) : ℂ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by
    rw [Int.cast_ofNat]
    ring
  refine ⟨fun n hn m => ?_, holdsAt_of hp a0 h0, holdsAt_of hp a1 h1, holdsAt_of hp a2 h2,
    holdsAt_of hp a3 h3⟩
  have hm : (m : ℂ) = (m % 4 : ℤ) + 4 * (m / 4 : ℤ) := by
    exact_mod_cast (Int.emod_add_mul_ediv m 4).symm
  have he : key.fn n (m * (Real.pi / 2)) = key.fn n ((m % 4 : ℤ) * (Real.pi / 2)) := by
    rw [← hp n ((m % 4 : ℤ) * (Real.pi / 2)) (m / 4) hn]
    refine congrArg (key.fn n) ?_
    linear_combination (Real.pi / 2 : ℂ) * hm
  refine ⟨he, ?_⟩
  rw [he]
  have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr
  · rw [hr, a0]
    exact mem_of_entry (h0 n)
  · rw [hr, a1]
    exact mem_of_entry (h1 n)
  · rw [hr, a2]
    exact mem_of_entry (h2 n)
  · rw [hr, a3]
    exact mem_of_entry (h3 n)

/-- The period `2 π` of a record, from a period of which it is a multiple. -/
private theorem shift_of {key : Key} {x : Period} (h : x.Holds key) (k : ℤ)
    (hk : (2 * Real.pi : ℂ) = k * x.generator) (n : ℕ) (u : ℂ) (j : ℤ) (hn : 1 ≤ n) :
    key.fn n (u + j * (2 * Real.pi)) = key.fn n u :=
  (h n hn _).2 ⟨j * k, by rw [hk, Int.cast_mul, mul_assoc]⟩ u

private theorem sin_turns : Family.quarterTurns.Holds .sin ∧
    QuarterTable.Holds .sin ⟨.zero, .one, .zero, .minusOne⟩ :=
  turns_of (shift_of (x := .twoPi) (Symmetries.symmetries .sin).1 1
      (by rw [Int.cast_one, one_mul, Period.generator]))
    (fun _ => congrArg some Complex.sin_zero) (fun _ => congrArg some Complex.sin_pi_div_two)
    (fun _ => congrArg some Complex.sin_pi)
    fun _ => congrArg some (by rw [Complex.sin_add_pi, Complex.sin_pi_div_two])

private theorem cos_turns : Family.quarterTurns.Holds .cos ∧
    QuarterTable.Holds .cos ⟨.one, .zero, .minusOne, .zero⟩ :=
  turns_of (shift_of (x := .twoPi) (Symmetries.symmetries .cos).1 1
      (by rw [Int.cast_one, one_mul, Period.generator]))
    (fun _ => congrArg some Complex.cos_zero) (fun _ => congrArg some Complex.cos_pi_div_two)
    (fun _ => congrArg some Complex.cos_pi)
    fun _ => congrArg some (by rw [Complex.cos_add_pi, Complex.cos_pi_div_two, neg_zero])

private theorem tan_turns : Family.quarterTurns.Holds .tan ∧
    QuarterTable.Holds .tan ⟨.zero, .undefined, .zero, .undefined⟩ :=
  turns_of (shift_of (x := .pi) (Symmetries.symmetries .tan).1 2
      (by rw [Int.cast_ofNat, Period.generator]))
    (fun _ => tan_zero) (fun _ => value_tan_eq_none Complex.cos_pi_div_two)
    (fun _ => tan_eq_zero_of Complex.sin_pi
      (Complex.cos_pi.trans_ne (neg_ne_zero.2 one_ne_zero)))
    fun _ => value_tan_eq_none (by rw [Complex.cos_add_pi, Complex.cos_pi_div_two, neg_zero])

/-- A record without the family `QuarterTurns` whose table is empty. -/
private theorem no_turns {key : Key}
    (h : registry.label key .family ≠ .family .quarterTurns ∧
      registry.label key .quarterTurns = .quarterTurns QuarterTable.none) :
    registry.label key .family = .family .quarterTurns ∨
        registry.label key .quarterTurns ≠ .quarterTurns QuarterTable.none →
      (registry.label key .quarterTurns).Holds key :=
  fun h' => (h'.elim h.1 fun h2 => h2 h.2).elim

/-! ## Roots of rationals and the modulus -/

/-- A rational is in the principal range of a root when it is nonnegative or
the degree is 1. -/
private theorem rational_mem_range {d : ℕ} (hd : 1 ≤ d) (s : ℚ) :
    (s : ℂ) ∈ PrincipalRange.rootArgument.values d ↔ 0 ≤ s ∨ d = 1 := by
  have hs : ((s : ℝ) : ℂ) = s := Complex.ofReal_ratCast s
  constructor
  · intro h
    by_contra! hn
    have h1 : (s : ℂ) ∈ negativeReals := by
      rw [← hs]
      exact ofReal_mem_negativeReals.2 (Rat.cast_lt_zero.2 hn.1)
    have h2 : (s : ℂ).arg ≤ Real.pi / d :=
      (Or.resolve_left h (ne_zero_of_mem_negativeReals h1)).2
    have h3 : (1 : ℝ) < d := by exact_mod_cast lt_of_le_of_ne hd hn.2.symm
    rw [arg_of_mem_negativeReals h1] at h2
    exact absurd h2 (not_le.2 (div_lt_self Real.pi_pos h3))
  · rintro (h | rfl)
    · have h1 : (s : ℂ).arg = 0 := by
        rw [← hs]
        exact Complex.arg_ofReal_of_nonneg (Rat.cast_nonneg.2 h)
      have h2 : 0 < Real.pi / d := div_pos Real.pi_pos (Nat.cast_pos.2 hd)
      refine Or.inr ?_
      rw [h1]
      exact ⟨neg_lt_zero.2 h2, h2.le⟩
    · refine Or.inr ?_
      rw [Nat.cast_one, div_one]
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

private theorem rational_roots {d : ℕ} (hd : 1 ≤ d) (q : ℚ) :
    (d = 1 → Key.rootn.fn d q = some (q : ℂ)) ∧
      (0 ≤ q → Key.rootn.fn d q = some (((q : ℝ) ^ (1 / d : ℝ) : ℝ) : ℂ)) ∧
      (q < 0 → Key.rootn.fn d q =
        some (((|(q : ℝ)| ^ (1 / d : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / d)))) ∧
      ∀ s : ℚ, Key.rootn.fn d q = some (s : ℂ) ↔ s ^ d = q ∧ (0 ≤ s ∨ d = 1) := by
  have hq : ((q : ℝ) : ℂ) = q := Complex.ofReal_ratCast q
  have hv : Key.rootn.fn d q = some (root ((q : ℝ) : ℂ) d) := by
    rw [hq]
    exact value_rootn hd q
  refine ⟨?_, fun h => ?_, fun h => ?_, fun s => ?_⟩
  · rintro rfl
    rw [fn_rootn_one]
  · rw [hv, root_ofReal_of_nonneg (Rat.cast_nonneg.2 h)]
  · rw [hv, root_ofReal_of_neg (Rat.cast_lt_zero.2 h)]
  · rw [rootn_eq_some_iff hd, rational_mem_range hd, ← Rat.cast_pow, Rat.cast_inj, and_comm]

private theorem rootn_roots : Family.principalRoots.Holds .rootn :=
  fun n hn => ⟨n, rfl, rational_roots hn⟩

private theorem sqrt_roots : Family.principalRoots.Holds .sqrt := by
  refine fun _ _ => ⟨2, rfl, ?_⟩
  rw [fn_sqrt_eq_rootn]
  exact rational_roots one_le_two

private theorem abs_modulus : Family.modulus.Holds .abs := by
  intro _ _ c
  have h1 : ‖(c : ℂ)‖ = (|c| : ℚ) := by rw [Complex.norm_ratCast, Rat.cast_abs]
  have h2 : ‖(c : ℂ) * Real.pi‖ = (|c| : ℚ) * Real.pi := by
    rw [norm_mul, h1, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h3 : ‖(c : ℂ) * Complex.I‖ = (|c| : ℚ) := by rw [norm_mul, h1, Complex.norm_I, mul_one]
  exact ⟨congrArg some ((congrArg Complex.ofReal h1).trans (Complex.ofReal_ratCast _)),
    congrArg some (congrArg Complex.ofReal h2),
    congrArg some ((congrArg Complex.ofReal h3).trans (Complex.ofReal_ratCast _))⟩

private theorem abs_I : value .abs [Complex.I] = some 1 := by
  rw [value_abs, Complex.norm_I, Complex.ofReal_one]

/-! ## The statement -/

/-- Proves `PointValues`. -/
public theorem pointValues : PointValues := by
  intro key
  cases key with
  | sin =>
    exact ⟨point (fun _ _ => congrArg some Complex.sin_zero) rfl, noValue, noValue, noValue,
      sin_turns.1, fun _ => sin_turns.2⟩
  | cos =>
    exact ⟨point (fun _ _ => congrArg some Complex.cos_zero) rfl, noValue, noValue, noValue,
      cos_turns.1, fun _ => cos_turns.2⟩
  | tan =>
    exact ⟨point (fun _ _ => tan_zero) rfl, noValue, noValue, noValue, tan_turns.1,
      fun _ => tan_turns.2⟩
  | asin =>
    exact ⟨point (fun _ _ => asin_points.1) rfl, point (fun _ _ => asin_points.2.1) rfl,
      point (fun _ _ => asin_points.2.2) rfl, noValue, trivial, no_turns (by decide +kernel)⟩
  | acos =>
    exact ⟨point (fun _ _ => acos_points.1) rfl, point (fun _ _ => acos_points.2.1) rfl,
      point (fun _ _ => acos_points.2.2) rfl, noValue, trivial, no_turns (by decide +kernel)⟩
  | atan =>
    exact ⟨point (fun _ _ => atan_points.1) rfl, point (fun _ _ => atan_points.2.1) rfl,
      point (fun _ _ => atan_points.2.2) rfl, noValue, trivial, no_turns (by decide +kernel)⟩
  | exp =>
    exact ⟨point (fun _ _ => congrArg some Complex.exp_zero) rfl, noValue, noValue, noValue,
      trivial, no_turns (by decide +kernel)⟩
  | log =>
    exact ⟨noValue, point (fun _ _ => (value_log one_ne_zero).trans
        (congrArg some Complex.log_one)) rfl, noValue, noValue, trivial,
      no_turns (by decide +kernel)⟩
  | sqrt =>
    exact ⟨point (fun n _ => (sqrt_points n).1) rfl, point (fun n _ => (sqrt_points n).2) rfl,
      noValue, noValue, sqrt_roots, no_turns (by decide +kernel)⟩
  | rootn =>
    exact ⟨point (fun _ hn => (rootn_points hn).1) rfl, point (fun _ hn => (rootn_points hn).2) rfl,
      noValue, noValue, rootn_roots, no_turns (by decide +kernel)⟩
  | abs =>
    exact ⟨noValue, noValue, noValue, point (fun _ _ => abs_I) rfl, abs_modulus,
      no_turns (by decide +kernel)⟩

end Kalyx.Proofs.Registry.Values
