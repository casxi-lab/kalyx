module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Roots
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the symmetries

Proves `Symmetries` of `Kalyx.Statements.Registry.Items`, record by record.

* A period is found from the values at one or two points: a period of `sin` or
  `cos` has the cosine 1, one of `tan` the sine 0, one of `exp` the exponential
  1, and the other records have their value at 0 nowhere else.
* The parities and the conjugation on the whole domain are the equations of
  Mathlib about the functions that represent the records, together with the
  symmetry of the domains (`map_of`).
* `exp`, `log` and the square root have no formula `f(-u) = s f(u) + c`: three
  points give three linear equations for `s` and `c` that no numbers solve.
* At a jump, a negative real, the operand is its own conjugate, but the value is
  not real, so it is not.
-/

namespace Kalyx.Proofs.Registry.Symmetries

open Kalyx.Spec.Registry Kalyx.Statements.Registry

/-! ## Periods -/

/-- The periods are the multiples of the generator, when these are periods and
every period is one of them. -/
private theorem period_of {key : Key} {x : Period}
    (h : ∀ (n : ℕ) (m : ℤ) (u : ℂ), key.fn n (u + m * x.generator) = key.fn n u)
    (h' : ∀ (n : ℕ) (p : ℂ), (∀ u : ℂ, key.fn n (u + p) = key.fn n u) →
      ∃ m : ℤ, p = m * x.generator) :
    x.Holds key := by
  intro n _ p
  refine ⟨h' n p, ?_⟩
  rintro ⟨m, rfl⟩ u
  exact h n m u

private theorem exists_of_cos_eq_one {p : ℂ} (h : Complex.cos p = 1) :
    ∃ m : ℤ, p = m * (2 * Real.pi) :=
  (Complex.cos_eq_one_iff.1 h).imp fun _ hm => hm.symm

private theorem sin_period : Period.twoPi.Holds .sin := by
  refine period_of (fun _ m u => congrArg some (Complex.sin_add_int_mul_two_pi u m))
    fun _ p h => ?_
  have h1 : Complex.sin (Real.pi / 2 + p) = Complex.sin (Real.pi / 2) :=
    Option.some_injective _ (h (Real.pi / 2))
  rw [add_comm, Complex.sin_add_pi_div_two, Complex.sin_pi_div_two] at h1
  exact exists_of_cos_eq_one h1

private theorem cos_period : Period.twoPi.Holds .cos := by
  refine period_of (fun _ m u => congrArg some (Complex.cos_add_int_mul_two_pi u m))
    fun _ p h => ?_
  have h1 : Complex.cos (0 + p) = Complex.cos 0 := Option.some_injective _ (h 0)
  rw [zero_add, Complex.cos_zero] at h1
  exact exists_of_cos_eq_one h1

/-- A shift by a multiple of `π` keeps the domain and the values of `tan`. -/
private theorem tan_add_int_mul_pi (u : ℂ) (m : ℤ) :
    value .tan [u + m * Real.pi] = value .tan [u] := by
  have hs : Complex.sin (m * Real.pi) = 0 := Complex.sin_int_mul_pi m
  have hm : Complex.cos (m * Real.pi) ≠ 0 := by
    intro h
    have h1 := Complex.sin_sq_add_cos_sq (m * Real.pi)
    rw [hs, h] at h1
    norm_num at h1
  have hc : Complex.cos (u + m * Real.pi) = Complex.cos u * Complex.cos (m * Real.pi) := by
    rw [Complex.cos_add, hs, mul_zero, sub_zero]
  by_cases h : Complex.cos u = 0
  · have h' : Complex.cos (u + m * Real.pi) = 0 := by rw [hc, h, zero_mul]
    rw [value_tan_eq_none h, value_tan_eq_none h']
  · have h' : Complex.cos (u + m * Real.pi) ≠ 0 := by
      rw [hc]
      exact mul_ne_zero h hm
    rw [value_tan h, value_tan h', Complex.tan_add_int_mul_pi]

private theorem tan_period : Period.pi.Holds .tan := by
  refine period_of (fun _ m u => tan_add_int_mul_pi u m) fun _ p h => ?_
  have h0 : Complex.cos 0 ≠ 0 := by
    rw [Complex.cos_zero]
    exact one_ne_zero
  have h1 : value .tan [0 + p] = value .tan [0] := h 0
  rw [zero_add, value_tan h0, Complex.tan_zero] at h1
  have hc : Complex.cos p ≠ 0 := isSome_tan.1 (Option.isSome_iff_exists.2 ⟨0, h1⟩)
  rw [value_tan hc, Complex.tan_eq_sin_div_cos] at h1
  have h2 := div_eq_zero_iff.1 (Option.some_injective _ h1)
  exact Complex.sin_eq_zero_iff.1 (h2.resolve_right hc)

private theorem exp_period : Period.twoPiI.Holds .exp := by
  refine period_of (fun _ m u => congrArg some (Complex.exp_periodic.int_mul m u))
    fun _ p h => ?_
  have h1 : Complex.exp (0 + p) = Complex.exp 0 := Option.some_injective _ (h 0)
  rw [zero_add, Complex.exp_zero] at h1
  exact Complex.exp_eq_one_iff.1 h1

/-- A record that takes its outcome at 0 nowhere else has no period but 0. -/
private theorem noPeriod_of {key : Key}
    (h : ∀ n : ℕ, 1 ≤ n → ∀ p, key.fn n p = key.fn n 0 → p = 0) : Period.noPeriod.Holds key := by
  intro n hn p
  constructor
  · intro hp
    have h0 := hp 0
    rw [zero_add] at h0
    exact ⟨0, (h n hn p h0).trans (mul_zero _).symm⟩
  · rintro ⟨m, hm⟩ u
    rw [hm.trans (mul_zero _), add_zero]

/-- The case of a record on the reals, with the real function `g`. -/
private theorem real_noPeriod {key : Key} (g : ℝ → ℝ)
    (hF : ∀ n, Represents (key.fn n) fun u => ((g u.re : ℝ) : ℂ))
    (h0 : ∀ n, (key.fn n 0).isSome) (hd : ∀ n u, (key.fn n u).isSome → u.im = 0)
    (hg : ∀ x, g x = g 0 → x = 0) : Period.noPeriod.Holds key := by
  refine noPeriod_of fun n _ p h => ?_
  have hs : (key.fn n p).isSome := by
    rw [h]
    exact h0 n
  have h1 := (hF n).eq_some hs
  rw [h, (hF n).eq_some (h0 n)] at h1
  have h2 := Complex.ofReal_injective (Option.some_injective _ h1)
  exact Complex.ext (hg p.re h2.symm) (hd n p hs)

private theorem asin_period : Period.noPeriod.Holds .asin :=
  real_noPeriod Real.arcsin represents_asin (fun _ => isSome_asin.2 (by norm_num))
    (fun _ _ h => (isSome_asin.1 h).1)
    fun _ h => Real.arcsin_eq_zero_iff.1 (h.trans Real.arcsin_zero)

private theorem acos_period : Period.noPeriod.Holds .acos :=
  real_noPeriod Real.arccos represents_acos (fun _ => isSome_acos.2 (by norm_num))
    (fun _ _ h => (isSome_acos.1 h).1)
    fun _ h => Real.arccos_eq_pi_div_two.1 (h.trans Real.arccos_zero)

private theorem atan_period : Period.noPeriod.Holds .atan :=
  real_noPeriod Real.arctan represents_atan (fun _ => isSome_atan.2 Complex.zero_im)
    (fun _ _ h => isSome_atan.1 h)
    fun _ h => Real.arctan_eq_zero_iff.1 (h.trans Real.arctan_zero)

private theorem log_period : Period.noPeriod.Holds .log := by
  refine noPeriod_of fun _ _ p h => ?_
  by_contra hp
  exact Option.some_ne_none _ ((value_log hp).symm.trans (h.trans value_log_zero))

private theorem rootn_period : Period.noPeriod.Holds .rootn := by
  refine noPeriod_of fun _ hn p h => ?_
  have h1 := (value_rootn hn p).symm.trans (h.trans (value_rootn hn 0))
  exact (root_eq_zero_iff hn).1 ((Option.some_injective _ h1).trans (root_zero hn))

private theorem sqrt_period : Period.noPeriod.Holds .sqrt := by
  intro _ _
  rw [fn_sqrt_eq_rootn]
  exact rootn_period 2 one_le_two

private theorem abs_period : Period.noPeriod.Holds .abs := by
  refine noPeriod_of fun _ _ p h => ?_
  have h1 : ((‖p‖ : ℝ) : ℂ) = ((‖(0 : ℂ)‖ : ℝ) : ℂ) := Option.some_injective _ h
  exact norm_eq_zero.1 ((Complex.ofReal_injective h1).trans norm_zero)

/-! ## Parity and conjugation on the domain -/

/-- A function with the representative `F` takes `a u` to `b (f u)`, when `F`
does so on the domain and the domain is unchanged under `a`. -/
private theorem map_of {f : ℂ → Option ℂ} {F : ℂ → ℂ} (hF : Represents f F) (a b : ℂ → ℂ) {u : ℂ}
    (hd : (f (a u)).isSome ↔ (f u).isSome) (h : (f u).isSome → F (a u) = b (F u)) :
    f (a u) = (f u).map b := by
  by_cases hu : (f u).isSome
  · rw [hF.eq_some hu, hF.eq_some (hd.2 hu), Option.map_some, h hu]
  · rw [Option.not_isSome_iff_eq_none.1 hu, Option.not_isSome_iff_eq_none.1 (mt hd.1 hu),
      Option.map_none]

private theorem reflects_of {f : ℂ → Option ℂ} {F : ℂ → ℂ} (hF : Represents f F) {s c : ℂ}
    (hd : ∀ u, (f (-u)).isSome ↔ (f u).isSome) (h : ∀ u, F (-u) = s * F u + c) :
    Reflects f s c :=
  fun u => map_of hF (fun z => -z) (fun v => s * v + c) (hd u) fun _ => h u

private theorem conjugates_of {f : ℂ → Option ℂ} {F : ℂ → ℂ} (hF : Represents f F)
    (hd : ∀ u, (f (starRingEnd ℂ u)).isSome ↔ (f u).isSome)
    (h : ∀ u, F (starRingEnd ℂ u) = starRingEnd ℂ (F u)) (u : ℂ) : ConjugatesAt f u :=
  map_of hF (starRingEnd ℂ) (starRingEnd ℂ) (hd u) fun _ => h u

private theorem odd_form (v : ℂ) : -v = -1 * v + 0 := by ring

private theorem even_form (v : ℂ) : v = 1 * v + 0 := by ring

private theorem reflection_form (a v : ℂ) : a - v = -1 * v + a := by ring

/-- The interval `[-1, 1]` is symmetric. -/
private theorem unit_neg (u : ℂ) :
    ((-u).im = 0 ∧ -1 ≤ (-u).re ∧ (-u).re ≤ 1) ↔ u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1 := by
  rw [Complex.neg_im, Complex.neg_re, neg_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

private theorem unit_conj (u : ℂ) :
    ((starRingEnd ℂ u).im = 0 ∧ -1 ≤ (starRingEnd ℂ u).re ∧ (starRingEnd ℂ u).re ≤ 1) ↔
      u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1 := by
  rw [Complex.conj_im, Complex.conj_re, neg_eq_zero]

private theorem im_neg_eq_zero (u : ℂ) : (-u).im = 0 ↔ u.im = 0 := by
  rw [Complex.neg_im, neg_eq_zero]

private theorem im_conj_eq_zero (u : ℂ) : (starRingEnd ℂ u).im = 0 ↔ u.im = 0 := by
  rw [Complex.conj_im, neg_eq_zero]

/-- A real function of the real part has a real value at the conjugate, that at
the operand. -/
private theorem real_conj (g : ℝ → ℝ) (u : ℂ) :
    ((g (starRingEnd ℂ u).re : ℝ) : ℂ) = starRingEnd ℂ ((g u.re : ℝ) : ℂ) := by
  rw [Complex.conj_re, Complex.conj_ofReal]

private theorem sin_parity : Parity.odd.Holds .sin := fun n _ =>
  reflects_of (represents_sin n) (fun _ => iff_of_true rfl rfl) fun u =>
    (Complex.sin_neg u).trans (odd_form _)

private theorem cos_parity : Parity.even.Holds .cos := fun n _ =>
  reflects_of (represents_cos n) (fun _ => iff_of_true rfl rfl) fun u =>
    (Complex.cos_neg u).trans (even_form _)

private theorem tan_parity : Parity.odd.Holds .tan := fun n _ =>
  reflects_of (represents_tan n)
    (fun u => isSome_tan.trans ((not_congr (by rw [Complex.cos_neg])).trans isSome_tan.symm))
    fun u => (Complex.tan_neg u).trans (odd_form _)

private theorem asin_parity : Parity.odd.Holds .asin := fun n _ =>
  reflects_of (represents_asin n)
    (fun u => isSome_asin.trans ((unit_neg u).trans isSome_asin.symm))
    fun u => (congrArg Complex.ofReal (Real.arcsin_neg u.re)).trans
      ((Complex.ofReal_neg _).trans (odd_form _))

private theorem acos_parity : Parity.reflection.Holds .acos := fun n _ =>
  reflects_of (represents_acos n)
    (fun u => isSome_acos.trans ((unit_neg u).trans isSome_acos.symm))
    fun u => (congrArg Complex.ofReal (Real.arccos_neg u.re)).trans
      ((Complex.ofReal_sub _ _).trans (reflection_form _ _))

private theorem atan_parity : Parity.odd.Holds .atan := fun n _ =>
  reflects_of (represents_atan n)
    (fun u => isSome_atan.trans ((im_neg_eq_zero u).trans isSome_atan.symm))
    fun u => (congrArg Complex.ofReal (Real.arctan_neg u.re)).trans
      ((Complex.ofReal_neg _).trans (odd_form _))

private theorem abs_parity : Parity.even.Holds .abs := fun n _ =>
  reflects_of (represents_abs n) (fun _ => iff_of_true rfl rfl) fun u =>
    (congrArg Complex.ofReal (norm_neg u)).trans (even_form _)

private theorem sin_conj : Conjugation.onDomain.Holds .sin := fun n _ =>
  conjugates_of (represents_sin n) (fun _ => iff_of_true rfl rfl) Complex.sin_conj

private theorem cos_conj : Conjugation.onDomain.Holds .cos := fun n _ =>
  conjugates_of (represents_cos n) (fun _ => iff_of_true rfl rfl) Complex.cos_conj

private theorem exp_conj : Conjugation.onDomain.Holds .exp := fun n _ =>
  conjugates_of (represents_exp n) (fun _ => iff_of_true rfl rfl) Complex.exp_conj

private theorem tan_conj : Conjugation.onDomain.Holds .tan := fun n _ =>
  conjugates_of (represents_tan n)
    (fun u => isSome_tan.trans
      (Iff.trans (by rw [Complex.cos_conj]; exact map_ne_zero _) isSome_tan.symm))
    Complex.tan_conj

private theorem asin_conj : Conjugation.onDomain.Holds .asin := fun n _ =>
  conjugates_of (represents_asin n)
    (fun u => isSome_asin.trans ((unit_conj u).trans isSome_asin.symm)) (real_conj Real.arcsin)

private theorem acos_conj : Conjugation.onDomain.Holds .acos := fun n _ =>
  conjugates_of (represents_acos n)
    (fun u => isSome_acos.trans ((unit_conj u).trans isSome_acos.symm)) (real_conj Real.arccos)

private theorem atan_conj : Conjugation.onDomain.Holds .atan := fun n _ =>
  conjugates_of (represents_atan n)
    (fun u => isSome_atan.trans ((im_conj_eq_zero u).trans isSome_atan.symm))
    (real_conj Real.arctan)

private theorem abs_conj : Conjugation.onDomain.Holds .abs := fun n _ =>
  conjugates_of (represents_abs n) (fun _ => iff_of_true rfl rfl) fun u =>
    (congrArg Complex.ofReal (Complex.norm_conj u)).trans (Complex.conj_ofReal _).symm

private theorem abs_signRule : SignRule.modulus.Holds .abs := fun _ _ x =>
  ⟨fun h => (value_abs_ofReal x).trans (congrArg (fun y : ℝ => some (y : ℂ)) (abs_of_nonneg h)),
    fun h => (value_abs_ofReal x).trans (congrArg (fun y : ℝ => some (y : ℂ)) (abs_of_nonpos h))⟩

/-! ## No parity -/

/-- A formula at one point, between the values at `-u` and `u`. -/
private theorem eq_at {f : ℂ → Option ℂ} {s c : ℂ} (h : Reflects f s c) {u v w : ℂ}
    (hv : f (-u) = some v) (hw : f u = some w) : v = s * w + c := by
  have h1 := h u
  rw [hv, hw, Option.map_some] at h1
  exact Option.some_injective _ h1

/-- At 0, `π i` and `π i / 2`, where `exp` is 1, -1 and `i`. -/
private theorem exp_parity : Parity.noParity.Holds .exp := by
  intro h
  obtain ⟨s, c, h⟩ := h 1 le_rfl
  have h0 := eq_at h (u := 0) (v := 1) (w := 1)
    (congrArg some (by rw [neg_zero, Complex.exp_zero])) (congrArg some Complex.exp_zero)
  have h1 := eq_at h (u := Real.pi * Complex.I) (v := -1) (w := -1)
    (congrArg some (by rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]))
    (congrArg some Complex.exp_pi_mul_I)
  have h2 := eq_at h (u := Real.pi / 2 * Complex.I) (v := -Complex.I) (w := Complex.I)
    (congrArg some (by rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]))
    (congrArg some Complex.exp_pi_div_two_mul_I)
  refine Complex.I_ne_zero ?_
  linear_combination (1 + Complex.I) / 4 * h0 + (1 - Complex.I) / 4 * h1 - h2 / 2

/-- At 1, -1 and `i`, where `log` is 0, `π i` and `π i / 2`. -/
private theorem log_parity : Parity.noParity.Holds .log := by
  intro h
  obtain ⟨s, c, h⟩ := h 1 le_rfl
  have hv {u v : ℂ} (h0 : u ≠ 0) (h : Complex.log u = v) : Key.log.fn 1 u = some v :=
    (value_log h0).trans (congrArg some h)
  have h0 := eq_at h (u := 1) (hv (neg_ne_zero.2 one_ne_zero) Complex.log_neg_one)
    (hv one_ne_zero Complex.log_one)
  have h1 := eq_at h (u := -1) (v := 0)
    (hv (neg_ne_zero.2 (neg_ne_zero.2 one_ne_zero)) (by rw [neg_neg, Complex.log_one]))
    (hv (neg_ne_zero.2 one_ne_zero) Complex.log_neg_one)
  have h2 := eq_at h (u := Complex.I) (hv (neg_ne_zero.2 Complex.I_ne_zero) Complex.log_neg_I)
    (hv Complex.I_ne_zero Complex.log_I)
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero ?_
  linear_combination h0 / 2 + h1 / 2 - h2

/-- At 0, 1 and -1, where the square root is 0, 1 and `i`. -/
private theorem root_parity : ¬∃ s c, Reflects (Key.rootn.fn 2) s c := by
  rintro ⟨s, c, h⟩
  have h12 : (1 : ℕ) ≤ 2 := one_le_two
  have hi : root (-1) (2 : ℕ) = Complex.I := by
    rw [Nat.cast_ofNat]
    exact root_neg_one_two
  have hv {u v : ℂ} (h : root u (2 : ℕ) = v) : Key.rootn.fn 2 u = some v :=
    (value_rootn h12 u).trans (congrArg some h)
  have h0 := eq_at h (u := 0) (v := 0) (hv (by rw [neg_zero, root_zero h12]))
    (hv (root_zero h12))
  have h1 := eq_at h (u := 1) (hv hi) (hv (root_one _))
  have h2 := eq_at h (u := -1) (v := 1) (hv (by rw [neg_neg, root_one])) (hv hi)
  have h3 : (2 : ℂ) = 0 := by
    linear_combination h2 - Complex.I * h1 - (1 - Complex.I) * h0 + Complex.I_sq
  exact two_ne_zero h3

private theorem rootn_parity : Parity.noParity.Holds .rootn := fun h =>
  root_parity (h 2 one_le_two)

private theorem sqrt_parity : Parity.noParity.Holds .sqrt := by
  intro h
  have h1 := h 1 le_rfl
  rw [fn_sqrt_eq_rootn] at h1
  exact root_parity h1

/-! ## Conjugation off the cut -/

/-- A function whose jumps are the negative reals commutes with conjugation off
its cut and at no jump, when its representative does so on the slit plane and
its values at the jumps are not real. -/
private theorem offCut_of {f : ℂ → Option ℂ} {F : ℂ → ℂ} (hF : Represents f F)
    (hj : jumps f = negativeReals) (hd : ∀ u ≠ 0, (f u).isSome)
    (hc : ∀ u ∈ Complex.slitPlane, F (starRingEnd ℂ u) = starRingEnd ℂ (F u))
    (hi : ∀ u ∈ negativeReals, (F u).im ≠ 0) :
    (∀ u ∉ cutOf f, ConjugatesAt f u) ∧ ∀ u ∈ jumps f, ¬ConjugatesAt f u := by
  constructor
  · intro u hu
    rw [cutOf_eq_nonpositiveReals hj, notMem_nonpositiveReals_iff] at hu
    have h0 := Complex.slitPlane_ne_zero hu
    exact map_of hF (starRingEnd ℂ) (starRingEnd ℂ)
      (iff_of_true (hd _ ((map_ne_zero (starRingEnd ℂ)).2 h0)) (hd u h0)) fun _ => hc u hu
  · intro u hu h
    rw [hj] at hu
    have h1 : f (starRingEnd ℂ u) = (f u).map (starRingEnd ℂ) := h
    rw [Complex.conj_eq_iff_im.2 hu.1, hF.eq_some (hd u (ne_zero_of_mem_negativeReals hu)),
      Option.map_some] at h1
    exact ne_conj (hi u hu) (Option.some_injective _ h1)

private theorem log_conj : Conjugation.offCut.Holds .log :=
  ⟨hasJump_log, fun n _ => offCut_of (represents_log n) (jumps_log n)
    (fun _ h => isSome_log.2 h)
    (fun u hu => Complex.log_conj u (Complex.mem_slitPlane_iff_arg.1 hu).1)
    fun _ hu => (log_im_of_mem_negativeReals hu).trans_ne Real.pi_ne_zero⟩

private theorem root_conj {u : ℂ} (hu : u ∈ Complex.slitPlane) (d : ℕ) :
    root (starRingEnd ℂ u) d = starRingEnd ℂ (root u d) := by
  rw [root, root, Complex.conj_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hu).1, map_inv₀,
    map_natCast]

/-- The label `OffCut` of `rootn` at one degree. -/
private theorem rootn_conj_at {n : ℕ} (hn : 1 ≤ n) :
    (∀ u ∉ cutOf (Key.rootn.fn n), ConjugatesAt (Key.rootn.fn n) u) ∧
      ∀ u ∈ jumps (Key.rootn.fn n), ¬ConjugatesAt (Key.rootn.fn n) u := by
  rcases hn.eq_or_lt with rfl | h
  · rw [jumps_rootn_one, fn_rootn_one]
    exact ⟨fun _ _ => rfl, fun u hu => absurd hu (Set.notMem_empty u)⟩
  · exact offCut_of (represents_rootn hn) (jumps_rootn h)
      (fun u _ => Option.isSome_iff_exists.2 ⟨_, value_rootn hn u⟩) (fun _ hu => root_conj hu n)
      fun _ hu => (root_im_pos h hu).ne'

private theorem rootn_conj : Conjugation.offCut.Holds .rootn :=
  ⟨hasJump_rootn, fun _ hn => rootn_conj_at hn⟩

private theorem sqrt_conj : Conjugation.offCut.Holds .sqrt := by
  refine ⟨hasJump_sqrt, fun _ _ => ?_⟩
  rw [fn_sqrt_eq_rootn]
  exact rootn_conj_at one_le_two

/-! ## The statement -/

/-- Proves `Symmetries`. -/
public theorem symmetries : Symmetries := by
  intro key
  cases key with
  | sin => exact ⟨sin_period, sin_parity, trivial, sin_conj⟩
  | cos => exact ⟨cos_period, cos_parity, trivial, cos_conj⟩
  | tan => exact ⟨tan_period, tan_parity, trivial, tan_conj⟩
  | asin => exact ⟨asin_period, asin_parity, trivial, asin_conj⟩
  | acos => exact ⟨acos_period, acos_parity, trivial, acos_conj⟩
  | atan => exact ⟨atan_period, atan_parity, trivial, atan_conj⟩
  | exp => exact ⟨exp_period, exp_parity, trivial, exp_conj⟩
  | log => exact ⟨log_period, log_parity, trivial, log_conj⟩
  | sqrt => exact ⟨sqrt_period, sqrt_parity, trivial, sqrt_conj⟩
  | rootn => exact ⟨rootn_period, rootn_parity, trivial, rootn_conj⟩
  | abs => exact ⟨abs_period, abs_parity, abs_signRule, abs_conj⟩

end Kalyx.Proofs.Registry.Symmetries
