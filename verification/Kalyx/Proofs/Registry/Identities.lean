module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Roots
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the identity list

Proves `IdentitiesHold` of `Kalyx.Statements.Registry.Items`. The order, the
conditions and the records of the entries are decided by evaluation. Each entry
then follows from the values of its two sides. For the two entries that are
stated under a condition, `√(u²) = |u|` and `log (exp u) = u`, the condition is
shown to be equivalent to the equality, which gives both that they hold where it
does and that they fail elsewhere.
-/

namespace Kalyx.Proofs.Registry.Identities

open Kalyx.Spec.Registry Kalyx.Statements.Registry
open Kalyx.Spec.Terms (zpowMeaning)

/-! ## Powers of roots -/

/-- A power with a natural exponent always has a value. -/
private theorem zpowMeaning_natCast (x : ℂ) (k : ℕ) : zpowMeaning x k = some (x ^ k) := by
  have h : ¬(x = 0 ∧ (k : ℤ) < 0) := fun h => not_lt.2 (Int.natCast_nonneg k) h.2
  rw [zpowMeaning, ite_eq_right h, zpow_natCast]

/-- `rootn(u, n)^k = u^⌊k/n⌋ rootn(u, n)^(k mod n)`. -/
private theorem rootPow_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (u : ℂ) :
    (value .rootn [u, n]).bind (zpowMeaning · k) = rootPowRight n k u (value .rootn [u, n]) := by
  have h : root u n ^ k = u ^ (k / n) * root u n ^ (k % n) := by
    calc
      root u n ^ k = root u n ^ (n * (k / n) + k % n) := by rw [Nat.div_add_mod]
      _ = u ^ (k / n) * root u n ^ (k % n) := by rw [pow_add, pow_mul, root_pow hn]
  simp only [value_rootn hn, rootPowRight, Option.bind_some, zpowMeaning_natCast,
    Option.map_some, h]

/-- The call of `sqrt` is that of `rootn` with the degree 2. -/
private theorem value_sqrt_eq_rootn (u : ℂ) : value .sqrt [u] = value .rootn [u, (2 : ℕ)] :=
  congrFun (fn_sqrt_eq_rootn 1) u

/-- `(√u)^k = u^⌊k/2⌋ (√u)^(k mod 2)`. -/
private theorem sqrtPow_eq (k : ℕ) (u : ℂ) :
    (value .sqrt [u]).bind (zpowMeaning · k) = rootPowRight 2 k u (value .sqrt [u]) := by
  rw [value_sqrt_eq_rootn]
  exact rootPow_eq one_le_two k u

/-! ## Equalities under a condition -/

/-- `√(u²) = |u|` exactly at the reals. The right side is in the range of the
square root, so what is left is `|u|² = u²`. -/
private theorem sqrtSq_iff (u : ℂ) : value .sqrt [u ^ 2] = value .abs [u] ↔ u.im = 0 := by
  have hp : 0 < Real.pi / (2 : ℕ) := div_pos Real.pi_pos (Nat.cast_pos.2 two_pos)
  have h1 : ((‖u‖ : ℝ) : ℂ) = 0 ∨ -(Real.pi / (2 : ℕ)) < ((‖u‖ : ℝ) : ℂ).arg ∧
      ((‖u‖ : ℝ) : ℂ).arg ≤ Real.pi / (2 : ℕ) := by
    rw [Complex.arg_ofReal_of_nonneg (norm_nonneg u)]
    exact .inr ⟨by linarith, hp.le⟩
  rw [value_sqrt_eq_rootn, value_rootn one_le_two, value_abs, Option.some_inj,
    root_eq_iff one_le_two, and_iff_right h1, ← Complex.ofReal_pow, Complex.sq_norm,
    Complex.normSq_apply, sq, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  refine ⟨fun h => mul_self_eq_zero.1 (by linarith [h.1]), fun h => ?_⟩
  rw [h]
  constructor <;> ring

/-- The left side of `log (exp u) = u` is defined everywhere. -/
private theorem exp_bind_log (u : ℂ) :
    (value .exp [u]).bind (value .log [·]) = some (Complex.log (Complex.exp u)) :=
  value_log (Complex.exp_ne_zero u)

/-- `log (exp u) = u` exactly in the strip `-π < Im u ≤ π`. -/
private theorem logExp_iff (u : ℂ) :
    (value .exp [u]).bind (value .log [·]) = some u ↔ -Real.pi < u.im ∧ u.im ≤ Real.pi := by
  rw [exp_bind_log, Option.some_inj]
  refine ⟨fun h => ?_, fun h => Complex.log_exp h.1 h.2⟩
  rw [← h, Complex.log_im]
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-! ## Equalities on the domain of the left side -/

/-- An identity keeps the domain of its left side `g (f u) = u`, when `f` is
defined exactly where the condition holds and `g` takes its values there back to
the operand. -/
private theorem keepsLeftDomain_holds {f g : ℂ → Option ℂ} {c : ℂ → Prop}
    (hf : ∀ u, (f u).isSome ↔ c u) (hg : ∀ u, c u → (f u).bind g = some u) :
    IdentityClass.keepsLeftDomain.Holds c (fun u => (f u).bind g) some := fun u =>
  ⟨⟨fun h => (hf u).1 (Option.isSome_of_isSome_bind h),
    fun h => Option.isSome_iff_exists.2 ⟨u, hg u h⟩⟩, rfl, hg u⟩

/-- A real number is its real part. -/
private theorem ofReal_re_eq {u : ℂ} (h : u.im = 0) : ((u.re : ℝ) : ℂ) = u := Complex.ext rfl h.symm

/-- `exp (log u) = u` away from 0. -/
private theorem expLog_eq {u : ℂ} (h : u ≠ 0) :
    (value .log [u]).bind (value .exp [·]) = some u := by
  rw [value_log h, Option.bind_some, value_exp, Complex.exp_log h]

/-- `sin (asin u) = u` at the reals of `[-1, 1]`. -/
private theorem sinAsin_eq {u : ℂ} (h : u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1) :
    (value .asin [u]).bind (value .sin [·]) = some u := by
  rw [value_asin h, Option.bind_some, value_sin, ← Complex.ofReal_sin,
    Real.sin_arcsin h.2.1 h.2.2, ofReal_re_eq h.1]

/-- `cos (acos u) = u` at the reals of `[-1, 1]`. -/
private theorem cosAcos_eq {u : ℂ} (h : u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1) :
    (value .acos [u]).bind (value .cos [·]) = some u := by
  rw [value_acos h, Option.bind_some, value_cos, ← Complex.ofReal_cos,
    Real.cos_arccos h.2.1 h.2.2, ofReal_re_eq h.1]

/-- `tan (atan u) = u` at the reals. -/
private theorem tanAtan_eq {u : ℂ} (h : u.im = 0) :
    (value .atan [u]).bind (value .tan [·]) = some u := by
  have hc : Complex.cos ((Real.arctan u.re : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.2 (Real.cos_arctan_pos u.re).ne'
  rw [value_atan h, Option.bind_some, value_tan hc, ← Complex.ofReal_tan, Real.tan_arctan,
    ofReal_re_eq h]

/-! ## The statement -/

/-- Every entry holds, with the records of its two sides. -/
private theorem entries_hold : ∀ entry ∈ registry.identities, entry.Holds := by
  intro entry he
  simp only [registry, identities, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, rfl, rfl⟩ <;> rintro _ _ ⟨⟩
  · intro u
    change value .rootn [u, 2] = value .sqrt [u]
    rw [value_sqrt_eq_rootn, Nat.cast_ofNat]
  · exact value_rootn_one
  · intro u
    change some (((‖((‖u‖ : ℝ) : ℂ)‖ : ℝ)) : ℂ) = some ((‖u‖ : ℝ) : ℂ)
    rw [Complex.norm_real, norm_norm]
  · next n k hn _ => exact rootPow_eq hn k
  · next k _ => exact sqrtPow_eq k
  · exact fun u hu => ⟨rfl, (sqrtSq_iff u).2 hu⟩
  · exact fun u hu => ⟨Option.isSome_iff_exists.2 ⟨u, (logExp_iff u).2 hu⟩, (logExp_iff u).2 hu⟩
  · exact keepsLeftDomain_holds (fun _ => isSome_log) fun _ => expLog_eq
  · exact keepsLeftDomain_holds (fun _ => isSome_asin) fun _ => sinAsin_eq
  · exact keepsLeftDomain_holds (fun _ => isSome_acos) fun _ => cosAcos_eq
  · exact keepsLeftDomain_holds (fun _ => isSome_atan) fun _ => tanAtan_eq

/-- The two entries of the class `UnderAssumption` have both sides defined
everywhere, and fail where the condition does not hold. -/
private theorem fail_elsewhere : ∀ entry ∈ registry.identities, entry.cls = .underAssumption →
    ∀ l r, Sides entry.id l r → ∀ u,
      (l u).isSome ∧ (r u).isSome ∧ (¬entry.condition.At u → l u ≠ r u) := by
  intro entry he hc
  have h := (by decide +kernel : ∀ e ∈ registry.identities, e.cls = .underAssumption →
    e = ⟨.sqrtSq, .underAssumption, .real, [.sqrt, .abs], 2⟩ ∨
      e = ⟨.logExp, .underAssumption, .principalStrip, [.log, .exp], 2⟩) entry he hc
  rcases h with rfl | rfl <;> rintro _ _ ⟨⟩ u
  · exact ⟨rfl, rfl, mt (sqrtSq_iff u).1⟩
  · exact ⟨Option.isSome_iff_exists.2 ⟨_, exp_bind_log u⟩, rfl, mt (logExp_iff u).1⟩

/-- Proves `IdentitiesHold`. -/
public theorem identitiesHold : IdentitiesHold :=
  ⟨by decide +kernel, entries_hold, by decide +kernel, fail_elsewhere, fun key =>
    (by decide +kernel : ∀ k ∈ Key.all, ∃ entry ∈ registry.identities,
      k ∈ entry.records.take entry.count) key (mem_keys key)⟩

end Kalyx.Proofs.Registry.Identities
