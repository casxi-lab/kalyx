module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Functions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the domains

Proves `DomainsExact` of `Kalyx.Statements.Registry.Items`: the domain, the
support and the undefined points of every record. The domain of a record is read
from its call with the right number of arguments, since with another number
neither side of a domain label holds. The excluded degrees of `rootn` are no
positive integers; for the real algebraic constants this is that an irreducible
polynomial over the rationals of a degree of at least 2 has no rational root.
-/

namespace Kalyx.Proofs.Registry.Domains

open Kalyx.Spec.Registry Kalyx.Statements.Registry
open Kalyx.Spec.Fields.QPoly (MonicIrreducible toPoly)

/-! ## Calls with one argument -/

/-- The function of a record other than `rootn` is its call with one argument. -/
private theorem fn_eq_value {key : Key} (hk : key ≠ .rootn) (n : ℕ) (u : ℂ) :
    key.fn n u = value key [u] := by
  cases key <;> first | exact absurd rfl hk | rfl

/-- A record other than `rootn` has a domain label when its function has a value
exactly where the condition of the label holds. -/
private theorem domain_holds {key : Key} {x : Domain} (hk : key ≠ .rootn)
    (hx : x ≠ .positiveDegree) (h : ∀ u, (key.fn 1 u).isSome ↔ x.Condition [u]) :
    x.Holds key := by
  rintro (_ | ⟨u, _ | ⟨_, _⟩⟩)
  · exact iff_of_false (by cases key <;> exact Bool.false_ne_true) (by cases x <;> exact id)
  · rw [← fn_eq_value hk 1 u]
    exact h u
  · exact iff_of_false (by cases key <;> first | exact absurd rfl hk | exact Bool.false_ne_true)
      (by cases x <;> first | exact absurd rfl hx | exact id)

/-- The labels of a record with one argument and a value at every operand. -/
private theorem total_holds {key : Key} (hk : key ≠ .rootn) (ha : (record key).arity = 1)
    (h : ∀ n u, (key.fn n u).isSome) :
    Domain.total.Holds key ∧ Support.complex.Holds key ∧ UndefinedPoints.noPoints.Holds key := by
  refine ⟨domain_holds (x := .total) hk (by decide) fun u => iff_of_true (h 1 u) trivial,
    fun n _ u _ => h n u, fun args hargs => ?_⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 (hargs.trans ha)
  rw [← fn_eq_value hk 1 u]
  exact h 1 u

/-! ## Real arguments only -/

/-- A record that is defined at reals only and has the values of a real function
there has real arguments and real values. -/
private theorem real_holds {key : Key} {F : ℂ → ℝ}
    (hF : ∀ n, Represents (key.fn n) fun u => (F u : ℂ))
    (h : ∀ n u, (key.fn n u).isSome → u.im = 0) : Support.real.Holds key := by
  intro n _ u v hv
  refine ⟨h n u (Option.isSome_iff_exists.2 ⟨v, hv⟩), ?_⟩
  rw [hF n u v hv, Complex.ofReal_im]

/-- A rational multiple of `i` other than 0 is not real. -/
private theorem ratCast_mul_I_im_ne_zero {c : ℚ} (hc : c ≠ 0) : ((c : ℂ) * Complex.I).im ≠ 0 := by
  have h : ((c : ℂ) * Complex.I).im = c := by simp
  rw [h]
  exact Rat.cast_ne_zero.2 hc

/-- The labels of `asin` and `acos`, which have a value at the reals of `[-1, 1]`
and nowhere else. -/
private theorem unitInterval_holds {key : Key} {F : ℂ → ℝ} (hk : key ≠ .rootn)
    (hF : ∀ n, Represents (key.fn n) fun u => (F u : ℂ))
    (h : ∀ n u, (key.fn n u).isSome ↔ u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1) :
    Domain.realUnitInterval.Holds key ∧ Support.real.Holds key ∧
      UndefinedPoints.beyondOneOrImaginary.Holds key := by
  refine ⟨domain_holds (x := .realUnitInterval) hk (by decide) (h 1),
    real_holds hF fun n u hu => ((h n u).1 hu).1,
    fun n _ => ⟨fun q hq => ?_, fun c hc => ?_⟩⟩ <;>
    refine Option.not_isSome_iff_eq_none.1 fun hs => ?_
  · have h1 := ((h n q).1 hs).2
    rw [Complex.ratCast_re] at h1
    have h2 : |(q : ℝ)| ≤ 1 := abs_le.2 h1
    exact not_lt.2 (by exact_mod_cast h2) hq
  · exact ratCast_mul_I_im_ne_zero hc ((h n _).1 hs).1

/-! ## Degrees -/

/-- A degree is a natural number `n ≥ 1` exactly when it is an integer `m ≥ 1`. -/
private theorem exists_nat_iff_exists_int {d : ℂ} :
    (∃ n : ℕ, 1 ≤ n ∧ d = n) ↔ ∃ m : ℤ, 1 ≤ m ∧ d = m := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, by exact_mod_cast hn, (Int.cast_natCast n).symm⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
    exact ⟨n, by exact_mod_cast hm, Int.cast_natCast n⟩

/-- The last coefficient of a list is that of its polynomial. -/
private theorem coeff_toPoly_concat (l : List ℚ) (c : ℚ) :
    (toPoly (l ++ [c])).coeff l.length = c := by
  induction l with
  | nil => simp [toPoly]
  | cons a l ih => simp [toPoly, ih]

/-- A natural number is no root of a monic irreducible polynomial over the
rationals of a degree of at least 2. -/
private theorem aeval_natCast_ne_zero {m : List ℚ} (hm : MonicIrreducible m)
    (hl : 3 ≤ m.length) (n : ℕ) : Polynomial.aeval (n : ℝ) (toPoly m) ≠ 0 := by
  intro h
  rw [← map_natCast (algebraMap ℚ ℝ)] at h
  refine hm.2.not_isRoot_of_natDegree_ne_one ?_ (Polynomial.isRoot_of_aeval_algebraMap_eq_zero h)
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hm.1
  have h1 : l.length ≤ (toPoly (l ++ [1])).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [coeff_toPoly_concat]; exact one_ne_zero)
  rw [List.length_append, List.length_singleton] at hl
  omega

/-- An excluded degree is no positive integer. -/
private theorem not_excludedDegree {n : ℕ} (hn : 1 ≤ n) : ¬ExcludedDegree n := by
  rintro (⟨m, hm, h⟩ | ⟨q, hq, h⟩ | h | h | ⟨_, ⟨hm, hl, -⟩, -, x, ⟨hx, -⟩, h⟩ |
    ⟨_, -, -, -, him, -⟩)
  · have h1 : (n : ℤ) = m := by exact_mod_cast h
    omega
  · have h1 : q = n := by exact_mod_cast h.symm
    exact hq (h1.symm ▸ (rfl : (n : ℚ).isInt = true))
  · have h1 : (n : ℝ) = Real.pi := by exact_mod_cast h
    have h2 : (3 : ℝ) < n := by rw [h1]; exact Real.pi_gt_three
    have h3 : (n : ℝ) < 4 := by rw [h1]; exact Real.pi_lt_four
    have h4 : 3 < n := by exact_mod_cast h2
    have h5 : n < 4 := by exact_mod_cast h3
    omega
  · have h1 := congrArg Complex.im h
    rw [Complex.natCast_im, Complex.I_im] at h1
    exact zero_ne_one h1
  · have h1 : (n : ℝ) = x := by exact_mod_cast h
    refine aeval_natCast_ne_zero hm hl n ?_
    rw [h1]
    exact (Polynomial.mem_aroots'.1 (Multiset.mem_toFinset.1 hx)).2
  · exact him (Complex.natCast_im n)

/-- The labels of `rootn`. -/
private theorem rootn_holds : Domain.positiveDegree.Holds .rootn ∧ Support.complex.Holds .rootn ∧
    UndefinedPoints.excludedDegrees.Holds .rootn := by
  refine ⟨?_, fun n hn _ _ => isSome_rootn.2 ⟨n, hn, rfl⟩,
    fun u => ⟨isSome_rootn.2 ⟨1, le_rfl, Nat.cast_one.symm⟩, fun d hd => ?_⟩⟩
  · rintro (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
    · exact iff_of_false Bool.false_ne_true id
    · exact iff_of_false Bool.false_ne_true id
    · exact isSome_rootn.trans exists_nat_iff_exists_int
    · exact iff_of_false Bool.false_ne_true id
  · refine Option.not_isSome_iff_eq_none.1 fun hs => ?_
    obtain ⟨n, hn, rfl⟩ := isSome_rootn.1 hs
    exact not_excludedDegree hn hd

/-! ## The statement -/

/-- The cosine is not 0 at a number that is not real. -/
private theorem cos_ne_zero {u : ℂ} (hu : u.im ≠ 0) : Complex.cos u ≠ 0 := by
  intro h
  obtain ⟨k, rfl⟩ := Complex.cos_eq_zero_iff.1 h
  have h1 : ((2 * k + 1) * Real.pi / 2 : ℂ) = (((2 * k + 1) * Real.pi / 2 : ℝ) : ℂ) := by simp
  exact hu (by rw [h1, Complex.ofReal_im])

/-- Proves `DomainsExact`. -/
public theorem domainsExact : DomainsExact := by
  intro key
  cases key
  case tan =>
    exact ⟨domain_holds (x := .cosineNonzero) (by decide) (by decide) fun _ => isSome_tan,
      fun _ _ _ hu => isSome_tan.2 (cos_ne_zero hu), fun _ _ m =>
        value_tan_eq_none (Complex.cos_eq_zero_iff.2 ⟨m, (mul_div_assoc _ _ _).symm⟩)⟩
  case asin => exact unitInterval_holds (by decide) represents_asin fun _ _ => isSome_asin
  case acos => exact unitInterval_holds (by decide) represents_acos fun _ _ => isSome_acos
  case atan =>
    exact ⟨domain_holds (x := .real) (by decide) (by decide) fun _ => isSome_atan,
      real_holds represents_atan fun _ _ h => isSome_atan.1 h, fun _ _ _ hc =>
        Option.not_isSome_iff_eq_none.1 fun h => ratCast_mul_I_im_ne_zero hc (isSome_atan.1 h)⟩
  case log =>
    exact ⟨domain_holds (x := .nonzero) (by decide) (by decide) fun _ => isSome_log,
      fun _ _ _ hu => isSome_log.2 fun h => hu (by rw [h, Complex.zero_im]),
      fun _ _ => value_log_zero⟩
  case rootn => exact rootn_holds
  all_goals exact total_holds (by decide) rfl fun _ _ => rfl

end Kalyx.Proofs.Registry.Domains
