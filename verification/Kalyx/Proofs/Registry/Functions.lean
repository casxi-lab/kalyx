module

public import Kalyx.Proofs.Registry.PartialFunctions
public import Kalyx.Spec.Registry.Items
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the functions of the records

For each record: the values of its calls (`value_*`) with their domains, an
ordinary function that represents its function at a degree (`represents_*`),
and whether it is real at the reals; `fn_*` writes the function of a record as
a call where a proof rewrites with it. The records other than `rootn` do not
read the degree, and `sqrt` is `rootn` at the degree 2, so what holds of
`rootn` at every degree gives what is needed of `sqrt`. The derivatives of
`sin`, `cos`, `tan` and `exp` are here too, since the proofs of the derivatives
and of the Taylor models both use them. The last lemmas turn a check of the
lists of the keys and the slots into a statement about all of them.
-/

namespace Kalyx.Proofs.Registry

open Filter Topology
open Kalyx.Spec.Registry

variable {u : ℂ}

/-! ## The function of a record as a call -/

/-- The function of `sin` is its call with one argument. -/
@[simp] public theorem fn_sin (n : ℕ) (u : ℂ) : Key.sin.fn n u = value .sin [u] := rfl
/-- The function of `exp` is its call with one argument. -/
@[simp] public theorem fn_exp (n : ℕ) (u : ℂ) : Key.exp.fn n u = value .exp [u] := rfl
/-- The function of `sqrt` is its call with one argument. -/
private theorem fn_sqrt (n : ℕ) (u : ℂ) : Key.sqrt.fn n u = value .sqrt [u] := rfl
/-- The function of `rootn` is its call with the degree as the second argument. -/
@[simp] public theorem fn_rootn (n : ℕ) (u : ℂ) : Key.rootn.fn n u = value .rootn [u, n] := rfl
/-- The function of `abs` is its call with one argument. -/
@[simp] public theorem fn_abs (n : ℕ) (u : ℂ) : Key.abs.fn n u = value .abs [u] := rfl

/-- Only `rootn` reads the degree. -/
private theorem fn_eq_fn_one {key : Key} (h : key ≠ .rootn) (n : ℕ) : key.fn n = key.fn 1 := by
  cases key <;> first | exact absurd rfl h | rfl

/-- A property of a record other than `rootn` at every degree is one at the
degree 1. -/
private theorem every_iff {key : Key} (h : key ≠ .rootn) {P : (ℂ → Option ℂ) → Prop} :
    key.Every P ↔ P (key.fn 1) :=
  ⟨fun hP => hP 1 le_rfl, fun hP n _ => by rw [fn_eq_fn_one h n]; exact hP⟩

/-! ## Values of the calls -/

/-- The value of `sin`. -/
@[simp] public theorem value_sin (u : ℂ) : value .sin [u] = some (Complex.sin u) := rfl
/-- The value of `cos`. -/
@[simp] public theorem value_cos (u : ℂ) : value .cos [u] = some (Complex.cos u) := rfl
/-- The value of `exp`. -/
@[simp] public theorem value_exp (u : ℂ) : value .exp [u] = some (Complex.exp u) := rfl
/-- The value of `sqrt`. -/
@[simp] public theorem value_sqrt (u : ℂ) : value .sqrt [u] = some (root u 2) := rfl
/-- The value of `abs`. -/
@[simp] public theorem value_abs (u : ℂ) : value .abs [u] = some ((‖u‖ : ℝ) : ℂ) := rfl

/-- The value of `tan` where the cosine is not 0. -/
public theorem value_tan (h : Complex.cos u ≠ 0) : value .tan [u] = some (Complex.tan u) := by
  rw [Complex.tan_eq_sin_div_cos]
  exact ite_eq_right h

/-- `tan` has no value where the cosine is 0. -/
public theorem value_tan_eq_none (h : Complex.cos u = 0) : value .tan [u] = none := ite_eq_left h

/-- The value of `asin` at the reals of `[-1, 1]`. -/
public theorem value_asin (h : u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1) :
    value .asin [u] = some ((Real.arcsin u.re : ℝ) : ℂ) := ite_eq_left h

/-- The value of `acos` at the reals of `[-1, 1]`. -/
public theorem value_acos (h : u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1) :
    value .acos [u] = some ((Real.arccos u.re : ℝ) : ℂ) := ite_eq_left h

/-- The value of `atan` at the reals. -/
public theorem value_atan (h : u.im = 0) : value .atan [u] = some ((Real.arctan u.re : ℝ) : ℂ) :=
  ite_eq_left h

/-- The value of `log` away from 0. -/
public theorem value_log (h : u ≠ 0) : value .log [u] = some (Complex.log u) := ite_eq_right h

/-- `log` has no value at 0. -/
@[simp] public theorem value_log_zero : value .log [0] = none := ite_eq_left rfl

/-- The value of `rootn` at a degree `n ≥ 1`. -/
public theorem value_rootn {n : ℕ} (hn : 1 ≤ n) (u : ℂ) :
    value .rootn [u, n] = some (root u n) := ite_eq_left ⟨n, hn, rfl⟩

/-- `rootn` at the degree 1 is the identity. -/
@[simp] public theorem value_rootn_one (u : ℂ) : value .rootn [u, 1] = some u := by
  have h := value_rootn le_rfl u
  simpa [root] using h

/-- The value of `asin` at a real of `[-1, 1]`. -/
public theorem value_asin_ofReal {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    value .asin [(x : ℂ)] = some ((Real.arcsin x : ℝ) : ℂ) := value_asin ⟨rfl, h1, h2⟩

/-- The value of `acos` at a real of `[-1, 1]`. -/
public theorem value_acos_ofReal {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    value .acos [(x : ℂ)] = some ((Real.arccos x : ℝ) : ℂ) := value_acos ⟨rfl, h1, h2⟩

/-- The value of `atan` at a real. -/
@[simp] public theorem value_atan_ofReal (x : ℝ) :
    value .atan [(x : ℂ)] = some ((Real.arctan x : ℝ) : ℂ) := value_atan rfl

/-- The value of `log` at a positive real. -/
public theorem value_log_ofReal {x : ℝ} (h : 0 < x) :
    value .log [(x : ℂ)] = some ((Real.log x : ℝ) : ℂ) := by
  rw [value_log (Complex.ofReal_ne_zero.2 h.ne'), Complex.ofReal_log h.le]

/-- The value of `abs` at a real. -/
public theorem value_abs_ofReal (x : ℝ) : value .abs [(x : ℂ)] = some ((|x| : ℝ) : ℂ) := by
  rw [value_abs, Complex.norm_real, Real.norm_eq_abs]

/-! ## Domains -/

/-- `tan` has a value where the cosine is not 0. -/
@[simp] public theorem isSome_tan : (value .tan [u]).isSome ↔ Complex.cos u ≠ 0 := by
  by_cases h : Complex.cos u = 0
  · simp [value_tan_eq_none h, h]
  · simp [value_tan h, h]

/-- `asin` has a value at the reals of `[-1, 1]`. -/
@[simp] public theorem isSome_asin :
    (value .asin [u]).isSome ↔ u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1 := Option.isSome_ite

/-- `acos` has a value at the reals of `[-1, 1]`. -/
@[simp] public theorem isSome_acos :
    (value .acos [u]).isSome ↔ u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1 := Option.isSome_ite

/-- `atan` has a value at the reals. -/
@[simp] public theorem isSome_atan : (value .atan [u]).isSome ↔ u.im = 0 := Option.isSome_ite

/-- `log` has a value away from 0. -/
@[simp] public theorem isSome_log : (value .log [u]).isSome ↔ u ≠ 0 := by
  by_cases h : u = 0
  · simp [h]
  · simp [value_log h, h]

/-- `rootn` has a value at the degrees that are natural numbers `n ≥ 1`. -/
@[simp] public theorem isSome_rootn {d : ℂ} :
    (value .rootn [u, d]).isSome ↔ ∃ n : ℕ, 1 ≤ n ∧ d = n := Option.isSome_ite

/-- The domain of `sin` is the whole plane. -/
@[simp] public theorem domainOf_sin (n : ℕ) : domainOf (Key.sin.fn n) = Set.univ :=
  domainOf_eq_univ value_sin

/-- The domain of `cos` is the whole plane. -/
@[simp] public theorem domainOf_cos (n : ℕ) : domainOf (Key.cos.fn n) = Set.univ :=
  domainOf_eq_univ value_cos

/-- The domain of `tan` is where the cosine is not 0. -/
@[simp] public theorem domainOf_tan (n : ℕ) :
    domainOf (Key.tan.fn n) = {u | Complex.cos u ≠ 0} := Set.ext fun _ => isSome_tan

/-- The domain of `exp` is the whole plane. -/
@[simp] public theorem domainOf_exp (n : ℕ) : domainOf (Key.exp.fn n) = Set.univ :=
  domainOf_eq_univ value_exp

/-! ## Representatives -/

/-- `sin` is represented by the sine. -/
public theorem represents_sin (n : ℕ) : Represents (Key.sin.fn n) Complex.sin :=
  represents_of_forall value_sin

/-- `cos` is represented by the cosine. -/
public theorem represents_cos (n : ℕ) : Represents (Key.cos.fn n) Complex.cos :=
  represents_of_forall value_cos

/-- `tan` is represented by the tangent. -/
public theorem represents_tan (n : ℕ) : Represents (Key.tan.fn n) Complex.tan := fun u v h => by
  have hs : (value .tan [u]).isSome := Option.isSome_iff_exists.2 ⟨v, h⟩
  exact Option.some_injective _ (h.symm.trans (value_tan (isSome_tan.1 hs)))

/-- `asin` is represented by the real arcsine of the real part. -/
public theorem represents_asin (n : ℕ) :
    Represents (Key.asin.fn n) fun u => ((Real.arcsin u.re : ℝ) : ℂ) := fun u v h => by
  have hs : (value .asin [u]).isSome := Option.isSome_iff_exists.2 ⟨v, h⟩
  exact Option.some_injective _ (h.symm.trans (value_asin (isSome_asin.1 hs)))

/-- `acos` is represented by the real arccosine of the real part. -/
public theorem represents_acos (n : ℕ) :
    Represents (Key.acos.fn n) fun u => ((Real.arccos u.re : ℝ) : ℂ) := fun u v h => by
  have hs : (value .acos [u]).isSome := Option.isSome_iff_exists.2 ⟨v, h⟩
  exact Option.some_injective _ (h.symm.trans (value_acos (isSome_acos.1 hs)))

/-- `atan` is represented by the real arctangent of the real part. -/
public theorem represents_atan (n : ℕ) :
    Represents (Key.atan.fn n) fun u => ((Real.arctan u.re : ℝ) : ℂ) := fun u v h => by
  have hs : (value .atan [u]).isSome := Option.isSome_iff_exists.2 ⟨v, h⟩
  exact Option.some_injective _ (h.symm.trans (value_atan (isSome_atan.1 hs)))

/-- `exp` is represented by the exponential function. -/
public theorem represents_exp (n : ℕ) : Represents (Key.exp.fn n) Complex.exp :=
  represents_of_forall value_exp

/-- `log` is represented by the principal logarithm. -/
public theorem represents_log (n : ℕ) : Represents (Key.log.fn n) Complex.log := fun u v h => by
  have hs : (value .log [u]).isSome := Option.isSome_iff_exists.2 ⟨v, h⟩
  exact Option.some_injective _ (h.symm.trans (value_log (isSome_log.1 hs)))

/-- `rootn` at a degree `n ≥ 1` is represented by the root of that degree. -/
public theorem represents_rootn {n : ℕ} (hn : 1 ≤ n) :
    Represents (Key.rootn.fn n) fun u => root u n :=
  represents_of_forall (value_rootn hn)

/-- `abs` is represented by the absolute value. -/
public theorem represents_abs (n : ℕ) : Represents (Key.abs.fn n) fun u => ((‖u‖ : ℝ) : ℂ) :=
  represents_of_forall value_abs

/-! ## Roots of the degrees 1 and 2 -/

/-- `rootn` at the degree 1 is the identity. -/
public theorem fn_rootn_one : Key.rootn.fn 1 = some := by
  funext u
  rw [fn_rootn, Nat.cast_one, value_rootn_one]

/-- `sqrt` is `rootn` at the degree 2. -/
public theorem fn_sqrt_eq_rootn (n : ℕ) : Key.sqrt.fn n = Key.rootn.fn 2 := by
  funext u
  rw [fn_rootn, value_rootn one_le_two, fn_sqrt, value_sqrt, Nat.cast_ofNat]

/-- A property of `sqrt` is one of `rootn` at the degree 2. -/
public theorem every_sqrt {P : (ℂ → Option ℂ) → Prop} :
    Key.sqrt.Every P ↔ P (Key.rootn.fn 2) := by
  rw [every_iff (key := .sqrt) (by decide), fn_sqrt_eq_rootn]

/-! ## Real values at the reals -/

/-- `sin` is real at the reals. -/
public theorem realOnReals_sin (n : ℕ) : RealOnReals (Key.sin.fn n) := fun x v h =>
  represents_sin n x v h ▸ Complex.sin_ofReal_im x

/-- `cos` is real at the reals. -/
public theorem realOnReals_cos (n : ℕ) : RealOnReals (Key.cos.fn n) := fun x v h =>
  represents_cos n x v h ▸ Complex.cos_ofReal_im x

/-- `tan` is real at the reals of its domain. -/
public theorem realOnReals_tan (n : ℕ) : RealOnReals (Key.tan.fn n) := fun x v h =>
  represents_tan n x v h ▸ Complex.tan_ofReal_im x

/-- `exp` is real at the reals. -/
public theorem realOnReals_exp (n : ℕ) : RealOnReals (Key.exp.fn n) := fun x v h =>
  represents_exp n x v h ▸ Complex.exp_ofReal_im x

/-! ## Derivatives of the elementary records -/

/-- The derivative of `sin` is the cosine. -/
public theorem hasComplexDeriv_sin (n : ℕ) (u : ℂ) :
    HasComplexDeriv (Key.sin.fn n) u (Complex.cos u) :=
  ⟨Complex.sin, Eventually.of_forall value_sin, Complex.hasDerivAt_sin u⟩

/-- The derivative of `cos` is the negative sine. -/
public theorem hasComplexDeriv_cos (n : ℕ) (u : ℂ) :
    HasComplexDeriv (Key.cos.fn n) u (-Complex.sin u) :=
  ⟨Complex.cos, Eventually.of_forall value_cos, Complex.hasDerivAt_cos u⟩

/-- The derivative of `exp` is `exp`. -/
public theorem hasComplexDeriv_exp (n : ℕ) (u : ℂ) :
    HasComplexDeriv (Key.exp.fn n) u (Complex.exp u) :=
  ⟨Complex.exp, Eventually.of_forall value_exp, Complex.hasDerivAt_exp u⟩

/-- The derivative of `tan` where the cosine is not 0 is its inverse square. -/
public theorem hasComplexDeriv_tan (n : ℕ) (h : Complex.cos u ≠ 0) :
    HasComplexDeriv (Key.tan.fn n) u (1 / Complex.cos u ^ 2) := by
  refine ⟨Complex.tan, ?_, Complex.hasDerivAt_tan h⟩
  filter_upwards [Complex.continuous_cos.continuousAt.eventually_ne h] with z hz
  exact value_tan hz

/-! ## Lists of all keys and slots -/

/-- Every key is in the list of the keys. -/
public theorem mem_keys (key : Key) : key ∈ Key.all := by cases key <;> decide

/-- Every slot is in the list of the slots. -/
public theorem mem_slots (slot : Slot) : slot ∈ Slot.all :=
  List.mem_of_getElem? (i := slot.ctorIdx) (by cases slot <;> rfl)

end Kalyx.Proofs.Registry
