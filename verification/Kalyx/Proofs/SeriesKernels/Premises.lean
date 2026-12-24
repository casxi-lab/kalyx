module

public import Kalyx.Statements.SeriesKernels.Premises
import Kalyx.Proofs.Enclosures.Arithmetic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas
import Mathlib.Util.CountHeartbeats

/-!
# The premises of the elementary kernels: a model

The theorem of the registered statement of
`Kalyx.Statements.SeriesKernels.Premises`, whose type is exactly that statement.

The model takes `Int` for the integers, `Rat` for the rationals, `Ball` of the
specification for the enclosures, and one value for the context. An arithmetic
operation that is defined at its arguments returns its exact result whenever a
`u64` holds the bit lengths of the numbers in it, and otherwise an error, as the
premises allow. The quotient by an enclosure that contains zero, and the inverse
of one, is a state, or an error if that enclosure is zero itself. That the
enclosures contain the true values is proved in
`Kalyx.Proofs.Enclosures.Arithmetic`. Mathlib is imported so that the gate counts
the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesKernels.Premises

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open Kalyx.Statements.SeriesKernels
open Kalyx.Spec.Enclosures (Ball Outcome)
open scoped Classical

/-! ## The model -/

private def RatFits (q : Rat) : Prop := Fits q.num ∧ Fits (q.den : Int)

private def BallFits (b : Ball) : Prop := RatFits b.lo ∧ RatFits b.hi

private def refusal : error.Error :=
  { cause := .Cancelled, span := none, message := "", frames := Slice.new _ }

/-- Returns `a` if `p` holds, and otherwise an error. -/
private noncomputable def give {A : Type} (p : Prop) (a : A) : Run A error.Error Unit :=
  if p then ok (.Ok a, ()) else ok (.Err refusal, ())

private noncomputable def settled (o : Outcome Ball) : Run (error.Settled Ball) error.Error Unit :=
  match o with
  | .ok b => give (BallFits b) (.Value b)
  | .state _ => ok (.Ok (.State .Undecided), ())
  | .err _ => ok (.Err refusal, ())

private def bitLength (n : Int) : U64 :=
  if h : Nat.size n.natAbs < 2 ^ 64 then
    UScalar.ofNatCore (Nat.size n.natAbs) (by simpa using h)
  else 0#u64

private noncomputable def model : Ops Int Rat Ball Unit where
  numerator q := q.num
  denominator q := (q.den : Int)
  lower b := b.lo
  upper b := b.hi
  bits n := ok (bitLength n)
  integerIsZero n := ok (decide (n = 0))
  magnitudeU64 n :=
    ok (if h : n.natAbs < 2 ^ 64 then some (UScalar.ofNatCore n.natAbs (by simpa using h))
      else none)
  shlBits n s := ok (n * 2 ^ s.val)
  increment n := ok (n + 1)
  divRemRounded n d := ok (.Ok (n.tdiv d, n.tmod d))
  clone x := ok x
  isZero x := ok (decide (x = 0))
  isPositive x := ok (decide (0 < x))
  isNegative x := ok (decide (x < 0))
  add x y _ := give (RatFits (x + y)) (x + y)
  subtract x y _ := give (RatFits (x - y)) (x - y)
  multiply x y _ := give (RatFits (x * y)) (x * y)
  divide x y _ := give (y ≠ 0 ∧ RatFits (x / y)) (x / y)
  compare x y _ := ok (.Ok (Ord.compare x y), ())
  absUnchecked x := ok |x|
  powerOfTwoUnchecked positive s :=
    ok ((2 : Rat) ^ (if positive then (s.val : Int) else -(s.val : Int)))
  integer n := ok (n.val : Rat)
  natural n := ok (n.val : Int)
  whole n := ok (n : Rat)
  half := ok (1 / 2)
  fraction n d _ :=
    give (d.val ≠ 0 ∧ RatFits ((n.val : Rat) / d.val)) ((n.val : Rat) / d.val)
  fromRational q _ _ := ok (.Ok (Ball.point q), ())
  fromBounds lo hi _ _ :=
    if h : lo ≤ hi then ok (.Ok (Ball.mk lo hi h), ()) else ok (.Err refusal, ())
  ballAdd x y _ _ := give (BallFits (x.add y)) (x.add y)
  ballSubtract x y _ _ := give (BallFits (x.sub y)) (x.sub y)
  ballMultiply x y _ _ := give (BallFits (x.mul y)) (x.mul y)
  ballDivide x y _ _ := settled (x.div y)
  reciprocal x _ _ := settled x.reciprocal
  square x _ _ := give (BallFits x.square) x.square
  negate x _ := give (BallFits x.neg) x.neg
  storageCost _ _ := ok (.Ok { nodes := 0#u64, bytes := 0#u64 }, ())
  limits _ :=
    ok { max_work := 0#u64, max_input_bytes := 0#u64, max_output_bytes := 0#u64,
         max_depth := 0#u64, max_nodes := 0#u64, max_storage_bytes := 0#u64,
         max_integer_bits := 100#u64, max_exponent := 0#u64, max_frames := 0#u64 }
  charge _ _ := ok (.Ok (), ())
  check _ _ _ := ok (.Ok ())
  checkBoundAt _ _ _ _ := ok (.Err refusal)
  checkWidthAt _ _ width n _ :=
    ok (match n with
      | some n => if n.val ≤ width.val then .Ok () else .Err refusal
      | none => .Err refusal)
  mark _ :=
    ok { frames := 0#usize, generation := 0#u64,
         temporaries := { nodes := 0#u64, bytes := 0#u64 } }
  restore _ _ := ok ()
  fault kind _ := ok { cause := .Fault kind, span := none, message := "", frames := Slice.new _ }

/-! ## What a call of the model returns -/

private theorem ok_inj {A : Type} {a b : A} (h : (ok a : Result A) = ok b) : a = b := by
  simpa using h

private theorem returns_value {A : Type} (a : A) (P : A → Prop) (h : P a) : Returns (ok a) P :=
  ⟨a, rfl, h⟩

private theorem yields_value {A : Type} {a : A} {P : A → Prop} (h : P a) :
    Yields (ok (.Ok a, ())) P :=
  ⟨_, rfl, by rintro _ ⟨⟩; exact h⟩

private theorem yields_error {A : Type} {P : A → Prop} : Yields (ok (.Err refusal, ())) P :=
  ⟨_, rfl, by rintro _ ⟨⟩⟩

private theorem give_eq {A : Type} {p : Prop} {a : A} (h : p) : give p a = ok (.Ok a, ()) :=
  ite_eq_left h

private theorem yields_give {A : Type} {p : Prop} {a : A} {P : A → Prop} (h : p → P a) :
    Yields (give p a) P := by
  unfold give
  split_ifs with hp
  · exact yields_value (h hp)
  · exact yields_error

private theorem yields_settled {o : Outcome Ball} {P : error.Settled Ball → Prop}
    (hvalue : ∀ b, o = .ok b → BallFits b → P (.Value b))
    (hstate : ∀ s, o = .state s → P (.State .Undecided)) : Yields (settled o) P := by
  cases o with
  | ok b => exact yields_give (hvalue b rfl)
  | state s => exact yields_value (hstate s rfl)
  | err _ => exact yields_error

/-! ## Values and validity in the model -/

private theorem fits_of_lt {n : Int} (h : n.natAbs < 2 ^ 63) : Fits n :=
  lt_of_le_of_lt (Nat.size_le.mpr h) (by norm_num)

private theorem ratFits_of {q : Rat} (h : q.num.natAbs < 2 ^ 63 ∧ q.den < 2 ^ 63) : RatFits q :=
  ⟨fits_of_lt h.1, fits_of_lt h.2⟩

private theorem ratFits_intCast {n : Int} (h : Fits n) : RatFits (n : Rat) :=
  ⟨h, fits_of_lt (n := 1) (by norm_num)⟩

private theorem ratFits_two_pow {s : Nat} (h : s + 1 < 2 ^ 64) :
    RatFits ((2 : Rat) ^ s) ∧ RatFits ((2 : Rat) ^ s)⁻¹ := by
  have hf : Fits ((2 : Int) ^ s) := by
    unfold Fits
    rw [Int.natAbs_pow]
    change Nat.size (2 ^ s) < _
    rw [Nat.size_pow]
    exact h
  have hp : (0 : Int) < 2 ^ s := by positivity
  have he : (2 : Rat) ^ s = ((2 ^ s : Int) : Rat) := by simp
  rw [he]
  refine ⟨ratFits_intCast hf, ?_, ?_⟩
  · rw [Rat.inv_intCast_num_of_pos hp]
    exact fits_of_lt (by norm_num)
  · rw [Rat.inv_intCast_den_of_pos hp]
    exact hf

private theorem value_eq (q : Rat) : value model id q = q := by
  change (q.num : Rat) / ((q.den : Int) : Rat) = q
  exact_mod_cast Rat.num_div_den q

private theorem valid_of {q : Rat} (h : RatFits q) : ValidRational model id q where
  positive := by
    change (0 : Int) < (q.den : Int)
    exact_mod_cast q.den_pos
  coprime := by
    change Int.gcd q.num (q.den : Int) = 1
    simpa [Int.gcd] using q.reduced
  numerator := h.1
  denominator := h.2

private theorem reads_of {q : Rat} (h : RatFits q) : Reads model id q q :=
  ⟨valid_of h, value_eq q⟩

private theorem ordered (b : Ball) :
    value model id (model.lower b) ≤ value model id (model.upper b) := by
  rw [value_eq, value_eq]
  exact b.le

private theorem valid_ball {b : Ball} (h : BallFits b) : ValidBall model id b :=
  ⟨valid_of h.1, valid_of h.2, ordered b⟩

private theorem mem_iff (b : Ball) (h : ValidBall model id b) (x : Real) :
    (ballOf model id b h).Mem x ↔ b.Mem x := by
  change ((value model id b.lo : Rat) : Real) ≤ x ∧ x ≤ ((value model id b.hi : Rat) : Real) ↔ _
  rw [value_eq, value_eq]
  exact Iff.rfl

private theorem encloses_of {b : Ball} {x : Real} (h : ValidBall model id b) (hx : b.Mem x) :
    Encloses model id b x :=
  ⟨h, (mem_iff b h x).mpr hx⟩

private theorem mem_of {b : Ball} {x : Real} (h : Encloses model id b x) : b.Mem x :=
  h.elim fun hv hm => (mem_iff b hv x).mp hm

private theorem containsZero_of_reciprocal {b : Ball} {s} (h : b.reciprocal = .state s) :
    ContainsZero model id b := by
  unfold Ball.reciprocal at h
  split_ifs at h with _ h0
  change value model id b.lo ≤ 0 ∧ 0 ≤ value model id b.hi
  rw [value_eq, value_eq]
  exact h0

private theorem containsZero_of_div {a b : Ball} {s} (h : a.div b = .state s) :
    ContainsZero model id b := by
  unfold Ball.div at h
  cases hr : b.reciprocal with
  | ok _ => simp [hr] at h
  | err _ => simp [hr] at h
  | state _ => exact containsZero_of_reciprocal hr

/-! ## The premises hold in the model -/

private theorem numberDelivers : NumberDelivers model id where
  bits n := returns_value _ _ (by
    intro h
    have h' : Nat.size n.natAbs < 2 ^ 64 := h
    simp only [bitLength, dite_eq_left h']
    rfl)
  integerIsZero _ := rfl
  magnitudeU64 n := returns_value _ _ (by
    by_cases h : n.natAbs < 2 ^ 64
    · simp only [dite_eq_left h]
      rfl
    · simp only [dite_eq_right h]
      exact not_lt.mp h)
  shlBits _ _ := returns_value _ _ rfl
  increment _ := returns_value _ _ rfl
  divRemRounded _ _ := returns_value _ _ fun _ _ _ => ⟨_, _, rfl, rfl, rfl⟩
  clone _ := returns_value _ _ fun h => ⟨h, rfl⟩
  isZero _ := returns_value _ _ fun _ => by rw [value_eq]
  isPositive _ := returns_value _ _ fun _ => by rw [value_eq]
  isNegative _ := returns_value _ _ fun _ => by rw [value_eq]
  add _ _ _ := yields_give fun h _ _ => by rw [value_eq, value_eq]; exact reads_of h
  subtract _ _ _ := yields_give fun h _ _ => by rw [value_eq, value_eq]; exact reads_of h
  multiply _ _ _ := yields_give fun h _ _ => by rw [value_eq, value_eq]; exact reads_of h
  divide _ _ _ := yields_give fun h _ _ => by
    rw [value_eq, value_eq]
    exact ⟨h.1, reads_of h.2⟩
  compare _ _ _ := yields_value fun _ _ => by rw [value_eq, value_eq]
  absUnchecked x := returns_value _ _ fun h => by
    rw [value_eq]
    refine reads_of ⟨?_, ?_⟩
    · unfold Fits
      rw [Rat.num_abs_eq_abs_num, Int.natAbs_abs]
      exact h.numerator
    · rw [Rat.den_abs_eq_den]
      exact h.denominator
  powerOfTwoUnchecked positive s := returns_value _ _ ⟨value_eq _, fun hs => valid_of (by
    cases positive with
    | true => simpa using (ratFits_two_pow hs).1
    | false => simpa using (ratFits_two_pow hs).2)⟩
  integer n := returns_value _ _ (by
    have hlo : -2 ^ 63 ≤ n.val := by scalar_tac
    have hhi : n.val < 2 ^ 63 := by scalar_tac
    have hf : Fits n.val :=
      lt_of_le_of_lt (Nat.size_le.mpr (by omega : n.val.natAbs < 2 ^ 64)) (by norm_num)
    exact reads_of (ratFits_intCast hf))
  natural _ := returns_value _ _ rfl
  whole _ := returns_value _ _ ⟨value_eq _, fun h => valid_of (ratFits_intCast h)⟩
  half := returns_value _ _ (reads_of (ratFits_of (by decide +kernel)))
  fraction _ _ _ := yields_give fun h => ⟨h.1, reads_of h.2⟩

private theorem ballReturns : BallReturns model id where
  fromRational _ _ _ := yields_value fun h => ⟨h, h, le_refl _⟩
  fromBounds lo hi _ _ := by
    change Yields (if h : lo ≤ hi then _ else _) _
    split_ifs with h
    · exact yields_value fun hlo hhi => ⟨hlo, hhi, ordered ⟨lo, hi, h⟩⟩
    · exact yields_error
  add _ _ _ _ := yields_give fun h _ _ => valid_ball h
  subtract _ _ _ _ := yields_give fun h _ _ => valid_ball h
  multiply _ _ _ _ := yields_give fun h _ _ => valid_ball h
  divide _ _ _ _ := yields_settled (fun _ _ h _ _ => valid_ball h)
    fun _ hs _ => containsZero_of_div hs
  reciprocal _ _ _ := yields_settled (fun _ _ h _ => valid_ball h)
    fun _ hs _ => containsZero_of_reciprocal hs
  square _ _ _ := yields_give fun h _ => valid_ball h
  negate _ _ := yields_give fun h _ => valid_ball h
  storageCost _ _ := yields_value trivial

private theorem encloses_point {q : Rat} (h : ValidRational model id q) :
    Encloses model id (Ball.point q) (q : Real) :=
  encloses_of ⟨h, h, le_refl _⟩ ⟨le_refl _, le_refl _⟩

private theorem ballEncloses : BallEncloses model id := by
  obtain ⟨-, -, hneg, hbinary, -, -, -, hreciprocal, -, hdiv, hsquare, -⟩ :=
    Kalyx.Proofs.Enclosures.Arithmetic.intervalArithmeticInclusion
  constructor
  case fromRational =>
    exact fun _ _ _ => yields_value fun h => by rw [value_eq]; exact encloses_point h
  case fromBounds =>
    intro lo hi bits c
    change Yields (if h : lo ≤ hi then _ else _) _
    split_ifs with h
    · exact yields_value fun _ _ => ⟨le_refl _, le_refl _⟩
    · exact yields_error
  case add =>
    exact fun _ _ _ _ => yields_give fun h _ _ hu hv =>
      encloses_of (valid_ball h) (hbinary _ _ _ _ (mem_of hu) (mem_of hv)).1
  case subtract =>
    exact fun _ _ _ _ => yields_give fun h _ _ hu hv =>
      encloses_of (valid_ball h) (hbinary _ _ _ _ (mem_of hu) (mem_of hv)).2.1
  case multiply =>
    exact fun _ _ _ _ => yields_give fun h _ _ hu hv =>
      encloses_of (valid_ball h) (hbinary _ _ _ _ (mem_of hu) (mem_of hv)).2.2
  case divide =>
    refine fun _ _ _ _ _ => yields_settled (fun _ hb h he _ _ hu hv => ?_) fun _ _ he => by cases he
    cases he
    have hq := hdiv _ _ _ _ _ hb (mem_of hu) (mem_of hv)
    exact ⟨hq.1, encloses_of (valid_ball h) hq.2⟩
  case reciprocal =>
    refine fun _ _ _ _ => yields_settled (fun _ hb h he _ hu => ?_) fun _ _ he => by cases he
    cases he
    have hr := hreciprocal _ _ _ hb (mem_of hu)
    exact ⟨hr.1, encloses_of (valid_ball h) hr.2⟩
  case square =>
    exact fun _ _ _ => yields_give fun h _ hu =>
      encloses_of (valid_ball h) (hsquare _ _ (mem_of hu)).1
  case negate =>
    exact fun _ _ => yields_give fun h _ hu =>
      encloses_of (valid_ball h) (hneg _ _ (mem_of hu))

private theorem contextReturns : ContextReturns model where
  limits _ := returns_value _ _ trivial
  charge _ _ := returns_value _ _ trivial
  check _ _ _ := returns_value _ _ trivial
  checkBoundAt _ _ _ _ := returns_value _ _ trivial
  checkWidthAt _ _ _ _ _ := returns_value _ _ trivial
  mark _ := returns_value _ _ trivial
  restore _ _ := returns_value _ _ trivial

private theorem widthBounded : WidthBounded model := by
  intro c width n span h
  simp only [model] at h
  by_contra hn
  simp [hn] at h

private theorem premises : Premises model id :=
  ⟨numberDelivers, ⟨ballReturns, ballEncloses⟩, contextReturns,
    fun _ _ => returns_value _ _ ⟨rfl, rfl⟩, widthBounded⟩

/-! ## The operations of the model do not only fail -/

private theorem model_integer : model.integer 1#i64 = ok 1 :=
  congrArg ok (by simp : (((1#i64 : I64).val : Int) : Rat) = 1)

private theorem model_fraction : model.fraction 1#i64 3#i64 () = ok (.Ok (1 / 3), ()) := by
  change give _ (((1#i64 : I64).val : Rat) / (3#i64 : I64).val) = _
  rw [show ((1#i64 : I64).val : Rat) / (3#i64 : I64).val = 1 / 3 by simp]
  exact give_eq ⟨by simp, ratFits_of (by decide +kernel)⟩

private theorem fits_sum : RatFits (1 + 1 / 3) := ratFits_of (by decide +kernel)

private theorem model_compare : model.compare 1 (1 / 3) () = ok (.Ok .gt, ()) := by
  change (ok (.Ok (Ord.compare (1 : Rat) (1 / 3)), ()) : Run Ordering error.Error Unit) = _
  rw [compare_gt_iff_gt.mpr (by norm_num : (1 : Rat) > 1 / 3)]

/-! ## Each group excludes a wrong function -/

/-- A product that returns its first operand gives `2 * 2 = 2`. -/
private theorem wrong_multiply :
    ¬ NumberDelivers { model with multiply := fun x _ c => ok (.Ok x, c) } id := by
  intro h
  have hv : ValidRational model id 2 := valid_of (ratFits_of (by decide +kernel))
  obtain ⟨r, hr, hP⟩ := h.multiply 2 2 ()
  have hr2 := ok_inj (show (ok (.Ok 2, ()) : Run Rat error.Error Unit) = ok r from hr)
  subst hr2
  have hq : value model id 2 = value model id 2 * value model id 2 :=
    (hP _ rfl ⟨hv.1, hv.2, hv.3, hv.4⟩ ⟨hv.1, hv.2, hv.3, hv.4⟩).2
  norm_num [value_eq] at hq

/-- The sum of enclosures does not enter into what an enclosure contains. -/
private theorem encloses_with (add : Ball → Ball → U32 → Unit → Run Ball error.Error Unit)
    (b : Ball) (x : Real) :
    Encloses { model with ballAdd := add } id b x ↔ Encloses model id b x := by
  constructor <;> rintro ⟨hv, hm⟩ <;>
    exact ⟨⟨⟨hv.lower.1, hv.lower.2, hv.lower.3, hv.lower.4⟩,
      ⟨hv.upper.1, hv.upper.2, hv.upper.3, hv.upper.4⟩, hv.ordered⟩, hm⟩

/-- A fixed enclosure of all sums contains its upper endpoint plus 1. -/
private theorem wrong_ballAdd (fixed : Ball) :
    ¬ BallDelivers { model with ballAdd := fun _ _ _ c => ok (.Ok fixed, c) } id := by
  intro h
  have hone : ValidRational model id 1 := valid_of (ratFits_of (by decide +kernel))
  have hsum : ∀ q : Rat, ValidRational model id q →
      Encloses model id fixed ((q : Real) + ((1 : Rat) : Real)) := by
    intro q hq
    obtain ⟨r, hr, hP⟩ := h.2.add (Ball.point q) (Ball.point 1) 0#u32 ()
    have hr2 := ok_inj (show (ok (.Ok fixed, ()) : Run Ball error.Error Unit) = ok r from hr)
    subst hr2
    exact (encloses_with _ _ _).mp (hP _ rfl _ _ ((encloses_with _ _ _).mpr (encloses_point hq))
      ((encloses_with _ _ _).mpr (encloses_point hone)))
  obtain ⟨hv, _⟩ := hsum 1 hone
  have hle := (mem_of (hsum fixed.hi hv.upper)).2
  norm_num at hle

private theorem wrong_charge :
    ¬ ContextReturns { model with charge := fun _ _ => fail .panic } := by
  intro h
  obtain ⟨r, hr, -⟩ := h.charge () 0#u64
  have hr' : (fail .panic : Run Unit error.Error Unit) = ok r := hr
  simp at hr'

/-- One error cannot have two kinds. -/
private theorem wrong_fault (fixed : error.Error) :
    ¬ FaultReturns { model with fault := fun _ _ => ok fixed } := by
  intro h
  obtain ⟨r, hr, h1, -⟩ := h .Syntax (toStr "")
  obtain ⟨r', hr', h2, -⟩ := h .Internal (toStr "")
  have e1 := ok_inj (show (ok fixed : Result error.Error) = ok r from hr)
  have e2 := ok_inj (show (ok fixed : Result error.Error) = ok r' from hr')
  subst e1
  subst e2
  rw [h1] at h2
  cases h2

private theorem wrong_checkWidthAt :
    ¬ WidthBounded { model with checkWidthAt := fun _ _ _ _ _ => ok (.Ok ()) } := by
  intro h
  have hle := h () 0#u64 1#u64 none rfl
  simp at hle

/-- Proves `KernelPremisesSatisfiable`. -/
public theorem kernelPremisesSatisfiable : KernelPremisesSatisfiable :=
  ⟨Int, Rat, Ball, Unit, model, id, premises,
    ⟨(), 1, 1 / 3, 1 + 1 / 3, Ball.point 1, Ball.point (1 / 3),
      (Ball.point 1).add (Ball.point (1 / 3)), model_integer, model_fraction, give_eq fits_sum,
      model_compare, rfl, rfl, give_eq ⟨fits_sum, fits_sum⟩⟩,
    wrong_multiply, wrong_ballAdd, wrong_charge, wrong_fault, wrong_checkWidthAt⟩

end Kalyx.Proofs.SeriesKernels.Premises
