module

public import Kalyx.Spec.Binary64.Format
import Mathlib.Util.CountHeartbeats

/-!
# Double-double multiplication: the budgets of the corrections

Helper module of the proof that the double-double multiplication meets its error
bound; it registers nothing and speaks of the reals only.

The exact product of two double-double numbers has four terms: the product `h` of
the high parts, the cross products `q` and `r`, and the product `p` of the low parts.
The algorithm rounds `h`, whose error `d` it computes exactly, and gathers the other
terms in four rounded steps. `corrections_bound` bounds the total error of these steps
by `4 * u ^ 2` times the exact product.

The unit roundoff `u` and the scale `S`, the product of the powers of two that open the
binades of the high parts, are variables here, so that the arithmetic never evaluates a
power of two. `RoundsAt` lists what is used of the rounding and `Terms` what is used of
the four terms.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.MulBudgets

/-! ## The assumptions -/

/-- What the budgets use of a rounding `rn` at the scale `S`: its error on inputs below
two, four and eight units `u * S` and on the product of the low parts, and that a result
below two units comes from an input below two units. -/
public structure RoundsAt (rn : Real -> Real) (u S : Real) : Prop where
  error_two : forall x : Real, |x| < 2 * u * S -> |rn x - x| <= u ^ 2 * S
  error_four : forall x : Real, |x| < 4 * u * S -> |rn x - x| <= 2 * u ^ 2 * S
  error_eight : forall x : Real, |x| < 8 * u * S -> |rn x - x| <= 4 * u ^ 2 * S
  error_low : forall x : Real, |x| <= u ^ 2 * S -> |rn x - x| <= 4 * u ^ 3 * S
  below_two : forall x : Real, |rn x| < 2 * u * S -> |x| < 2 * u * S

/-- The sizes of the four terms and of the error `d` of the rounded product of the high
parts, in units of the scale `S`. -/
public structure Terms (u S h q r p d : Real) : Prop where
  scale_le : S <= |h|
  left : |q| <= (2 * u - 2 * u ^ 2) * S
  right : |r| <= (2 * u - 2 * u ^ 2) * S
  cross : |q| + |r| <= u * (|h| + S)
  low : |p| <= u ^ 2 * S
  residual : |d| <= 2 * u * S
  residual_small : |h| < 2 * S -> |d| <= u * S

/-- The sizes of the terms follow from those of the parts: `X` and `Y` open the binades of
the high parts `x1` and `y1`, and the low parts `x0` and `y0` are at most half a unit in
the last place of these binades. -/
public theorem terms_of_parts {u X Y x1 x0 y1 y0 d : Real} (hu : 0 <= u) (hu1 : u <= 1)
    (hX : 0 <= X) (hY : 0 <= Y) (hx : X <= |x1|) (hx' : |x1| <= (2 - 2 * u) * X)
    (hx0 : |x0| <= u * X) (hy : Y <= |y1|) (hy' : |y1| <= (2 - 2 * u) * Y)
    (hy0 : |y0| <= u * Y) (hd : |d| <= 2 * u * (X * Y))
    (hd' : |x1 * y1| < 2 * (X * Y) -> |d| <= u * (X * Y)) :
    Terms u (X * Y) (x1 * y1) (x1 * y0) (x0 * y1) (x0 * y0) d := by
  have hc : 0 <= 2 - 2 * u := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, hd, hd'⟩ <;> simp only [abs_mul]
  . exact mul_le_mul hx hy hY (abs_nonneg _)
  . linarith [mul_le_mul hx' hy0 (abs_nonneg _) (mul_nonneg hc hX)]
  . linarith [mul_le_mul hx0 hy' (abs_nonneg _) (mul_nonneg hu hX)]
  . have h1 := mul_le_mul_of_nonneg_left hy0 (abs_nonneg x1)
    have h2 := mul_le_mul_of_nonneg_right hx0 (abs_nonneg y1)
    have h3 := mul_nonneg hu (mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy))
    linarith
  . linarith [mul_le_mul hx0 hy0 (abs_nonneg _) (mul_nonneg hu hX)]

/-- The margin of the exact product over the scale: neither high part is the power of two
that opens its binade, so each is at least one unit in the last place above it, of which
the low part takes away at most a half. -/
public theorem margin_of_parts {u X Y x1 x0 y1 y0 : Real} (hu : 0 <= u) (hY : 0 <= Y)
    (hx : (1 + 2 * u) * X <= |x1|) (hx0 : |x0| <= u * X) (hy : (1 + 2 * u) * Y <= |y1|)
    (hy0 : |y0| <= u * Y) :
    (1 + u) ^ 2 * (X * Y) <= |(x1 + x0) * (y1 + y0)| := by
  have h1 : (1 + u) * X <= |x1 + x0| := by
    have := abs_sub_abs_le_abs_sub x1 (-x0)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have h2 : (1 + u) * Y <= |y1 + y0| := by
    have := abs_sub_abs_le_abs_sub y1 (-y0)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  rw [abs_mul]
  linarith [mul_le_mul h1 h2 (mul_nonneg (by linarith) hY) (abs_nonneg _)]

/-! ## The inputs of the steps -/

section

variable {rn : Real -> Real} {u S h q r p d t0 t1 c : Real}

/-- The powers of `u` at the scale `S` are far apart, which is all that the budgets use of
the size of `u`. -/
private theorem units (hu : 0 < u) (hu1 : 1024 * u <= 1) (hS : 0 < S) :
    0 < u ^ 3 * S /\ 1024 * (u ^ 3 * S) <= u ^ 2 * S /\ 1024 * (u ^ 2 * S) <= u * S := by
  have h1 := mul_le_mul_of_nonneg_right hu1 (mul_pos hu hS).le
  have h2 := mul_le_mul_of_nonneg_right hu1 (mul_pos (pow_pos hu 2) hS).le
  exact ⟨mul_pos (pow_pos hu 3) hS, by linarith, by linarith⟩

/-- A rounded value is at most its input and its error. -/
private theorem abs_le_of_error {x y e : Real} (h : |y - x| <= e) : |y| <= |x| + e := by
  have := abs_add_le (y - x) x
  rw [sub_add_cancel] at this
  linarith

/-- The input of the first fused step is below two units. -/
private theorem first_input (hu : 0 < u) (hu1 : 1024 * u <= 1) (hS : 0 < S)
    (hr : RoundsAt rn u S) (ht : Terms u S h q r p d) (h0 : t0 = rn p) :
    |q + t0| < 2 * u * S := by
  obtain ⟨m1, m2, -⟩ := units hu hu1 hS
  have e0 := abs_le_of_error (hr.error_low p ht.low)
  rw [<- h0] at e0
  linarith [abs_add_le q t0, ht.left, ht.low]

/-- The input of the second fused step is below four units. -/
private theorem second_input (hu : 0 < u) (hu1 : 1024 * u <= 1) (hS : 0 < S)
    (hr : RoundsAt rn u S) (ht : Terms u S h q r p d) (h0 : t0 = rn p)
    (h1 : t1 = rn (q + t0)) : |r + t1| < 4 * u * S := by
  obtain ⟨m1, m2, -⟩ := units hu hu1 hS
  have i1 := first_input hu hu1 hS hr ht h0
  have e1 := abs_le_of_error (hr.error_two _ i1)
  rw [<- h1] at e1
  linarith [abs_add_le r t1, ht.right]

/-- The correction in terms of the product of the high parts: the cross products together
are smaller than their separate bounds when this product is small. -/
private theorem correction_le (hu : 0 < u) (hu1 : 1024 * u <= 1) (hS : 0 < S)
    (hr : RoundsAt rn u S) (ht : Terms u S h q r p d) (h0 : t0 = rn p)
    (h1 : t1 = rn (q + t0)) (h2 : c = rn (r + t1)) :
    |c| <= u * (|h| + S) + (4 * u ^ 2 + 4 * u ^ 3) * S := by
  have e0 := abs_le_of_error (hr.error_low p ht.low)
  have e1 := abs_le_of_error (hr.error_two _ (first_input hu hu1 hS hr ht h0))
  have e2 := abs_le_of_error (hr.error_four _ (second_input hu hu1 hS hr ht h0 h1))
  rw [<- h0] at e0
  rw [<- h1] at e1
  rw [<- h2] at e2
  linarith [abs_add_le q t0, abs_add_le r t1, ht.cross, ht.low]

/-- The input of the last addition is below eight units. -/
private theorem last_input (hu : 0 < u) (hu1 : 1024 * u <= 1) (hS : 0 < S)
    (hr : RoundsAt rn u S) (ht : Terms u S h q r p d) (h0 : t0 = rn p)
    (h1 : t1 = rn (q + t0)) (h2 : c = rn (r + t1)) : |d + c| < 8 * u * S := by
  obtain ⟨m1, m2, m3⟩ := units hu hu1 hS
  have i2 := second_input hu hu1 hS hr ht h0 h1
  have e2 := abs_le_of_error (hr.error_four _ i2)
  rw [<- h2] at e2
  linarith [abs_add_le d c, ht.residual]

/-- The input of the last addition is below four units when the product of the high parts
is below 15/8 of the scale. -/
private theorem last_input_small (hu : 0 < u) (hu1 : 1024 * u <= 1) (hS : 0 < S)
    (hr : RoundsAt rn u S) (ht : Terms u S h q r p d) (h0 : t0 = rn p)
    (h1 : t1 = rn (q + t0)) (h2 : c = rn (r + t1)) (hh : |h| < 15 / 8 * S) :
    |d + c| < 4 * u * S := by
  obtain ⟨m1, m2, m3⟩ := units hu hu1 hS
  have hc := correction_le hu hu1 hS hr ht h0 h1 h2
  have hd := ht.residual_small (by linarith)
  linarith [abs_add_le d c, mul_lt_mul_of_pos_left hh hu]

/-! ## The total error -/

/-- The exact product is at least that of the high parts less eight units. -/
private theorem product_lower (hu : 0 < u) (hS : 0 < S) (ht : Terms u S h q r p d) :
    |h| - 8 * u * S <= |h + q + r + p| := by
  have a1 := abs_sub_abs_le_abs_sub h (-(q + r + p))
  rw [abs_neg, show h - -(q + r + p) = h + q + r + p by ring] at a1
  linarith [abs_add_le (q + r) p, abs_add_le q r, ht.left, ht.right, ht.low,
    mul_pos hu hS, mul_pos (pow_pos hu 2) hS]

private theorem abs_sum_le (e0 e1 e2 e3 : Real) :
    |e0 + e1 + e2 + e3| <= |e0| + |e1| + |e2| + |e3| := by
  linarith [abs_add_le e0 e1, abs_add_le (e0 + e1) e2, abs_add_le (e0 + e1 + e2) e3]

/-- The first three errors together, which are all when the last addition is exact. -/
private theorem total_of_exact {e0 e1 e2 V : Real} (hu : 0 < u) (hu1 : 1024 * u <= 1)
    (hS : 0 < S) (hh : S <= |h|) (hV : |h| - 8 * u * S <= V) (h0 : |e0| <= 4 * u ^ 3 * S)
    (h1 : |e1| <= u ^ 2 * S) (h2 : |e2| <= 2 * u ^ 2 * S) :
    |e0| + |e1| + |e2| <= 4 * u ^ 2 * V := by
  obtain ⟨m1, m2, -⟩ := units hu hu1 hS
  have hu2 : 0 <= 4 * u ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hV hu2, mul_le_mul_of_nonneg_left hh hu2]

/-- The four errors together, when the product of the high parts reaches 15/8 of the
scale. -/
private theorem total_of_large {e0 e1 e2 e3 V : Real} (hu : 0 < u) (hu1 : 1024 * u <= 1)
    (hS : 0 < S) (hh : 15 / 8 * S <= |h|) (hV : |h| - 8 * u * S <= V)
    (h0 : |e0| <= 4 * u ^ 3 * S) (h1 : |e1| <= u ^ 2 * S) (h2 : |e2| <= 2 * u ^ 2 * S)
    (h3 : |e3| <= 4 * u ^ 2 * S) : |e0| + |e1| + |e2| + |e3| <= 4 * u ^ 2 * V := by
  obtain ⟨m1, m2, -⟩ := units hu hu1 hS
  have hu2 : 0 <= 4 * u ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hV hu2, mul_le_mul_of_nonneg_left hh hu2]

/-- The four errors together in the remaining case. The bound `4 * u ^ 2 * S` of the last
three leaves nothing for the first one, which the margin of the exact product over the
scale has to cover. -/
private theorem total_of_margin {e0 e1 e2 e3 V : Real} (hu : 0 < u) (hS : 0 < S)
    (hV : (1 + u) ^ 2 * S <= V) (h0 : |e0| <= 4 * u ^ 3 * S) (h1 : |e1| <= u ^ 2 * S)
    (h2 : |e2| <= u ^ 2 * S) (h3 : |e3| <= 2 * u ^ 2 * S) :
    |e0| + |e1| + |e2| + |e3| <= 4 * u ^ 2 * V := by
  have hu2 : 0 <= 4 * u ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hV hu2, mul_pos (pow_pos hu 3) hS,
    mul_pos (pow_pos hu 4) hS]

/-- The errors of the four rounded corrections total at most `4 * u ^ 2` times the exact
product. Two facts about the last addition are assumed: it is exact when the correction
reaches two units and the sum stays below four, and either it is exact or the product
has the margin `(1 + u) ^ 2` over the scale. -/
public theorem corrections_bound (hu : 0 < u) (hu1 : 1024 * u <= 1) (hS : 0 < S)
    (hr : RoundsAt rn u S) (ht : Terms u S h q r p d) (h0 : t0 = rn p)
    (h1 : t1 = rn (q + t0)) (h2 : c = rn (r + t1))
    (hexact : 2 * u * S <= |c| -> |d + c| < 4 * u * S -> rn (d + c) = d + c)
    (hmargin : rn (d + c) = d + c \/ (1 + u) ^ 2 * S <= |h + q + r + p|) :
    |t0 - p + (t1 - (q + t0)) + (c - (r + t1)) + (rn (d + c) - (d + c))| <=
      4 * u ^ 2 * |h + q + r + p| := by
  have i2 := second_input hu hu1 hS hr ht h0 h1
  have e0 := hr.error_low p ht.low
  have e1 := hr.error_two _ (first_input hu hu1 hS hr ht h0)
  have e2 := hr.error_four _ i2
  have e3 := hr.error_eight _ (last_input hu hu1 hS hr ht h0 h1 h2)
  have hV := product_lower hu hS ht
  rw [<- h0] at e0
  rw [<- h1] at e1
  rw [<- h2] at e2
  refine (abs_sum_le _ _ _ _).trans ?_
  by_cases hx : rn (d + c) = d + c
  . rw [hx, sub_self, abs_zero, add_zero]
    exact total_of_exact hu hu1 hS ht.scale_le hV e0 e1 e2
  rcases le_or_gt (15 / 8 * S) |h| with hh | hh
  . exact total_of_large hu hu1 hS hh hV e0 e1 e2 e3
  have i3 := last_input_small hu hu1 hS hr ht h0 h1 h2 hh
  have hc : |c| < 2 * u * S := not_le.1 fun hc => hx (hexact hc i3)
  have e2' := hr.error_two _ (hr.below_two (r + t1) (by rwa [<- h2]))
  rw [<- h2] at e2'
  exact total_of_margin hu hS (hmargin.resolve_left hx) e0 e1 e2' (hr.error_four _ i3)

end

end Kalyx.Proofs.Binary64DoubleDoubleMath.MulBudgets
