module

public import Kalyx.Spec.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Mathlib.Util.CountHeartbeats

/-!
# Double-double multiplication: the grid of a product

Helper module of the proof that the double-double multiplication meets its error
bound; it registers nothing and speaks of the reals only.

For representable `x` and `y` with `2 ^ m <= |x|` and `2 ^ n <= |y|`, the product, its
rounding and a representable value from `2 ^ (m + n - 52)` on are multiples of
`2 ^ (m + n - 104)`. The error of the rounded product is therefore representable, and so
is its sum with such a value while the sum stays below `2 ^ (m + n - 51)`. The exponents
are those of the operands and not that of the product, whose binade may be one higher:
the bound of the last correction needs the finer grid.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.MulLattice

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.HalfUlpBounds

/-! ## Multiples of a power of two -/

/-- A multiple of `2 ^ q` below `2 ^ (q + 53)` in magnitude is representable, for every
quantum exponent `q` of binary64. -/
private theorem mem_of_grid {z : Real} {q : Int} (h1 : -1074 <= q) (h2 : q <= 971)
    (hz : exists n : Int, z = (n : Real) * (2 : Real) ^ q) (h : |z| < (2 : Real) ^ (q + 53)) :
    binary64.repr z := by
  refine mem_of_multiple binary64 (q := q)
    (show (-1022 : Int) - (((53 : Nat) : Int) - 1) <= q by omega)
    (show q <= (1023 : Int) - (((53 : Nat) : Int) - 1) by omega) hz ?_
  rw [add_comm, two_zpow_add] at h
  exact_mod_cast h

/-- A representable value from `2 ^ k` on is a multiple of `2 ^ (k - 52)`. -/
private theorem multiple_of_mem {z : Real} {k : Int} (hz : binary64.repr z)
    (h : (2 : Real) ^ k <= |z|) : exists n : Int, z = (n : Real) * (2 : Real) ^ (k - 52) :=
  repr_multiple binary64 hz h

section

variable {x y c : Real} {m n : Int}

/-- The product of two representable values is a multiple of `2 ^ (m + n - 104)`. -/
private theorem product_multiple (hx : binary64.repr x) (hy : binary64.repr y)
    (hm : (2 : Real) ^ m <= |x|) (hn : (2 : Real) ^ n <= |y|) :
    exists j : Int, x * y = (j : Real) * (2 : Real) ^ (m + n - 104) := by
  obtain ⟨i, hi⟩ := multiple_of_mem hx hm
  obtain ⟨j, hj⟩ := multiple_of_mem hy hn
  refine ⟨i * j, ?_⟩
  rw [show m + n - 104 = (m - 52) + (n - 52) by ring, two_zpow_add, hi, hj]
  push_cast
  ring

/-- The error of a rounded product is a multiple of `2 ^ (m + n - 104)`: the rounding does
not fall below `2 ^ (m + n)`. -/
private theorem residual_multiple (hx : binary64.repr x) (hy : binary64.repr y)
    (hm : (2 : Real) ^ m <= |x|) (hn : (2 : Real) ^ n <= |y|) (h1 : -1074 <= m + n)
    (h2 : m + n <= 1023) :
    exists j : Int, x * y - binary64.nearest (x * y) =
      (j : Real) * (2 : Real) ^ (m + n - 104) := by
  have hp : (0 : Real) < (2 : Real) ^ (m + n) := zpow_pos (by norm_num) _
  have hxy : (2 : Real) ^ (m + n) <= |x * y| := by
    rw [two_zpow_add, abs_mul]
    exact mul_le_mul hm hn (zpow_pos (by norm_num) _).le (abs_nonneg _)
  have hr := abs_le_abs_nearest binary64 (two_zpow_mem binary64 h1 h2) (z := x * y)
    (by rwa [abs_of_pos hp])
  rw [abs_of_pos hp] at hr
  obtain ⟨i, hi⟩ := product_multiple hx hy hm hn
  obtain ⟨j, hj⟩ := multiple_of_le (q := m + n - 104) (by omega)
    (multiple_of_mem (nearest_mem binary64 _) hr)
  refine ⟨i - j, ?_⟩
  push_cast
  linarith

/-- The error of a rounded product is representable when it is at most `2 ^ (m + n - 52)`. -/
public theorem residual_mem (hx : binary64.repr x) (hy : binary64.repr y)
    (hm : (2 : Real) ^ m <= |x|) (hn : (2 : Real) ^ n <= |y|) (h1 : -970 <= m + n)
    (h2 : m + n <= 1023)
    (h : |x * y - binary64.nearest (x * y)| <= (2 : Real) ^ (m + n - 52)) :
    binary64.repr (x * y - binary64.nearest (x * y)) :=
  mem_of_grid (by omega) (by omega) (residual_multiple hx hy hm hn (by omega) h2)
    (h.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega)))

/-- The sum of the error of a rounded product and a representable value is representable
when the value reaches `2 ^ (m + n - 52)` and the sum stays below twice this power. -/
public theorem residual_add_mem (hx : binary64.repr x) (hy : binary64.repr y)
    (hc : binary64.repr c) (hm : (2 : Real) ^ m <= |x|) (hn : (2 : Real) ^ n <= |y|)
    (h1 : -970 <= m + n) (h2 : m + n <= 1023) (hl : (2 : Real) ^ (m + n - 52) <= |c|)
    (h : |x * y - binary64.nearest (x * y) + c| < (2 : Real) ^ (m + n - 51)) :
    binary64.repr (x * y - binary64.nearest (x * y) + c) := by
  obtain ⟨i, hi⟩ := residual_multiple hx hy hm hn (by omega) h2
  obtain ⟨j, hj⟩ := multiple_of_mem hc hl
  rw [show m + n - 52 - 52 = m + n - 104 by ring] at hj
  refine mem_of_grid (q := m + n - 104) (by omega) (by omega) ⟨i + j, ?_⟩
    (by rwa [show m + n - 104 + 53 = m + n - 51 by ring])
  push_cast
  linarith

/-- The product of a power of two, with either sign, and a representable value is
representable. -/
public theorem product_mem_of_power (hy : binary64.repr y) (hx : |x| = (2 : Real) ^ m)
    (hn : (2 : Real) ^ n <= |y|) (hy' : |y| < (2 : Real) ^ (n + 1)) (h1 : -1022 <= m + n)
    (h2 : m + n <= 1023) : binary64.repr (x * y) := by
  have hp : (0 : Real) < (2 : Real) ^ m := zpow_pos (by norm_num) _
  obtain ⟨j, hj⟩ := multiple_of_mem hy hn
  refine mem_of_grid (q := m + n - 52) (by omega) (by omega) ?_ ?_
  . rw [show m + n - 52 = m + (n - 52) by ring, two_zpow_add]
    rcases (abs_eq hp.le).1 hx with h | h
    . exact ⟨j, by rw [h, hj]; ring⟩
    . exact ⟨-j, by rw [h, hj]; push_cast; ring⟩
  . rw [show m + n - 52 + 53 = m + (n + 1) by ring, two_zpow_add, abs_mul, hx]
    exact mul_lt_mul_of_pos_left hy' hp

end

end Kalyx.Proofs.Binary64DoubleDoubleMath.MulLattice
