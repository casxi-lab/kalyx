module

public import Kalyx.Spec.Binary64.Data

/-!
# Statements about the binary64 format, rounding, operations and special values

Registered Part 1 statements for the mathematical format model, real-level
directed rounding (`down`/`up`), round-to-nearest ties-to-even (`nearest`) and
its relative error bound, datum rounding (`Format.round`), single-rounding
primitive operations (`add`, `sub`, `mul`, `div`, `sqrt`, `fma`), and IEEE 754
special-value rules (`docs/components/binary64/contract.md`, FP-R01, FP-R02,
FP-R04, FP-R05).
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- Format representation laws (FP-R01): `binary64` parameter values,
`mem_repr_iff`, quantum bounds, finiteness of `repr`, negation closure,
small-integer and boundary representability (`0`, `1`, `maxFinite`), range and
overflow-threshold inequalities, binade logarithm bounds, and binade spacing
(`repr_multiple`, `mem_gap_above`, `mem_gap_below`). -/
def FormatRepresentation : Prop :=
  (binary64.p = 53 /\ binary64.emin = -1022 /\ binary64.emax = 1023 /\
    binary64.qmin = -1074 /\ binary64.qmax = 971) /\
  (forall (F : Format) (x : Real),
    F.repr x <-> exists m e : Int,
      |m| <= 2 ^ F.p - 1 /\ F.qmin <= e /\ e <= F.qmax /\ x = (m : Real) * (2 : Real) ^ e) /\
  (forall F : Format,
    (1 : Int) <= 2 ^ F.p - 1 /\ F.qmin <= F.qmax /\
    0 <= F.emax /\ F.qmin <= 0 /\ 0 <= F.qmax /\
    F.repr.Finite /\ F.repr 0 /\ F.repr 1 /\ F.repr F.maxFinite /\
    0 < F.maxFinite /\ F.maxFinite < (2 : Real) ^ (F.emax + 1) /\
    F.threshold < (2 : Real) ^ (F.emax + 1) /\ F.maxFinite < F.threshold) /\
  (forall (F : Format) (x : Real), F.repr x ->
    F.repr (-x) /\ x <= F.maxFinite /\ -F.maxFinite <= x) /\
  (forall (F : Format) (n : Int), |n| <= 2 ^ F.p - 1 -> F.repr (n : Real)) /\
  (forall x : Real, Ne x 0 -> (2 : Real) ^ Int.log 2 |x| <= |x|) /\
  (forall x : Real, |x| < (2 : Real) ^ (Int.log 2 |x| + 1)) /\
  (forall (r : Real) (k : Int), (2 : Real) ^ k <= r -> r < (2 : Real) ^ (k + 1) ->
    Int.log 2 r = k) /\
  (forall (F : Format) (f : Real) (k : Int), F.repr f -> (2 : Real) ^ k <= |f| ->
    exists n : Int, f = (n : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1))) /\
  (forall (F : Format) (f : Real) (k N : Int), F.repr f ->
    (2 : Real) ^ k <= (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) ->
    (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) < f ->
    ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1)) <= f) /\
  (forall (F : Format) (f : Real) (k N : Int), F.repr f ->
    (2 : Real) ^ k <= (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) ->
    f < ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1)) ->
    f <= (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)))

/-- Real-level directed rounding (`down` and `up`) laws: finiteness and
nonemptiness of `below`/`above`, representability and optimality of `down`/`up`,
exactness on representable values, monotonicity, commutation with `min`/`max`,
negation duality, and conventional empty-set values outside `[-maxFinite, maxFinite]`. -/
def DirectedRealRounding : Prop :=
  (forall (F : Format) (x : Real), (F.below x).Finite /\ (F.above x).Finite) /\
  (forall (F : Format) (x : Real), -F.maxFinite <= x ->
    (F.below x).Nonempty /\ F.repr (F.down x) /\ F.down x <= x /\
    (forall c : Real, (forall f : Real, F.repr f -> f <= x -> f <= c) -> F.down x <= c) /\
    F.up (-x) = -F.down x) /\
  (forall (F : Format) (x : Real), x <= F.maxFinite ->
    (F.above x).Nonempty /\ F.repr (F.up x) /\ x <= F.up x /\
    (forall c : Real, (forall f : Real, F.repr f -> x <= f -> c <= f) -> c <= F.up x) /\
    F.down (-x) = -F.up x) /\
  (forall (F : Format) (x f : Real), F.repr f ->
    (f <= x -> f <= F.down x) /\ (x <= f -> F.up x <= f)) /\
  (forall (F : Format) (x : Real), F.repr x -> F.down x = x /\ F.up x = x) /\
  (forall (F : Format) (x y : Real), -F.maxFinite <= x -> x <= y -> F.down x <= F.down y) /\
  (forall (F : Format) (x y : Real), y <= F.maxFinite -> x <= y -> F.up x <= F.up y) /\
  (forall (F : Format) (a b : Real), -F.maxFinite <= a -> -F.maxFinite <= b ->
    F.down (min a b) = min (F.down a) (F.down b)) /\
  (forall (F : Format) (a b : Real), a <= F.maxFinite -> b <= F.maxFinite ->
    F.up (max a b) = max (F.up a) (F.up b)) /\
  (forall (F : Format) (x : Real), F.maxFinite < x -> F.up x = 0) /\
  (forall (F : Format) (x : Real), x < -F.maxFinite -> F.down x = 0)

/-- Rounding to nearest with ties to even (`FP-R02`) and relative error bound:
`quantumExp`/`ulp` laws, `choose` distance and negation symmetry, `nearest`
representability, identity on `repr`, bracketing by `down`/`up`, negation
symmetry, monotonicity, best-approximation optimality, `nearest_of_between`,
and `HalfUlpBound -> RelativeBound` via `ulp_le_of_normal`. -/
def RoundingToNearestEven : Prop :=
  (forall (F : Format) (x : Real),
    (Ne x 0 -> F.quantumExp x = max (Int.log 2 |x|) F.emin - ((F.p : Int) - 1)) /\
    F.quantumExp 0 = F.qmin /\ F.ulp 0 = (2 : Real) ^ F.qmin /\ 0 < F.ulp x /\
    F.quantumExp (-x) = F.quantumExp x /\ F.ulp (-x) = F.ulp x) /\
  (forall (F : Format) (x d u : Real),
    (F.choose x d u = d \/ F.choose x d u = u) /\
    F.choose x x x = x /\
    (d <= x -> x <= u -> |x - F.choose x d u| <= x - d /\ |x - F.choose x d u| <= u - x) /\
    ((d = u \/ Ne (Int.fract (x / F.ulp x)) 0) -> F.choose (-x) (-u) (-d) = -F.choose x d u)) /\
  (forall (F : Format) (x : Real) (n : Int), |x| <= F.maxFinite ->
    x / F.ulp x = (n : Real) -> F.repr x) /\
  (forall (F : Format) (x : Real),
    F.repr (F.nearest x) /\
    (F.repr x -> F.nearest x = x) /\
    F.nearest (-x) = -F.nearest x /\
    (-F.maxFinite <= x -> x <= F.maxFinite ->
      (F.nearest x = F.down x \/ F.nearest x = F.up x) /\
      F.down x <= F.nearest x /\ F.nearest x <= F.up x /\
      (forall f : Real, F.repr f -> |x - F.nearest x| <= |x - f|))) /\
  (forall (F : Format) (x y : Real), x <= y -> F.nearest x <= F.nearest y) /\
  (forall (F : Format) (x : Real) (k N : Int),
    (2 : Real) ^ k <= (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) ->
    F.repr ((N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1))) ->
    F.repr (((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1))) ->
    (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) < x ->
    x < ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1)) ->
    F.down x = (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) /\
    F.up x = ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1)) /\
    F.nearest x = F.choose x ((N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)))
      (((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1)))) /\
  (forall (F : Format) (x : Real), (2 : Real) ^ F.emin <= |x| ->
    F.ulp x <= (2 : Real) ^ (1 - (F.p : Int)) * |x|) /\
  (forall F : Format, F.HalfUlpBound -> F.RelativeBound)

/-- Datum projections and `Format.round` laws: representability of `toReal`,
negation of `toReal`, `none` on `inf`/`nan`, `ofValue` and `round` non-NaN and
exactness, directed and nearest `round` bounds, overflow at `threshold`, and
minimum subnormal magnitude `2 ^ qmin`. -/
def DatumAndRounding : Prop :=
  (forall (F : Format) (a : Fp F) (x : Real), a.toReal = some x ->
    F.repr x /\ a.neg.toReal = some (-x)) /\
  (forall (F : Format) (n : Bool),
    (Fp.nan : Fp F).toReal = none /\ (Fp.inf n : Fp F).toReal = none) /\
  (forall (F : Format) (v : Real) (n : Bool), F.repr v ->
    (F.ofValue n v).toReal = some v /\ Ne (F.ofValue n v) .nan) /\
  (forall (F : Format) (mode : Mode) (x : Real), Ne (F.round mode x) .nan) /\
  (forall (F : Format) (mode : Mode) (x : Real) (hx : F.repr x) (h0 : Ne x 0),
    F.round mode x = .finite x hx h0) /\
  (forall (F : Format) (x v : Real),
    ((F.round .down x).toReal = some v -> v <= x) /\
    ((F.round .up x).toReal = some v -> x <= v) /\
    ((F.round .nearestEven x).toReal = some v -> v = F.nearest x)) /\
  (forall (F : Format) (x : Real),
    (-F.maxFinite <= x -> (F.round .down x).toReal = some (F.down x)) /\
    (x <= F.maxFinite -> (F.round .up x).toReal = some (F.up x)) /\
    (F.threshold <= x ->
      F.round .nearestEven x = .inf false /\ F.round .nearestEven (-x) = .inf true)) /\
  (forall (F : Format) (x : Real), F.repr x -> Ne x 0 -> (2 : Real) ^ F.qmin <= |x|)

/-- Single-rounding operations (`FP-R04`): `Exact` NaN propagation and
`Fp.exact` lifting, exact delivery of representable results for `add`, `sub`,
`mul`, `div`, `sqrt`, and single-rounding `fma`, reduction of nonzero finite
sums and products to `Format.round`, and subtraction as addition of negation. -/
def SingleRoundingOperations : Prop :=
  (forall (mode : Mode) (e : Exact),
    Exact.add mode .nan e = .nan /\ e.add mode .nan = .nan /\
    e.mul .nan = .nan /\ e.div .nan = .nan) /\
  (forall (F : Format) (a : Fp F) (x : Real), a.toReal = some x ->
    a.exact = .num a.negative x) /\
  (forall (F : Format) (mode : Mode) (v : Real) (n : Bool), F.repr v ->
    (F.deliver mode (.num n v)).toReal = some v) /\
  (forall (F : Format) (mode : Mode) (a b : Fp F) (x y : Real),
    a.toReal = some x -> b.toReal = some y ->
    (F.repr (x + y) -> (F.add mode a b).toReal = some (x + y)) /\
    (F.repr (x - y) -> (F.sub mode a b).toReal = some (x - y)) /\
    (F.repr (x * y) -> (F.mul mode a b).toReal = some (x * y)) /\
    (Ne y 0 -> F.repr (x / y) -> (F.div mode a b).toReal = some (x / y)) /\
    (Ne (x + y) 0 -> F.add mode a b = F.round mode (x + y)) /\
    (Ne (x * y) 0 -> F.mul mode a b = F.round mode (x * y)) /\
    (Ne x 0 -> Ne y 0 -> F.div mode a b = F.round mode (x / y))) /\
  (forall (F : Format) (mode : Mode) (a : Fp F) (x : Real),
    a.toReal = some x -> 0 < x ->
    (F.repr (Real.sqrt x) -> (F.sqrt mode a).toReal = some (Real.sqrt x)) /\
    F.sqrt mode a = F.round mode (Real.sqrt x)) /\
  (forall (F : Format) (mode : Mode) (a b c : Fp F) (x y z : Real),
    a.toReal = some x -> b.toReal = some y -> c.toReal = some z ->
    (F.repr (x * y + z) -> (F.fma mode a b c).toReal = some (x * y + z)) /\
    (Ne (x * y + z) 0 -> F.fma mode a b c = F.round mode (x * y + z))) /\
  (forall (F : Format) (mode : Mode) (a b : Fp F),
    F.sub mode a b = F.add mode a b.neg)

/-- IEEE 754 special-value laws (`FP-R05`): NaN propagation through all six
operations, `inf + (-inf) = nan` and `(-inf) + (-inf) = -inf`, signed-zero
addition (`(-0) + (-0) = -0`, `(+0) + (-0) = +0` under `nearestEven` and `-0`
under `down`), `x - x = +0` in `nearestEven`, `inf * 0 = nan`, division by zero
and infinity rules, and square-root domain and signed-zero rules. -/
def SpecialValueRules : Prop :=
  (forall (F : Format) (mode : Mode) (a b c : Fp F),
    F.add mode .nan b = .nan /\ F.add mode a .nan = .nan /\
    F.mul mode .nan b = .nan /\ F.mul mode a .nan = .nan /\
    F.div mode .nan b = .nan /\ F.div mode a .nan = .nan /\
    F.sqrt mode .nan = .nan /\
    F.fma mode .nan b c = .nan /\ F.fma mode a .nan c = .nan /\ F.fma mode a b .nan = .nan) /\
  (forall (F : Format) (mode : Mode),
    F.add mode (.inf false) (.inf true) = .nan /\
    F.add mode (.inf true) (.inf true) = .inf true /\
    F.add mode (.zero true) (.zero true) = .zero true /\
    F.add .nearestEven (.zero false) (.zero true) = .zero false /\
    F.add .down (.zero false) (.zero true) = .zero true) /\
  (forall (F : Format) (a : Fp F) (x : Real), a.toReal = some x ->
    F.sub .nearestEven a a = .zero false) /\
  (forall (F : Format) (mode : Mode) (s t : Bool),
    F.mul mode (.inf s) (.zero t) = .nan /\
    F.div mode (.zero s) (.zero t) = .nan /\
    F.div mode (.inf s) (.inf t) = .nan /\
    F.div mode (.zero s) (.inf t) = .zero (xor s t) /\
    F.sqrt mode (.inf false) = .inf false /\
    F.sqrt mode (.inf true) = .nan /\
    F.sqrt mode (.zero s) = .zero s) /\
  (forall (F : Format) (mode : Mode) (t : Bool) (x : Real) (hx : F.repr x) (h0 : Ne x 0),
    open Classical in
    F.div mode (.finite x hx h0) (.zero t) = .inf (xor (decide (x < 0)) t) /\
    F.div mode (.finite x hx h0) (.inf t) = .zero (xor (decide (x < 0)) t)) /\
  (forall (F : Format) (mode : Mode) (x : Real) (hx : F.repr x) (hneg : x < 0),
    F.sqrt mode (.finite x hx hneg.ne) = .nan)

end Kalyx.Statements.Binary64

end
