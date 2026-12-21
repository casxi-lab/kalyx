module

public import Kalyx.Spec.Binary64.Format
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Operations

/-!
# Binary64 scalar specification: data, rounding modes, operations and comparisons

IEEE 754 data (`Fp`), rounding modes (`Mode`), single-rounding delivery
(`Format.round`, `Format.deliver`), exact intermediate results (`Exact`),
the six primitive operations (`add`, `sub`, `mul`, `div`, `sqrt`, `fma`),
and IEEE 754 extended-real comparisons (`Fp.toEReal`, `Fp.lt`, `Fp.le`).
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-! ## Data of the format -/

/-- A datum of format `F`: signed zero, nonzero finite representable value,
signed infinity, or payload-free NaN. -/
inductive Fp (F : Format) where
  | zero (negative : Bool)
  | finite (x : Real) (mem : F.repr x) (ne : Ne x 0)
  | inf (negative : Bool)
  | nan

namespace Fp

variable {F : Format}

/-- The exact real value of a finite datum; infinities and NaN have none. -/
def toReal : Fp F -> Option Real
  | zero _ => some 0
  | finite x _ _ => some x
  | inf _ => none
  | nan => none

/-- The sign bit of a datum; NaN carries no meaningful sign and reads `false`. -/
noncomputable def negative : Fp F -> Bool
  | zero n => n
  | finite x _ _ => open Classical in decide (x < 0)
  | inf n => n
  | nan => false

/-- Negation flips the sign bit of zeros, finite values, and infinities; NaN
stays NaN. -/
noncomputable def neg : Fp F -> Fp F
  | zero n => zero (!n)
  | finite x hx h0 =>
    finite (-x)
      (match hx with
      | Exists.intro me (And.intro (And.intro (And.intro hm1 hm2) (And.intro he1 he2)) hme) =>
        Exists.intro (-me.1, me.2)
          (And.intro (And.intro (And.intro (by omega) (by omega)) (And.intro he1 he2))
            (by rw [<- hme]; push_cast; ring)))
      (neg_ne_zero.2 h0)
  | inf n => inf (!n)
  | nan => nan

/-- The value of a non-NaN datum in the extended reals `EReal`. -/
noncomputable def toEReal : Fp F -> Option EReal
  | zero _ => some 0
  | finite x _ _ => some (x : EReal)
  | inf n => some (if n then (Bot.bot : EReal) else (Top.top : EReal))
  | nan => none

/-- IEEE 754 numerical strict comparison `a < b`; false whenever either operand
is NaN, and false between `-0` and `+0`. -/
def lt (a b : Fp F) : Prop :=
  exists u v, a.toEReal = some u /\ b.toEReal = some v /\ u < v

/-- IEEE 754 numerical order `a <= b`; false whenever either operand is NaN,
and true between `-0` and `+0` in either order. -/
def le (a b : Fp F) : Prop :=
  exists u v, a.toEReal = some u /\ b.toEReal = some v /\ u <= v

end Fp

/-! ## Rounding modes and datum rounding -/

/-- The rounding directions used by the binary64 scalar path: round to nearest
with ties to even, toward negative infinity, and toward positive infinity. -/
inductive Mode where
  | nearestEven
  | down
  | up
  deriving DecidableEq, Repr

namespace Format

variable (F : Format)

/-- Deliver a representable real value as a datum with zero sign `negative`,
returning NaN if the value is not representable (never reached by `round`). -/
noncomputable def ofValue (negative : Bool) (v : Real) : Fp F :=
  open Classical in
  if hv : F.repr v then
    if h0 : v = 0 then .zero negative else .finite v hv h0
  else .nan

/-- Round a real number to a datum in format `F` under `mode`. Exact zero is
delivered as `+0`; exact-zero signs of operations are decided by `Exact`. -/
noncomputable def round : Mode -> Real -> Fp F
  | .nearestEven, x =>
    open Classical in
    if x = 0 then .zero false
    else if F.threshold <= x then .inf false
    else if x <= -F.threshold then .inf true
    else F.ofValue (decide (x < 0)) (F.nearest x)
  | .down, x =>
    open Classical in
    if x = 0 then .zero false
    else if x < -F.maxFinite then .inf true
    else F.ofValue (decide (x < 0)) (F.down x)
  | .up, x =>
    open Classical in
    if x = 0 then .zero false
    else if F.maxFinite < x then .inf false
    else F.ofValue (decide (x < 0)) (F.up x)

end Format

/-! ## Operations as the single rounding of the exact result -/

/-- Exact intermediate result prior to the single rounding step. -/
inductive Exact where
  | nan
  | inf (negative : Bool)
  | num (negative : Bool) (value : Real)

namespace Exact

/-- IEEE 754 sign of an exact zero sum: negative only when both operands are
negative in round-to-nearest and round-up, and whenever either is negative in
round-down. -/
def zeroSign (mode : Mode) (s t : Bool) : Bool :=
  if mode = .down then s || t else s && t

/-- Exact addition; `inf + (-inf)` is NaN. -/
noncomputable def add (mode : Mode) : Exact -> Exact -> Exact
  | nan, _ => nan
  | _, nan => nan
  | inf s, inf t => if s = t then inf s else nan
  | inf s, num _ _ => inf s
  | num _ _, inf t => inf t
  | num s x, num t y =>
    open Classical in
    num (if x + y = 0 then zeroSign mode s t else decide (x + y < 0)) (x + y)

/-- Exact multiplication; `inf * 0` and `0 * inf` are NaN. -/
noncomputable def mul : Exact -> Exact -> Exact
  | nan, _ => nan
  | _, nan => nan
  | inf s, inf t => inf (xor s t)
  | inf s, num t y => open Classical in if y = 0 then nan else inf (xor s t)
  | num s x, inf t => open Classical in if x = 0 then nan else inf (xor s t)
  | num s x, num t y => num (xor s t) (x * y)

/-- Exact division; `0 / 0` and `inf / inf` are NaN, nonzero finite divided by
zero is signed infinity, and finite divided by infinity is signed zero. -/
noncomputable def div : Exact -> Exact -> Exact
  | nan, _ => nan
  | _, nan => nan
  | inf _, inf _ => nan
  | inf s, num t _ => inf (xor s t)
  | num s _, inf t => num (xor s t) 0
  | num s x, num t y =>
    open Classical in
    if y = 0 then (if x = 0 then nan else inf (xor s t)) else num (xor s t) (x / y)

/-- Exact square root; negative inputs and `-inf` are NaN, and signed zeros
preserve their sign. -/
noncomputable def sqrt : Exact -> Exact
  | nan => nan
  | inf s => if s then nan else inf false
  | num s x =>
    open Classical in
    if x = 0 then num s 0 else if x < 0 then nan else num false (Real.sqrt x)

end Exact

namespace Fp

variable {F : Format}

/-- Lift a datum to its exact mathematical value. -/
noncomputable def exact : Fp F -> Exact
  | zero n => .num n 0
  | finite x _ _ => open Classical in .num (decide (x < 0)) x
  | inf n => .inf n
  | nan => .nan

end Fp

namespace Format

variable (F : Format)

/-- Deliver an exact intermediate result as a datum via one rounding step. -/
noncomputable def deliver (mode : Mode) : Exact -> Fp F
  | .nan => .nan
  | .inf n => .inf n
  | .num n v => open Classical in if v = 0 then .zero n else F.round mode v

/-- Addition as a single rounding of the exact sum. -/
noncomputable def add (mode : Mode) (a b : Fp F) : Fp F :=
  F.deliver mode (a.exact.add mode b.exact)

/-- Subtraction as addition of the negation, including for signed zeros. -/
noncomputable def sub (mode : Mode) (a b : Fp F) : Fp F :=
  F.add mode a b.neg

/-- Multiplication as a single rounding of the exact product. -/
noncomputable def mul (mode : Mode) (a b : Fp F) : Fp F :=
  F.deliver mode (a.exact.mul b.exact)

/-- Division as a single rounding of the exact quotient. -/
noncomputable def div (mode : Mode) (a b : Fp F) : Fp F :=
  F.deliver mode (a.exact.div b.exact)

/-- Square root as a single rounding of the exact square root. -/
noncomputable def sqrt (mode : Mode) (a : Fp F) : Fp F :=
  F.deliver mode a.exact.sqrt

/-- Fused multiply-add: a single rounding of the exact `a * b + c`. -/
noncomputable def fma (mode : Mode) (a b c : Fp F) : Fp F :=
  F.deliver mode ((a.exact.mul b.exact).add mode c.exact)

end Format

end Kalyx.Spec.Binary64

end
