module

public import Kalyx.Spec.Encoding.Values

/-!
# Stable value encoding: the acceptance domain of Part 1 values

`Part1Value.Canonical` says how a value is written; `Accepted` says that the
library can hold the value at all. The two are separate: `canonicalize` reaches
a canonical spelling for every value, while no rewriting turns a composite
modulus or a reserved name into a value of the library. Decoding checks
`Accepted` last, after every limit, and answers `invalid` when it fails
(`ENC-R05`, `ENC-R06`).

`Accepted` asks for:
* the names `pi`, `i` and `undefined` to be free of any symbol, polynomial
  variable or key of an assumption scope;
* a prime modulus of a prime field, an irreducible minimal polynomial of a
  number field, and an embedding index below its degree;
* an algebraic number whose polynomial is irreducible and whose index is that of
  a root of its kind, and which has no closed form when it is a constant;
* evidence that establishes the truth value of a query;
* the construction conditions of `Precision`, `RealBall`, `ComplexBall` and
  `RoundedReal`;
* a payload that `Reval.accept` takes.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Value (Truth)

/-! ## Names, primes, and evidence -/

/-- The names with a meaning of their own, which no symbol, polynomial variable or
key of an assumption scope takes (`check_name` in `src/term/symbol.rs`). -/
def reservedNames : List String :=
  ["pi", "i", "undefined"]

/-- Whether an identifier is none of `reservedNames`. -/
def Ident.isFree (x : Ident) : Bool :=
  !reservedNames.contains x.name

/-- Whether `p` is a prime number: at least 2 and without a divisor from 2 to
`p - 1`. -/
def IsPrime (p : Nat) : Prop :=
  2 <= p /\ forall d, d < p -> 2 <= d -> Not (Dvd.dvd d p)

instance instDecidableIsPrime (p : Nat) : Decidable (IsPrime p) :=
  inferInstanceAs (Decidable (2 <= p /\ forall d, d < p -> 2 <= d -> Not (Dvd.dvd d p)))

/-- The truth value that evidence establishes (`Evidence::truth` in
`src/shared.rs`): numerical evidence is not a proof. -/
def Evidence.truth : Evidence -> Truth
  | .proved => .true
  | .refuted => .false
  | .numericEvidence | .unknown => .unknown

/-! ## Algebraic constants with a closed form -/

/-- The constant `c` of a binomial `x^deg + c`, or `none` when the minimal
polynomial has another shape. -/
def AlgMinPoly.binomialConstant (p : AlgMinPoly) : Option RawFraction :=
  match p.lower with
  | [(0, c)] => some c
  | _ => none

/-- Whether the library writes an algebraic constant in closed form, so that the
constant kinds `0x19` and `0x1A` do not hold it (`src/term/algebraic.rs`):
* every root of degree 1 or 2 has a closed form;
* so does every real root of a binomial `x^n + c`;
* of the non-real roots of a binomial, only the principal root does, which exists
  for positive `c` and is the last of the ascending `(Re, Im)` order.

The kinds `0x10` and `0x11` hold every algebraic number. -/
def closedForm (fl : AlgFlavor) (p : AlgMinPoly) (index : Nat) : Bool :=
  match fl with
  | .realAlgebraic | .complexAlgebraic => false
  | .algebraicConstant => decide (p.deg <= 2) || p.binomialConstant.isSome
  | .complexAlgebraicConstant =>
    decide (p.deg <= 2) ||
      p.binomialConstant.any fun c => decide (0 < c.num) && decide (index + 1 = p.deg)

/-! ## Numerical construction conditions -/

/-- Whether a reduced fraction is a binary floating-point number of at most
`bits` significant bits with an unbounded exponent: its denominator is a power
of two, and its numerator without the trailing zero bits has at most `bits`
bits. -/
def RawFraction.representable (bits : Nat) (f : RawFraction) : Bool :=
  decide (f.den = 2 ^ (f.den.size - 1)) &&
    decide ((f.num.natAbs / Nat.gcd f.num.natAbs (2 ^ f.num.natAbs.size)).size <= bits)

/-- Whether rounding by `mode` can give a value with numerator `num` that stands
in `relation` to the exact value (`less` when the rounded value is the smaller
one). The exponent has no lower bound, so only an exact zero rounds to zero;
otherwise a directed mode never moves against its direction. -/
def RoundingMode.allows (mode : RoundingMode) (num : Int) (relation : Ordering) : Bool :=
  if num = 0 then relation == .eq
  else match mode with
    | .toNearestEven => true
    | .towardPositive => relation != .lt
    | .towardNegative => relation != .gt
    | .towardZero => if 0 < num then relation != .gt else relation != .lt
    | .awayFromZero => if 0 < num then relation != .lt else relation != .gt

/-! ## Acceptance -/

/-- Acceptance of an `ErasedPoly`: a free variable name and an existing
coefficient ring. -/
def ErasedPoly.Accepted (M : Reval) (p : ErasedPoly) : Prop :=
  p.var.isFree = true /\
    match p with
    | .primeField m .. => IsPrime m
    | .numberField mp emb .. =>
      M.irreducible mp = true /\ emb.all (fun k => decide (k < mp.deg)) = true
    | _ => True

/-- Acceptance of a Part 1 value in canonical form: the library can hold it. -/
def Accepted (M : Reval) : Part1Value -> Prop
  | .number _ | .binary64 _ | .constant _ | .truth _ | .evidence _ => True
  | .polynomial p => p.Accepted M
  | .algebraic fl a =>
    M.root fl a.minPoly a.rootIndex = true /\ closedForm fl a.minPoly a.rootIndex = false
  | .symbol x => x.isFree = true
  | .query t e bs => t = e.truth /\ M.accept .query bs = true
  | .relation c bs => M.accept (.relation c) bs = true
  | .precision _ _ _ atol rtol ig mg _ =>
    0 <= atol.num /\ 0 <= rtol.num /\ Not (atol.num = 0 /\ rtol.num = 0) /\ ig <= mg
  | .realBall lo hi _ _ _ _ bb _ _ _ =>
    1 <= bb /\ lo.representable bb = true /\ hi.representable bb = true
  | .complexBall rlo rhi ilo ihi _ _ _ _ _ rb ib _ _ _ =>
    (1 <= rb /\ rlo.representable rb = true /\ rhi.representable rb = true) /\
      (1 <= ib /\ ilo.representable ib = true /\ ihi.representable ib = true)
  | .roundedReal val mode bits _ relation =>
    val.representable bits = true /\ mode.allows val.num relation = true
  | .assumptionScope es _ => es.all (fun e => e.1.isFree) = true
  | .structured sk bs => M.accept (.structured sk) bs = true

instance instDecidableErasedPolyAccepted (M : Reval) (p : ErasedPoly) :
    Decidable (p.Accepted M) := by
  cases p <;> unfold ErasedPoly.Accepted <;> infer_instance

instance instDecidableAccepted (M : Reval) (v : Part1Value) : Decidable (Accepted M v) := by
  cases v <;> unfold Accepted <;> infer_instance

end Kalyx.Spec.Encoding

end
