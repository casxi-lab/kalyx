module

public import Kalyx.Spec.Binary64.Normalize
public import Kalyx.Spec.Binary64.Primitives

/-!
# Statements about primitives, error-free transformations and positive normalization

Registered Part 1 statements for:
* the trusted hardware primitive boundary (`Primitives.Refines`, zero axioms,
  satisfiability, non-triviality, explicit rejection of the three canonical
  IEEE 754 primitive faults: ties-to-odd, `inf * 0 = inf`, and
  `(+0) + (-0) = -0`, and bit-level refinement of `twoSum`/`twoProduct`);
* the error-free transformations `Format.twoSum` and `Format.twoProduct`
  (`FP-R07`);
* positive finite normalization `normalizePositive` (`src/binary64/normalize.rs`,
  `FP-R11`), including exact reconstruction, unit mantissa in `[1, 2)`,
  exponent range `[-1074, 1023]`, and the `<= 52` subnormal shift bound.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- Primitive boundary consistency, three-fault rejection, and EFT bit-level
refinement (`FP-R02`, `FP-R04`, `FP-R05`, `FP-R07`):
1. `Primitives.Refines` is satisfiable (by encoding model results via `ofBits`
   surjectivity) and non-trivial (the constant-first-operand provider fails it).
2. Any provider satisfying `Primitives.Refines` rejects the three canonical
   IEEE 754 faults: ties-to-odd (`1 + 2^-53` rounds to `1`, not `1 + 2^-52`;
   `2^53 + 1` rounds to `2^53`, not `2^53 + 2`), `inf * 0 = inf` (every signed
   `inf * 0` decodes to `.nan`), and `(+0) + (-0) = -0` (raw result is `+0`,
   not `-0`).
3. Under `Primitives.Refines`, bit-level `P.twoSum` and `P.twoProduct` refine
   `binary64.twoSum` and `binary64.twoProduct` through `ofBits`. -/
def PrimitiveRefinementBoundary : Prop :=
  (exists P : Primitives, P.Refines) /\
  Not (Primitives.Refines (Primitives.mk (fun a _ => a) (fun a _ => a) (fun a _ => a)
    (fun a _ => a) (fun a => a) (fun a _ _ => a))) /\
  (forall P : Primitives, P.Refines ->
    P.add 0x3ff0000000000000#64 0x3ca0000000000000#64 = 0x3ff0000000000000#64 /\
    Ne (P.add 0x3ff0000000000000#64 0x3ca0000000000000#64) 0x3ff0000000000001#64 /\
    P.add 0x4340000000000000#64 0x3ff0000000000000#64 = 0x4340000000000000#64 /\
    Ne (P.add 0x4340000000000000#64 0x3ff0000000000000#64) 0x4340000000000001#64 /\
    (forall s t : Bool,
      ofBits (P.mul (infBits s) (zeroBits t)) = .nan /\
      Ne (ofBits (P.mul (infBits s) (zeroBits t))) (.inf false) /\
      Ne (ofBits (P.mul (infBits s) (zeroBits t))) (.inf true)) /\
    P.add (zeroBits false) (zeroBits true) = zeroBits false /\
    Ne (P.add (zeroBits false) (zeroBits true)) (zeroBits true) /\
    (forall a b : BitVec 64,
      ofBits (P.twoSum a b).1 = (binary64.twoSum (ofBits a) (ofBits b)).1 /\
      ofBits (P.twoSum a b).2 = (binary64.twoSum (ofBits a) (ofBits b)).2 /\
      ofBits (P.twoProduct a b).1 = (binary64.twoProduct (ofBits a) (ofBits b)).1 /\
      ofBits (P.twoProduct a b).2 = (binary64.twoProduct (ofBits a) (ofBits b)).2))

/-- Error-free transformation laws (`FP-R07`): first components match rounded
sum/product, `TwoSumExact` yields `t = (x + y) - s`, representable sums yield
exact sum and `+0` error (even for two negative zeros), and representable
products yield exact product and zero error. -/
def ErrorFreeTransformations : Prop :=
  (forall (F : Format) (a b : Fp F),
    (F.twoSum a b).1 = F.add .nearestEven a b /\
    (F.twoProduct a b).1 = F.mul .nearestEven a b) /\
  (forall (F : Format) (_hex : F.TwoSumExact) (a b : Fp F) (x y s t : Real),
    a.toReal = some x -> b.toReal = some y ->
    (F.twoSum a b).1.toReal = some s -> (F.twoSum a b).2.toReal = some t ->
    t = (x + y) - s) /\
  (forall (F : Format) (a b : Fp F) (x y : Real),
    a.toReal = some x -> b.toReal = some y -> F.repr (x + y) ->
    (F.twoSum a b).1.toReal = some (x + y) /\
    (F.twoSum a b).2.toReal = some 0 /\
    (F.twoSum a b).2 = .zero false) /\
  (forall (F : Format) (a b : Fp F) (x y : Real),
    a.toReal = some x -> b.toReal = some y -> F.repr (x * y) ->
    (F.twoProduct a b).1.toReal = some (x * y) /\
    (F.twoProduct a b).2.toReal = some 0)

/-- Positive finite normalization laws (`FP-R11`, `src/binary64/normalize.rs`):
1. `packMantissa` always produces clear sign bit, exponent field `1023`,
   fraction `sig % 2 ^ 52`, and reading `(2 ^ 52 + sig % 2 ^ 52) * 2 ^ (-52)`,
   lying in `[1, 2)` whenever `2 ^ 52 <= sig < 2 ^ 53`.
2. Dyadic reconstruction identities hold for doubling, normal inputs, and
   subnormal left shifts.
3. For every positive finite bit pattern `0 < w.toNat < infMag`,
   `(m, e) = normalizePositive w` satisfies clear sign bit, `expField m = 1023`,
   `-1074 <= e <= 1023`, exact real reconstruction `x = xm * 2 ^ e` with
   `1 <= xm < 2`, direct return on normal inputs, and `1 <= shiftCount <= 52`
   with `2 ^ 52 <= sig < 2 ^ 53` and `-1074 <= e <= -1023` on subnormal inputs. -/
def PositiveNormalization : Prop :=
  (forall sig : Nat,
    signBit (packMantissa sig) = false /\
    expField (packMantissa sig) = 1023 /\
    fracField (packMantissa sig) = sig % 2 ^ 52 /\
    (ofBits (packMantissa sig)).toReal =
      some (((2 ^ 52 + sig % 2 ^ 52 : Nat) : Real) * (2 : Real) ^ (-52 : Int))) /\
  (forall sig : Nat, 2 ^ 52 <= sig -> sig < 2 ^ 53 ->
    (ofBits (packMantissa sig)).toReal = some ((sig : Real) * (2 : Real) ^ (-52 : Int)) /\
    1 <= (sig : Real) * (2 : Real) ^ (-52 : Int) /\
    (sig : Real) * (2 : Real) ^ (-52 : Int) < 2) /\
  (forall (s : Nat) (e : Int),
    ((2 * s : Nat) : Real) * (2 : Real) ^ (e - 1) = (s : Real) * (2 : Real) ^ e) /\
  (forall (field fraction : Nat), Ne field 0 ->
    ((2 ^ 52 + fraction : Nat) : Real) * (2 : Real) ^ (-52 : Int) *
      (2 : Real) ^ ((field : Int) - 1023) = fieldValue field fraction) /\
  (forall (fraction count : Nat),
    ((fraction * 2 ^ count : Nat) : Real) * (2 : Real) ^ (-52 : Int) *
      (2 : Real) ^ (-1022 - (count : Int)) = fieldValue 0 fraction) /\
  (forall w : BitVec 64, isPositiveFiniteBits w = true ->
    let res := normalizePositive w
    signBit res.1 = false /\
    expField res.1 = 1023 /\
    -1074 <= res.2 /\ res.2 <= 1023 /\
    (exists xm x : Real,
      (ofBits res.1).toReal = some xm /\
      (ofBits w).toReal = some x /\
      1 <= xm /\ xm < 2 /\
      x = xm * (2 : Real) ^ res.2) /\
    (Ne (expField w) 0 ->
      res.1 = packMantissa (fracField w) /\ res.2 = (expField w : Int) - 1023 /\
      -1022 <= res.2) /\
    (expField w = 0 ->
      1 <= shiftCount 52 (fracField w) /\ shiftCount 52 (fracField w) <= 52 /\
      2 ^ 52 <= (shiftLoop 52 (fracField w) (-1022)).1 /\
      (shiftLoop 52 (fracField w) (-1022)).1 < 2 ^ 53 /\
      -1074 <= res.2 /\ res.2 <= -1023))

end Kalyx.Statements.Binary64

end
