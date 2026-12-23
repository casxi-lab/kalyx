module

public import KalyxGen.Binary64Normalization.Funs
public import Kalyx.Spec.Binary64.Normalize

/-!
# Refinement statements about positive finite normalization

`normalize_positive` of `src/binary64/normalize.rs`, as Aeneas translates it into
`KalyxGen.Binary64Normalization`, computes `normalizePositive` of the
specification and meets the postcondition of the contract
(`docs/components/binary64/contract.md`, "Positive finite normalization"). The
code is integer code: no statement here has a premise.

The target has its own copy of the struct `Binary64`, so `NormalizeCode` reads
its pattern here, all 64 bits of it. The domain is that of the contract, the
positive finite patterns. Nothing is claimed outside it, where the function has no
meaning: on `+0` its loop runs until the exponent overflows.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Normalization
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64

namespace NormalizeCode

/-- The struct `Binary64` of `src/binary64.rs` in this target. -/
abbrev Datum := KalyxGen.Binary64Normalization.binary64.Binary64

/-- The 64-bit pattern of a value of the code. -/
def bitsOf (a : Datum) : BitVec 64 := a.bits.bv

/-- The value of the code with the pattern `w`, the inverse of `bitsOf`. -/
def patternOf (w : BitVec 64) : Datum := { bits := UScalar.mk w }

/-- The pattern and the integer that a result of the code holds. -/
def resultOf (r : Prod Datum I32) : Prod (BitVec 64) Int := (bitsOf r.1, r.2.val)

end NormalizeCode

open NormalizeCode

/-- For every positive finite pattern, `normalize_positive` returns, so its loop
ends and neither its shifts nor its exponent arithmetic panics, and its result is
that of `normalizePositive`: the pattern of the mantissa and the exponent. This
result meets the contract: the mantissa `m` lies in `[1, 2)`, the exponent `e` in
`[-1074, 1023]`, and the value of the operand is exactly `m * 2 ^ e`. -/
def NormalizePositiveRefines : Prop :=
  forall a : Datum, isPositiveFiniteBits (bitsOf a) = true ->
    spec (binary64.normalize.normalize_positive a) fun r =>
      resultOf r = normalizePositive (bitsOf a) /\
      -1074 <= r.2.val /\ r.2.val <= 1023 /\
      exists m x : Real,
        (ofBits (bitsOf r.1)).toReal = some m /\ (ofBits (bitsOf a)).toReal = some x /\
          1 <= m /\ m < 2 /\ x = m * (2 : Real) ^ r.2.val

/-- Positive finite patterns and their normalization: `1`, `1.5`, `0.1`, `3` and
`2 ^ 53 + 2`; the subnormal patterns `1`, `2` and `3` units, the power of two
`2 ^ (-1023)` and the largest one; and the least and the largest normal pattern. -/
def normalizationVectors : List (Prod (BitVec 64) (Prod (BitVec 64) Int)) :=
  [(0x3ff0000000000000, (0x3ff0000000000000, 0)),
    (0x3ff8000000000000, (0x3ff8000000000000, 0)),
    (0x3fb999999999999a, (0x3ff999999999999a, -4)),
    (0x4008000000000000, (0x3ff8000000000000, 1)),
    (0x4340000000000001, (0x3ff0000000000001, 53)),
    (0x0000000000000001, (0x3ff0000000000000, -1074)),
    (0x0000000000000002, (0x3ff0000000000000, -1073)),
    (0x0000000000000003, (0x3ff8000000000000, -1073)),
    (0x0008000000000000, (0x3ff0000000000000, -1023)),
    (0x000fffffffffffff, (0x3ffffffffffffffe, -1023)),
    (0x0010000000000000, (0x3ff0000000000000, -1022)),
    (0x7fefffffffffffff, (0x3fffffffffffffff, 1023))]

/-- `normalize_positive` gives the results of the 12 vectors, which
`Kalyx.SpecTests.Binary64.NormalizationVectorTests` evaluates. -/
def NormalizationVectorWitnesses : Prop :=
  forall v, List.Mem v normalizationVectors ->
    spec (binary64.normalize.normalize_positive (patternOf v.1)) fun r => resultOf r = v.2

end Kalyx.Statements.Binary64

end
