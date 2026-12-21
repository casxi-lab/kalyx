module

public meta import Kalyx.Spec.Fields.PrimeField
public meta import Kalyx.Statements.PrimeField.Representation

/-!
# Prime fields: executable cross-check on the four frozen vectors

Executable `#guard` checks verifying that the pure machine-word operations
and domain-layer wrappers in `Kalyx.Statements.PrimeField.Representation`
satisfy the 64-bit product bound, agree with the expected residues and
multiplicative inverses, and report exact `OutsideDomain` and
`DivisionByZero` outcomes on all four frozen prime-field vectors:

1. `F_2` (`p = 2`, `p - 2 = 0`);
2. `F_7` (`p = 7`, `3^-1 = 5`);
3. `F_65521` (`p = 65521`, largest 16-bit prime);
4. `F_4294967291` (`p = 4294967291`, largest 32-bit prime and `u64` product
   bound `(p - 1) * (p - 1) < 2 ^ 64`).
-/

namespace Kalyx.SpecTests.PrimeField.Vectors

open Kalyx.Spec.Fields
open Kalyx.Statements.PrimeField

/-- Checks the `u64` product bound `(p - 1) * (p - 1) < 2 ^ 64` and word
modulus bound `p < 2 ^ 32`. -/
meta def fitsWordAndProduct (p : Nat) : Bool :=
  p < 2 ^ 32 && (p - 1) * (p - 1) < 2 ^ 64

/-- Checks that `wordInv p a` is canonical and multiplies with `a` to `1`
modulo `p`. -/
meta def inverseRoundtrips (p a : Nat) : Bool :=
  let inv := wordInv p a
  inv < p && wordMul p a inv == 1 && wordMul p inv a == 1

/-- Checks that the domain-checked wrappers report `OutsideDomain` on `p`
and `DivisionByZero` on the inverse of `0`. -/
meta def domainErrorsMatch (p : Nat) : Bool :=
  checkedAdd p p 0 == .fault .outsideDomain &&
  checkedAdd p 0 p == .fault .outsideDomain &&
  checkedSub p p 0 == .fault .outsideDomain &&
  checkedSub p 0 p == .fault .outsideDomain &&
  checkedMul p p 1 == .fault .outsideDomain &&
  checkedMul p 1 p == .fault .outsideDomain &&
  checkedInv p p == .fault .outsideDomain &&
  checkedInv p 0 == .fault .divisionByZero

/-- Checks that the domain-checked pure wrappers agree directly with
`Kalyx.Spec.Fields.PrimeField.field` on the given operands. -/
meta def agreesWithSpecField (p : Nat) (pairs : List (Prod Nat Nat)) (singles : List Nat) : Bool :=
  match Kalyx.Spec.Fields.PrimeField.new p with
  | .built F =>
    pairs.all (fun (a, b) =>
      checkedAdd p a b == Kalyx.Spec.Fields.PrimeField.field.add F { value := a } { value := b } &&
      checkedSub p a b == Kalyx.Spec.Fields.PrimeField.field.subtract F { value := a } { value := b } &&
      checkedMul p a b == Kalyx.Spec.Fields.PrimeField.field.multiply F { value := a } { value := b }) &&
    singles.all (fun a =>
      checkedInv p a == Kalyx.Spec.Fields.PrimeField.field.inverse F { value := a })
  | .rejected => false

-- Vector 1: F_2 (p = 2, p - 2 = 0)
#guard fitsWordAndProduct 2
#guard 2 - 2 == 0
#guard checkedAdd 2 1 1 == .value { value := 0 }
#guard checkedSub 2 0 1 == .value { value := 1 }
#guard checkedMul 2 1 1 == .value { value := 1 }
#guard checkedInv 2 1 == .value { value := 1 }
#guard inverseRoundtrips 2 1
#guard domainErrorsMatch 2
#guard agreesWithSpecField 2 [(0, 0), (1, 1), (0, 1), (2, 0), (0, 2)] [0, 1, 2]

-- Vector 2: F_7 (p = 7, 3^-1 = 5)
#guard fitsWordAndProduct 7
#guard checkedAdd 7 5 4 == .value { value := 2 }
#guard checkedSub 7 2 5 == .value { value := 4 }
#guard checkedMul 7 3 5 == .value { value := 1 }
#guard checkedInv 7 3 == .value { value := 5 }
#guard inverseRoundtrips 7 3
#guard ([1, 2, 3, 4, 5, 6].all (inverseRoundtrips 7))
#guard domainErrorsMatch 7
#guard agreesWithSpecField 7 [(5, 4), (2, 5), (3, 5), (7, 1), (1, 7)] [0, 1, 2, 3, 4, 5, 6, 7]

-- Vector 3: F_65521 (p = 65521, largest 16-bit prime)
#guard fitsWordAndProduct 65521
#guard checkedAdd 65521 65520 65520 == .value { value := 65519 }
#guard checkedSub 65521 0 1 == .value { value := 65520 }
#guard checkedMul 65521 65520 65520 == .value { value := 1 }
#guard checkedInv 65521 3 == .value { value := 43681 }
#guard checkedInv 65521 65520 == .value { value := 65520 }
#guard inverseRoundtrips 65521 3
#guard inverseRoundtrips 65521 65520
#guard domainErrorsMatch 65521
#guard agreesWithSpecField 65521 [(65520, 65520), (0, 1), (65521, 0)] [0, 3, 65520, 65521]

-- Vector 4: F_4294967291 (p = 4294967291, largest 32-bit prime and u64 product bound)
#guard fitsWordAndProduct 4294967291
#guard (4294967291 - 1) * (4294967291 - 1) == 18446744022169944100
#guard checkedAdd 4294967291 4294967290 4294967290 == .value { value := 4294967289 }
#guard checkedSub 4294967291 0 4294967290 == .value { value := 1 }
#guard checkedMul 4294967291 4294967290 4294967290 == .value { value := 1 }
#guard checkedInv 4294967291 3 == .value { value := 1431655764 }
#guard checkedInv 4294967291 4294967290 == .value { value := 4294967290 }
#guard inverseRoundtrips 4294967291 2
#guard inverseRoundtrips 4294967291 3
#guard inverseRoundtrips 4294967291 4294967290
#guard domainErrorsMatch 4294967291
#guard ((4294967290 : ZMod 4294967291) + (4294967290 : ZMod 4294967291)).val == 4294967289
#guard ((0 : ZMod 4294967291) - (4294967290 : ZMod 4294967291)).val == 1
#guard ((4294967290 : ZMod 4294967291) * (4294967290 : ZMod 4294967291)).val == 1
#guard (Inv.inv (3 : ZMod 4294967291)).val == 1431655764

end Kalyx.SpecTests.PrimeField.Vectors
