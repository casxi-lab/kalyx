module

public import KalyxGen.PrimeField.Funs
public import Kalyx.Spec.Fields.PrimeField

/-!
# Prime fields: representation and pure machine-word reference operations

How the values of the machine-word prime-field core
(`src/coefficient/prime.rs`), as Aeneas translates them into
`KalyxGen.PrimeField`, stand for values of the prime-field specification
(`Kalyx.Spec.Fields.PrimeField`).

- `RustPrimeField`, `RustPrimeResidue`, `SpecPrimeField` and
  `SpecPrimeResidue` disambiguate the extracted Rust structures from the
  0.2 specification structures of the same names.
- `FieldValid`, `specFieldOf`, `residueOf`, `residueOfU32`, `ResidueValid`
  and `RustResidueValid` bridge the extracted `u32` values to
  `Kalyx.Spec.Fields.PrimeField`, `Kalyx.Spec.Fields.PrimeResidue` and
  `Kalyx.Spec.Fields.PrimeField.model`.
- `wordAdd`, `wordSub`, `wordMul`, `binaryPowMod` and `wordInv` state the
  machine-word arithmetic kernels in pure executable Lean.
- `checkedAdd`, `checkedSub`, `checkedMul` and `checkedInv` wrap those pure
  kernels with the domain-layer residue bounds (`OutsideDomain`) and zero
  divisor check (`DivisionByZero`) of `Kalyx.Spec.Fields.PrimeField.field`.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KalyxGen.PrimeField
open Kalyx.Spec.Fields

namespace Kalyx.Statements.PrimeField

/-! ## Type aliases -/

/-- The extracted Rust `PrimeField` structure (`src/coefficient/prime.rs`). -/
abbrev RustPrimeField := KalyxGen.PrimeField.coefficient.prime.PrimeField

/-- The extracted Rust `PrimeResidue` structure (`src/coefficient/prime.rs`). -/
abbrev RustPrimeResidue := KalyxGen.PrimeField.coefficient.prime.PrimeResidue

/-- The 0.2 specification `PrimeField` structure. -/
abbrev SpecPrimeField := Kalyx.Spec.Fields.PrimeField

/-- The 0.2 specification `PrimeResidue` structure. -/
abbrev SpecPrimeResidue := Kalyx.Spec.Fields.PrimeResidue

/-! ## Bridges to the extracted code and the 0.2 specification -/

/-- A Rust `PrimeField` is valid when its `u32` modulus is prime. Its
machine-word bound `p < 2 ^ 32` holds for every `u32`. -/
def FieldValid (f : RustPrimeField) : Prop :=
  Nat.Prime f.p.val

/-- The 0.2 specification `PrimeField` denoted by a valid Rust
`PrimeField`. Its machine-word bound `p < 2 ^ 32` holds for every `u32`. -/
def specFieldOf (f : RustPrimeField) (hf : FieldValid f) : SpecPrimeField :=
  { modulus := f.p.val
    prime := hf
    word := by
      have h := f.p.hBounds
      simp [UScalarTy.numBits] at h
      exact h }

/-- The 0.2 specification `PrimeResidue` denoted by a Rust `PrimeResidue`. -/
def residueOf (r : RustPrimeResidue) : SpecPrimeResidue :=
  { value := r.residue.val }

/-- The 0.2 specification `PrimeResidue` denoted by a raw `u32` residue. -/
def residueOfU32 (a : U32) : SpecPrimeResidue :=
  { value := a.val }

/-- A raw `u32` operand is a canonical residue of `f` when `a < f.p`. -/
def ResidueValid (f : RustPrimeField) (a : U32) : Prop :=
  a.val < f.p.val

/-- A Rust `PrimeResidue` is a canonical residue of `f` when
`r.residue < f.p`. -/
def RustResidueValid (f : RustPrimeField) (r : RustPrimeResidue) : Prop :=
  r.residue.val < f.p.val

/-! ## Pure executable machine-word kernels -/

/-- Pure modular addition `(a + b) mod p`, matching `PrimeField::add`. -/
def wordAdd (p a b : Nat) : Nat :=
  (a + b) % p

/-- Pure modular subtraction `(a + p - b) mod p`, matching
`PrimeField::sub`. -/
def wordSub (p a b : Nat) : Nat :=
  (a + p - b) % p

/-- Pure modular multiplication `(a * b) mod p`, matching
`PrimeField::mul`. -/
def wordMul (p a b : Nat) : Nat :=
  (a * b) % p

/-- Pure binary modular exponentiation `acc * base ^ exp mod p` by
right-shifting `exp`, matching the loop of `PrimeField::inverse`. -/
def binaryPowMod (p base exp acc : Nat) : Nat :=
  if exp = 0 then
    acc
  else
    let acc1 := if exp % 2 = 1 then (acc * base) % p else acc
    let exp1 := exp / 2
    if exp1 = 0 then
      acc1
    else
      binaryPowMod p ((base * base) % p) exp1 acc1
termination_by exp
decreasing_by
  omega

/-- Pure Fermat inversion `a ^ (p - 2) mod p` by binary powering, matching
`PrimeField::inverse`. -/
def wordInv (p a : Nat) : Nat :=
  binaryPowMod p a (p - 2) 1

/-! ## Domain-layer wrappers matching `Kalyx.Spec.Fields.PrimeField.field` -/

/-- Domain-checked addition: rejects operands at or above `p` with
`OutsideDomain`, otherwise returns `wordAdd p a b`. -/
def checkedAdd (p a b : Nat) : Outcome SpecPrimeResidue :=
  if a < p then
    if b < p then .value { value := wordAdd p a b }
    else .fault .outsideDomain
  else .fault .outsideDomain

/-- Domain-checked subtraction: rejects operands at or above `p` with
`OutsideDomain`, otherwise returns `wordSub p a b`. -/
def checkedSub (p a b : Nat) : Outcome SpecPrimeResidue :=
  if a < p then
    if b < p then .value { value := wordSub p a b }
    else .fault .outsideDomain
  else .fault .outsideDomain

/-- Domain-checked multiplication: rejects operands at or above `p` with
`OutsideDomain`, otherwise returns `wordMul p a b`. -/
def checkedMul (p a b : Nat) : Outcome SpecPrimeResidue :=
  if a < p then
    if b < p then .value { value := wordMul p a b }
    else .fault .outsideDomain
  else .fault .outsideDomain

/-- Domain-checked inversion: rejects operands at or above `p` with
`OutsideDomain`, rejects zero with `DivisionByZero`, and otherwise returns
`wordInv p a`. -/
def checkedInv (p a : Nat) : Outcome SpecPrimeResidue :=
  if a < p then
    if a = 0 then .fault .divisionByZero
    else .value { value := wordInv p a }
  else .fault .outsideDomain

end Kalyx.Statements.PrimeField
