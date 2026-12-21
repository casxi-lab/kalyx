module

public import Kalyx.Statements.PrimeField.Representation

/-!
# Prime fields: refinement statements

Refinement statements for the machine-word prime-field core in
`src/coefficient/prime.rs`, relating every extracted function of
`KalyxGen.PrimeField` (`PrimeField::modulus`, `PrimeResidue::value`,
`PrimeField::add`, `PrimeField::sub`, `PrimeField::mul` and
`PrimeField::inverse`) to the pure machine-word model in
`Kalyx.Statements.PrimeField.Representation` and directly to the 0.2
prime-field specification in `Kalyx.Spec.Fields.PrimeField`
(`PrimeField.field`, `PrimeField.model` and `WordModulus`).

- `WordModulusMulLt` states the 64-bit product bound under `WordModulus`,
  including `(p - 1) * (p - 1) < 2 ^ 64` for every `p < 2 ^ 32`, aligning
  with the no-overflow `u64` multiplication intermediate of `PrimeField::mul`.
- `WordOpsRefineSpec` states that the domain-checked pure machine-word
  operations (`checkedAdd`, `checkedSub`, `checkedMul`, `checkedInv`) equal
  `Kalyx.Spec.Fields.PrimeField.field` on all inputs, covering canonical
  residues, `OutsideDomain` and `DivisionByZero`.
- `PrimeFieldModulusRefines`, `PrimeResidueValueRefines`,
  `PrimeFieldAddRefines`, `PrimeFieldSubRefines`, `PrimeFieldMulRefines`
  and `PrimeFieldInverseRefines` characterize all six extracted functions on
  every `u32` input (both normal results and arithmetic failure paths) and
  bridge valid-field inputs to `Kalyx.Spec.Fields.PrimeField.field` across
  valid-residue success, `OutsideDomain` and `DivisionByZero`.
- `FrozenVectorWitnesses` instantiates the extracted functions and domain
  outcomes on the four frozen prime-field vectors (`F_2`, `F_7`, `F_65521`
  and `F_4294967291`), establishing non-vacuity and exact agreement.

The theorems in `Kalyx.Proofs.PrimeField.Operations` prove these statements.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result Error
open KalyxGen.PrimeField
open Kalyx.Spec.Fields

namespace Kalyx.Statements.PrimeField

/-! ## Word-modulus bound and 0.2 specification correspondence -/

/-- Under a word modulus (`p < 2 ^ 32`), the product of any two canonical
residues `a < p` and `b < p` fits strictly below `2 ^ 64`, and in particular
`(p - 1) * (p - 1) < 2 ^ 64`, guaranteeing that the `u64` intermediate of
`PrimeField::mul` never overflows. -/
def WordModulusMulLt : Prop :=
  (forall p a b : Nat, WordModulus p -> a < p -> b < p -> a * b < 2 ^ 64) /\
  (forall p : Nat, WordModulus p -> (p - 1) * (p - 1) < 2 ^ 64)

/-- For every 0.2 specification prime field `F` and arbitrary residues
`a b : SpecPrimeResidue`, the domain-checked pure machine-word operations
agree identically with `Kalyx.Spec.Fields.PrimeField.field` across valid
canonical residues, `OutsideDomain` and `DivisionByZero`. -/
def WordOpsRefineSpec : Prop :=
  forall (F : SpecPrimeField) (a b : SpecPrimeResidue),
    checkedAdd F.modulus a.value b.value = Kalyx.Spec.Fields.PrimeField.field.add F a b /\
    checkedSub F.modulus a.value b.value = Kalyx.Spec.Fields.PrimeField.field.subtract F a b /\
    checkedMul F.modulus a.value b.value = Kalyx.Spec.Fields.PrimeField.field.multiply F a b /\
    checkedInv F.modulus a.value = Kalyx.Spec.Fields.PrimeField.field.inverse F a

/-! ## Accessors -/

/-- `PrimeField::modulus(&self)` succeeds for every `PrimeField` and returns
its exact `u32` modulus `self.p`, satisfying `WordModulus` and agreeing with
`(specFieldOf f hf).modulus` on valid fields. -/
def PrimeFieldModulusRefines : Prop :=
  (forall f : RustPrimeField,
    spec (coefficient.prime.PrimeField.modulus f) fun m =>
      m = f.p /\ m.val = f.p.val /\ WordModulus m.val) /\
  (forall (f : RustPrimeField) (hf : FieldValid f),
    spec (coefficient.prime.PrimeField.modulus f) fun m =>
      m.val = (specFieldOf f hf).modulus)

/-- `PrimeResidue::value(&self)` succeeds for every `PrimeResidue` and
returns its stored `u32` value `self.residue`, agreeing with `residueOf` and
with `PrimeField.model` on canonical residues of valid fields. -/
def PrimeResidueValueRefines : Prop :=
  (forall r : RustPrimeResidue,
    spec (coefficient.prime.PrimeResidue.value r) fun v =>
      v = r.residue /\ v.val = (residueOf r).value) /\
  (forall (f : RustPrimeField) (hf : FieldValid f) (r : RustPrimeResidue),
    RustResidueValid f r ->
    spec (coefficient.prime.PrimeResidue.value r) fun v =>
      (Kalyx.Spec.Fields.PrimeField.model (specFieldOf f hf)).canonical (residueOf r) /\
      (Kalyx.Spec.Fields.PrimeField.model (specFieldOf f hf)).interpret (residueOf r) =
        (v.val : ZMod f.p.val))

/-! ## Machine-word arithmetic kernels -/

/-- `PrimeField::add(self, a, b)`:
- for every nonzero modulus `0 < f.p`, succeeds for all `u32` operands and
  returns `wordAdd f.p a b`, a canonical residue denoting `a + b` in
  `ZMod f.p`;
- for `f.p = 0`, fails with `divisionByZero`;
- for every valid prime field `f`, refines `PrimeField.field.add` on
  canonical residues and corresponds to `OutsideDomain` when either operand
  is at or above `f.p`. -/
def PrimeFieldAddRefines : Prop :=
  (forall (f : RustPrimeField) (a b : U32),
    (0 < f.p.val ->
      spec (coefficient.prime.PrimeField.add f a b) fun r =>
        r.val = wordAdd f.p.val a.val b.val /\
        r.val < f.p.val /\
        (r.val : ZMod f.p.val) = (a.val : ZMod f.p.val) + (b.val : ZMod f.p.val)) /\
    (f.p.val = 0 ->
      coefficient.prime.PrimeField.add f a b = Result.fail Error.divisionByZero)) /\
  (forall (f : RustPrimeField) (hf : FieldValid f) (a b : U32),
    (ResidueValid f a -> ResidueValid f b ->
      spec (coefficient.prime.PrimeField.add f a b) fun r =>
        Kalyx.Spec.Fields.PrimeField.field.add (specFieldOf f hf)
          (residueOfU32 a) (residueOfU32 b) = .value (residueOfU32 r) /\
        (Kalyx.Spec.Fields.PrimeField.model (specFieldOf f hf)).canonical (residueOfU32 r)) /\
    ((Not (ResidueValid f a) \/ Not (ResidueValid f b)) ->
      Kalyx.Spec.Fields.PrimeField.field.add (specFieldOf f hf)
        (residueOfU32 a) (residueOfU32 b) = .fault .outsideDomain))

/-- `PrimeField::sub(self, a, b)`:
- for every nonzero modulus `0 < f.p` and `b <= a + f.p`, succeeds and
  returns `wordSub f.p a b`, a canonical residue denoting `a - b` in
  `ZMod f.p`;
- fails with `integerOverflow` when `a + f.p < b` and with `divisionByZero`
  otherwise when `f.p = 0`;
- for every valid prime field `f`, refines `PrimeField.field.subtract` on
  canonical residues and corresponds to `OutsideDomain` when either operand
  is at or above `f.p`. -/
def PrimeFieldSubRefines : Prop :=
  (forall (f : RustPrimeField) (a b : U32),
    (0 < f.p.val -> b.val <= a.val + f.p.val ->
      spec (coefficient.prime.PrimeField.sub f a b) fun r =>
        r.val = wordSub f.p.val a.val b.val /\
        r.val < f.p.val /\
        (r.val : ZMod f.p.val) = (a.val : ZMod f.p.val) - (b.val : ZMod f.p.val)) /\
    ((f.p.val = 0 \/ a.val + f.p.val < b.val) ->
      coefficient.prime.PrimeField.sub f a b =
        Result.fail (if a.val + f.p.val < b.val then Error.integerOverflow
          else Error.divisionByZero))) /\
  (forall (f : RustPrimeField) (hf : FieldValid f) (a b : U32),
    (ResidueValid f a -> ResidueValid f b ->
      spec (coefficient.prime.PrimeField.sub f a b) fun r =>
        Kalyx.Spec.Fields.PrimeField.field.subtract (specFieldOf f hf)
          (residueOfU32 a) (residueOfU32 b) = .value (residueOfU32 r) /\
        (Kalyx.Spec.Fields.PrimeField.model (specFieldOf f hf)).canonical (residueOfU32 r)) /\
    ((Not (ResidueValid f a) \/ Not (ResidueValid f b)) ->
      Kalyx.Spec.Fields.PrimeField.field.subtract (specFieldOf f hf)
        (residueOfU32 a) (residueOfU32 b) = .fault .outsideDomain))

/-- `PrimeField::mul(self, a, b)`:
- for every nonzero modulus `0 < f.p`, the widened product satisfies
  `a * b < 2 ^ 64` (no `u64` overflow), and `mul` succeeds for all `u32`
  operands and returns `wordMul f.p a b`, a canonical residue denoting
  `a * b` in `ZMod f.p`;
- for `f.p = 0`, fails with `divisionByZero`;
- for every valid prime field `f`, refines `PrimeField.field.multiply` on
  canonical residues and corresponds to `OutsideDomain` when either operand
  is at or above `f.p`. -/
def PrimeFieldMulRefines : Prop :=
  (forall (f : RustPrimeField) (a b : U32),
    (0 < f.p.val ->
      a.val * b.val < 2 ^ 64 /\
      spec (coefficient.prime.PrimeField.mul f a b) fun r =>
        r.val = wordMul f.p.val a.val b.val /\
        r.val < f.p.val /\
        (r.val : ZMod f.p.val) = (a.val : ZMod f.p.val) * (b.val : ZMod f.p.val)) /\
    (f.p.val = 0 ->
      coefficient.prime.PrimeField.mul f a b = Result.fail Error.divisionByZero)) /\
  (forall (f : RustPrimeField) (hf : FieldValid f) (a b : U32),
    (ResidueValid f a -> ResidueValid f b ->
      spec (coefficient.prime.PrimeField.mul f a b) fun r =>
        Kalyx.Spec.Fields.PrimeField.field.multiply (specFieldOf f hf)
          (residueOfU32 a) (residueOfU32 b) = .value (residueOfU32 r) /\
        (Kalyx.Spec.Fields.PrimeField.model (specFieldOf f hf)).canonical (residueOfU32 r)) /\
    ((Not (ResidueValid f a) \/ Not (ResidueValid f b)) ->
      Kalyx.Spec.Fields.PrimeField.field.multiply (specFieldOf f hf)
        (residueOfU32 a) (residueOfU32 b) = .fault .outsideDomain))

/-- `PrimeField::inverse(self, a)`:
- for every modulus `2 <= f.p`, succeeds for all `u32` operands and returns
  `wordInv f.p a`, a canonical residue denoting `a ^ (f.p - 2)` in
  `ZMod f.p`;
- for `f.p < 2`, fails with `integerOverflow` on `self.p - 2`;
- for every valid prime field `f`, refines `PrimeField.field.inverse` on
  every nonzero canonical residue `0 < a < f.p` (with `a * r = 1` in
  `ZMod f.p`), while zero maps to `DivisionByZero` and any operand at or
  above `f.p` maps to `OutsideDomain`. -/
def PrimeFieldInverseRefines : Prop :=
  (forall (f : RustPrimeField) (a : U32),
    (2 <= f.p.val ->
      spec (coefficient.prime.PrimeField.inverse f a) fun r =>
        r.val = wordInv f.p.val a.val /\
        r.val < f.p.val /\
        (r.val : ZMod f.p.val) = (a.val : ZMod f.p.val) ^ (f.p.val - 2)) /\
    (f.p.val < 2 ->
      coefficient.prime.PrimeField.inverse f a = Result.fail Error.integerOverflow)) /\
  (forall (f : RustPrimeField) (hf : FieldValid f) (a : U32),
    (ResidueValid f a -> Not (a.val = 0) ->
      spec (coefficient.prime.PrimeField.inverse f a) fun r =>
        Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f hf)
          (residueOfU32 a) = .value (residueOfU32 r) /\
        (Kalyx.Spec.Fields.PrimeField.model (specFieldOf f hf)).canonical (residueOfU32 r) /\
        (a.val : ZMod f.p.val) * (r.val : ZMod f.p.val) = 1) /\
    (a.val = 0 ->
      Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f hf)
        (residueOfU32 a) = .fault .divisionByZero) /\
    (Not (ResidueValid f a) ->
      Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f hf)
        (residueOfU32 a) = .fault .outsideDomain))

/-! ## Concrete witnesses for the four frozen prime-field vectors -/

/-- Concrete witnesses on the extracted Rust functions and the 0.2
specification for the four frozen prime-field vectors, confirming
non-vacuity of `FieldValid` and exact agreement across boundary primes:
1. `F_2` (`p = 2`, `p - 2 = 0`): zero-iteration binary powering, arithmetic
   and `DivisionByZero`/`OutsideDomain` domain outcomes;
2. `F_7` (`p = 7`): `3^-1 = 5`, `3 * 5 = 1`, `5 + 4 = 2`, `2 - 5 = 4` and
   domain errors on `0` and `7`;
3. `F_65521` (`p = 65521`, largest 16-bit prime): boundary arithmetic,
   `3^-1 = 43681` and domain errors on `0` and `65521`;
4. `F_4294967291` (`p = 4294967291`, largest 32-bit prime): `u64` product
   bound `(p - 1) * (p - 1) < 2 ^ 64`, `u64`-widened sum/difference/product,
   `3^-1 = 1431655764` and domain errors on `0` and `4294967291`. -/
def FrozenVectorWitnesses : Prop :=
  -- Vector 1: F_2 (p = 2, p - 2 = 0)
  (let f2 : RustPrimeField := { p := 2#u32 }
   exists hf2 : FieldValid f2,
     spec (coefficient.prime.PrimeField.modulus f2) (fun m => m = 2#u32) /\
     spec (coefficient.prime.PrimeResidue.value { residue := 1#u32 }) (fun v => v = 1#u32) /\
     spec (coefficient.prime.PrimeField.add f2 1#u32 1#u32) (fun r => r = 0#u32) /\
     spec (coefficient.prime.PrimeField.sub f2 0#u32 1#u32) (fun r => r = 1#u32) /\
     spec (coefficient.prime.PrimeField.mul f2 1#u32 1#u32) (fun r => r = 1#u32) /\
     spec (coefficient.prime.PrimeField.inverse f2 1#u32) (fun r => r = 1#u32) /\
     Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f2 hf2) { value := 0 } =
       .fault .divisionByZero /\
     Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f2 hf2) { value := 2 } =
       .fault .outsideDomain) /\
  -- Vector 2: F_7 (p = 7, 3^-1 = 5)
  (let f7 : RustPrimeField := { p := 7#u32 }
   exists hf7 : FieldValid f7,
     spec (coefficient.prime.PrimeField.modulus f7) (fun m => m = 7#u32) /\
     spec (coefficient.prime.PrimeResidue.value { residue := 3#u32 }) (fun v => v = 3#u32) /\
     spec (coefficient.prime.PrimeField.add f7 5#u32 4#u32) (fun r => r = 2#u32) /\
     spec (coefficient.prime.PrimeField.sub f7 2#u32 5#u32) (fun r => r = 4#u32) /\
     spec (coefficient.prime.PrimeField.mul f7 3#u32 5#u32) (fun r => r = 1#u32) /\
     spec (coefficient.prime.PrimeField.inverse f7 3#u32) (fun r => r = 5#u32) /\
     Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f7 hf7) { value := 0 } =
       .fault .divisionByZero /\
     Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f7 hf7) { value := 7 } =
       .fault .outsideDomain) /\
  -- Vector 3: F_65521 (p = 65521, largest 16-bit prime)
  (let f65521 : RustPrimeField := { p := 65521#u32 }
   exists hf65521 : FieldValid f65521,
     spec (coefficient.prime.PrimeField.modulus f65521) (fun m => m = 65521#u32) /\
     spec (coefficient.prime.PrimeResidue.value { residue := 65520#u32 }) (fun v => v = 65520#u32) /\
     spec (coefficient.prime.PrimeField.add f65521 65520#u32 65520#u32) (fun r => r = 65519#u32) /\
     spec (coefficient.prime.PrimeField.sub f65521 0#u32 1#u32) (fun r => r = 65520#u32) /\
     spec (coefficient.prime.PrimeField.mul f65521 65520#u32 65520#u32) (fun r => r = 1#u32) /\
     spec (coefficient.prime.PrimeField.inverse f65521 3#u32) (fun r => r = 43681#u32) /\
     Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f65521 hf65521) { value := 0 } =
       .fault .divisionByZero /\
     Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf f65521 hf65521) { value := 65521 } =
       .fault .outsideDomain) /\
  -- Vector 4: F_4294967291 (p = 4294967291, largest 32-bit prime and u64 product bound)
  (let fMax : RustPrimeField := { p := 4294967291#u32 }
   exists hfMax : FieldValid fMax,
     (4294967291 - 1) * (4294967291 - 1) < 2 ^ 64 /\
     spec (coefficient.prime.PrimeField.modulus fMax) (fun m => m = 4294967291#u32) /\
     spec (coefficient.prime.PrimeResidue.value { residue := 4294967290#u32 })
       (fun v => v = 4294967290#u32) /\
     spec (coefficient.prime.PrimeField.add fMax 4294967290#u32 4294967290#u32)
       (fun r => r = 4294967289#u32) /\
     spec (coefficient.prime.PrimeField.sub fMax 0#u32 4294967290#u32)
       (fun r => r = 1#u32) /\
     spec (coefficient.prime.PrimeField.mul fMax 4294967290#u32 4294967290#u32)
       (fun r => r = 1#u32) /\
     spec (coefficient.prime.PrimeField.inverse fMax 3#u32)
       (fun r => r = 1431655764#u32) /\
     Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf fMax hfMax) { value := 0 } =
       .fault .divisionByZero /\
     Kalyx.Spec.Fields.PrimeField.field.inverse (specFieldOf fMax hfMax) { value := 4294967291 } =
       .fault .outsideDomain)

end Kalyx.Statements.PrimeField
