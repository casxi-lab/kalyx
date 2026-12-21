module

public import Kalyx.Statements.PrimeField.Operations
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Util.CountHeartbeats

/-!
# Prime fields: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.PrimeField.Operations`, whose type is exactly that
statement.

- `wordModulusMulLt` proves the 64-bit product bound for residues below a word
  modulus `p < 2 ^ 32`.
- `wordOpsRefineSpec` proves that the domain-checked pure machine-word
  operations (`checkedAdd`, `checkedSub`, `checkedMul`, `checkedInv`) agree
  identically with `Kalyx.Spec.Fields.PrimeField.field`, using the algebraic
  characterization of `binaryPowMod` and Fermat's little theorem in `ZMod p`.
- `primeFieldModulusRefines`, `primeResidueValueRefines`,
  `primeFieldAddRefines`, `primeFieldSubRefines`, `primeFieldMulRefines` and
  `primeFieldInverseRefines` prove that all six extracted functions of
  `KalyxGen.PrimeField` refine the pure kernels and
  `Kalyx.Spec.Fields.PrimeField.field` across valid residues, `OutsideDomain`,
  `DivisionByZero` and arithmetic failure paths.
- `frozenVectorWitnesses` instantiates the extracted functions and domain
  outcomes on the four frozen prime-field vectors (`F_2`, `F_7`, `F_65521` and
  `F_4294967291`), with Lucas primality certificates for `65521` and
  `4294967291`.
-/

namespace Kalyx.Proofs.PrimeField.Operations

open Aeneas Aeneas.Std Aeneas.Std.WP Result Error
open KalyxGen.PrimeField
open Kalyx.Spec.Fields
open Kalyx.Statements.PrimeField

/-! ## Scalar and Result helpers -/

private theorem u32_val_lt (x : U32) : x.val < 2 ^ 32 := by
  have h := x.hBounds
  simp [UScalarTy.numBits] at h
  exact h

private theorem fromU64U32_val (x : U32) :
    (core.convert.num.FromU64U32.from x).val = x.val := by
  have hx := u32_val_lt x
  simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth,
    UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

private theorem castU32_val (x : U64) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  simpa [UScalarTy.numBits] using Nat.mod_eq_of_lt hx

private theorem u64_add_val_spec (x y : U64) (h : x.val + y.val <= UScalar.max .U64) :
    spec (x + y) fun z => z.val = x.val + y.val :=
  WP.spec_mono (UScalar.add_bv_spec h) fun _ hz => hz.1

private theorem u64_mul_val_spec (x y : U64) (h : x.val * y.val <= UScalar.max .U64) :
    spec (x * y) fun z => z.val = x.val * y.val :=
  WP.spec_mono (UScalar.mul_bv_spec h) fun _ hz => hz.1

private theorem uscalar_sub_val_spec {ty : UScalarTy} (x y : UScalar ty) (h : y.val <= x.val) :
    spec (x - y) fun z => z.val = x.val - y.val :=
  WP.spec_mono (UScalar.sub_bv_spec h) fun _ hz => hz.1

private theorem uscalar_sub_fail {ty : UScalarTy} (x y : UScalar ty) (h : x.val < y.val) :
    x - y = Result.fail Error.integerOverflow := by
  change UScalar.sub x y = Result.fail Error.integerOverflow
  simp [UScalar.sub, h]

private theorem u64_rem_fail (x y : U64) (h : y.val = 0) :
    x % y = Result.fail Error.divisionByZero := by
  change UScalar.rem x y = Result.fail Error.divisionByZero
  simp [UScalar.rem, h]

private theorem result_eq_ok_of_spec {T : Type} {r : Result T} {P : T -> Prop}
    (h : spec r P) : exists v, r = ok v /\ P v := by
  cases r using Result.cases with
  | ret v => exact Exists.intro v (And.intro rfl (by simpa using h))
  | vis _ _ => simp at h
  | div => simp at h

private theorem u32_and_one_val (n : U32) : (n &&& 1#u32).val = n.val % 2 := by
  simp only [HAnd.hAnd, UScalar.and, UScalar.val]
  exact Nat.and_one_is_mod n.val

private theorem u32_shr_one_spec (n : U32) :
    spec (n >>> 1#i32) fun z => z.val = n.val / 2 := by
  refine WP.spec_mono (UScalar.ShiftRight_IScalar_spec n 1#i32 (by decide) (by decide)) ?_
  intro z hz
  rw [hz.1]
  change n.val >>> 1 = n.val / 2
  rw [Nat.shiftRight_eq_div_pow]

private theorem u32_bne_zero_iff (n : U32) :
    (n != 0#u32) = true <-> Not (n.val = 0) := by
  constructor
  . intro h h0
    have heq : n = 0#u32 := UScalar.eq_of_val_eq h0
    simp [heq] at h
  . intro hne
    by_cases h : n = 0#u32
    . exact absurd (congrArg UScalar.val h) hne
    . simp [bne, h]

private theorem u32_mul_lt_u64 (a b : U32) : a.val * b.val < 2 ^ 64 := by
  have ha := u32_val_lt a
  have hb := u32_val_lt b
  have hmul : a.val * b.val < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  simpa using hmul

private theorem u32_mul_le_u64_max (a b : U32) : a.val * b.val <= UScalar.max .U64 := by
  have h := u32_mul_lt_u64 a b
  rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  omega

private theorem u32_add_le_u64_max (a b : U32) : a.val + b.val <= UScalar.max .U64 := by
  have ha := u32_val_lt a
  have hb := u32_val_lt b
  rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  omega

/-! ## Algebraic characterization of `binaryPowMod` and `wordInv` -/

private theorem binaryPowMod_spec (p : Nat) (hp : 0 < p) :
    forall (exp base acc : Nat), acc < p ->
      binaryPowMod p base exp acc < p /\
      binaryPowMod p base exp acc = (acc * base ^ exp) % p := by
  intro exp
  induction exp using Nat.strong_induction_on with
  | h exp ih =>
    intro base acc hacc
    unfold binaryPowMod
    by_cases hexp : exp = 0
    . simp only [hexp, ite_true]
      refine And.intro hacc ?_
      simp [Nat.mod_eq_of_lt hacc]
    . simp only [hexp, ite_false]
      set acc1 : Nat := if exp % 2 = 1 then (acc * base) % p else acc
      set exp1 : Nat := exp / 2
      have hacc1_lt : acc1 < p := by
        dsimp only [acc1]
        split_ifs
        . exact Nat.mod_lt _ hp
        . exact hacc
      have hacc1_mod : acc1 % p = (acc * base ^ (exp % 2)) % p := by
        dsimp only [acc1]
        split_ifs with hbit
        . rw [hbit, pow_one, Nat.mod_mod]
        . have hbit0 : exp % 2 = 0 := by omega
          rw [hbit0, pow_zero, Nat.mul_one]
      by_cases hexp1 : exp1 = 0
      . simp only [hexp1, ite_true]
        have hexp_eq : exp = 1 := by omega
        refine And.intro hacc1_lt ?_
        have h1 : acc1 = (acc * base) % p := by
          dsimp only [acc1]
          simp [hexp_eq]
        rw [h1, hexp_eq, pow_one]
      . simp only [hexp1, ite_false]
        have hexp1_lt : exp1 < exp := Nat.div_lt_self (Nat.pos_of_ne_zero hexp) (by decide)
        have hrec := ih exp1 hexp1_lt ((base * base) % p) acc1 hacc1_lt
        refine And.intro hrec.1 ?_
        rw [hrec.2]
        have hpow_sq : (((base * base) % p) ^ exp1) % p = (base ^ (2 * exp1)) % p := by
          rw [<- Nat.pow_mod, <- Nat.pow_two, <- Nat.pow_mul]
        have hdecomp : exp % 2 + 2 * exp1 = exp := by omega
        calc
          (acc1 * ((base * base) % p) ^ exp1) % p
            = ((acc1 % p) * ((((base * base) % p) ^ exp1) % p)) % p := Nat.mul_mod _ _ _
          _ = (((acc * base ^ (exp % 2)) % p) * ((base ^ (2 * exp1)) % p)) % p := by
              rw [hacc1_mod, hpow_sq]
          _ = ((acc * base ^ (exp % 2)) * base ^ (2 * exp1)) % p := (Nat.mul_mod _ _ _).symm
          _ = (acc * (base ^ (exp % 2) * base ^ (2 * exp1))) % p := by rw [Nat.mul_assoc]
          _ = (acc * base ^ (exp % 2 + 2 * exp1)) % p := by rw [<- Nat.pow_add]
          _ = (acc * base ^ exp) % p := by rw [hdecomp]

private theorem wordInv_spec {p : Nat} (hp : 2 <= p) (a : Nat) :
    wordInv p a < p /\ wordInv p a = (a ^ (p - 2)) % p := by
  have h := binaryPowMod_spec p (by omega) (p - 2) a 1 (by omega)
  simpa [wordInv] using h

/-! ## Lucas primality certificate helpers -/

private def fastPowMod (p base exp acc : Nat) : Nat -> Nat
  | 0 => acc % p
  | fuel + 1 =>
    if exp = 0 then acc % p
    else
      let acc1 := if exp % 2 = 1 then (acc * base) % p else acc
      fastPowMod p ((base * base) % p) (exp / 2) acc1 fuel

private theorem fastPowMod_lt (p : Nat) (hp : 0 < p) :
    forall (fuel base exp acc : Nat), fastPowMod p base exp acc fuel < p
  | 0, _, _, _ => Nat.mod_lt _ hp
  | fuel + 1, base, exp, acc => by
    unfold fastPowMod
    by_cases hexp : exp = 0
    . simp only [hexp, ite_true]
      exact Nat.mod_lt _ hp
    . simp only [hexp, ite_false]
      exact fastPowMod_lt p hp fuel ((base * base) % p) (exp / 2) _

private theorem fastPowMod_eq_pow_mod (p : Nat) (hp : 0 < p) :
    forall (fuel base exp acc : Nat), exp < 2 ^ fuel ->
      fastPowMod p base exp acc fuel = (acc * base ^ exp) % p
  | 0, base, exp, acc, hfuel => by
    have hexp : exp = 0 := by simp at hfuel; omega
    simp [fastPowMod, hexp]
  | fuel + 1, base, exp, acc, hfuel => by
    unfold fastPowMod
    by_cases hexp : exp = 0
    . simp [hexp]
    . simp only [hexp, ite_false]
      have hdiv : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hfuel
        omega
      set acc1 : Nat := if exp % 2 = 1 then (acc * base) % p else acc
      have hacc1_mod : acc1 % p = (acc * base ^ (exp % 2)) % p := by
        dsimp only [acc1]
        split_ifs with hbit
        . rw [hbit, pow_one, Nat.mod_mod]
        . have hbit0 : exp % 2 = 0 := by omega
          rw [hbit0, pow_zero, Nat.mul_one]
      have ih := fastPowMod_eq_pow_mod p hp fuel ((base * base) % p) (exp / 2) acc1 hdiv
      have hsq : (((base * base) % p) ^ (exp / 2)) % p = (base ^ (2 * (exp / 2))) % p := by
        rw [<- Nat.pow_mod, <- Nat.pow_two, <- Nat.pow_mul]
      have hdecomp : exp % 2 + 2 * (exp / 2) = exp := by omega
      rw [ih]
      calc
        (acc1 * ((base * base) % p) ^ (exp / 2)) % p
          = ((acc1 % p) * ((((base * base) % p) ^ (exp / 2)) % p)) % p := Nat.mul_mod _ _ _
        _ = (((acc * base ^ (exp % 2)) % p) * ((base ^ (2 * (exp / 2))) % p)) % p := by
            rw [hacc1_mod, hsq]
        _ = ((acc * base ^ (exp % 2)) * base ^ (2 * (exp / 2))) % p := (Nat.mul_mod _ _ _).symm
        _ = (acc * (base ^ (exp % 2) * base ^ (2 * (exp / 2)))) % p := by rw [Nat.mul_assoc]
        _ = (acc * base ^ (exp % 2 + 2 * (exp / 2))) % p := by rw [<- Nat.pow_add]
        _ = (acc * base ^ exp) % p := by rw [hdecomp]

private theorem zmod_pow_eq_fastPowMod {p : Nat} (hp : 0 < p) (base exp fuel : Nat)
    (hfuel : exp < 2 ^ fuel) :
    ((base : ZMod p) ^ exp) = ((fastPowMod p base exp 1 fuel : Nat) : ZMod p) := by
  rw [fastPowMod_eq_pow_mod p hp fuel base exp 1 hfuel, Nat.one_mul, ZMod.natCast_mod, Nat.cast_pow]

private theorem zmod_pow_eq_one_of_fastPowMod {p : Nat} (hp : 1 < p) (base exp fuel : Nat)
    (hfuel : exp < 2 ^ fuel) (h : fastPowMod p base exp 1 fuel = 1) :
    (base : ZMod p) ^ exp = 1 := by
  rw [zmod_pow_eq_fastPowMod (by omega) base exp fuel hfuel, h, Nat.cast_one]

private theorem zmod_pow_ne_one_of_fastPowMod {p : Nat} (hp : 1 < p) (base exp fuel : Nat)
    (hfuel : exp < 2 ^ fuel) (h : Not (fastPowMod p base exp 1 fuel = 1)) :
    Not ((base : ZMod p) ^ exp = 1) := by
  intro heq
  have : NeZero p := NeZero.mk (by omega)
  have : Fact (1 < p) := Fact.mk hp
  rw [zmod_pow_eq_fastPowMod (by omega) base exp fuel hfuel] at heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (fastPowMod_lt p (by omega) fuel base exp 1), ZMod.val_one] at hval
  exact h hval

private theorem prime_dvd_mul_eq {q a b : Nat} (hq : q.Prime) (ha : a.Prime)
    (hdvd : Dvd.dvd q (a * b)) : q = a \/ Dvd.dvd q b := by
  rcases hq.dvd_mul.mp hdvd with hqa | hqb
  . exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq ha).mp hqa)
  . exact Or.inr hqb

private theorem prime_65521 : Nat.Prime 65521 := by
  apply lucas_primality 65521 (17 : ZMod 65521)
  . exact zmod_pow_eq_one_of_fastPowMod (by decide) 17 65520 16 (by decide) (by decide)
  . intro q hq hdvd
    change Dvd.dvd q 65520 at hdvd
    have hfac : 65520 = 2 * (2 * (2 * (2 * (3 * (3 * (5 * (7 * 13))))))) := by decide
    rw [hfac] at hdvd
    have hp2 : Nat.Prime 2 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have hp5 : Nat.Prime 5 := by norm_num
    have hp7 : Nat.Prime 7 := by norm_num
    have hp13 : Nat.Prime 13 := by norm_num
    rcases prime_dvd_mul_eq hq hp2 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 2) 16 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp2 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 2) 16 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp2 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 2) 16 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp2 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 2) 16 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp3 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 3) 16 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp3 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 3) 16 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp5 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 5) 16 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp7 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 7) 16 (by decide) (by decide)
    have hq13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq hp13).mp hdvd
    subst hq13
    exact zmod_pow_ne_one_of_fastPowMod (by decide) 17 (65520 / 13) 16 (by decide) (by decide)

private theorem prime_22605091 : Nat.Prime 22605091 := by
  apply lucas_primality 22605091 (11 : ZMod 22605091)
  . exact zmod_pow_eq_one_of_fastPowMod (by decide) 11 22605090 25 (by decide) (by decide)
  . intro q hq hdvd
    change Dvd.dvd q 22605090 at hdvd
    have hfac : 22605090 = 2 * (3 * (5 * (23 * (181 * 181)))) := by decide
    rw [hfac] at hdvd
    have hp2 : Nat.Prime 2 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have hp5 : Nat.Prime 5 := by norm_num
    have hp23 : Nat.Prime 23 := by norm_num
    have hp181 : Nat.Prime 181 := by norm_num
    rcases prime_dvd_mul_eq hq hp2 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 11 (22605090 / 2) 25 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp3 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 11 (22605090 / 3) 25 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp5 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 11 (22605090 / 5) 25 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp23 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 11 (22605090 / 23) 25 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp181 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 11 (22605090 / 181) 25 (by decide) (by decide)
    have hq181 : q = 181 := (Nat.prime_dvd_prime_iff_eq hq hp181).mp hdvd
    subst hq181
    exact zmod_pow_ne_one_of_fastPowMod (by decide) 11 (22605090 / 181) 25 (by decide) (by decide)

private theorem prime_4294967291 : Nat.Prime 4294967291 := by
  apply lucas_primality 4294967291 (2 : ZMod 4294967291)
  . exact zmod_pow_eq_one_of_fastPowMod (by decide) 2 4294967290 32 (by decide) (by decide)
  . intro q hq hdvd
    change Dvd.dvd q 4294967290 at hdvd
    have hfac : 4294967290 = 2 * (5 * (19 * 22605091)) := by decide
    rw [hfac] at hdvd
    have hp2 : Nat.Prime 2 := by norm_num
    have hp5 : Nat.Prime 5 := by norm_num
    have hp19 : Nat.Prime 19 := by norm_num
    rcases prime_dvd_mul_eq hq hp2 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 2 (4294967290 / 2) 32 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp5 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 2 (4294967290 / 5) 32 (by decide) (by decide)
    rcases prime_dvd_mul_eq hq hp19 hdvd with rfl | hdvd
    . exact zmod_pow_ne_one_of_fastPowMod (by decide) 2 (4294967290 / 19) 32 (by decide) (by decide)
    have hqBig : q = 22605091 := (Nat.prime_dvd_prime_iff_eq hq prime_22605091).mp hdvd
    subst hqBig
    exact zmod_pow_ne_one_of_fastPowMod (by decide) 2 (4294967290 / 22605091) 32 (by decide) (by decide)

/-! ## Registered refinement theorems -/

/-- Proves `WordModulusMulLt`. -/
public theorem wordModulusMulLt : WordModulusMulLt := by
  constructor
  . intro p a b hp ha hb
    unfold WordModulus at hp
    have ha' : a < 2 ^ 32 := Nat.lt_trans ha hp
    have hb' : b < 2 ^ 32 := Nat.lt_trans hb hp
    have hmul : a * b < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha' hb'
    simpa using hmul
  . intro p hp
    unfold WordModulus at hp
    have hp1 : p - 1 < 2 ^ 32 := by omega
    have hmul : (p - 1) * (p - 1) < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hp1 hp1
    simpa using hmul

/-- Proves `WordOpsRefineSpec`. -/
public theorem wordOpsRefineSpec : WordOpsRefineSpec := by
  intro F a b
  have hp : F.modulus.Prime := F.prime
  have : Fact F.modulus.Prime := Fact.mk hp
  have hp2 : 2 <= F.modulus := hp.two_le
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . -- checkedAdd
    unfold checkedAdd Kalyx.Spec.Fields.PrimeField.field Kalyx.Spec.Fields.PrimeField.binary
      Kalyx.Spec.Fields.PrimeField.requireResidue Kalyx.Spec.Fields.PrimeField.toZMod
      Kalyx.Spec.Fields.PrimeField.ofZMod
    by_cases ha : a.value < F.modulus
    . by_cases hb : b.value < F.modulus
      . simp only [ha, hb, ite_true, Outcome.map, Outcome.value.injEq,
          Kalyx.Spec.Fields.PrimeResidue.mk.injEq, wordAdd]
        rw [<- Nat.cast_add, ZMod.val_natCast]
      . simp [ha, hb]
    . simp [ha]
  . -- checkedSub
    unfold checkedSub Kalyx.Spec.Fields.PrimeField.field Kalyx.Spec.Fields.PrimeField.binary
      Kalyx.Spec.Fields.PrimeField.requireResidue Kalyx.Spec.Fields.PrimeField.toZMod
      Kalyx.Spec.Fields.PrimeField.ofZMod
    by_cases ha : a.value < F.modulus
    . by_cases hb : b.value < F.modulus
      . simp only [ha, hb, ite_true, Outcome.map, Outcome.value.injEq,
          Kalyx.Spec.Fields.PrimeResidue.mk.injEq, wordSub]
        have hle : b.value <= a.value + F.modulus := by omega
        have hcast : ((a.value + F.modulus - b.value : Nat) : ZMod F.modulus) =
            (a.value : ZMod F.modulus) - (b.value : ZMod F.modulus) := by
          rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [<- hcast, ZMod.val_natCast]
      . simp [ha, hb]
    . simp [ha]
  . -- checkedMul
    unfold checkedMul Kalyx.Spec.Fields.PrimeField.field Kalyx.Spec.Fields.PrimeField.binary
      Kalyx.Spec.Fields.PrimeField.requireResidue Kalyx.Spec.Fields.PrimeField.toZMod
      Kalyx.Spec.Fields.PrimeField.ofZMod
    by_cases ha : a.value < F.modulus
    . by_cases hb : b.value < F.modulus
      . simp only [ha, hb, ite_true, Outcome.map, Outcome.value.injEq,
          Kalyx.Spec.Fields.PrimeResidue.mk.injEq, wordMul]
        rw [<- Nat.cast_mul, ZMod.val_natCast]
      . simp [ha, hb]
    . simp [ha]
  . -- checkedInv
    unfold checkedInv Kalyx.Spec.Fields.PrimeField.field Kalyx.Spec.Fields.PrimeField.unary
      Kalyx.Spec.Fields.PrimeField.requireResidue Kalyx.Spec.Fields.PrimeField.toZMod
      Kalyx.Spec.Fields.PrimeField.ofZMod primeInverseOp primeInverse FieldError.lift
    by_cases ha : a.value < F.modulus
    . by_cases ha0 : a.value = 0
      . simp [ha0, Outcome.map]
      . have hz_ne : Not ((a.value : ZMod F.modulus) = 0) := by
          intro hz
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt ha, ZMod.val_zero] at hval
          exact ha0 hval
        simp only [ha, ha0, hz_ne, ite_true, ite_false, Outcome.map, Outcome.value.injEq,
          Kalyx.Spec.Fields.PrimeResidue.mk.injEq]
        have hflt : (a.value : ZMod F.modulus) ^ (F.modulus - 1) = 1 :=
          ZMod.pow_card_sub_one_eq_one hz_ne
        have hsub : F.modulus - 1 = (F.modulus - 2) + 1 := by omega
        have hmul1 : (a.value : ZMod F.modulus) ^ (F.modulus - 2) * (a.value : ZMod F.modulus) = 1 := by
          rw [<- pow_succ, <- hsub, hflt]
        have hinv_eq : Inv.inv (a.value : ZMod F.modulus) = (a.value : ZMod F.modulus) ^ (F.modulus - 2) :=
          (eq_inv_of_mul_eq_one_left hmul1).symm
        rw [hinv_eq, <- Nat.cast_pow, ZMod.val_natCast]
        exact (wordInv_spec hp2 a.value).2
    . simp [ha]

/-- Proves `PrimeFieldModulusRefines`. -/
public theorem primeFieldModulusRefines : PrimeFieldModulusRefines := by
  constructor
  . intro f
    unfold coefficient.prime.PrimeField.modulus
    simp only [spec_ok]
    exact And.intro trivial (And.intro trivial (u32_val_lt f.p))
  . intro f hf
    unfold coefficient.prime.PrimeField.modulus
    simp [spec_ok, specFieldOf]

/-- Proves `PrimeResidueValueRefines`. -/
public theorem primeResidueValueRefines : PrimeResidueValueRefines := by
  constructor
  . intro r
    unfold coefficient.prime.PrimeResidue.value
    simp [spec_ok, residueOf]
  . intro f hf r hr
    unfold coefficient.prime.PrimeResidue.value
    simp only [spec_ok, Kalyx.Spec.Fields.PrimeField.model, specFieldOf, residueOf,
      Kalyx.Spec.Fields.PrimeField.toZMod]
    exact And.intro hr trivial

/-- Proves `PrimeFieldAddRefines`. -/
public theorem primeFieldAddRefines : PrimeFieldAddRefines := by
  have hpart1 : forall (f : RustPrimeField) (a b : U32),
      (0 < f.p.val ->
        spec (coefficient.prime.PrimeField.add f a b) fun r =>
          r.val = wordAdd f.p.val a.val b.val /\
          r.val < f.p.val /\
          (r.val : ZMod f.p.val) = (a.val : ZMod f.p.val) + (b.val : ZMod f.p.val)) /\
      (f.p.val = 0 ->
        coefficient.prime.PrimeField.add f a b = Result.fail Error.divisionByZero) := by
    intro f a b
    constructor
    . intro hp
      unfold coefficient.prime.PrimeField.add
      simp only [lift, bind_ok]
      set i : U64 := core.convert.num.FromU64U32.from a
      set i1 : U64 := core.convert.num.FromU64U32.from b
      set i3 : U64 := core.convert.num.FromU64U32.from f.p
      have hi : i.val = a.val := fromU64U32_val a
      have hi1 : i1.val = b.val := fromU64U32_val b
      have hi3 : i3.val = f.p.val := fromU64U32_val f.p
      have hadd_le : i.val + i1.val <= UScalar.max .U64 := by
        rw [hi, hi1]
        exact u32_add_le_u64_max a b
      apply WP.spec_bind (u64_add_val_spec i i1 hadd_le)
      intro i2 hi2
      apply WP.spec_bind (UScalar.rem_spec i2 (by rw [hi3]; omega))
      intro i4 hi4
      simp only [spec_ok]
      have hi4_eq : i4.val = (a.val + b.val) % f.p.val := by
        rw [hi4, hi2, hi, hi1, hi3]
      have hi4_lt_p : i4.val < f.p.val := by
        rw [hi4_eq]
        exact Nat.mod_lt _ hp
      have hcast : (UScalar.cast .U32 i4).val = i4.val :=
        castU32_val i4 (Nat.lt_trans hi4_lt_p (u32_val_lt f.p))
      refine And.intro ?_ (And.intro ?_ ?_)
      . rw [hcast, hi4_eq]; rfl
      . rw [hcast]; exact hi4_lt_p
      . rw [hcast, hi4_eq, ZMod.natCast_mod, Nat.cast_add]
    . intro hp0
      unfold coefficient.prime.PrimeField.add
      simp only [lift, bind_ok]
      set i : U64 := core.convert.num.FromU64U32.from a
      set i1 : U64 := core.convert.num.FromU64U32.from b
      set i3 : U64 := core.convert.num.FromU64U32.from f.p
      have hi : i.val = a.val := fromU64U32_val a
      have hi1 : i1.val = b.val := fromU64U32_val b
      have hi3 : i3.val = f.p.val := fromU64U32_val f.p
      have hadd_le : i.val + i1.val <= UScalar.max .U64 := by
        rw [hi, hi1]
        exact u32_add_le_u64_max a b
      cases result_eq_ok_of_spec (u64_add_val_spec i i1 hadd_le) with
      | intro i2 hi2_all =>
        rw [hi2_all.1]
        simp only [bind_ok]
        rw [u64_rem_fail i2 i3 (by rw [hi3, hp0])]
        simp
  refine And.intro hpart1 ?_
  intro f hf a b
  have hspec := (wordOpsRefineSpec (specFieldOf f hf) (residueOfU32 a) (residueOfU32 b)).1
  constructor
  . intro ha hb
    refine WP.spec_mono ((hpart1 f a b).1 hf.pos) ?_
    intro r hr
    refine And.intro ?_ hr.2.1
    rw [<- hspec]
    simp only [checkedAdd, specFieldOf, residueOfU32]
    have ha' : a.val < f.p.val := ha
    have hb' : b.val < f.p.val := hb
    simp [ha', hb', hr.1]
  . intro hout
    rw [<- hspec]
    simp only [checkedAdd, specFieldOf, residueOfU32]
    rcases hout with ha | hb
    . have ha' : Not (a.val < f.p.val) := ha
      simp [ha']
    . have hb' : Not (b.val < f.p.val) := hb
      split_ifs <;> simp [hb']

/-- Proves `PrimeFieldSubRefines`. -/
public theorem primeFieldSubRefines : PrimeFieldSubRefines := by
  have hpart1 : forall (f : RustPrimeField) (a b : U32),
      (0 < f.p.val -> b.val <= a.val + f.p.val ->
        spec (coefficient.prime.PrimeField.sub f a b) fun r =>
          r.val = wordSub f.p.val a.val b.val /\
          r.val < f.p.val /\
          (r.val : ZMod f.p.val) = (a.val : ZMod f.p.val) - (b.val : ZMod f.p.val)) /\
      ((f.p.val = 0 \/ a.val + f.p.val < b.val) ->
        coefficient.prime.PrimeField.sub f a b =
          Result.fail (if a.val + f.p.val < b.val then Error.integerOverflow
            else Error.divisionByZero)) := by
    intro f a b
    constructor
    . intro hp hle
      unfold coefficient.prime.PrimeField.sub
      simp only [lift, bind_ok]
      set i : U64 := core.convert.num.FromU64U32.from a
      set i1 : U64 := core.convert.num.FromU64U32.from f.p
      set i3 : U64 := core.convert.num.FromU64U32.from b
      have hi : i.val = a.val := fromU64U32_val a
      have hi1 : i1.val = f.p.val := fromU64U32_val f.p
      have hi3 : i3.val = b.val := fromU64U32_val b
      have hadd_le : i.val + i1.val <= UScalar.max .U64 := by
        rw [hi, hi1]
        exact u32_add_le_u64_max a f.p
      apply WP.spec_bind (u64_add_val_spec i i1 hadd_le)
      intro i2 hi2
      have hsub_le : i3.val <= i2.val := by rw [hi2, hi, hi1, hi3]; exact hle
      apply WP.spec_bind (uscalar_sub_val_spec i2 i3 hsub_le)
      intro i4 hi4
      apply WP.spec_bind (UScalar.rem_spec i4 (by rw [hi1]; omega))
      intro i6 hi6
      simp only [spec_ok]
      have hi6_eq : i6.val = (a.val + f.p.val - b.val) % f.p.val := by
        rw [hi6, hi4, hi2, hi, hi1, hi3]
      have hi6_lt_p : i6.val < f.p.val := by
        rw [hi6_eq]
        exact Nat.mod_lt _ hp
      have hcast : (UScalar.cast .U32 i6).val = i6.val :=
        castU32_val i6 (Nat.lt_trans hi6_lt_p (u32_val_lt f.p))
      refine And.intro ?_ (And.intro ?_ ?_)
      . rw [hcast, hi6_eq]; rfl
      . rw [hcast]; exact hi6_lt_p
      . rw [hcast, hi6_eq, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add,
          ZMod.natCast_self, add_zero]
    . intro hfail
      unfold coefficient.prime.PrimeField.sub
      simp only [lift, bind_ok]
      set i : U64 := core.convert.num.FromU64U32.from a
      set i1 : U64 := core.convert.num.FromU64U32.from f.p
      set i3 : U64 := core.convert.num.FromU64U32.from b
      have hi : i.val = a.val := fromU64U32_val a
      have hi1 : i1.val = f.p.val := fromU64U32_val f.p
      have hi3 : i3.val = b.val := fromU64U32_val b
      have hadd_le : i.val + i1.val <= UScalar.max .U64 := by
        rw [hi, hi1]
        exact u32_add_le_u64_max a f.p
      cases result_eq_ok_of_spec (u64_add_val_spec i i1 hadd_le) with
      | intro i2 hi2_all =>
        have hi2_eq := hi2_all.1
        have hi2_val := hi2_all.2
        rw [hi2_eq]
        simp only [bind_ok]
        by_cases hlt : a.val + f.p.val < b.val
        . simp only [hlt, ite_true]
          rw [uscalar_sub_fail i2 i3 (by rw [hi2_val, hi, hi1, hi3]; exact hlt)]
          simp
        . simp only [hlt, ite_false]
          have hp0 : f.p.val = 0 := by
            rcases hfail with hp0 | hlt'
            . exact hp0
            . exact absurd hlt' hlt
          have hsub_le : i3.val <= i2.val := by rw [hi2_val, hi, hi1, hi3]; omega
          cases result_eq_ok_of_spec (uscalar_sub_val_spec i2 i3 hsub_le) with
          | intro i4 hi4_all =>
            rw [hi4_all.1]
            simp only [bind_ok]
            rw [u64_rem_fail i4 i1 (by rw [hi1, hp0])]
            simp
  refine And.intro hpart1 ?_
  intro f hf a b
  have hspec := (wordOpsRefineSpec (specFieldOf f hf) (residueOfU32 a) (residueOfU32 b)).2.1
  constructor
  . intro ha hb
    have hle : b.val <= a.val + f.p.val := by
      have hb' : b.val < f.p.val := hb
      omega
    refine WP.spec_mono ((hpart1 f a b).1 hf.pos hle) ?_
    intro r hr
    refine And.intro ?_ hr.2.1
    rw [<- hspec]
    simp only [checkedSub, specFieldOf, residueOfU32]
    have ha' : a.val < f.p.val := ha
    have hb' : b.val < f.p.val := hb
    simp [ha', hb', hr.1]
  . intro hout
    rw [<- hspec]
    simp only [checkedSub, specFieldOf, residueOfU32]
    rcases hout with ha | hb
    . have ha' : Not (a.val < f.p.val) := ha
      simp [ha']
    . have hb' : Not (b.val < f.p.val) := hb
      split_ifs <;> simp [hb']

/-- Proves `PrimeFieldMulRefines`. -/
public theorem primeFieldMulRefines : PrimeFieldMulRefines := by
  have hpart1 : forall (f : RustPrimeField) (a b : U32),
      (0 < f.p.val ->
        a.val * b.val < 2 ^ 64 /\
        spec (coefficient.prime.PrimeField.mul f a b) fun r =>
          r.val = wordMul f.p.val a.val b.val /\
          r.val < f.p.val /\
          (r.val : ZMod f.p.val) = (a.val : ZMod f.p.val) * (b.val : ZMod f.p.val)) /\
      (f.p.val = 0 ->
        coefficient.prime.PrimeField.mul f a b = Result.fail Error.divisionByZero) := by
    intro f a b
    constructor
    . intro hp
      refine And.intro (u32_mul_lt_u64 a b) ?_
      unfold coefficient.prime.PrimeField.mul
      simp only [lift, bind_ok]
      set i : U64 := core.convert.num.FromU64U32.from a
      set i1 : U64 := core.convert.num.FromU64U32.from b
      set i3 : U64 := core.convert.num.FromU64U32.from f.p
      have hi : i.val = a.val := fromU64U32_val a
      have hi1 : i1.val = b.val := fromU64U32_val b
      have hi3 : i3.val = f.p.val := fromU64U32_val f.p
      have hmul_le : i.val * i1.val <= UScalar.max .U64 := by
        rw [hi, hi1]
        exact u32_mul_le_u64_max a b
      apply WP.spec_bind (u64_mul_val_spec i i1 hmul_le)
      intro i2 hi2
      apply WP.spec_bind (UScalar.rem_spec i2 (by rw [hi3]; omega))
      intro i4 hi4
      simp only [spec_ok]
      have hi4_eq : i4.val = (a.val * b.val) % f.p.val := by
        rw [hi4, hi2, hi, hi1, hi3]
      have hi4_lt_p : i4.val < f.p.val := by
        rw [hi4_eq]
        exact Nat.mod_lt _ hp
      have hcast : (UScalar.cast .U32 i4).val = i4.val :=
        castU32_val i4 (Nat.lt_trans hi4_lt_p (u32_val_lt f.p))
      refine And.intro ?_ (And.intro ?_ ?_)
      . rw [hcast, hi4_eq]; rfl
      . rw [hcast]; exact hi4_lt_p
      . rw [hcast, hi4_eq, ZMod.natCast_mod, Nat.cast_mul]
    . intro hp0
      unfold coefficient.prime.PrimeField.mul
      simp only [lift, bind_ok]
      set i : U64 := core.convert.num.FromU64U32.from a
      set i1 : U64 := core.convert.num.FromU64U32.from b
      set i3 : U64 := core.convert.num.FromU64U32.from f.p
      have hi : i.val = a.val := fromU64U32_val a
      have hi1 : i1.val = b.val := fromU64U32_val b
      have hi3 : i3.val = f.p.val := fromU64U32_val f.p
      have hmul_le : i.val * i1.val <= UScalar.max .U64 := by
        rw [hi, hi1]
        exact u32_mul_le_u64_max a b
      cases result_eq_ok_of_spec (u64_mul_val_spec i i1 hmul_le) with
      | intro i2 hi2_all =>
        rw [hi2_all.1]
        simp only [bind_ok]
        rw [u64_rem_fail i2 i3 (by rw [hi3, hp0])]
        simp
  refine And.intro hpart1 ?_
  intro f hf a b
  have hspec := (wordOpsRefineSpec (specFieldOf f hf) (residueOfU32 a) (residueOfU32 b)).2.2.1
  constructor
  . intro ha hb
    refine WP.spec_mono ((hpart1 f a b).1 hf.pos).2 ?_
    intro r hr
    refine And.intro ?_ hr.2.1
    rw [<- hspec]
    simp only [checkedMul, specFieldOf, residueOfU32]
    have ha' : a.val < f.p.val := ha
    have hb' : b.val < f.p.val := hb
    simp [ha', hb', hr.1]
  . intro hout
    rw [<- hspec]
    simp only [checkedMul, specFieldOf, residueOfU32]
    rcases hout with ha | hb
    . have ha' : Not (a.val < f.p.val) := ha
      simp [ha']
    . have hb' : Not (b.val < f.p.val) := hb
      split_ifs <;> simp [hb']

/-- Proves `PrimeFieldInverseRefines`. -/
public theorem primeFieldInverseRefines : PrimeFieldInverseRefines := by
  have hpart1 : forall (f : RustPrimeField) (a : U32),
      (2 <= f.p.val ->
        spec (coefficient.prime.PrimeField.inverse f a) fun r =>
          r.val = wordInv f.p.val a.val /\
          r.val < f.p.val /\
          (r.val : ZMod f.p.val) = (a.val : ZMod f.p.val) ^ (f.p.val - 2)) /\
      (f.p.val < 2 ->
        coefficient.prime.PrimeField.inverse f a = Result.fail Error.integerOverflow) := by
    intro f a
    constructor
    . intro hp2
      have hp : 0 < f.p.val := by omega
      unfold coefficient.prime.PrimeField.inverse
      apply WP.spec_bind (uscalar_sub_val_spec f.p 2#u32 (by simp; omega))
      intro n0 hn0
      have hn0_eq : n0.val = f.p.val - 2 := by simpa using hn0
      unfold coefficient.prime.PrimeField.inverse_loop
      apply loop.spec_decr_nat
        (measure := fun s : Prod U32 (Prod U32 U32) => s.2.1.val)
        (inv := fun s : Prod U32 (Prod U32 U32) =>
          s.2.2.val < f.p.val /\
          binaryPowMod f.p.val s.1.val s.2.1.val s.2.2.val = wordInv f.p.val a.val)
      . intro s hinv_all
        cases s with
        | mk curA rest =>
          cases rest with
          | mk curN curR =>
        have hcurR_lt : curR.val < f.p.val := hinv_all.1
        have hinv : binaryPowMod f.p.val curA.val curN.val curR.val = wordInv f.p.val a.val :=
          hinv_all.2
        unfold coefficient.prime.PrimeField.inverse_loop.body
        by_cases hn_zero : curN.val = 0
        . have hne_false : (curN != 0#u32) = false := by
            cases h : (curN != 0#u32)
            . rfl
            . exact absurd hn_zero ((u32_bne_zero_iff curN).mp h)
          simp only [hne_false, Bool.false_eq_true, ite_false, spec_ok]
          have hr_eq : curR.val = wordInv f.p.val a.val := by
            rw [<- hinv, hn_zero]
            unfold binaryPowMod
            simp
          refine And.intro hr_eq (And.intro hcurR_lt ?_)
          rw [hr_eq, (wordInv_spec hp2 a.val).2, ZMod.natCast_mod, Nat.cast_pow]
        . have hne_true : (curN != 0#u32) = true := (u32_bne_zero_iff curN).mpr hn_zero
          simp only [hne_true, ite_true, lift, bind_ok]
          have hbit_val : (curN &&& 1#u32).val = curN.val % 2 := u32_and_one_val curN
          have hstep_res : spec
              (if (curN &&& 1#u32) != 0#u32
                then coefficient.prime.PrimeField.mul { p := f.p } curR curA
                else ok curR)
              fun result1 =>
                result1.val < f.p.val /\
                result1.val = (if curN.val % 2 = 1 then (curR.val * curA.val) % f.p.val else curR.val) := by
            by_cases hodd : curN.val % 2 = 1
            . have hbit_ne : ((curN &&& 1#u32) != 0#u32) = true :=
                (u32_bne_zero_iff (curN &&& 1#u32)).mpr (by rw [hbit_val]; omega)
              simp only [hbit_ne, ite_true, hodd]
              refine WP.spec_mono ((primeFieldMulRefines.1 { p := f.p } curR curA).1 hp).2 ?_
              intro r hr
              exact And.intro hr.2.1 hr.1
            . have hbit_eq0 : (curN &&& 1#u32).val = 0 := by rw [hbit_val]; omega
              have hbit_false : ((curN &&& 1#u32) != 0#u32) = false := by
                cases h : ((curN &&& 1#u32) != 0#u32)
                . rfl
                . exact absurd hbit_eq0 ((u32_bne_zero_iff (curN &&& 1#u32)).mp h)
              simp only [hbit_false, Bool.false_eq_true, ite_false, hodd, spec_ok]
              exact And.intro hcurR_lt trivial
          apply WP.spec_bind hstep_res
          intro result1 hresult1
          apply WP.spec_bind (u32_shr_one_spec curN)
          intro n1 hn1
          have hn1_lt : n1.val < curN.val := by rw [hn1]; omega
          have hstep_unfold : binaryPowMod f.p.val curA.val curN.val curR.val =
              if curN.val / 2 = 0 then result1.val
              else binaryPowMod f.p.val ((curA.val * curA.val) % f.p.val) (curN.val / 2) result1.val := by
            conv_lhs => unfold binaryPowMod
            simp only [hn_zero, ite_false, <- hresult1.2]
          by_cases hn1_zero : n1.val = 0
          . have hn1_false : (n1 != 0#u32) = false := by
              cases h : (n1 != 0#u32)
              . rfl
              . exact absurd hn1_zero ((u32_bne_zero_iff n1).mp h)
            simp only [hn1_false, Bool.false_eq_true, ite_false, spec_ok]
            refine And.intro (And.intro hresult1.1 ?_) hn1_lt
            have hdiv0 : curN.val / 2 = 0 := by omega
            rw [hdiv0] at hstep_unfold
            simp only [ite_true] at hstep_unfold
            rw [hn1_zero]
            unfold binaryPowMod
            simp only [ite_true]
            rw [<- hstep_unfold, hinv]
          . have hn1_true : (n1 != 0#u32) = true := (u32_bne_zero_iff n1).mpr hn1_zero
            simp only [hn1_true, ite_true]
            apply WP.spec_bind ((primeFieldMulRefines.1 { p := f.p } curA curA).1 hp).2
            intro a1 ha1
            simp only [spec_ok]
            refine And.intro (And.intro hresult1.1 ?_) hn1_lt
            have hdiv_ne : Not (curN.val / 2 = 0) := by omega
            simp only [hdiv_ne, ite_false] at hstep_unfold
            have ha1_eq : a1.val = (curA.val * curA.val) % f.p.val := ha1.1
            rw [ha1_eq, hn1, <- hstep_unfold, hinv]
      . refine And.intro (by simp; omega) ?_
        rw [hn0_eq]
        rfl
    . intro hp_lt
      unfold coefficient.prime.PrimeField.inverse
      rw [uscalar_sub_fail f.p 2#u32 (by simpa using hp_lt)]
      simp
  refine And.intro hpart1 ?_
  intro f hf a
  have hspec := (wordOpsRefineSpec (specFieldOf f hf) (residueOfU32 a) (residueOfU32 a)).2.2.2
  have : Fact f.p.val.Prime := Fact.mk hf
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro ha ha0
    refine WP.spec_mono ((hpart1 f a).1 hf.two_le) ?_
    intro r hr
    refine And.intro ?_ (And.intro hr.2.1 ?_)
    . rw [<- hspec]
      simp only [checkedInv, specFieldOf, residueOfU32]
      have ha' : a.val < f.p.val := ha
      simp [ha', ha0, hr.1]
    . have hz_ne : Not ((a.val : ZMod f.p.val) = 0) := by
        intro hz
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt ha, ZMod.val_zero] at hval
        exact ha0 hval
      have hsub : f.p.val - 1 = (f.p.val - 2) + 1 := by
        have := hf.two_le
        omega
      rw [hr.2.2, mul_comm, <- pow_succ, <- hsub]
      exact ZMod.pow_card_sub_one_eq_one hz_ne
  . intro ha0
    rw [<- hspec]
    simp only [checkedInv, specFieldOf, residueOfU32]
    have hlt : 0 < f.p.val := hf.pos
    simp [ha0, hlt]
  . intro hout
    rw [<- hspec]
    simp only [checkedInv, specFieldOf, residueOfU32]
    have ha' : Not (a.val < f.p.val) := hout
    simp [ha']

/-! ## Frozen vector witness helpers -/

private theorem spec_u32_eq_of_val {r : Result U32} {expected : U32}
    (h : spec r fun v => v.val = expected.val) :
    spec r fun v => v = expected :=
  WP.spec_mono h fun _ hv => UScalar.eq_of_val_eq hv

private theorem spec_inverse_witness (f : RustPrimeField) (hf : FieldValid f)
    (a expected : U32) (ha : a.val < f.p.val) (ha0 : Not (a.val = 0))
    (hexp : expected.val < f.p.val)
    (hprod : (a.val * expected.val) % f.p.val = 1) :
    spec (coefficient.prime.PrimeField.inverse f a) fun r => r = expected := by
  have : Fact f.p.val.Prime := Fact.mk hf
  refine spec_u32_eq_of_val ?_
  refine WP.spec_mono ((primeFieldInverseRefines.2 f hf a).1 ha ha0) ?_
  intro r hr
  have hr_lt : r.val < f.p.val := hr.2.1
  have hmul_r : (a.val : ZMod f.p.val) * (r.val : ZMod f.p.val) = 1 := hr.2.2
  have hmul_e : (expected.val : ZMod f.p.val) * (a.val : ZMod f.p.val) = 1 := by
    rw [mul_comm, <- Nat.cast_mul, <- ZMod.natCast_mod, hprod, Nat.cast_one]
  have hzeq : (r.val : ZMod f.p.val) = (expected.val : ZMod f.p.val) := by
    calc (r.val : ZMod f.p.val)
        = 1 * (r.val : ZMod f.p.val) := (one_mul _).symm
      _ = ((expected.val : ZMod f.p.val) * (a.val : ZMod f.p.val)) * (r.val : ZMod f.p.val) := by
            rw [hmul_e]
      _ = (expected.val : ZMod f.p.val) * ((a.val : ZMod f.p.val) * (r.val : ZMod f.p.val)) :=
            mul_assoc _ _ _
      _ = (expected.val : ZMod f.p.val) * 1 := by rw [hmul_r]
      _ = (expected.val : ZMod f.p.val) := mul_one _
  have hval := congrArg ZMod.val hzeq
  rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_natCast_of_lt hexp] at hval
  exact hval

/-- Proves `FrozenVectorWitnesses`. -/
public theorem frozenVectorWitnesses : FrozenVectorWitnesses := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . -- Vector 1: F_2
    let f2 : RustPrimeField := { p := 2#u32 }
    have hf2 : FieldValid f2 := by
      show Nat.Prime (2#u32).val
      norm_num
    refine Exists.intro hf2 ?_
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    . exact WP.spec_mono (primeFieldModulusRefines.1 f2) fun _ hm => hm.1
    . exact WP.spec_mono (primeResidueValueRefines.1 { residue := 1#u32 }) fun _ hv => hv.1
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldAddRefines.1 f2 1#u32 1#u32).1 (by decide))
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldSubRefines.1 f2 0#u32 1#u32).1 (by decide) (by decide))
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldMulRefines.1 f2 1#u32 1#u32).1 (by decide)).2
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_inverse_witness f2 hf2 1#u32 1#u32 (by decide) (by decide) (by decide) (by decide)
    . exact (primeFieldInverseRefines.2 f2 hf2 0#u32).2.1 (by decide)
    . exact (primeFieldInverseRefines.2 f2 hf2 2#u32).2.2 (by unfold ResidueValid; decide)
  . -- Vector 2: F_7
    let f7 : RustPrimeField := { p := 7#u32 }
    have hf7 : FieldValid f7 := by
      show Nat.Prime (7#u32).val
      norm_num
    refine Exists.intro hf7 ?_
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    . exact WP.spec_mono (primeFieldModulusRefines.1 f7) fun _ hm => hm.1
    . exact WP.spec_mono (primeResidueValueRefines.1 { residue := 3#u32 }) fun _ hv => hv.1
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldAddRefines.1 f7 5#u32 4#u32).1 (by decide))
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldSubRefines.1 f7 2#u32 5#u32).1 (by decide) (by decide))
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldMulRefines.1 f7 3#u32 5#u32).1 (by decide)).2
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_inverse_witness f7 hf7 3#u32 5#u32 (by decide) (by decide) (by decide) (by decide)
    . exact (primeFieldInverseRefines.2 f7 hf7 0#u32).2.1 (by decide)
    . exact (primeFieldInverseRefines.2 f7 hf7 7#u32).2.2 (by unfold ResidueValid; decide)
  . -- Vector 3: F_65521
    let f65521 : RustPrimeField := { p := 65521#u32 }
    have hf65521 : FieldValid f65521 := by
      show Nat.Prime (65521#u32).val
      simpa using prime_65521
    refine Exists.intro hf65521 ?_
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    . exact WP.spec_mono (primeFieldModulusRefines.1 f65521) fun _ hm => hm.1
    . exact WP.spec_mono (primeResidueValueRefines.1 { residue := 65520#u32 }) fun _ hv => hv.1
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldAddRefines.1 f65521 65520#u32 65520#u32).1 (by decide))
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldSubRefines.1 f65521 0#u32 1#u32).1 (by decide) (by decide))
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldMulRefines.1 f65521 65520#u32 65520#u32).1 (by decide)).2
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_inverse_witness f65521 hf65521 3#u32 43681#u32 (by decide) (by decide) (by decide) (by decide)
    . exact (primeFieldInverseRefines.2 f65521 hf65521 0#u32).2.1 (by decide)
    . exact (primeFieldInverseRefines.2 f65521 hf65521 65521#u32).2.2 (by unfold ResidueValid; decide)
  . -- Vector 4: F_4294967291
    let fMax : RustPrimeField := { p := 4294967291#u32 }
    have hfMax : FieldValid fMax := by
      show Nat.Prime (4294967291#u32).val
      simpa using prime_4294967291
    refine Exists.intro hfMax ?_
    refine And.intro (by decide) (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
    . exact WP.spec_mono (primeFieldModulusRefines.1 fMax) fun _ hm => hm.1
    . exact WP.spec_mono (primeResidueValueRefines.1 { residue := 4294967290#u32 }) fun _ hv => hv.1
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldAddRefines.1 fMax 4294967290#u32 4294967290#u32).1 (by decide))
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldSubRefines.1 fMax 0#u32 4294967290#u32).1 (by decide) (by decide))
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_u32_eq_of_val (WP.spec_mono ((primeFieldMulRefines.1 fMax 4294967290#u32 4294967290#u32).1 (by decide)).2
        fun _ hr => by rw [hr.1]; decide)
    . exact spec_inverse_witness fMax hfMax 3#u32 1431655764#u32 (by decide) (by decide) (by decide) (by decide)
    . exact (primeFieldInverseRefines.2 fMax hfMax 0#u32).2.1 (by decide)
    . exact (primeFieldInverseRefines.2 fMax hfMax 4294967291#u32).2.2 (by unfold ResidueValid; decide)

end Kalyx.Proofs.PrimeField.Operations
