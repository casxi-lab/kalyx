module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: proofs for kinds, erased polynomials, and binary64

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement.
-/

namespace Kalyx.Proofs.Value.Kinds

open Kalyx.Spec.Value
open Kalyx.Statements.Value

private theorem lowerHexDigit_utf8Size_fin :
    forall n : Fin 16, (lowerHexDigit n.val).utf8Size = 1 := by
  decide

private theorem lowerHexDigit_utf8Size (n : Nat) :
    (lowerHexDigit n).utf8Size = 1 := by
  have h : lowerHexDigit n = lowerHexDigit (n % 16) := by
    simp [lowerHexDigit]
  rw [h]
  exact lowerHexDigit_utf8Size_fin (Fin.mk (n % 16) (Nat.mod_lt n (by decide)))

private theorem lowerHexDigit_inj_fin :
    forall a b : Fin 16, lowerHexDigit a.val = lowerHexDigit b.val -> a = b := by
  decide

private theorem lowerHexDigit_inj {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : lowerHexDigit a = lowerHexDigit b) : a = b :=
  congrArg Fin.val (lowerHexDigit_inj_fin (Fin.mk a ha) (Fin.mk b hb) h)

private theorem nat_eq_of_nibbles :
    forall (m a b : Nat), a < 16 ^ m -> b < 16 ^ m ->
      (forall k : Nat, k < m -> (a / 16 ^ k) % 16 = (b / 16 ^ k) % 16) -> a = b
  | 0, a, b, ha, hb, _ => by
    simp at ha hb
    omega
  | m + 1, a, b, ha, hb, h => by
    have h0 : a % 16 = b % 16 := by
      simpa using h 0 (Nat.zero_lt_succ m)
    have hdiv : a / 16 = b / 16 := by
      apply nat_eq_of_nibbles m (a / 16) (b / 16)
      . rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [Nat.pow_succ] using ha
      . rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [Nat.pow_succ] using hb
      . intro k hk
        have hk' := h (k + 1) (Nat.succ_lt_succ hk)
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm 16 (16 ^ k), <- Nat.pow_succ]
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm 16 (16 ^ k), <- Nat.pow_succ]
        exact hk'
    omega

private theorem list_sum_map_const {A : Type} (c : Nat) :
    forall xs : List A, (xs.map fun _ => c).sum = xs.length * c
  | [] => by simp
  | _ :: xs => by
    simp [list_sum_map_const c xs, Nat.succ_mul, Nat.add_comm]

private theorem utf8ByteSize_ofList_eq (cs : List Char) :
    (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hpush : String.ofList (c :: rest) = ("".push c) ++ String.ofList rest := by
      apply String.ext
      simp
    rw [hpush, String.utf8ByteSize_append, String.utf8ByteSize_push, ih]
    simp [Nat.add_comm]

/-- Proves `ValueKindRegistry`. -/
public theorem valueKindRegistry : ValueKindRegistry := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro (by decide)
    (And.intro (by decide) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro rfl
    (And.intro rfl (And.intro ?_ (And.intro ?_ ?_))))))))))))
  . intro k
    cases k <;> (unfold ValueKind.all; repeat first | exact List.Mem.head _ | apply List.Mem.tail)
  . intro k
    cases k <;> rfl
  . intro k
    cases k <;> simp [ValueKind.descriptor]
  . intro k
    cases k <;> simp [ValueKind.descriptor]
  . intro k
    cases k <;> rfl
  . intro t ht
    unfold reservedSlotTags at ht
    cases ht with
    | head => rfl
    | tail _ ht =>
      cases ht with
      | head => rfl
      | tail _ ht =>
        cases ht with
        | head => rfl
        | tail _ ht =>
          cases ht with
          | head => rfl
          | tail _ ht => cases ht
  . intro t hnone hres
    unfold resolveConstructibleTag classifyTag
    rw [hnone]
    dsimp only
    rw [hres]
    rfl

/-- Proves `ErasedPolynomialDispatch`. -/
public theorem erasedPolynomialDispatch : ErasedPolynomialDispatch := by
  refine And.intro rfl (And.intro (by decide) (And.intro ?_ (And.intro ?_ ?_)))
  . intro r
    cases r <;> (unfold BaseScalarRing.all; repeat first | exact List.Mem.head _ | apply List.Mem.tail)
  . intro Parent Elem target p
    simp [ErasedPoly.downcast]
  . intro Parent Elem sameParent a b
    constructor
    . simp [ErasedPoly.checkPair]
    . simp only [ErasedPoly.checkPair]
      by_cases hring : a.ring = b.ring
      . cases hsp : sameParent a.ring a.parent b.parent
        . simp [hring]
        . simp [hring]
      . simp [hring]

/-- Proves `Binary64BitIdentity`. -/
public theorem binary64BitIdentity : Binary64BitIdentity := by
  refine And.intro rfl (And.intro rfl (And.intro (by decide)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  . intro bits _ hexp
    simp [mkBinary64Bits, isFiniteBinary64Bits, hexp]
  . intro bits hlt hexp
    have hlt' : bits < 18446744073709551616 := hlt
    simp [mkBinary64Bits, isFiniteBinary64Bits, hlt', hexp]
  . intro bits
    have hpre : ("binary64(0x" : String).utf8ByteSize = 11 := rfl
    have hsuf : (")" : String).utf8ByteSize = 1 := rfl
    rw [binary64Display, String.utf8ByteSize_append, String.utf8ByteSize_append,
      hpre, hsuf, utf8ByteSize_ofList_eq]
    have hmap : ((binary64HexDigits bits).map Char.utf8Size) = (List.range 16).map (fun _ => 1) := by
      simp [binary64HexDigits, List.map_map, Function.comp_def, lowerHexDigit_utf8Size]
    rw [hmap, list_sum_map_const]
    decide
  . intro b1 b2 hb1 hb2 hdisp
    have hlist : (binary64Display b1).toList = (binary64Display b2).toList :=
      congrArg String.toList hdisp
    simp only [binary64Display, String.toList_append, String.toList_ofList] at hlist
    have hdigits : binary64HexDigits b1 = binary64HexDigits b2 :=
      List.append_cancel_left (List.append_cancel_right hlist)
    apply nat_eq_of_nibbles 16 b1 b2
    . simpa using hb1
    . simpa using hb2
    . intro k hk
      let i : Nat := 15 - k
      have hi : i < 16 := by omega
      have hidx : (binary64HexDigits b1)[i]? = (binary64HexDigits b2)[i]? := by
        rw [hdigits]
      simp only [binary64HexDigits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.some.injEq] at hidx
      have hsub : 15 - i = k := by omega
      have hpow : 2 ^ (4 * k) = 16 ^ k := by
        rw [Nat.pow_mul]
      rw [hsub, hpow] at hidx
      exact lowerHexDigit_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hidx

end Kalyx.Proofs.Value.Kinds
