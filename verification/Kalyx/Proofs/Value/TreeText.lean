module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: proofs for collection tree and text core

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement.
-/

namespace Kalyx.Proofs.Value.TreeText

open Kalyx.Spec.Fields (LimitField)
open Kalyx.Spec.Value
open Kalyx.Statements.Value

/-! ## Charge model unfolding lemmas -/

private theorem workChargeModel_ok {amount : Nat} {ctx : WorkCtx}
    (h : ctx.used + amount <= ctx.limit) :
    workChargeModel.charge amount ctx = .ok { ctx with used := ctx.used + amount } := by
  simp [workChargeModel, h]

private theorem workChargeModel_err {amount : Nat} {ctx : WorkCtx}
    (h : Not (ctx.used + amount <= ctx.limit)) :
    workChargeModel.charge amount ctx = .error .work := by
  simp [workChargeModel, h]

private theorem infallibleChargeModel_charge (amount : Nat) :
    infallibleChargeModel.charge amount () = .ok () :=
  rfl

private theorem uint32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  have ha : UInt32.ofNat a.toNat = a := UInt32.ofNat_toNat
  have hb : UInt32.ofNat b.toNat = b := UInt32.ofNat_toNat
  rw [<- ha, <- hb, h]

/-! ## Text scan and slice-bounds helpers -/

private theorem nat_testBit_zero_of_lt_pow (m i : Nat) (h : m < 2 ^ i) :
    m.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

private theorem nat_land_192_eq_128_iff (n : Nat) (hlt : n < 256) :
    n &&& 192 = 128 <-> 128 <= n /\ n < 192 := by
  have h192_7 : (192 : Nat).testBit 7 = true := rfl
  have h192_6 : (192 : Nat).testBit 6 = true := rfl
  have h128_7 : (128 : Nat).testBit 7 = true := rfl
  have h128_6 : (128 : Nat).testBit 6 = false := rfl
  have hbits : (n &&& 192 = 128) <-> (n.testBit 7 = true /\ n.testBit 6 = false) := by
    constructor
    . intro h
      have h7 : (n &&& 192).testBit 7 = (128 : Nat).testBit 7 := congrArg (fun x => x.testBit 7) h
      have h6 : (n &&& 192).testBit 6 = (128 : Nat).testBit 6 := congrArg (fun x => x.testBit 6) h
      rw [Nat.testBit_and, h192_7, h128_7, Bool.and_true] at h7
      rw [Nat.testBit_and, h192_6, h128_6, Bool.and_true] at h6
      exact And.intro h7 h6
    . intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi6 : i = 6
      . subst hi6
        rw [h.2, h192_6, h128_6, Bool.false_and]
      . by_cases hi7 : i = 7
        . subst hi7
          rw [h.1, h192_7, h128_7, Bool.true_and]
        . have hc0 : (192 : Nat).testBit i = false := by
            have hlt8 : i < 8 \/ 8 <= i := Nat.lt_or_ge i 8
            cases hlt8 with
            | inl h8 =>
              have hcases : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            | inr h8 =>
              exact nat_testBit_zero_of_lt_pow 192 i
                (Nat.lt_of_lt_of_le (by decide : 192 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) h8))
          have h80 : (128 : Nat).testBit i = false := by
            have hlt8 : i < 8 \/ 8 <= i := Nat.lt_or_ge i 8
            cases hlt8 with
            | inl h8 =>
              have hcases : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            | inr h8 =>
              exact nat_testBit_zero_of_lt_pow 128 i
                (Nat.lt_of_lt_of_le (by decide : 128 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) h8))
          rw [hc0, h80, Bool.and_false]
  rw [hbits]
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_false_iff_not]
  have h128 : 2 ^ 7 = 128 := rfl
  have h64 : 2 ^ 6 = 64 := rfl
  rw [h128, h64]
  omega

private theorem startsCharacter_iff (b : UInt8) :
    startsCharacter b = true <-> b.toNat < 0x80 \/ 0xC0 <= b.toNat := by
  simp only [startsCharacter, bne_iff_ne, ne_eq]
  have htonat : ((b &&& 0xC0) = 0x80) <-> (b.toNat &&& 192 = 128) := by
    constructor
    . intro h
      have h' := congrArg UInt8.toNat h
      simpa [UInt8.toNat_and] using h'
    . intro h
      have h1 : (b &&& 0xC0).toNat = (0x80 : UInt8).toNat := by
        simpa [UInt8.toNat_and] using h
      have ha : UInt8.ofNat (b &&& 0xC0).toNat = b &&& 0xC0 := UInt8.ofNat_toNat
      have hb : UInt8.ofNat (0x80 : UInt8).toNat = 0x80 := UInt8.ofNat_toNat
      rw [<- ha, <- hb, h1]
  rw [htonat, nat_land_192_eq_128_iff b.toNat b.toNat_lt]
  omega

private theorem charCountAux_ok :
    forall (bytes : List UInt8) (count : Nat) (ctx : WorkCtx),
      ctx.used + bytes.length <= ctx.limit ->
      charCountAux workChargeModel bytes count ctx =
        .ok (count + (bytes.filter startsCharacter).length,
          { ctx with used := ctx.used + bytes.length })
  | [], count, ctx, _ => by
    simp [charCountAux]
  | b :: rest, count, ctx, hle => by
    have h1 : ctx.used + 1 <= ctx.limit := by
      simp only [List.length_cons] at hle
      omega
    have hrest : (ctx.used + 1) + rest.length <= ctx.limit := by
      simp only [List.length_cons] at hle
      omega
    rw [charCountAux, workChargeModel_ok h1]
    dsimp only
    rw [charCountAux_ok rest (if startsCharacter b then count + 1 else count)
      { ctx with used := ctx.used + 1 } hrest]
    cases hs : startsCharacter b
    . simp only [Bool.false_eq_true, ite_false, List.filter, hs, List.length_cons]
      have hus : ctx.used + 1 + rest.length = ctx.used + (rest.length + 1) := by omega
      rw [hus]
    . simp only [ite_true, List.filter, hs, List.length_cons]
      have hcnt : count + 1 + (rest.filter startsCharacter).length =
          count + ((rest.filter startsCharacter).length + 1) := by omega
      have hus : ctx.used + 1 + rest.length = ctx.used + (rest.length + 1) := by omega
      rw [hcnt, hus]

private theorem charCountAux_err :
    forall (bytes : List UInt8) (count : Nat) (ctx : WorkCtx),
      ctx.used <= ctx.limit ->
      ctx.limit < ctx.used + bytes.length ->
      charCountAux workChargeModel bytes count ctx = .error .work
  | [], _, ctx, hle, hlt => by
    simp only [List.length_nil, Nat.add_zero] at hlt
    omega
  | b :: rest, count, ctx, _, hlt => by
    rw [charCountAux]
    by_cases h1 : ctx.used + 1 <= ctx.limit
    . rw [workChargeModel_ok h1]
      dsimp only
      have hrest : ctx.limit < (ctx.used + 1) + rest.length := by
        simp only [List.length_cons] at hlt
        omega
      exact charCountAux_err rest _ { ctx with used := ctx.used + 1 } h1 hrest
    . rw [workChargeModel_err h1]

private theorem nthStartOffsetAux_shift :
    forall (bytes : List UInt8) (pos idx seen : Nat),
      nthStartOffsetAux bytes pos idx seen = idx + nthStartOffsetAux bytes pos 0 seen
  | [], _, idx, _ => by simp [nthStartOffsetAux]
  | b :: rest, pos, idx, seen => by
    simp only [nthStartOffsetAux]
    split
    . split
      . omega
      . rw [nthStartOffsetAux_shift rest pos (idx + 1) (seen + 1),
          nthStartOffsetAux_shift rest pos 1 (seen + 1)]
        omega
    . rw [nthStartOffsetAux_shift rest pos (idx + 1) seen,
        nthStartOffsetAux_shift rest pos 1 seen]
      omega

private theorem nthStartOffsetAux_spec :
    forall (bytes : List UInt8) (pos seen : Nat), seen <= pos ->
      let idx := nthStartOffsetAux bytes pos 0 seen
      idx <= bytes.length /\
      (pos - seen < (bytes.filter startsCharacter).length ->
        idx < bytes.length /\
        (exists b, bytes[idx]? = some b /\ startsCharacter b = true) /\
        ((bytes.take idx).filter startsCharacter).length = pos - seen) /\
      ((bytes.filter startsCharacter).length <= pos - seen ->
        idx = bytes.length)
  | [], pos, seen, _ => by
    simp [nthStartOffsetAux]
  | b :: rest, pos, seen, hle => by
    cases hs : startsCharacter b
    . have ih := nthStartOffsetAux_spec rest pos seen hle
      have ih1 : nthStartOffsetAux rest pos 0 seen <= rest.length := ih.1
      simp only [nthStartOffsetAux, hs, Bool.false_eq_true, ite_false,
        nthStartOffsetAux_shift rest pos 1 seen, List.filter, List.length_cons]
      refine And.intro (by omega) (And.intro ?_ ?_)
      . intro hlt
        have hpart := ih.2.1 hlt
        have hidx_lt := hpart.1
        cases hpart.2.1 with
        | intro c hc =>
          have htake := hpart.2.2
          refine And.intro (by omega) (And.intro (Exists.intro c (And.intro ?_ hc.2)) ?_)
          . rw [Nat.add_comm 1]
            exact hc.1
          . rw [Nat.add_comm 1, List.take_succ_cons, List.filter, hs]
            exact htake
      . intro hge
        have heq := ih.2.2 hge
        omega
    . by_cases hsp : seen = pos
      . simp only [nthStartOffsetAux, hs, ite_true, hsp, beq_self_eq_true, List.filter,
          List.length_cons, Nat.sub_self]
        refine And.intro (Nat.zero_le _) (And.intro ?_ ?_)
        . intro _
          exact And.intro (Nat.zero_lt_succ _)
            (And.intro (Exists.intro b (And.intro rfl hs)) rfl)
        . intro hge
          omega
      . have hle' : seen + 1 <= pos := by omega
        have ih := nthStartOffsetAux_spec rest pos (seen + 1) hle'
        have ih1 : nthStartOffsetAux rest pos 0 (seen + 1) <= rest.length := ih.1
        have hbeq : (seen == pos) = false := beq_eq_false_iff_ne.mpr hsp
        simp only [nthStartOffsetAux, hs, ite_true, hbeq, Bool.false_eq_true, ite_false,
          nthStartOffsetAux_shift rest pos 1 (seen + 1), List.filter, List.length_cons]
        refine And.intro (by omega) (And.intro ?_ ?_)
        . intro hlt
          have hlt' : pos - (seen + 1) < (rest.filter startsCharacter).length := by omega
          have hpart := ih.2.1 hlt'
          have hidx_lt := hpart.1
          cases hpart.2.1 with
          | intro c hc =>
            have htake := hpart.2.2
            refine And.intro (by omega) (And.intro (Exists.intro c (And.intro ?_ hc.2)) ?_)
            . rw [Nat.add_comm 1]
              exact hc.1
            . rw [Nat.add_comm 1, List.take_succ_cons, List.filter, hs]
              simp only [List.length_cons]
              omega
        . intro hge
          have hge' : (rest.filter startsCharacter).length <= pos - (seen + 1) := by omega
          have heq := ih.2.2 hge'
          omega

private def offsetChargesAux (bytes : List UInt8) (pos seen : Nat) : Nat :=
  if pos - seen < (bytes.filter startsCharacter).length then
    nthStartOffsetAux bytes pos 0 seen + 1
  else
    bytes.length

private theorem offsetChargesAux_false (b : UInt8) (rest : List UInt8) (pos seen : Nat)
    (hs : startsCharacter b = false) :
    offsetChargesAux (b :: rest) pos seen = 1 + offsetChargesAux rest pos seen := by
  simp only [offsetChargesAux, List.filter, hs, nthStartOffsetAux, Bool.false_eq_true, ite_false,
    nthStartOffsetAux_shift rest pos 1 seen, List.length_cons]
  split_ifs <;> omega

private theorem offsetChargesAux_true_eq (b : UInt8) (rest : List UInt8) (pos : Nat)
    (hs : startsCharacter b = true) :
    offsetChargesAux (b :: rest) pos pos = 1 := by
  simp [offsetChargesAux, List.filter, hs, nthStartOffsetAux]

private theorem offsetChargesAux_true_lt (b : UInt8) (rest : List UInt8) (pos seen : Nat)
    (hs : startsCharacter b = true) (hlt_sp : seen < pos) :
    offsetChargesAux (b :: rest) pos seen = 1 + offsetChargesAux rest pos (seen + 1) := by
  have hne : Not (seen = pos) := by omega
  have hbeq : (seen == pos) = false := beq_eq_false_iff_ne.mpr hne
  simp only [offsetChargesAux, List.filter, hs, nthStartOffsetAux, ite_true, hbeq,
    Bool.false_eq_true, ite_false, nthStartOffsetAux_shift rest pos 1 (seen + 1), List.length_cons]
  by_cases hlt : pos - seen < (rest.filter startsCharacter).length + 1
  . have hlt' : pos - (seen + 1) < (rest.filter startsCharacter).length := by omega
    simp only [hlt, hlt', ite_true]
    omega
  . have hlt' : Not (pos - (seen + 1) < (rest.filter startsCharacter).length) := by omega
    simp only [hlt, hlt', ite_false]
    omega

private theorem charOffsetAux_ok :
    forall (bytes : List UInt8) (pos idx seen : Nat) (ctx : WorkCtx),
      seen <= pos ->
      ctx.used + offsetChargesAux bytes pos seen <= ctx.limit ->
      charOffsetAux workChargeModel bytes pos idx seen ctx =
        .ok (nthStartOffsetAux bytes pos idx seen,
          { ctx with used := ctx.used + offsetChargesAux bytes pos seen })
  | [], _, idx, _, ctx, _, _ => by
    simp [charOffsetAux, nthStartOffsetAux, offsetChargesAux]
  | b :: rest, pos, idx, seen, ctx, hle, hlim => by
    cases hs : startsCharacter b
    . have hchg := offsetChargesAux_false b rest pos seen hs
      have h1 : ctx.used + 1 <= ctx.limit := by omega
      have hrest : (ctx.used + 1) + offsetChargesAux rest pos seen <= ctx.limit := by omega
      rw [charOffsetAux, workChargeModel_ok h1]
      dsimp only
      simp only [hs, Bool.false_eq_true, ite_false, nthStartOffsetAux]
      rw [charOffsetAux_ok rest pos (idx + 1) seen { ctx with used := ctx.used + 1 } hle hrest]
      rw [hchg]
      have hus : ctx.used + 1 + offsetChargesAux rest pos seen =
          ctx.used + (1 + offsetChargesAux rest pos seen) := by omega
      rw [hus]
    . by_cases hsp : seen = pos
      . subst hsp
        have hchg := offsetChargesAux_true_eq b rest seen hs
        have h1 : ctx.used + 1 <= ctx.limit := by omega
        rw [charOffsetAux, workChargeModel_ok h1]
        dsimp only
        simp [hs, nthStartOffsetAux, hchg]
      . have hlt_sp : seen < pos := by omega
        have hle' : seen + 1 <= pos := by omega
        have hbeq : (seen == pos) = false := beq_eq_false_iff_ne.mpr hsp
        have hchg := offsetChargesAux_true_lt b rest pos seen hs hlt_sp
        have h1 : ctx.used + 1 <= ctx.limit := by omega
        have hrest : (ctx.used + 1) + offsetChargesAux rest pos (seen + 1) <= ctx.limit := by omega
        rw [charOffsetAux, workChargeModel_ok h1]
        dsimp only
        simp only [hs, ite_true, hbeq, Bool.false_eq_true, ite_false, nthStartOffsetAux]
        rw [charOffsetAux_ok rest pos (idx + 1) (seen + 1) { ctx with used := ctx.used + 1 }
          hle' hrest]
        rw [hchg]
        have hus : ctx.used + 1 + offsetChargesAux rest pos (seen + 1) =
            ctx.used + (1 + offsetChargesAux rest pos (seen + 1)) := by omega
        rw [hus]

private theorem charOffsetAux_err :
    forall (bytes : List UInt8) (pos idx seen : Nat) (ctx : WorkCtx),
      seen <= pos ->
      ctx.used <= ctx.limit ->
      ctx.limit < ctx.used + offsetChargesAux bytes pos seen ->
      charOffsetAux workChargeModel bytes pos idx seen ctx = .error .work
  | [], _, _, _, ctx, _, hle, hlt => by
    simp only [offsetChargesAux, List.filter_nil, List.length_nil, Nat.not_lt_zero, ite_false,
      Nat.add_zero] at hlt
    omega
  | b :: rest, pos, idx, seen, ctx, hseen, _, hlt => by
    rw [charOffsetAux]
    by_cases h1 : ctx.used + 1 <= ctx.limit
    . rw [workChargeModel_ok h1]
      dsimp only
      cases hs : startsCharacter b
      . have hchg := offsetChargesAux_false b rest pos seen hs
        simp only [Bool.false_eq_true, ite_false]
        apply charOffsetAux_err rest pos (idx + 1) seen { ctx with used := ctx.used + 1 } hseen h1
        dsimp only
        omega
      . by_cases hsp : seen = pos
        . subst hsp
          have hchg := offsetChargesAux_true_eq b rest seen hs
          omega
        . have hlt_sp : seen < pos := by omega
          have hle' : seen + 1 <= pos := by omega
          have hbeq : (seen == pos) = false := beq_eq_false_iff_ne.mpr hsp
          have hchg := offsetChargesAux_true_lt b rest pos seen hs hlt_sp
          simp only [ite_true, hbeq, Bool.false_eq_true, ite_false]
          apply charOffsetAux_err rest pos (idx + 1) (seen + 1)
            { ctx with used := ctx.used + 1 } hle' h1
          dsimp only
          omega
    . rw [workChargeModel_err h1]

/-! ## Charged copy helpers -/

private theorem copyKeys_ok {K : Type} :
    forall (ks : List K) (ctx : WorkCtx),
      ctx.used + ks.length <= ctx.limit ->
      copyKeys workChargeModel ks ctx =
        .ok (ks, { ctx with used := ctx.used + ks.length })
  | [], ctx, _ => by simp [copyKeys]
  | k :: rest, ctx, hle => by
    have h1 : ctx.used + 1 <= ctx.limit := by
      simp only [List.length_cons] at hle
      omega
    have hrest : (ctx.used + 1) + rest.length <= ctx.limit := by
      simp only [List.length_cons] at hle
      omega
    rw [copyKeys, workChargeModel_ok h1]
    dsimp only
    rw [copyKeys_ok rest { ctx with used := ctx.used + 1 } hrest]
    simp only [List.length_cons]
    have hus : ctx.used + 1 + rest.length = ctx.used + (rest.length + 1) := by omega
    rw [hus]

private theorem copyKeys_err {K : Type} :
    forall (ks : List K) (ctx : WorkCtx),
      ctx.used <= ctx.limit ->
      ctx.limit < ctx.used + ks.length ->
      copyKeys workChargeModel ks ctx = .error .work
  | [], ctx, hle, hlt => by
    simp only [List.length_nil, Nat.add_zero] at hlt
    omega
  | k :: rest, ctx, _, hlt => by
    rw [copyKeys]
    by_cases h1 : ctx.used + 1 <= ctx.limit
    . rw [workChargeModel_ok h1]
      dsimp only
      have hrest : ctx.limit < (ctx.used + 1) + rest.length := by
        simp only [List.length_cons] at hlt
        omega
      rw [copyKeys_err rest { ctx with used := ctx.used + 1 } h1 hrest]
    . rw [workChargeModel_err h1]

mutual
private theorem copyTree_ok {A : Type} :
    forall (t : Tree A) (ctx : WorkCtx),
      ctx.used + copyTreeWork t <= ctx.limit ->
      copyTree workChargeModel id t ctx =
        .ok (t, { ctx with used := ctx.used + copyTreeWork t })
  | .atom a, ctx, _ => by simp [copyTree, copyTreeWork]
  | .text s, ctx, _ => by simp [copyTree, copyTreeWork]
  | .list cs, ctx, hle => by
    simp only [copyTreeWork] at hle
    simp only [copyTree, copyTreeWork]
    rw [copyItems_ok cs ctx hle]
    rfl
  | .tuple cs, ctx, hle => by
    simp only [copyTreeWork] at hle
    simp only [copyTree, copyTreeWork]
    rw [copyItems_ok cs ctx hle]
    rfl
  | .record ks cs, ctx, hle => by
    simp only [copyTreeWork] at hle
    have hk : ctx.used + ks.length <= ctx.limit := by omega
    have hcs : (ctx.used + ks.length) + copyItemsWork cs <= ctx.limit := by omega
    simp only [copyTree, copyKeys_ok ks ctx hk]
    rw [copyItems_ok cs { ctx with used := ctx.used + ks.length } hcs]
    simp only [finish, copyTreeWork]
    have hus : ctx.used + ks.length + copyItemsWork cs =
        ctx.used + (ks.length + copyItemsWork cs) := by omega
    rw [hus]
  | .map ks cs, ctx, hle => by
    simp only [copyTreeWork] at hle
    have hk : ctx.used + ks.length <= ctx.limit := by omega
    have hcs : (ctx.used + ks.length) + copyItemsWork cs <= ctx.limit := by omega
    simp only [copyTree, copyKeys_ok ks ctx hk]
    rw [copyItems_ok cs { ctx with used := ctx.used + ks.length } hcs]
    simp only [finish, copyTreeWork]
    have hus : ctx.used + ks.length + copyItemsWork cs =
        ctx.used + (ks.length + copyItemsWork cs) := by omega
    rw [hus]

private theorem copyItems_ok {A : Type} :
    forall (items : List (Tree A)) (ctx : WorkCtx),
      ctx.used + copyItemsWork items <= ctx.limit ->
      copyItems workChargeModel id items ctx =
        .ok (items, { ctx with used := ctx.used + copyItemsWork items })
  | [], ctx, hle => by
    simp only [copyItemsWork] at hle
    rw [copyItems, workChargeModel_ok hle]
    rfl
  | t :: rest, ctx, hle => by
    simp only [copyItemsWork] at hle
    have h1 : ctx.used + 1 <= ctx.limit := by omega
    have ht : (ctx.used + 1) + copyTreeWork t <= ctx.limit := by omega
    have hrest : ((ctx.used + 1) + copyTreeWork t) + copyItemsWork rest <= ctx.limit := by omega
    rw [copyItems, workChargeModel_ok h1]
    dsimp only
    rw [copyTree_ok t { ctx with used := ctx.used + 1 } ht]
    dsimp only
    rw [copyItems_ok rest { ctx with used := (ctx.used + 1) + copyTreeWork t } hrest]
    simp only [copyItemsWork]
    have hus : ctx.used + 1 + copyTreeWork t + copyItemsWork rest =
        ctx.used + (1 + copyTreeWork t + copyItemsWork rest) := by omega
    rw [hus]
end

mutual
private theorem copyTree_err {A : Type} :
    forall (t : Tree A) (ctx : WorkCtx),
      ctx.used <= ctx.limit ->
      ctx.limit < ctx.used + copyTreeWork t ->
      copyTree workChargeModel id t ctx = .error .work
  | .atom _, ctx, hle, hlt => by simp [copyTreeWork] at hlt; omega
  | .text _, ctx, hle, hlt => by simp [copyTreeWork] at hlt; omega
  | .list cs, ctx, hle, hlt => by
    simp only [copyTreeWork] at hlt
    simp only [copyTree]
    rw [copyItems_err cs ctx hle hlt]
  | .tuple cs, ctx, hle, hlt => by
    simp only [copyTreeWork] at hlt
    simp only [copyTree]
    rw [copyItems_err cs ctx hle hlt]
  | .record ks cs, ctx, hle, hlt => by
    simp only [copyTreeWork] at hlt
    simp only [copyTree]
    by_cases hk : ctx.used + ks.length <= ctx.limit
    . rw [copyKeys_ok ks ctx hk]
      dsimp only
      have hcs : ctx.limit < (ctx.used + ks.length) + copyItemsWork cs := by omega
      rw [copyItems_err cs { ctx with used := ctx.used + ks.length } hk hcs]
    . have hk_lt : ctx.limit < ctx.used + ks.length := by omega
      rw [copyKeys_err ks ctx hle hk_lt]
  | .map ks cs, ctx, hle, hlt => by
    simp only [copyTreeWork] at hlt
    simp only [copyTree]
    by_cases hk : ctx.used + ks.length <= ctx.limit
    . rw [copyKeys_ok ks ctx hk]
      dsimp only
      have hcs : ctx.limit < (ctx.used + ks.length) + copyItemsWork cs := by omega
      rw [copyItems_err cs { ctx with used := ctx.used + ks.length } hk hcs]
    . have hk_lt : ctx.limit < ctx.used + ks.length := by omega
      rw [copyKeys_err ks ctx hle hk_lt]

private theorem copyItems_err {A : Type} :
    forall (items : List (Tree A)) (ctx : WorkCtx),
      ctx.used <= ctx.limit ->
      ctx.limit < ctx.used + copyItemsWork items ->
      copyItems workChargeModel id items ctx = .error .work
  | [], ctx, _, hlt => by
    simp only [copyItemsWork] at hlt
    have hnot : Not (ctx.used + 1 <= ctx.limit) := by omega
    rw [copyItems, workChargeModel_err hnot]
  | t :: rest, ctx, _, hlt => by
    simp only [copyItemsWork] at hlt
    rw [copyItems]
    by_cases h1 : ctx.used + 1 <= ctx.limit
    . rw [workChargeModel_ok h1]
      dsimp only
      by_cases ht : (ctx.used + 1) + copyTreeWork t <= ctx.limit
      . rw [copyTree_ok t { ctx with used := ctx.used + 1 } ht]
        dsimp only
        have hrest : ctx.limit < ((ctx.used + 1) + copyTreeWork t) + copyItemsWork rest := by omega
        rw [copyItems_err rest { ctx with used := (ctx.used + 1) + copyTreeWork t } ht hrest]
      . have ht_lt : ctx.limit < (ctx.used + 1) + copyTreeWork t := by omega
        rw [copyTree_err t { ctx with used := ctx.used + 1 } h1 ht_lt]
    . rw [workChargeModel_err h1]
end

/-! ## Infallible equality walk helpers -/

private theorem compareChars_eq_iff :
    forall a b : List Char, compareChars a b = .eq <-> a = b
  | [], [] => by simp [compareChars]
  | [], _ :: _ => by simp [compareChars]
  | _ :: _, [] => by simp [compareChars]
  | c :: cs, d :: ds => by
    simp only [compareChars, List.cons.injEq]
    by_cases h1 : c.val < d.val
    . have hne : Not (c = d) := fun h => by subst h; exact Nat.lt_irrefl _ h1
      simp [h1, hne]
    . by_cases h2 : d.val < c.val
      . have hne : Not (c = d) := fun h => by subst h; exact Nat.lt_irrefl _ h2
        simp [h1, h2, hne]
      . have hcd : c = d := by
          apply Char.ext
          apply uint32_eq_of_toNat
          have h1' : Not (c.val.toNat < d.val.toNat) := h1
          have h2' : Not (d.val.toNat < c.val.toNat) := h2
          omega
        simp [hcd, compareChars_eq_iff cs ds]

private theorem compareString_eq_iff (a b : String) :
    compareString a b = .eq <-> a = b := by
  rw [compareString, compareChars_eq_iff]
  exact Iff.intro String.ext (congrArg String.toList)

private theorem compareBool_eq_iff (a b : Bool) : compareBool a b = .eq <-> a = b := by
  cases a <;> cases b <;> simp [compareBool]

private theorem int_compare_eq_iff (a b : Int) : compare a b = .eq <-> a = b := by
  simp only [compare, compareOfLessAndEq]
  split_ifs <;> simp <;> omega

private theorem mapKey_cmp_eq_iff (a b : MapKey) : MapKey.cmp a b = .eq <-> a = b := by
  cases a <;> cases b
  . simp [MapKey.cmp, compareBool_eq_iff]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, compareString_eq_iff]

private theorem sameKeysAux_infallible {K : Type} [DecidableEq K] (keyLen : K -> Nat)
    (keyCmp : K -> K -> Ordering) (heq : forall a b, keyCmp a b = .eq <-> a = b) :
    forall (xs ys : List K),
      sameKeysAux infallibleChargeModel keyLen keyCmp xs ys () = .ok (decide (xs = ys), ())
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
    rw [sameKeysAux, compareKeys, infallibleChargeModel_charge]
    dsimp only
    cases hc : keyCmp a b
    . have hne : Not (a = b) := fun h => by
        have h' := (heq a b).mpr h
        rw [hc] at h'
        cases h'
      simp [hne]
    . have hab : a = b := (heq a b).mp hc
      subst hab
      dsimp only
      rw [sameKeysAux_infallible keyLen keyCmp heq xs ys]
      simp
    . have hne : Not (a = b) := fun h => by
        have h' := (heq a b).mpr h
        rw [hc] at h'
        cases h'
      simp [hne]

private theorem sameKeys_infallible {K : Type} [DecidableEq K] (keyLen : K -> Nat)
    (keyCmp : K -> K -> Ordering) (heq : forall a b, keyCmp a b = .eq <-> a = b)
    (xs ys : List K) :
    sameKeys infallibleChargeModel keyLen keyCmp xs ys () = .ok (decide (xs = ys), ()) := by
  simp only [sameKeys]
  by_cases hlen : xs.length = ys.length
  . simp [hlen, sameKeysAux_infallible keyLen keyCmp heq xs ys]
  . have hne : Not (xs = ys) := fun h => hlen (congrArg List.length h)
    simp [hlen, hne]

private theorem truth_and_assoc (a b c : Truth) :
    Truth.and (Truth.and a b) c = Truth.and a (Truth.and b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem truth_and_true_left (a : Truth) : Truth.and .true a = a := by
  cases a <;> rfl

private theorem truth_and_true_right (a : Truth) : Truth.and a .true = a := by
  cases a <;> rfl

private theorem truth_and_false_left (a : Truth) : Truth.and .false a = .false := by
  cases a <;> rfl

private theorem truth_and_false_right (a : Truth) : Truth.and a .false = .false := by
  cases a <;> rfl

private theorem treeListToVals_length {A : Type} :
    forall ts : List (Tree A), (treeListToVals ts).length = ts.length
  | [] => rfl
  | _ :: rest => by simp [treeListToVals, treeListToVals_length rest]

private theorem equalList_length_ne {A : Type} (eq : A -> A -> Truth) :
    forall xs ys : List (Val A), Not (xs.length = ys.length) -> equalList eq xs ys = .false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => by simp [equalList]
  | _ :: _, [], _ => by simp [equalList]
  | _ :: xs, _ :: ys, h => by
    have h' : Not (xs.length = ys.length) := fun he => h (by simp [he])
    simp only [equalList, equalList_length_ne eq xs ys h', truth_and_false_right]

private theorem equalRecord_length_ne {A : Type} (eq : A -> A -> Truth) :
    forall xs ys : List (Prod String (Val A)),
      Not (xs.length = ys.length) -> equalRecord eq xs ys = .false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => by simp [equalRecord]
  | _ :: _, [], _ => by simp [equalRecord]
  | (_, _) :: xs, (_, _) :: ys, h => by
    have h' : Not (xs.length = ys.length) := fun he => h (by simp [he])
    simp only [equalRecord, equalRecord_length_ne eq xs ys h', truth_and_false_right]

private theorem equalMap_length_ne {A : Type} (eq : A -> A -> Truth) :
    forall xs ys : List (Prod MapKey (Val A)),
      Not (xs.length = ys.length) -> equalMap eq xs ys = .false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => by simp [equalMap]
  | _ :: _, [], _ => by simp [equalMap]
  | (_, _) :: xs, (_, _) :: ys, h => by
    have h' : Not (xs.length = ys.length) := fun he => h (by simp [he])
    simp only [equalMap, equalMap_length_ne eq xs ys h', truth_and_false_right]

private theorem equalRecord_zip_eq {A : Type} (eq : A -> A -> Truth) :
    forall (ks : List String) (xs ys : List (Val A)),
      ks.length = xs.length -> xs.length = ys.length ->
      equalRecord eq (ks.zip xs) (ks.zip ys) = equalList eq xs ys
  | [], [], [], _, _ => by simp [equalRecord, equalList]
  | k :: ks, x :: xs, y :: ys, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [List.zip_cons_cons, equalRecord, equalList, Truth.ofDecide, ite_true,
      truth_and_true_left, equalRecord_zip_eq eq ks xs ys h1 h2]
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | [], [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

private theorem equalRecord_zip_ne {A : Type} (eq : A -> A -> Truth) :
    forall (ks ls : List String) (xs ys : List (Val A)),
      ks.length = xs.length -> ls.length = ys.length -> xs.length = ys.length ->
      Not (ks = ls) ->
      equalRecord eq (ks.zip xs) (ls.zip ys) = .false
  | [], [], [], [], _, _, _, hne => absurd rfl hne
  | k :: ks, l :: ls, x :: xs, y :: ys, h1, h2, h3, hne => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
    simp only [List.zip_cons_cons, equalRecord]
    by_cases hkl : k = l
    . subst hkl
      have hne' : Not (ks = ls) := fun h => hne (by rw [h])
      rw [equalRecord_zip_ne eq ks ls xs ys h1 h2 h3 hne', truth_and_false_right]
    . simp [Truth.ofDecide, hkl, truth_and_false_left]
  | [], _ :: _, _, _, h1, h2, h3, _ => by simp at h1 h2 h3; omega
  | _ :: _, [], _, _, h1, h2, h3, _ => by simp at h1 h2 h3; omega
  | [], [], _ :: _, _, h1, _, _, _ => by simp at h1
  | [], [], [], _ :: _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, [], _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2

private theorem equalMap_zip_eq {A : Type} (eq : A -> A -> Truth) :
    forall (ks : List MapKey) (xs ys : List (Val A)),
      ks.length = xs.length -> xs.length = ys.length ->
      equalMap eq (ks.zip xs) (ks.zip ys) = equalList eq xs ys
  | [], [], [], _, _ => by simp [equalMap, equalList]
  | k :: ks, x :: xs, y :: ys, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [List.zip_cons_cons, equalMap, equalList, Truth.ofDecide, ite_true,
      truth_and_true_left, equalMap_zip_eq eq ks xs ys h1 h2]
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | [], [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

private theorem equalMap_zip_ne {A : Type} (eq : A -> A -> Truth) :
    forall (ks ls : List MapKey) (xs ys : List (Val A)),
      ks.length = xs.length -> ls.length = ys.length -> xs.length = ys.length ->
      Not (ks = ls) ->
      equalMap eq (ks.zip xs) (ls.zip ys) = .false
  | [], [], [], [], _, _, _, hne => absurd rfl hne
  | k :: ks, l :: ls, x :: xs, y :: ys, h1, h2, h3, hne => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
    simp only [List.zip_cons_cons, equalMap]
    by_cases hkl : k = l
    . subst hkl
      have hne' : Not (ks = ls) := fun h => hne (by rw [h])
      rw [equalMap_zip_ne eq ks ls xs ys h1 h2 h3 hne', truth_and_false_right]
    . simp [Truth.ofDecide, hkl, truth_and_false_left]
  | [], _ :: _, _, _, h1, h2, h3, _ => by simp at h1 h2 h3; omega
  | _ :: _, [], _, _, h1, h2, h3, _ => by simp at h1 h2 h3; omega
  | [], [], _ :: _, _, h1, _, _, _ => by simp at h1
  | [], [], [], _ :: _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, [], _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2

mutual
private theorem equalTree_infallible {A : Type} (eq : A -> A -> Truth) (mapKeyLen : MapKey -> Nat) :
    forall (t1 t2 : Tree A) (acc : Truth),
      t1.Valid -> t2.Valid -> Not (acc = .false) ->
      equalTree infallibleChargeModel (pureAtomSame eq) mapKeyLen t1 t2 acc () =
        .ok (Truth.and acc (equal eq t1.toVal t2.toVal), ())
  | .atom p, .atom q, acc, _, _, hacc => by
    simp only [equalTree, pureAtomSame, Tree.toVal, equal]
    cases heq : eq p q <;> cases acc <;> simp_all [Truth.and]
  | .text a, .text b, acc, _, _, _ => by
    rw [equalTree, infallibleChargeModel_charge]
    dsimp only
    simp only [Tree.toVal, equal, Truth.ofDecide]
    by_cases hab : a = b
    . subst hab
      simp [truth_and_true_right]
    . have hlist : Not (a.toList = b.toList) := fun h => hab (String.ext h)
      have hbeq : (a == b) = false := beq_eq_false_iff_ne.mpr hab
      simp [hbeq, hlist, truth_and_false_right]
  | .list cs, .list ds, acc, hv1, hv2, hacc => by
    simp only [equalTree, Tree.toVal, equal]
    by_cases hlen : cs.length = ds.length
    . simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact equalWalk_infallible eq mapKeyLen cs ds acc hv1 hv2 hlen hacc
    . have hne : (cs.length != ds.length) = true := bne_iff_ne.mpr hlen
      have hval_ne : Not ((treeListToVals cs).length = (treeListToVals ds).length) := by
        simpa [treeListToVals_length] using hlen
      simp [hne, equalList_length_ne eq _ _ hval_ne, truth_and_false_right]
  | .tuple cs, .tuple ds, acc, hv1, hv2, hacc => by
    simp only [equalTree, Tree.toVal, equal]
    by_cases hlen : cs.length = ds.length
    . simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact equalWalk_infallible eq mapKeyLen cs ds acc hv1 hv2 hlen hacc
    . have hne : (cs.length != ds.length) = true := bne_iff_ne.mpr hlen
      have hval_ne : Not ((treeListToVals cs).length = (treeListToVals ds).length) := by
        simpa [treeListToVals_length] using hlen
      simp [hne, equalList_length_ne eq _ _ hval_ne, truth_and_false_right]
  | .record ks cs, .record ls ds, acc, hv1, hv2, hacc => by
    have hkc := hv1.1
    have hvc := hv1.2
    have hld := hv2.1
    have hvd := hv2.2
    simp only [equalTree, Tree.toVal, equal]
    by_cases hlen : cs.length = ds.length
    . simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false,
        sameKeys_infallible stringKeyLen compareString compareString_eq_iff]
      by_cases hkl : ks = ls
      . subst hkl
        simp only [decide_true]
        rw [equalWalk_infallible eq mapKeyLen cs ds acc hvc hvd hlen hacc]
        rw [equalRecord_zip_eq eq ks (treeListToVals cs) (treeListToVals ds)
          (by rw [treeListToVals_length]; exact hkc)
          (by rw [treeListToVals_length, treeListToVals_length]; exact hlen)]
      . simp only [decide_eq_false hkl]
        rw [equalRecord_zip_ne eq ks ls (treeListToVals cs) (treeListToVals ds)
          (by rw [treeListToVals_length]; exact hkc)
          (by rw [treeListToVals_length]; exact hld)
          (by rw [treeListToVals_length, treeListToVals_length]; exact hlen)
          hkl, truth_and_false_right]
    . have hne : (cs.length != ds.length) = true := bne_iff_ne.mpr hlen
      have hzip_ne : Not ((ks.zip (treeListToVals cs)).length = (ls.zip (treeListToVals ds)).length) := by
        simp [List.length_zip, treeListToVals_length, hkc, hld, hlen]
      simp [hne, equalRecord_length_ne eq _ _ hzip_ne, truth_and_false_right]
  | .map ks cs, .map ls ds, acc, hv1, hv2, hacc => by
    have hkc := hv1.1
    have hvc := hv1.2
    have hld := hv2.1
    have hvd := hv2.2
    simp only [equalTree, Tree.toVal, equal]
    by_cases hlen : cs.length = ds.length
    . simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false,
        sameKeys_infallible mapKeyLen MapKey.cmp mapKey_cmp_eq_iff]
      by_cases hkl : ks = ls
      . subst hkl
        simp only [decide_true]
        rw [equalWalk_infallible eq mapKeyLen cs ds acc hvc hvd hlen hacc]
        rw [equalMap_zip_eq eq ks (treeListToVals cs) (treeListToVals ds)
          (by rw [treeListToVals_length]; exact hkc)
          (by rw [treeListToVals_length, treeListToVals_length]; exact hlen)]
      . simp only [decide_eq_false hkl]
        rw [equalMap_zip_ne eq ks ls (treeListToVals cs) (treeListToVals ds)
          (by rw [treeListToVals_length]; exact hkc)
          (by rw [treeListToVals_length]; exact hld)
          (by rw [treeListToVals_length, treeListToVals_length]; exact hlen)
          hkl, truth_and_false_right]
    . have hne : (cs.length != ds.length) = true := bne_iff_ne.mpr hlen
      have hzip_ne : Not ((ks.zip (treeListToVals cs)).length = (ls.zip (treeListToVals ds)).length) := by
        simp [List.length_zip, treeListToVals_length, hkc, hld, hlen]
      simp [hne, equalMap_length_ne eq _ _ hzip_ne, truth_and_false_right]
  | .atom _, .text _, acc, _, _, _ | .atom _, .list _, acc, _, _, _ | .atom _, .tuple _, acc, _, _, _
  | .atom _, .record _ _, acc, _, _, _ | .atom _, .map _ _, acc, _, _, _
  | .text _, .atom _, acc, _, _, _ | .text _, .list _, acc, _, _, _ | .text _, .tuple _, acc, _, _, _
  | .text _, .record _ _, acc, _, _, _ | .text _, .map _ _, acc, _, _, _
  | .list _, .atom _, acc, _, _, _ | .list _, .text _, acc, _, _, _ | .list _, .tuple _, acc, _, _, _
  | .list _, .record _ _, acc, _, _, _ | .list _, .map _ _, acc, _, _, _
  | .tuple _, .atom _, acc, _, _, _ | .tuple _, .text _, acc, _, _, _ | .tuple _, .list _, acc, _, _, _
  | .tuple _, .record _ _, acc, _, _, _ | .tuple _, .map _ _, acc, _, _, _
  | .record _ _, .atom _, acc, _, _, _ | .record _ _, .text _, acc, _, _, _ | .record _ _, .list _, acc, _, _, _
  | .record _ _, .tuple _, acc, _, _, _ | .record _ _, .map _ _, acc, _, _, _
  | .map _ _, .atom _, acc, _, _, _ | .map _ _, .text _, acc, _, _, _ | .map _ _, .list _, acc, _, _, _
  | .map _ _, .tuple _, acc, _, _, _ | .map _ _, .record _ _, acc, _, _, _ => by
    simp [equalTree, Tree.toVal, equal, truth_and_false_right]

private theorem equalWalk_infallible {A : Type} (eq : A -> A -> Truth) (mapKeyLen : MapKey -> Nat) :
    forall (left right : List (Tree A)) (acc : Truth),
      TreeListValid left -> TreeListValid right ->
      left.length = right.length -> Not (acc = .false) ->
      equalWalk infallibleChargeModel (pureAtomSame eq) mapKeyLen left right acc () =
        .ok (Truth.and acc (equalList eq (treeListToVals left) (treeListToVals right)), ())
  | [], [], acc, _, _, _, _ => by
    rw [equalWalk, infallibleChargeModel_charge]
    dsimp only
    simp [treeListToVals, equalList, truth_and_true_right]
  | x :: xs, y :: ys, acc, hvx_all, hvy_all, hlen, hacc => by
    have hvx := hvx_all.1
    have hvxs := hvx_all.2
    have hvy := hvy_all.1
    have hvys := hvy_all.2
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [equalWalk, infallibleChargeModel_charge]
    dsimp only
    simp only [treeListToVals, equalList]
    rw [equalTree_infallible eq mapKeyLen x y acc hvx hvy hacc]
    cases hnext : Truth.and acc (equal eq x.toVal y.toVal)
    . dsimp only
      rw [<- truth_and_assoc, hnext, truth_and_false_left]
    . dsimp only
      rw [equalWalk_infallible eq mapKeyLen xs ys .true hvxs hvys hlen (by decide)]
      rw [<- truth_and_assoc, hnext]
    . dsimp only
      rw [equalWalk_infallible eq mapKeyLen xs ys .unknown hvxs hvys hlen (by decide)]
      rw [<- truth_and_assoc, hnext]
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
end

/-- Proves `TextScanAndSliceBounds`. -/
public theorem textScanAndSliceBounds : TextScanAndSliceBounds := by
  refine And.intro startsCharacter_iff (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_)))))
  . intro bytes ctx
    refine And.intro ?_ ?_
    . intro hle
      simpa [charCount] using charCountAux_ok bytes 0 ctx hle
    . intro hle hlt
      exact charCountAux_err bytes 0 ctx hle hlt
  . intro bytes pos
    simpa [nthStartOffset] using nthStartOffsetAux_spec bytes pos 0 (Nat.zero_le pos)
  . intro bytes pos ctx
    have hchg : offsetChargesAux bytes pos 0 = offsetCharges bytes pos := by
      simp [offsetChargesAux, offsetCharges, nthStartOffset]
    refine And.intro ?_ ?_
    . intro hle
      rw [<- hchg] at hle
      rw [<- hchg]
      exact charOffsetAux_ok bytes pos 0 0 ctx (Nat.zero_le pos) hle
    . intro hle hlt
      rw [<- hchg] at hlt
      exact charOffsetAux_err bytes pos 0 0 ctx (Nat.zero_le pos) hle hlt
  . intro a b
    simp only [smaller, Nat.min_def]
    split_ifs <;> omega
  . intro len lo hi
    simp only [sliceBounds]
    refine And.intro ?_ (And.intro ?_ ?_)
    . by_cases h1 : len < hi
      . simp [h1]
      . by_cases h2 : hi < lo <;> simp [h1, h2]
    . by_cases h1 : len < hi
      . have hnot : Not (hi <= len) := by omega
        simp [h1, hnot]
      . have hle : hi <= len := by omega
        by_cases h2 : hi < lo <;> simp [h1, hle, h2]
    . by_cases h1 : len < hi
      . have hnot : Not (hi <= len) := by omega
        simp [h1, hnot]
      . have hle1 : hi <= len := by omega
        by_cases h2 : hi < lo
        . have hnot2 : Not (lo <= hi) := by omega
          simp [h1, h2, hnot2]
        . have hle2 : lo <= hi := by omega
          simp [h1, h2, hle1, hle2]
  . intro B xs lo hi
    simp only [sliceBounds, sliceList]
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro h
      by_cases h1 : xs.length < hi
      . simp [h1]
      . by_cases h2 : hi < lo <;> simp [h1, h2] at h
    . intro h
      by_cases h1 : xs.length < hi
      . simp [h1] at h
      . by_cases h2 : hi < lo
        . simp [h1, h2]
        . simp [h1, h2] at h
    . intro h
      by_cases h1 : xs.length < hi
      . simp [h1] at h
      . by_cases h2 : hi < lo
        . simp [h1, h2] at h
        . exact Exists.intro ((xs.drop lo).take (hi - lo)) (by simp [h1, h2])

/-- Proves `TreeTraversalAndKeyCompare`. -/
public theorem treeTraversalAndKeyCompare : TreeTraversalAndKeyCompare := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  . intro K keyLen keyCmp a b ctx
    simp only [compareKeys, workChargeModel]
    refine And.intro ?_ ?_
    . intro hle
      simp [hle]
    . intro hlt
      have hnot : Not (ctx.used + (smaller (keyLen a) (keyLen b) + 1) <= ctx.limit) := by omega
      simp [hnot]
  . intro Ctx Err K M keyLen keyCmp a b ctx e herr
    simp [compareKeys, herr]
  . intro A cs rks mks
    exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  . intro A items ctx
    exact And.intro (copyItems_ok items ctx) (copyItems_err items ctx)
  . intro A Ctx Err M dup items ctx e herr
    cases items <;> simp [copyItems, herr]
  . intro A Ctx Err M same mapKeyLen left right ctx hne
    have hb : (left.length != right.length) = true := bne_iff_ne.mpr hne
    simp [equalItems, hb]
  . intro A Ctx Err M same mapKeyLen left right acc ctx e hlen herr
    cases left <;> cases right
    . simp [equalWalk, herr]
    . simp at hlen
    . simp at hlen
    . simp [equalWalk, herr]
  . intro A eq mapKeyLen left right hvl hvr
    simp only [equalItems]
    by_cases hlen : left.length = right.length
    . simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [equalWalk_infallible eq mapKeyLen left right .true hvl hvr hlen (by decide)]
      rw [truth_and_true_left]
    . have hb : (left.length != right.length) = true := bne_iff_ne.mpr hlen
      have hval_ne : Not ((treeListToVals left).length = (treeListToVals right).length) := by
        simpa [treeListToVals_length] using hlen
      simp [hb, equalList_length_ne eq _ _ hval_ne]

end Kalyx.Proofs.Value.TreeText
