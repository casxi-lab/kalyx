module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Analytic
import Kalyx.Proofs.Registry.Cuts
import Kalyx.Proofs.Registry.Roots
import Kalyx.Proofs.Registry.Slots
import Kalyx.Proofs.Registry.Symmetries
import Kalyx.Proofs.Registry.Values
import Kalyx.Proofs.Registry.Verified
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the rejected registries

Proves `FalseFactsRejected` of `Kalyx.Statements.Registry.Items`.

* A change of a table is described for every table and every fact: a label of the
  changed table is the old one or the changed one, and so is an entry of the
  identity list (`label_replace`, `mem_identities_replace`). So the 40 changed
  tables are not evaluated.
* A changed fact is in the verified set of its table because its label states
  something (`mem_facts_replace`), and in that of the registry it is not, since
  every fact there holds.
* Each of the 40 facts is false: most fail at one point, such as 0, 1, -1 or
  `i`, and the others contradict what the registry says of the same record.
-/

namespace Kalyx.Proofs.Registry.Rejections

open Kalyx.Spec.Registry
open Kalyx.Spec.Terms (zpowMeaning)
open Kalyx.Statements.Registry (FalseFactsRejected)

/-! ## The change of a table -/

/-- What a changed label does to an item of its record. -/
private def put (label x : Label) : Label := if x.slot = label.slot then label else x

private theorem slot_put (label x : Label) : (put label x).slot = x.slot := by
  by_cases h : x.slot = label.slot
  · rw [put, ite_eq_left h, h]
  · rw [put, ite_eq_right h]

/-- The item of a slot after the change of a label of the same record. -/
private theorem find?_replace (table : Table) (key : Key) (label : Label) (slot : Slot) :
    ((table.replace (.cell key label)).items key).find? (·.slot = slot) =
      ((table.items key).find? (·.slot = slot)).map (put label) := by
  have h : (table.replace (.cell key label)).items key = (table.items key).map (put label) :=
    ite_eq_left rfl
  have hp : ((fun x : Label => decide (x.slot = slot)) ∘ put label) =
      fun x => decide (x.slot = slot) :=
    funext fun x => by simp only [Function.comp_apply, slot_put]
  rw [h, List.find?_map, hp]

/-- A label of a changed table is the old one or the changed one. -/
private theorem label_replace (table : Table) (fact : Fact) (key : Key) (slot : Slot) :
    (table.replace fact).label key slot = table.label key slot ∨
      fact = .cell key ((table.replace fact).label key slot) := by
  cases fact with
  | identity _ => exact .inl rfl
  | cell k label =>
    by_cases hk : key = k
    · subst hk
      unfold Table.label
      rw [find?_replace]
      cases (table.items key).find? (·.slot = slot) with
      | none => exact .inl rfl
      | some l =>
        by_cases hl : l.slot = label.slot
        · have h : put label l = label := ite_eq_left hl
          exact .inr (congrArg (Fact.cell key) h.symm)
        · have h : put label l = l := ite_eq_right hl
          exact .inl h
    · have h : (table.replace (.cell k label)).items key = table.items key := ite_eq_right hk
      exact .inl (by rw [Table.label, h, Table.label])

/-- The identities of a changed table have the same names in the same order. -/
private theorem map_id_replace (table : Table) (fact : Fact) :
    (table.replace fact).identities.map (·.id) = table.identities.map (·.id) := by
  cases fact with
  | cell _ _ => rfl
  | identity entry =>
    refine List.map_map.trans (List.map_congr_left fun e _ => ?_)
    by_cases h : e.id = entry.id
    · exact (congrArg IdentityEntry.id (ite_eq_left h)).trans h.symm
    · exact congrArg IdentityEntry.id (ite_eq_right h)

/-- An identity of a changed table is an old one or the changed one. -/
private theorem mem_identities_replace (table : Table) (fact : Fact) :
    ∀ entry ∈ (table.replace fact).identities,
      entry ∈ table.identities ∨ fact = .identity entry := by
  cases fact with
  | cell _ _ => exact fun _ => .inl
  | identity entry =>
    intro e h
    obtain ⟨d, hd, he⟩ := List.mem_map.1 h
    by_cases hi : d.id = entry.id
    · exact .inr (congrArg Fact.identity ((ite_eq_left hi).symm.trans he))
    · have h1 : d = e := (ite_eq_right hi).symm.trans he
      exact .inl (h1 ▸ hd)

/-! ## The changed facts -/

/-- A changed label that states something, in a slot of the verified set, or a
changed entry with a name of the identity list. -/
private def stated : Fact → Bool
  | .cell _ label => label.slot ∉ exemptSlots ∧ label.slot ≠ .expansion ∧
    label ∉ [.atZero .noValue, .atOne .noValue, .atMinusOne .noValue, .atUnit .noValue,
      .family .noFamily, .signRule .noSignRule, .principalRange .singleValued,
      .taylorModel .notEligible] ∧
    label ≠ .quarterTurns QuarterTable.none
  | .identity entry => ∃ e ∈ registry.identities, e.id = entry.id

/-- Such a fact is in the verified set of the changed registry. -/
private theorem mem_facts_replace {fact : Fact} (h : stated fact = true) :
    fact ∈ (registry.replace fact).facts := by
  cases fact with
  | cell key label =>
    obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
    have hl : (registry.replace (.cell key label)).label key label.slot = label := by
      unfold Table.label
      rw [find?_replace]
      cases hf : (registry.items key).find? (·.slot = label.slot) with
      | none =>
        exact absurd ((Slots.exemptSlotsEmpty.2.2.2.2.2.2 key label.slot).1
          (congrArg (fun o : Option Label => o.getD (.empty label.slot)) hf)) h1
      | some l =>
        have hs : l.slot = label.slot := of_decide_eq_true
          (List.find?_some (p := fun x : Label => decide (x.slot = label.slot)) hf)
        have hp : put label l = label := ite_eq_left hs
        exact hp
    have hm := Verified.cell_mem_facts (table := registry.replace (.cell key label)) (key := key)
      h1 h2 (by rw [hl]; exact h3) fun h5 => h4 (hl.symm.trans h5.1)
    rwa [hl] at hm
  | identity entry =>
    obtain ⟨e, he, hi⟩ := of_decide_eq_true h
    exact Verified.identity_mem_facts (List.mem_map.2 ⟨e, he, ite_eq_left hi⟩)

/-- The slot of a changed label. -/
private def slotOf : Fact → Option Slot
  | .cell _ label => some label.slot
  | .identity _ => none

/-- Every slot of the verified set has a changed label. -/
private theorem exists_label {slot : Slot} (h1 : slot ∉ exemptSlots) (h2 : slot ≠ .expansion) :
    ∃ key label, .cell key label ∈ falseFacts ++ otherFalseFacts ∧ label.slot = slot := by
  obtain ⟨fact, h, hs⟩ := (by decide +kernel : ∀ s ∈ Slot.all, s ∉ exemptSlots → s ≠ .expansion →
    ∃ fact ∈ falseFacts ++ otherFalseFacts, slotOf fact = some s) slot (mem_slots slot) h1 h2
  cases fact with
  | cell key label => exact ⟨key, label, h, Option.some_injective _ hs⟩
  | identity _ => exact (Option.some_ne_none slot hs.symm).elim

/-! ## Values that refute -/

private theorem pi_ne_zero : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero

private theorem I_im_ne_zero : Complex.I.im ≠ 0 := by
  rw [Complex.I_im]
  exact one_ne_zero

private theorem exp_ofReal_ne_one {x : ℝ} (hx : x ≠ 0) : Complex.exp x ≠ 1 := fun h =>
  hx ((Real.exp_eq_one_iff x).1 (Complex.ofReal_eq_one.1 ((Complex.ofReal_exp x).trans h)))

private theorem log_zero (n : ℕ) (v : ℂ) : Key.log.fn n 0 ≠ some v := fun h =>
  Option.some_ne_none v (h.symm.trans value_log_zero)

private theorem sqrt_neg_one : value .sqrt [-1] = some Complex.I := by
  rw [value_sqrt, root_neg_one_two]

private theorem acos_neg_one : value .acos [((-1 : ℝ) : ℂ)] = some (Real.pi : ℂ) :=
  (value_acos_ofReal (by norm_num) (by norm_num)).trans (by rw [Real.arccos_neg_one])

/-- A record has one value at a point, so two labels that name one agree. -/
private theorem number_unique {key : Key} {p : ℂ} {x y : PointValue} (hx : x.Holds key p)
    (hy : y.Holds key p) (h1 : x ≠ .noValue) (h2 : y ≠ .noValue) : x.number p = y.number p :=
  ((Or.resolve_left hx h1) 1 le_rfl).2.symm.trans ((Or.resolve_left hy h2) 1 le_rfl).2

private theorem not_noCut {key : Key} (h : key.HasJump) : ¬key.Every fun f => jumps f = ∅ := by
  obtain ⟨n, hn, u, hu⟩ := h
  intro h
  rw [h n hn] at hu
  exact Set.notMem_empty u hu

private theorem complexSet_eq {key : Key} {r : Region} (h : r.Holds key) :
    r.complex (key.fn 1) = complexSet (key.fn 1) := (h.2.2 1 le_rfl).2.2.1

/-! ## The facts that mutants of the code state -/

private theorem log_atZero : ¬PointValue.zero.Holds .log 0 := by
  rintro (h | h)
  · cases h
  · exact log_zero 1 0 (h 1 le_rfl).2

/-- The domain is not empty, but no point of it has a complex derivative. -/
private theorem asin_region : ¬Region.domain.Holds .asin := by
  intro h
  have h1 : (0 : ℂ) ∈ domainOf (Key.asin.fn 1) := isSome_asin.2 (by norm_num)
  have h2 : domainOf (Key.asin.fn 1) = complexSet (Key.asin.fn 1) := complexSet_eq h
  have h3 : complexSet (Key.asin.fn 1) = ∅ := complexSet_eq_empty fun _ h => (isSome_asin.1 h).1
  rw [h2, h3] at h1
  exact Set.notMem_empty _ h1

private theorem log_noCut : ¬Cut.noCut.Holds .log := fun h => not_noCut hasJump_log h

private theorem log_rootCut : ¬Cut.root.Holds .log := by
  intro h
  obtain ⟨-, -, h1, -⟩ := h 1 le_rfl
  exact log_zero 1 0 h1

private theorem sin_cut : ¬Cut.logarithm.Holds .sin := by
  intro h
  obtain ⟨-, -, h1⟩ := h 1 le_rfl
  exact Option.some_ne_none _ h1

/-- At the degree 1 there is no jump. -/
private theorem rootn_cut : ¬Cut.root.Holds .rootn := by
  intro h
  obtain ⟨h1, -⟩ := h 1 le_rfl
  have h2 := neg_one_mem_negativeReals
  rw [← h1, jumps_rootn_one] at h2
  exact Set.notMem_empty _ h2

/-- The region on real paths would hold 0, where a root has no derivative. -/
private theorem sqrt_region : ¬Region.offCutOrRealDomain.Holds .sqrt := by
  intro h
  have h1 : Region.real (Key.sqrt.fn 1) .offCutOrRealDomain ⊆ realSet (Key.sqrt.fn 1) :=
    (h.2.2 1 le_rfl).2.2.2.1
  rw [fn_sqrt_eq_rootn] at h1
  have h2 : ((0 : ℝ) : ℂ) ∈ domainOf (Key.rootn.fn 2) := isSome_rootn.2 ⟨2, one_le_two, rfl⟩
  exact zero_notMem_realSet_rootn le_rfl (h1 h2)

/-- The entry at `π` is 1, and the cosine there is -1. -/
private theorem cos_quarterTurns : ¬QuarterTable.Holds .cos ⟨.one, .zero, .one, .zero⟩ := by
  rintro ⟨-, -, h, -⟩
  have h1 : Complex.cos ((4 * (0 : ℤ) + (2 : ℤ)) * (Real.pi / 2)) = 1 :=
    Option.some_injective _ (h 1 le_rfl 0)
  have h2 : ((4 * (0 : ℤ) + (2 : ℤ)) * (Real.pi / 2) : ℂ) = Real.pi := by
    push_cast
    ring
  rw [h2, Complex.cos_pi] at h1
  norm_num at h1

private theorem exp_period : ¬Period.pi.Holds .exp := by
  intro h
  have h1 : Complex.exp (0 + Real.pi) = Complex.exp 0 := Option.some_injective _
    ((h 1 le_rfl Real.pi).2 ⟨1, by rw [Int.cast_one, one_mul, Period.generator]⟩ 0)
  rw [zero_add, Complex.exp_zero] at h1
  exact exp_ofReal_ne_one Real.pi_ne_zero h1

private theorem tan_domain : ¬Domain.total.Holds .tan := fun h =>
  isSome_tan.1 ((h [(Real.pi / 2 : ℂ)]).2 trivial) Complex.cos_pi_div_two

/-- At 1 the logarithm is 0, and its derivative is 1. -/
private theorem log_derivative : ¬Derivative.itself.Holds .log := by
  intro h
  have h1 : value .log [1] = some (1 : ℂ)⁻¹ :=
    (h 1 le_rfl).1 1 _ (hasComplexDeriv_log 1 Complex.one_mem_slitPlane)
  rw [value_log one_ne_zero, Complex.log_one, inv_one] at h1
  exact zero_ne_one (Option.some_injective _ h1)

private theorem cos_parity : ¬Parity.odd.Holds .cos := by
  intro h
  have h1 : Complex.cos (-0) = -1 * Complex.cos 0 + 0 := Option.some_injective _ (h 1 le_rfl 0)
  rw [neg_zero, Complex.cos_zero] at h1
  norm_num at h1

private theorem sqrt_signRule : ¬SignRule.modulus.Holds .sqrt := by
  intro h
  have h1 : value .sqrt [((-1 : ℝ) : ℂ)] = some ((-(-1) : ℝ) : ℂ) :=
    (h 1 le_rfl (-1)).2 (by norm_num)
  rw [neg_neg, Complex.ofReal_neg, Complex.ofReal_one, sqrt_neg_one] at h1
  have h2 := congrArg Complex.im (Option.some_injective _ h1)
  exact I_im_ne_zero (h2.trans Complex.one_im)

private theorem tan_quarterTurns :
    ¬QuarterTable.Holds .tan ⟨.zero, .noQuarterTurns, .zero, .undefined⟩ := by
  rintro ⟨-, h, -⟩
  exact h 1 le_rfl 0

/-- The region would hold -1, a jump. -/
private theorem log_region : ¬Region.domain.Holds .log := by
  intro h
  have h1 : (-1 : ℂ) ∈ domainOf (Key.log.fn 1) := isSome_log.2 (neg_ne_zero.2 one_ne_zero)
  have h2 : domainOf (Key.log.fn 1) = complexSet (Key.log.fn 1) := complexSet_eq h
  rw [h2] at h1
  refine (complexSet_subset h1).2 ?_
  rw [jumps_log]
  exact neg_one_mem_negativeReals

private theorem abs_region : ¬Region.offCutOrRealNonzero.Holds .abs := fun h =>
  not_noCut (h.1 (by decide)) (Cuts.cutsExact .abs).2.1

private theorem sin_period : ¬Period.noPeriod.Holds .sin := by
  intro h
  obtain ⟨m, hm⟩ := (h 1 le_rfl (2 * Real.pi)).1 fun u =>
    congrArg some (Complex.sin_add_two_pi u)
  exact mul_ne_zero two_ne_zero pi_ne_zero (hm.trans (mul_zero _))

private theorem abs_parity : ¬Parity.noParity.Holds .abs := by
  intro h
  have h1 : Parity.even.Holds .abs := (Symmetries.symmetries .abs).2.1
  exact h fun n hn => ⟨1, 0, h1 n hn⟩

private theorem expLog_unconditional :
    ¬IdentityEntry.Holds ⟨.expLog, .unconditional, .nonzero, [.exp, .log], 2⟩ := by
  intro h
  have h1 : ∀ u, (value .log [u]).bind (value .exp [·]) = some u := h.1 _ _ .expLog
  have h2 := h1 0
  rw [value_log_zero, Option.bind_none] at h2
  exact Option.some_ne_none _ h2.symm

private theorem falseFacts_false : ∀ fact ∈ falseFacts, ¬fact.Holds :=
  List.forall_iff_forall_mem.1 ⟨log_atZero, asin_region, log_noCut, log_rootCut, sin_cut, rootn_cut,
    sqrt_region, cos_quarterTurns, exp_period, tan_domain, log_derivative, cos_parity,
    sqrt_signRule, tan_quarterTurns, log_region, abs_region, sin_period, abs_parity,
    expLog_unconditional⟩

/-! ## The facts for the other slots -/

private theorem asin_support : ¬Support.complex.Holds .asin := fun h =>
  I_im_ne_zero (isSome_asin.1 (h 1 le_rfl Complex.I I_im_ne_zero)).1

private theorem log_closedSide : ¬ClosedSide.noCut.Holds .log := not_noCut hasJump_log

/-- At -1 the root is `i`, and the label gives `ln 1 + π i`. -/
private theorem sqrt_cutValue : ¬CutValue.logarithm.Holds .sqrt := by
  rintro ⟨-, h⟩
  obtain ⟨v, hv, hw, -⟩ := h 1 le_rfl (-1) (by
    rw [fn_sqrt_eq_rootn, jumps_rootn le_rfl]
    exact neg_one_mem_negativeReals)
  have h1 : (Real.log ‖(-1 : ℂ)‖ : ℂ) + Real.pi * Complex.I = Complex.I :=
    Option.some_injective _ (hv.trans (hw.symm.trans sqrt_neg_one))
  rw [norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, zero_add] at h1
  have h2 := Complex.ofReal_eq_one.1
    (mul_right_cancel₀ Complex.I_ne_zero (h1.trans (one_mul Complex.I).symm))
  linarith [Real.two_le_pi]

/-- `acos (-1) = π` is not in the range of `asin`. -/
private theorem acos_principalRange : ¬PrincipalRange.closedHalfPi.Holds .acos := by
  rintro (h | h)
  · cases h
  · have h1 : (Real.pi : ℂ) ∈ PrincipalRange.values .closedHalfPi 1 :=
      (Set.ext_iff.1 (h 1 le_rfl).1 _).2 ⟨_, acos_neg_one⟩
    obtain ⟨-, -, h2⟩ := h1
    have h3 : Real.pi ≤ Real.pi / 2 := h2
    linarith [Real.pi_pos]

private theorem acos_atOne : ¬PointValue.halfPi.Holds .acos 1 := by
  intro h
  have h1 : (Real.pi / 2 : ℂ) = 0 := Option.some_injective _
    (number_unique (y := .zeroPi) h (Values.pointValues .acos).2.1 (by decide) (by decide))
  exact div_ne_zero pi_ne_zero two_ne_zero h1

private theorem atan_atMinusOne : ¬PointValue.quarterPi.Holds .atan (-1) := by
  intro h
  have h1 : (Real.pi / 4 : ℂ) = -(Real.pi / 4) := Option.some_injective _
    (number_unique (y := .minusQuarterPi) h (Values.pointValues .atan).2.2.1 (by decide)
      (by decide))
  exact pi_ne_zero (by linear_combination 2 * h1)

private theorem abs_atUnit : ¬PointValue.argument.Holds .abs Complex.I := by
  intro h
  have h1 : Complex.I = 1 := Option.some_injective _
    (number_unique (y := .one) h (Values.pointValues .abs).2.2.2.1 (by decide) (by decide))
  exact I_im_ne_zero ((congrArg Complex.im h1).trans Complex.one_im)

/-- `exp (2 π)` is not the value `exp 0` at the remainder of 4 modulo 4. -/
private theorem exp_family : ¬Family.quarterTurns.Holds .exp := by
  intro h
  have h1 : Complex.exp ((4 : ℤ) * (Real.pi / 2)) = Complex.exp ((4 % 4 : ℤ) * (Real.pi / 2)) :=
    Option.some_injective _ (h 1 le_rfl 4).1
  have h2 : ((4 : ℤ) * (Real.pi / 2) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Int.emod_self, Int.cast_zero, zero_mul, Complex.exp_zero, h2] at h1
  exact exp_ofReal_ne_one Real.two_pi_pos.ne' h1

private theorem log_undefinedPoints : ¬UndefinedPoints.noPoints.Holds .log := fun h =>
  isSome_log.1 (h [0] rfl) rfl

private theorem log_conjugation : ¬Conjugation.onDomain.Holds .log := by
  intro h
  have h1 : Conjugation.offCut.Holds .log := (Symmetries.symmetries .log).2.2.2
  obtain ⟨⟨n, hn, u, hu⟩, h1⟩ := h1
  exact (h1 n hn).2 u hu (h n hn u)

/-- The only zero of `acos` is 1. -/
private theorem acos_zeros : ¬ZerosAndPoles.zeroAtOrigin.Holds .acos := by
  intro h
  have h1 : ZerosAndPoles.zeroAtOne.Holds .acos := (Analytic.zerosAndPoles .acos).1
  have h2 : ({0} : Set ℂ) = {1} := (h 1 le_rfl).1.symm.trans (h1 1 le_rfl).1
  exact zero_ne_one (Set.singleton_injective h2)

private theorem tan_poles : ¬PoleExpansion.noPoles.Holds .tan := by
  intro h
  have h1 : PoleExpansion.tangentQuotient.Holds .tan := (Analytic.zerosAndPoles .tan).2
  obtain ⟨⟨p, hp⟩, -⟩ := h1 1 le_rfl
  exact h 1 le_rfl p hp

private theorem sin_kernel : ¬Kernel.cosine.Holds .sin := by
  intro h
  have h1 : Complex.sin 0 = Complex.cos 0 := Option.some_injective _ (h 1 le_rfl 0)
  rw [Complex.sin_zero, Complex.cos_zero] at h1
  exact zero_ne_one h1

private theorem asin_requirement : ¬Requirement.noRequirement.Holds .asin := by
  intro h
  obtain ⟨u, hu, hs⟩ := h 1 le_rfl
  exact hu (isSome_asin.1 hs).1

/-- No record has one value other than 0 at both 0 and `π`: most are 0 at 0, or
not defined at one of the points. -/
private theorem not_constant (key : Key) {w : ℂ} (hw : w ≠ 0) (h0 : key.fn 1 0 = some w)
    (h1 : key.fn 1 Real.pi = some w) : False := by
  have hz (x : ZerosAndPoles) (hx : x.Holds key) (h : (0 : ℂ) ∈ x.zeros) : False := by
    rw [← (hx 1 le_rfl).1] at h
    exact hw (Option.some_injective _ (h0.symm.trans (h : key.fn 1 0 = some 0)))
  cases key
  case sin => exact hz .multiplesOfPi (Analytic.zerosAndPoles .sin).1 ⟨0, by simp⟩
  case tan => exact hz .tangentZerosAndPoles (Analytic.zerosAndPoles .tan).1 ⟨0, by simp⟩
  case cos =>
    have h2 : Complex.cos 0 = Complex.cos Real.pi := Option.some_injective _ (h0.trans h1.symm)
    rw [Complex.cos_zero, Complex.cos_pi] at h2
    norm_num at h2
  case acos =>
    have hs : (Key.acos.fn 1 Real.pi).isSome := by rw [h1, Option.isSome_some]
    have h2 : Real.pi ≤ 1 := (isSome_acos.1 hs).2.2
    linarith [Real.two_le_pi]
  case exp =>
    have h2 : Complex.exp 0 = Complex.exp Real.pi := Option.some_injective _ (h0.trans h1.symm)
    rw [Complex.exp_zero] at h2
    exact exp_ofReal_ne_one Real.pi_ne_zero h2.symm
  case log => exact log_zero 1 w h0
  case asin => exact hz .zeroAtOrigin (Analytic.zerosAndPoles .asin).1 (Set.mem_singleton 0)
  case atan => exact hz .zeroAtOrigin (Analytic.zerosAndPoles .atan).1 (Set.mem_singleton 0)
  case sqrt => exact hz .zeroAtOrigin (Analytic.zerosAndPoles .sqrt).1 (Set.mem_singleton 0)
  case rootn => exact hz .zeroAtOrigin (Analytic.zerosAndPoles .rootn).1 (Set.mem_singleton 0)
  case abs => exact hz .zeroAtOrigin (Analytic.zerosAndPoles .abs).1 (Set.mem_singleton 0)

private theorem eq_zpow {x y : ℂ} {m : ℤ} (h : zpowMeaning x m = some y) : y = x ^ m := by
  unfold zpowMeaning at h
  by_cases h1 : x = 0 ∧ m < 0
  · rw [ite_eq_left h1] at h
    exact (Option.some_ne_none y h.symm).elim
  · rw [ite_eq_right h1] at h
    exact (Option.some_injective _ h).symm

/-- The derivative `1 / cos² x` of `tan` is 1 at 0 and at `π`, and 4 at `π / 3`.
A record in its rule would have one value other than 0 at 0 and at `π`; so would
a power of the operand, which is then constant, and not 4 times itself. -/
private theorem tan_taylorModel : ¬TaylorModel.eligible.Holds .tan := by
  rintro ⟨keys, hk, h⟩
  obtain ⟨c, g, hg, h⟩ := h .tan hk 1 le_rfl
  have hv (x : ℝ) {a : ℂ} (ha : Complex.cos x = a) (h0 : a ≠ 0) :
      ∃ w, g x = some w ∧ c * w = 1 / a ^ 2 := by
    subst ha
    obtain ⟨d, hd, hc⟩ := h x (isSome_tan.2 h0)
    rw [hasRealDeriv_unique hd (hasRealDeriv_of_hasComplexDeriv (hasComplexDeriv_tan 1 h0))] at hc
    exact Option.map_eq_some_iff.1 hc
  obtain ⟨w, h0, hw⟩ := hv 0 (by rw [Complex.ofReal_zero, Complex.cos_zero]) one_ne_zero
  obtain ⟨v, h1, hv1⟩ := hv Real.pi Complex.cos_pi (neg_ne_zero.2 one_ne_zero)
  have h2 : c * w = 1 := hw.trans (by norm_num)
  have h3 : c * v = 1 := hv1.trans (by norm_num)
  have hw0 : w ≠ 0 := right_ne_zero_of_mul_eq_one h2
  have hvw : v = w := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h3.trans h2.symm)
  rw [hvw] at h1
  rw [Complex.ofReal_zero] at h0
  rcases hg with ⟨k, -, rfl⟩ | ⟨m, rfl⟩
  · exact not_constant k hw0 h0 h1
  · rcases eq_or_ne m 0 with rfl | hm
    · obtain ⟨u, h4, h5⟩ := hv (Real.pi / 3) (a := 1 / 2)
        (by rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num) (by norm_num)
      rw [(eq_zpow h0).trans (zpow_zero _)] at h2
      rw [(eq_zpow h4).trans (zpow_zero _), h2] at h5
      norm_num at h5
    · exact hw0 ((eq_zpow h0).trans (zero_zpow m hm))

private theorem sin_binary64 : ¬Binary64.cosine.Holds .sin := by
  intro h
  have h1 : value .cos [((0 : ℝ) : ℂ)] = some ((0 : ℝ) : ℂ) := (h 1 le_rfl 0 0).1 (by
    rw [Complex.ofReal_zero, fn_sin, value_sin, Complex.sin_zero])
  rw [Complex.ofReal_zero, value_cos, Complex.cos_zero] at h1
  exact one_ne_zero (Option.some_injective _ h1)

private theorem log_analyticity : ¬Analyticity.entire.Holds .log := by
  intro h
  have h1 : (0 : ℂ) ∈ complexSet (Key.log.fn 1) := by
    rw [(h 1 le_rfl).1]
    exact Set.mem_univ _
  exact isSome_log.1 (complexSet_subset h1).1 rfl

private theorem log_inference : ¬Inference.realOnReals.Holds .log := by
  intro h
  have hu : ((-1 : ℝ) : ℂ) ∈ negativeReals := ofReal_mem_negativeReals.2 (by norm_num)
  exact Real.pi_ne_zero ((log_im_of_mem_negativeReals hu).symm.trans
    (h 1 le_rfl (-1) _ (value_log (ne_zero_of_mem_negativeReals hu))))

private theorem asin_atUnit : ¬PointValue.minusHalfPi.Holds .asin Complex.I := by
  rintro (h | h)
  · cases h
  · exact I_im_ne_zero (isSome_asin.1 (h 1 le_rfl).1).1

/-- At `2 π i` the left side is `log 1 = 0`. -/
private theorem logExp_noCondition :
    ¬IdentityEntry.Holds ⟨.logExp, .underAssumption, .noCondition, [.log, .exp], 2⟩ := by
  intro h
  have h1 : (value .exp [2 * Real.pi * Complex.I]).bind (value .log [·]) =
      some (2 * Real.pi * Complex.I) := (h.1 _ _ .logExp (2 * Real.pi * Complex.I) trivial).2
  rw [value_exp, Complex.exp_two_pi_mul_I, Option.bind_some, value_log one_ne_zero,
    Complex.log_one] at h1
  exact Complex.two_pi_I_ne_zero (Option.some_injective _ h1).symm

private theorem expLog_noCondition :
    ¬IdentityEntry.Holds ⟨.expLog, .keepsLeftDomain, .noCondition, [.exp, .log], 2⟩ := by
  intro h
  have h1 : ((value .log [0]).bind (value .exp [·])).isSome := (h.1 _ _ .expLog 0).1.2 trivial
  rw [value_log_zero] at h1
  exact Bool.false_ne_true h1

private theorem otherFalseFacts_false : ∀ fact ∈ otherFalseFacts, ¬fact.Holds :=
  List.forall_iff_forall_mem.1 ⟨asin_support, log_closedSide, sqrt_cutValue, acos_principalRange,
    acos_atOne, atan_atMinusOne, abs_atUnit, exp_family, log_undefinedPoints, log_conjugation,
    acos_zeros, tan_poles, sin_kernel, asin_requirement, tan_taylorModel, sin_binary64,
    log_analyticity, log_inference, asin_atUnit, logExp_noCondition, expLog_noCondition⟩

/-! ## The statement -/

/-- Proves `FalseFactsRejected`. -/
public theorem falseFactsRejected : FalseFactsRejected := by
  have hs : ∀ fact ∈ falseFacts ++ otherFalseFacts, stated fact = true := by decide +kernel
  refine ⟨rfl, rfl, by decide +kernel, fun fact h => ?_, fun fact _ => ⟨label_replace registry fact,
    map_id_replace registry fact, mem_identities_replace registry fact⟩, fun _ => exists_label,
    fun cls => ?_⟩
  · have hf : ¬fact.Holds := (List.mem_append.1 h).elim (falseFacts_false fact)
      (otherFalseFacts_false fact)
    exact ⟨mem_facts_replace (hs fact h), fun h1 => hf (Verified.verifiedFacts.1 fact h1), hf⟩
  · cases cls
    · exact ⟨⟨.expLog, .unconditional, .nonzero, [.exp, .log], 2⟩, by decide +kernel, rfl⟩
    · exact ⟨⟨.logExp, .underAssumption, .noCondition, [.log, .exp], 2⟩, by decide +kernel, rfl⟩
    · exact ⟨⟨.expLog, .keepsLeftDomain, .noCondition, [.exp, .log], 2⟩, by decide +kernel, rfl⟩

end Kalyx.Proofs.Registry.Rejections
