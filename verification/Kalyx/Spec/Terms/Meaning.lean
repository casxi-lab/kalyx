module

public import Kalyx.Spec.Terms.Semantics
public import Kalyx.Spec.Terms.Eval

/-!
# Terms: the meaning of a term

The meaning of a term (architecture, "Meaning of a function value") is a
strict partial function from the assignments of its symbols to the complex
numbers: `Term.denote I ρ t` is `some v` where `t` is defined at `ρ` with the
value `v`, and `none` where it is undefined. The interpretation `I` of what
the term core does not fix, and its laws, are those of `Semantics.lean`.

Two of the special forms do not read every argument at the assignment of the
call (architecture, "Branches", "Call nodes"):

* `piecewise(c, a, b)` is the branch that its condition selects;
* `substitute(u, x1 = v1, …)` is `u` at the assignment in which the names
  `x1, …` have the values of `v1, …` (`updated`). These values are all taken
  at the assignment of the call, so they are bound together and not one after
  the other, and all of them have to be defined.

`derivative` is an atom, a function of the values of its arguments, as a
registered function is: where the derivative itself does not exist is not seen
here.

This module is not computable, and the computable modules of the
specification do not import it.
-/

@[expose] public section

namespace Kalyx.Spec.Terms.OpenPoles

/-- The assignment `ρ` with each name of `xs` bound to its value, where `vs`
holds the values of the tail `x1, v1, …, xk, vk` of a `substitute`. The value
of a name itself, which stands before the value bound to it, is not read. The
names are distinct where this is used (`updated`), so their order does not
matter. -/
noncomputable def bindNames (ρ : Assignment) : List String → List ℂ → Assignment
  | x :: xs, _ :: v :: vs => Function.update (bindNames ρ xs vs) x v
  | _, _ => ρ
  termination_by structural xs _ => xs

/-- The assignment at which `substitute` evaluates its target: `ρ` with each
name of the tail `bs` bound to its value, where `vs` are the values of `bs` at
`ρ`. A tail that is not well formed (`substituteBoundNames?`), which kalyx
never builds, binds nothing, as in `Term.freeSymbolsIn`. -/
noncomputable def updated (ρ : Assignment) (bs : List Term) (vs : List ℂ) : Assignment :=
  match substituteBoundNames? bs with
  | some xs => bindNames ρ xs vs
  | none => ρ

mutual

/-- The meaning of a term at an assignment `ρ` under the interpretation `I`:
a number is its value, a constant `Constant.denote`, and a symbol its value
in `ρ`; a call `piecewise(c, a, b)` is the meaning of `a` where `c` is true,
of `b` where `c` is false, and undefined where `c` is undefined; a call
`substitute(u, x1, v1, …)` is the meaning of `u` at the assignment `updated`
with the values of its other arguments, where they are all defined; any other
call is `I.call` of its head and the values of its arguments, where they are
all defined; a power `b ^ k` is `zpowMeaning` of the value of `b`; a product
and a sum are the product of their coefficient and their factors and the sum
of their constant and their monomials, where every part is defined; a
condition has no value. -/
noncomputable def Term.denote (I : Interp) (ρ : Assignment) : Term → Option ℂ
  | .number q => some q
  | .constant c => some (c.denote I)
  | .symbol s => some (ρ s)
  | .call h args =>
    match h, args with
    | ⟨"piecewise", .formal⟩, [c, a, b] =>
      match Term.holds I ρ c with
      | some true => Term.denote I ρ a
      | some false => Term.denote I ρ b
      | none => none
    | ⟨"substitute", .formal⟩, u :: bs =>
      (Term.denoteList I ρ bs).bind fun vs => Term.denote I (updated ρ bs vs) u
    | h, args => (Term.denoteList I ρ args).map (I.call h)
  | .power b k => (Term.denote I ρ b).bind fun x => zpowMeaning x k
  | .product c fs => (Term.denoteList I ρ fs).map fun vs => c * vs.prod
  | .sum c ms => (Term.denotePairs I ρ ms).map fun v => c + v
  | .condition .. => none
  termination_by structural t => t

/-- The truth of a condition at an assignment: `I.cond` of its shape and the
meanings of its operands. A value has no truth. -/
noncomputable def Term.holds (I : Interp) (ρ : Assignment) : Term → Option Bool
  | .condition s ops => I.cond s (Term.meanings I ρ ops)
  | _ => none
  termination_by structural t => t

/-- The values of a list of terms, where all of them are defined. -/
noncomputable def Term.denoteList (I : Interp) (ρ : Assignment) :
    List Term → Option (List ℂ)
  | [] => some []
  | t :: ts => (Term.denote I ρ t).bind fun v => (Term.denoteList I ρ ts).map (v :: ·)
  termination_by structural ts => ts

/-- The meanings of the operands of a condition, in order: the truth of each
condition and the value of each value. -/
noncomputable def Term.meanings (I : Interp) (ρ : Assignment) : List Term → List Meaning
  | [] => []
  | t :: ts =>
    (if t.isCondition then .truth (Term.holds I ρ t) else .value (Term.denote I ρ t)) ::
      Term.meanings I ρ ts
  termination_by structural ts => ts

/-- The sum of the monomials `a · t` of a list, where every core is
defined. -/
noncomputable def Term.denotePairs (I : Interp) (ρ : Assignment) : List (ℚ × Term) → Option ℂ
  | [] => some 0
  | (a, t) :: ms => (Term.denote I ρ t).bind fun v => (Term.denotePairs I ρ ms).map (a * v + ·)
  termination_by structural ms => ms

end

end Kalyx.Spec.Terms.OpenPoles

end
