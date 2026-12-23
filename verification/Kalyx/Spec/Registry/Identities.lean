module

public import Kalyx.Spec.Registry.Items
public import Kalyx.Spec.Registry.Semantics

/-!
# Function registry: what an identity states

A2 specification of the entries of the identity list of the function registry
(`docs/components/registry/contract.md`, "Identity list", FUN-R06). An entry
holds no formula; its identifier fixes its two sides (`Sides`), which are
partial functions of the operand `u`. What the entry states follows from its
class and its condition (`IdentityClass.Holds`), and its records are those of
the calls of its two sides.
-/

@[expose] public section

namespace Kalyx.Spec.Registry

open Kalyx.Spec.Terms (zpowMeaning)

/-- The condition of an entry on the operand. -/
def IdentityCondition.At : IdentityCondition → ℂ → Prop
  | .noCondition, _ => True
  | .real, u => u.im = 0
  | .principalStrip, u => -Real.pi < u.im ∧ u.im ≤ Real.pi
  | .nonzero, u => u ≠ 0
  | .realUnitInterval, u => u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1

/-- The right side of `root_pow`: `u ^ ⌊k/n⌋` times the power `k mod n` of the
root `r` of `u`. -/
noncomputable def rootPowRight (n k : ℕ) (u : ℂ) (r : Option ℂ) : Option ℂ :=
  (zpowMeaning u (k / n : ℕ)).bind fun a =>
    (r.bind (zpowMeaning · (k % n : ℕ))).map (a * ·)

/-- The two sides of an identity, left and right, as partial functions of the
operand. `root_pow` has two sides for every degree `n ≥ 1` and every `k ≥ 1`,
and again with `sqrt` as the root of degree 2; the others have one pair. -/
inductive Sides : IdentityId → (ℂ → Option ℂ) → (ℂ → Option ℂ) → Prop where
  /-- `rootn(u, 2) = √u`. -/
  | sqrtEqRootn : Sides .sqrtEqRootn (fun u => value .rootn [u, 2]) (fun u => value .sqrt [u])
  /-- `rootn(u, 1) = u`. -/
  | rootnOne : Sides .rootnOne (fun u => value .rootn [u, 1]) some
  /-- `||u|| = |u|`. -/
  | absAbs :
    Sides .absAbs (fun u => (value .abs [u]).bind (value .abs [·])) (fun u => value .abs [u])
  /-- `rootn(u, n)^k = u^⌊k/n⌋ rootn(u, n)^(k mod n)`. -/
  | rootPow (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Sides .rootPow (fun u => (value .rootn [u, n]).bind (zpowMeaning · k))
      (fun u => rootPowRight n k u (value .rootn [u, n]))
  /-- `(√u)^k = u^⌊k/2⌋ (√u)^(k mod 2)`. -/
  | sqrtPow (k : ℕ) (hk : 1 ≤ k) :
    Sides .rootPow (fun u => (value .sqrt [u]).bind (zpowMeaning · k))
      (fun u => rootPowRight 2 k u (value .sqrt [u]))
  /-- `√(u²) = |u|`. -/
  | sqrtSq : Sides .sqrtSq (fun u => value .sqrt [u ^ 2]) (fun u => value .abs [u])
  /-- `log(exp u) = u`. -/
  | logExp : Sides .logExp (fun u => (value .exp [u]).bind (value .log [·])) some
  /-- `exp(log u) = u`. -/
  | expLog : Sides .expLog (fun u => (value .log [u]).bind (value .exp [·])) some
  /-- `sin(asin u) = u`. -/
  | sinAsin : Sides .sinAsin (fun u => (value .asin [u]).bind (value .sin [·])) some
  /-- `cos(acos u) = u`. -/
  | cosAcos : Sides .cosAcos (fun u => (value .acos [u]).bind (value .cos [·])) some
  /-- `tan(atan u) = u`. -/
  | tanAtan : Sides .tanAtan (fun u => (value .atan [u]).bind (value .tan [·])) some

/-- The records of the calls of the two sides, in the order in which the entry
names them. -/
def IdentityId.functions : IdentityId → List Key
  | .sqrtEqRootn | .rootPow => [.sqrt, .rootn]
  | .rootnOne => [.rootn]
  | .absAbs => [.abs]
  | .sqrtSq => [.sqrt, .abs]
  | .logExp => [.log, .exp]
  | .expLog => [.exp, .log]
  | .sinAsin => [.sin, .asin]
  | .cosAcos => [.cos, .acos]
  | .tanAtan => [.tan, .atan]

/-- What a class states of the sides `l` and `r` under the condition `c`.
`Unconditional`: at every operand both sides are undefined, or both are defined
with the same value. `UnderAssumption`: where the condition holds, both sides
are defined and equal, and where it does not, the identity fails.
`KeepsLeftDomain`: the left side is defined exactly where the condition holds,
the right side everywhere, and they are equal where the left side is defined. -/
def IdentityClass.Holds (c : ℂ → Prop) (l r : ℂ → Option ℂ) : IdentityClass → Prop
  | .unconditional => ∀ u, l u = r u
  | .underAssumption => ∀ u, (c u → (l u).isSome ∧ l u = r u) ∧ (¬c u → l u ≠ r u)
  | .keepsLeftDomain => ∀ u, ((l u).isSome ↔ c u) ∧ (r u).isSome ∧ (c u → l u = r u)

/-- What an entry states: its class holds of its two sides, it has no condition
exactly when it is unconditional, and its first `count` records are those of
the calls of its sides, with the first record repeated in the positions after
them. -/
def IdentityEntry.Holds (entry : IdentityEntry) : Prop :=
  (∀ l r, Sides entry.id l r → entry.cls.Holds entry.condition.At l r) ∧
    (entry.cls = .unconditional ↔ entry.condition = .noCondition) ∧
    entry.count = entry.id.functions.length ∧
    entry.records = (entry.id.functions ++ entry.id.functions.take 1).take 2

end Kalyx.Spec.Registry

end
