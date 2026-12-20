module

public import Kalyx.Statements.MonomialOrders.Orders
import Mathlib.Util.CountHeartbeats

/-!
# Monomial orders: planned refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.MonomialOrders.Orders`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Kalyx.Proofs.MonomialOrders.Orders

open Kalyx.Statements.MonomialOrders

/-- Proves `KeyCmpIsTotalOrder`. -/
public theorem keyCmpIsTotalOrder : KeyCmpIsTotalOrder := by
  sorry

/-- Proves `OrderCmpRefinesSpec`. -/
public theorem orderCmpRefinesSpec : OrderCmpRefinesSpec := by
  sorry

/-- Proves `MonomialOrderBlock`. -/
public theorem monomialOrderBlock : MonomialOrderBlock := by
  sorry

/-- Proves `MonomialOrderOrdCmp`. -/
public theorem monomialOrderOrdCmp : MonomialOrderOrdCmp := by
  sorry

/-- Proves `MonomialNew`. -/
public theorem monomialNew : MonomialNew := by
  sorry

/-- Proves `MonomialPowers`. -/
public theorem monomialPowers : MonomialPowers := by
  sorry

/-- Proves `MonomialDegree`. -/
public theorem monomialDegree : MonomialDegree := by
  sorry

/-- Proves `CompareLexRefines`. -/
public theorem compareLexRefines : CompareLexRefines := by
  sorry

/-- Proves `CompareReverseRefines`. -/
public theorem compareReverseRefines : CompareReverseRefines := by
  sorry

/-- Proves `CompareReverseRangeRefines`. -/
public theorem compareReverseRangeRefines : CompareReverseRangeRefines := by
  sorry

/-- Proves `PartialDegreeRefines`. -/
public theorem partialDegreeRefines : PartialDegreeRefines := by
  sorry

/-- Proves `CompareGradedReverseRefines`. -/
public theorem compareGradedReverseRefines : CompareGradedReverseRefines := by
  sorry

/-- Proves `CompareBlocksRefines`. -/
public theorem compareBlocksRefines : CompareBlocksRefines := by
  sorry

/-- Proves `CompareExponentsRefines`. -/
public theorem compareExponentsRefines : CompareExponentsRefines := by
  sorry

/-- Proves `MonomialOrdCmpRefines`. -/
public theorem monomialOrdCmpRefines : MonomialOrdCmpRefines := by
  sorry

/-- Proves `MonomialPartialOrdCmpRefines`. -/
public theorem monomialPartialOrdCmpRefines : MonomialPartialOrdCmpRefines := by
  sorry

/-- Proves `FrozenVectorWitnesses`. -/
public theorem frozenVectorWitnesses : FrozenVectorWitnesses := by
  sorry

end Kalyx.Proofs.MonomialOrders.Orders
