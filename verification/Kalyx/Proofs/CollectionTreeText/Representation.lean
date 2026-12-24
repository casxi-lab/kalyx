module

public import Kalyx.Statements.CollectionTreeText.Representation
import Mathlib.Util.CountHeartbeats

/-!
# Values and premises of the extracted collection core: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.CollectionTreeText.Representation`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.CollectionTreeText.Representation

open Kalyx.Statements.CollectionTreeText

/-- Proves `PremisesSatisfiable`. -/
public theorem premisesSatisfiable : PremisesSatisfiable := by
  sorry

/-- Proves `TreeAbstractionFaithful`. -/
public theorem treeAbstractionFaithful : TreeAbstractionFaithful := by
  sorry

end Kalyx.Proofs.CollectionTreeText.Representation
