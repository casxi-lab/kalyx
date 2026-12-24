module

public import Kalyx.Statements.Binary64Directed.Roundings
import Mathlib.Util.CountHeartbeats

/-!
# Roundings of the directed helpers: planned proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64Directed.Roundings`, whose type is exactly that statement.

It is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.Roundings

open Kalyx.Statements.Binary64Directed

/-- Proves `DirectedCodeRoundings`. -/
public theorem directedCodeRoundings : DirectedCodeRoundings := by
  sorry

end Kalyx.Proofs.Binary64Directed.Roundings
