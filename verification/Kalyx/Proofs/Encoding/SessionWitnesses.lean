module

public import Kalyx.Statements.Encoding.SessionWitnesses
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: the witnesses of programs, functions and streams, planned proof

The theorem of the registered statement of
`Kalyx.Statements.Encoding.SessionWitnesses`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Encoding.SessionWitnesses

open Kalyx.Statements.Encoding

/-- Proves `SessionKindWitnesses`. -/
public theorem sessionKindWitnesses : SessionKindWitnesses := by
  sorry

end Kalyx.Proofs.Encoding.SessionWitnesses
