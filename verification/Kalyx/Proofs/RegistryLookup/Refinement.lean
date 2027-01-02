module

public import Kalyx.Statements.RegistryLookup.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# Function registry, records and lookup: refinement proofs, planned

One theorem for each registered statement of
`Kalyx.Statements.RegistryLookup.Refinement`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.RegistryLookup.Refinement

open Kalyx.Statements.RegistryLookup

/-- Proves `LookupRepresentationFaithful`. -/
public theorem lookupRepresentationFaithful : LookupRepresentationFaithful := by
  sorry

/-- Proves `NamedRefines`. -/
public theorem namedRefines : NamedRefines := by
  sorry

/-- Proves `LookupRefines`. -/
public theorem lookupRefines : LookupRefines := by
  sorry

/-- Proves `ResolveRefines`. -/
public theorem resolveRefines : ResolveRefines := by
  sorry

/-- Proves `RecordRefines`. -/
public theorem recordRefines : RecordRefines := by
  sorry

/-- Proves `LookupInvertsRecord`. -/
public theorem lookupInvertsRecord : LookupInvertsRecord := by
  sorry

end Kalyx.Proofs.RegistryLookup.Refinement
