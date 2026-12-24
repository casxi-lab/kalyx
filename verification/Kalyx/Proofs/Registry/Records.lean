module

public import Kalyx.Statements.Registry.Records
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: planned proofs for the records and the lookup

Every theorem here is planned until an independent proof pull request proves it.
The statements are in `Kalyx.Statements.Registry.Records`.
-/

namespace Kalyx.Proofs.Registry.Records

open Kalyx.Statements.Registry

/-- Proves `RecordsFollowKeys`. -/
public theorem recordsFollowKeys : RecordsFollowKeys := by
  sorry

/-- Proves `LookupFindsNames`. -/
public theorem lookupFindsNames : LookupFindsNames := by
  sorry

/-- Proves `CallErrorOrder`. -/
public theorem callErrorOrder : CallErrorOrder := by
  sorry

end Kalyx.Proofs.Registry.Records
