module

public import Kalyx.Statements.Enclosures.Domains
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: planned proofs for kernel domains and endpoint evaluation order

One theorem for each registered statement of `Kalyx.Statements.Enclosures.Domains`.
Every theorem here is planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Enclosures.Domains

open Kalyx.Statements.Enclosures

/-- Proves `DomainClassificationAndRoot`. -/
public theorem domainClassificationAndRoot : DomainClassificationAndRoot := by
  sorry

/-- Proves `ExpAndDomainOutcomes`. -/
public theorem expAndDomainOutcomes : ExpAndDomainOutcomes := by
  sorry

end Kalyx.Proofs.Enclosures.Domains
