module

public import Kalyx.Statements.Enclosures.Series
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: planned proofs for series remainders, evaluator bounds, summation, and elementary series kernels

One theorem for each registered statement of `Kalyx.Statements.Enclosures.Series`.
Every theorem here is planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Enclosures.Series

open Kalyx.Statements.Enclosures

/-- Proves `SeriesRemainderAndTaylorBounds`. -/
public theorem seriesRemainderAndTaylorBounds : SeriesRemainderAndTaylorBounds := by
  sorry

/-- Proves `EvaluatorErrorBounds`. -/
public theorem evaluatorErrorBounds : EvaluatorErrorBounds := by
  sorry

/-- Proves `SummationLoopAndProgress`. -/
public theorem summationLoopAndProgress : SummationLoopAndProgress := by
  sorry

/-- Proves `ElementarySeriesContracts`. -/
public theorem elementarySeriesContracts : ElementarySeriesContracts := by
  sorry

end Kalyx.Proofs.Enclosures.Series
