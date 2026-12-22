module

public import Kalyx.Spec.Enclosures.Series

/-!
# Statements about series enclosures, evaluator error bounds, summation, and elementary series kernels

Registered A2 statements covering:
* `SeriesRemainderAndTaylorBounds` (NUM-R05): symmetric and nonnegative
  remainder enclosures (`Ball.ofRadius`, `Remainder.ball`, `Ball.enclose`) and
  Taylor remainder bounds for `exp`, `log(1 - x)`, `log((1 + z)/(1 - z))`,
  `sin`, and `cos`;
* `EvaluatorErrorBounds` (NUM-R11): premise-form error bounds for geometric
  nonnegative series, general ratio-bounded series, alternating series with
  antitone terms, bracketing approximants, regular continued fractions, and
  backward and forward recurrences;
* `SummationLoopAndProgress` (NUM-R05): stop threshold positivity, exact `<=`
  stop rule (`small`), summation partition/optimality/limit characterization,
  verbatim `maximum` acceptance with no hidden cap, zero-bound immediate
  `KernelState.iterationLimit`, rational and interval summation enclosures,
  eventual termination for vanishing tails, monotonicity under raising
  `maximum`, and ratio decay to zero;
* `ElementarySeriesContracts`: pure mathematical contracts for `ExpSeries`,
  `LogSeries`, `AtanSeries`, their argument reductions, Machin's `pi`
  identity, and the `num-*`-free `ValuationContract` stop-rule equivalence
  used by downstream `series-summation` refinement.
-/

@[expose] public section

namespace Kalyx.Statements.Enclosures

open Kalyx.Spec.Enclosures

/-- NUM-R05: radius and remainder-shape enclosures (`Ball.ofRadius`,
`Remainder.ball`, `Ball.enclose`) and Mathlib Taylor/series remainder bounds
for `exp`, `log`, `sin`, and `cos`. -/
def SeriesRemainderAndTaylorBounds : Prop :=
  (forall S T y : Real, |y - S| <= T -> S - T <= y /\ y <= S + T) /\
  (forall (s t : Rat) (ht : 0 <= t),
    (Ball.ofRadius s t ht).hi - (Ball.ofRadius s t ht).lo = 2 * t /\
    (forall y : Real, |y - (s : Real)| <= (t : Real) -> (Ball.ofRadius s t ht).Mem y)) /\
  (forall (r : Remainder) (t : Rat) (ht : 0 <= t),
    (r.ball t ht).hi - (r.ball t ht).lo <= 2 * t) /\
  (forall (t : Rat) (ht : 0 <= t) (rho : Real),
    (0 <= rho -> rho <= (t : Real) -> (Remainder.nonnegative.ball t ht).Mem rho) /\
    (|rho| <= (t : Real) -> (Remainder.symmetric.ball t ht).Mem rho)) /\
  (forall (s : Ball) (r : Remainder) (t : Rat) (ht : 0 <= t) (S y : Real),
    s.Mem S -> (r.ball t ht).Mem (y - S) ->
    (s.add (r.ball t ht)).Mem y /\ (s.enclose t ht r).Mem y) /\
  (forall (x : Real), |x| <= 1 -> forall n : Nat, 0 < n ->
    (Finset.range n).sum (fun m => x ^ m / (Nat.factorial m : Real)) -
      |x| ^ n * (((n.succ : Nat) : Real) / ((Nat.factorial n : Real) * (n : Real))) <=
      Real.exp x /\
    Real.exp x <=
      (Finset.range n).sum (fun m => x ^ m / (Nat.factorial m : Real)) +
      |x| ^ n * (((n.succ : Nat) : Real) / ((Nat.factorial n : Real) * (n : Real)))) /\
  (forall (x : Real), 0 <= x -> x <= 1 -> forall n : Nat, 0 < n ->
    0 <= Real.exp x - (Finset.range n).sum (fun m => x ^ m / (Nat.factorial m : Real)) /\
    Real.exp x - (Finset.range n).sum (fun m => x ^ m / (Nat.factorial m : Real)) <=
      2 * (x ^ n / (Nat.factorial n : Real))) /\
  (forall (x : Real), |x| < 1 -> forall n : Nat,
    -(Finset.range n).sum (fun i => x ^ (i + 1) / ((i + 1 : Nat) : Real)) -
      |x| ^ (n + 1) / (1 - |x|) <= Real.log (1 - x) /\
    Real.log (1 - x) <=
      -(Finset.range n).sum (fun i => x ^ (i + 1) / ((i + 1 : Nat) : Real)) +
      |x| ^ (n + 1) / (1 - |x|)) /\
  (forall (z : Real), 0 <= z -> z < 1 -> forall n : Nat,
    0 <= Real.log (1 + z) - Real.log (1 - z) -
      (Finset.range n).sum (fun k => 2 * (z ^ (2 * k + 1) / (2 * (k : Real) + 1))) /\
    Real.log (1 + z) - Real.log (1 - z) -
      (Finset.range n).sum (fun k => 2 * (z ^ (2 * k + 1) / (2 * (k : Real) + 1))) <=
      2 * (z ^ (2 * n + 1) / (2 * (n : Real) + 1)) / (1 - z ^ 2)) /\
  (forall x : Real, |x| <= 1 ->
    (x - x ^ 3 / 6) - |x| ^ 4 * (5 / 96) <= Real.sin x /\
    Real.sin x <= (x - x ^ 3 / 6) + |x| ^ 4 * (5 / 96) /\
    (1 - x ^ 2 / 2) - |x| ^ 4 * (5 / 96) <= Real.cos x /\
    Real.cos x <= (1 - x ^ 2 / 2) + |x| ^ 4 * (5 / 96))

/-- NUM-R11: premise-form evaluator error bounds for nonnegative geometric
tails, signed ratio-bounded tails, alternating series with antitone terms,
bracketing approximants, regular continued fractions, and backward/forward
recurrences. -/
def EvaluatorErrorBounds : Prop :=
  (forall (f : Nat -> Real) (y r : Real) (n : Nat),
    HasSum f y -> (forall k, 0 <= f k) -> 0 <= r -> r < 1 ->
    (forall k, n <= k -> f (k + 1) <= r * f k) ->
    0 <= y - (Finset.range n).sum f /\ y - (Finset.range n).sum f <= f n / (1 - r)) /\
  (forall (f : Nat -> Real) (r : Real) (n : Nat),
    0 <= r -> r < 1 -> (forall k, n <= k -> |f (k + 1)| <= r * |f k|) ->
    Summable f /\ |(tsum f) - (Finset.range n).sum f| <= |f n| / (1 - r)) /\
  (forall (f : Nat -> Real), Antitone f ->
    Filter.Tendsto f Filter.atTop (nhds 0) ->
    exists l,
      Filter.Tendsto (fun n => (Finset.range n).sum (fun i => (-1 : Real) ^ i * f i))
        Filter.atTop (nhds l) /\
      (forall k,
        (Finset.range (2 * k)).sum (fun i => (-1 : Real) ^ i * f i) <= l /\
        l <= (Finset.range (2 * k + 1)).sum (fun i => (-1 : Real) ^ i * f i))) /\
  (forall (f : Nat -> Real), Antitone f -> forall l : Real,
    Filter.Tendsto (fun n => (Finset.range n).sum (fun i => (-1 : Real) ^ i * f i))
      Filter.atTop (nhds l) ->
    forall n : Nat,
      |l - (Finset.range n).sum (fun i => (-1 : Real) ^ i * f i)| <= f n) /\
  (forall c d y : Real, min c d <= y /\ y <= max c d -> |y - c| <= |d - c|) /\
  (forall (v : Real) (n : Nat), Not ((GenContFract.of v).TerminatedAt n) ->
    (GenContFract.of v).convs n -
      1 / ((GenContFract.of v).dens n * (GenContFract.of v).dens (n + 1)) <= v /\
    v <= (GenContFract.of v).convs n +
      1 / ((GenContFract.of v).dens n * (GenContFract.of v).dens (n + 1))) /\
  (forall (e : Nat -> Real) (rho : Real), 0 <= rho -> forall N : Nat,
    (forall n, n < N -> |e n| <= rho * |e (n + 1)|) ->
    |e 0| <= rho ^ N * |e N|) /\
  (forall (e : Nat -> Real) (kappa delta : Real), 0 <= kappa -> forall N : Nat,
    (forall n, n < N -> |e (n + 1)| <= kappa * |e n| + delta) ->
    |e N| <= kappa ^ N * |e 0| + delta * (Finset.range N).sum (fun i => kappa ^ i))

/-- NUM-R05 and verbatim iteration-bound behavior: threshold positivity,
inclusive `small` stop rule, summation partition/optimality/limit equivalence,
zero-bound immediate `KernelState.iterationLimit`, rational and interval
series enclosures, progress under vanishing or geometrically shrinking tails,
and stability under raising `maximum` (with no hidden cap on `maximum`). -/
def SummationLoopAndProgress : Prop :=
  (forall bits : Nat, 0 < threshold bits) /\
  (forall (q : Rat) (bits : Nat), small q bits = true <-> q <= threshold bits) /\
  (forall (tail : Nat -> Rat) (t : Rat) (fuel start : Nat),
    (exists n, summation tail t fuel start = .ok n) \/
    summation tail t fuel start = .state .iterationLimit) /\
  (forall (tail : Nat -> Rat) (t : Rat) (fuel start n : Nat),
    summation tail t fuel start = .ok n ->
    start <= n /\ n < start + fuel /\ tail n <= t /\
    (forall m, start <= m -> m < n -> t < tail m)) /\
  (forall (tail : Nat -> Rat) (t : Rat) (fuel start : Nat),
    summation tail t fuel start = .state .iterationLimit <->
    (forall n, start <= n -> n < start + fuel -> t < tail n)) /\
  (forall (tail : Nat -> Rat) (bits : Nat),
    sumSeries tail bits 0 = .state .iterationLimit) /\
  (forall (sums tail : Nat -> Rat) (htail : forall n, 0 <= tail n) (y : Real),
    (forall n, |y - (sums n : Real)| <= (tail n : Real)) ->
    forall (bits maximum n : Nat), sumSeries tail bits maximum = .ok n ->
    (Ball.ofRadius (sums n) (tail n) (htail n)).Mem y /\ n < maximum /\
    (Ball.ofRadius (sums n) (tail n) (htail n)).hi -
      (Ball.ofRadius (sums n) (tail n) (htail n)).lo <= 2 * threshold bits) /\
  (forall (sums : Nat -> Ball) (exact : Nat -> Real) (tail : Nat -> Rat)
    (htail : forall n, 0 <= tail n) (r : Remainder) (y : Real),
    (forall n, (sums n).Mem (exact n)) ->
    (forall n, (r.ball (tail n) (htail n)).Mem (y - exact n)) ->
    forall (bits maximum n : Nat), sumSeries tail bits maximum = .ok n ->
    ((sums n).enclose (tail n) (htail n) r).Mem y /\ n < maximum /\
    (r.ball (tail n) (htail n)).hi - (r.ball (tail n) (htail n)).lo <= 2 * threshold bits) /\
  (forall (tail : Nat -> Rat) (bits maximum n : Nat),
    tail n <= threshold bits -> n < maximum ->
    exists m, m <= n /\ sumSeries tail bits maximum = .ok m) /\
  (forall (tail : Nat -> Rat),
    Filter.Tendsto tail Filter.atTop (nhds 0) ->
    forall bits : Nat, exists J : Nat, forall maximum : Nat, J < maximum ->
      exists i, i <= J /\ sumSeries tail bits maximum = .ok i) /\
  (forall (tail : Nat -> Rat) (bits maximum maximum' i : Nat),
    sumSeries tail bits maximum = .ok i -> maximum <= maximum' ->
    sumSeries tail bits maximum' = .ok i) /\
  (forall (u : Nat -> Rat) (rho : Rat),
    (forall n, 0 <= u n) -> 0 <= rho -> rho < 1 ->
    (forall n, u (n + 1) <= rho * u n) ->
    Filter.Tendsto u Filter.atTop (nhds 0))

/-- Downstream `series-summation` specification contracts without `num-*`
dependencies: `ValuationContract` stop-rule equivalence, `ExpSeries` tail
bound (factor 2) with halving/squaring and negative-argument reciprocal
reductions, `LogSeries` tail bound (factor 3 on `[0, 1/3]`) with binary
argument reduction via `log(2)` at `z = 1/3`, `AtanSeries` alternating tail
bound (factor 2 on `[0, 1/2]`) with sign, reciprocal, and `pi / 4` reductions,
and Machin's `pi` identity (`16 * atan(1/5) - 4 * atan(1/239) = pi`). -/
def ElementarySeriesContracts : Prop :=
  (forall (Q : Type) (vc : ValuationContract Q) (q t : Q) (bits : Nat),
    vc.val t = threshold bits -> vc.small q t = small (vc.val q) bits) /\
  (forall (x : Real), 0 <= x -> x <= 1 / 2 -> forall n : Nat,
    0 <= Real.exp x - (Finset.range (n + 1)).sum (expSeriesTerm x) /\
    Real.exp x - (Finset.range (n + 1)).sum (expSeriesTerm x) <=
      (tailMultiplier .expSeries : Real) * expSeriesTerm x (n + 1)) /\
  (forall (x : Real) (s : Nat),
    (Real.exp (x / (2 : Real) ^ s)) ^ (2 ^ s) = Real.exp x) /\
  (forall x : Real, Real.exp (-x) = 1 / Real.exp x) /\
  (forall (z : Real), 0 <= z -> z <= 1 / 3 -> forall n : Nat,
    0 <= Real.log (1 + z) - Real.log (1 - z) - (Finset.range n).sum (logSeriesTerm z) /\
    Real.log (1 + z) - Real.log (1 - z) - (Finset.range n).sum (logSeriesTerm z) <=
      (tailMultiplier .logSeries : Real) * (z ^ (2 * n + 1) / (2 * (n : Real) + 1))) /\
  (forall m : Real, 1 <= m -> m < 2 ->
    0 <= (m - 1) / (m + 1) /\ (m - 1) / (m + 1) < 1 / 3 /\
    Real.log m = Real.log (1 + (m - 1) / (m + 1)) - Real.log (1 - (m - 1) / (m + 1))) /\
  (forall (q : Real) (e : Int), 0 < q ->
    Real.log (q / (2 : Real) ^ e) +
      (e : Real) * (Real.log (1 + (1 / 3 : Real)) - Real.log (1 - (1 / 3 : Real))) =
    Real.log q) /\
  (forall (x : Real), 0 <= x -> x <= 1 / 2 ->
    Antitone (atanSeriesTerm x) /\
    Filter.Tendsto (atanSeriesTerm x) Filter.atTop (nhds 0) /\
    forall n : Nat,
      |Real.arctan x -
        (Finset.range n).sum (fun k => (-1 : Real) ^ k * atanSeriesTerm x k)| <=
      (tailMultiplier .atanSeries : Real) * atanSeriesTerm x n) /\
  (forall x : Real, Real.arctan (-x) = -Real.arctan x) /\
  (forall x : Real, 0 < x -> Real.arctan x = Real.pi / 2 - Real.arctan (1 / x)) /\
  (forall x : Real, 0 < x ->
    Real.arctan x = Real.pi / 4 + Real.arctan ((x - 1) / (x + 1))) /\
  (forall x : Real, 1 / 2 < x -> x <= 1 -> |(x - 1) / (x + 1)| <= 1 / 3) /\
  (machinPi = Real.pi)

end Kalyx.Statements.Enclosures

end
