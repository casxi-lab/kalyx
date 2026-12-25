module

public import Kalyx.Statements.Binary64Directed.Roundings
import Kalyx.Proofs.Binary64.Directed
import Kalyx.Proofs.Binary64.TwoSumExact
import Kalyx.Proofs.Binary64Directed.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Roundings of the directed helpers: proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64Directed.Roundings`, whose type is exactly that statement.

The refinement theorems of `Kalyx.Proofs.Binary64Directed.Operations` give the data
of the five pairs, and `Kalyx.Proofs.Binary64.Directed.directedPairs` says which
roundings these are, with TwoSum exact by `Kalyx.Proofs.Binary64.TwoSumExact`. No
function of the code is unfolded here. Mathlib is imported so that the gate counts
the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.Roundings

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed
open Kalyx.Proofs.Binary64.Directed
open Kalyx.Proofs.Binary64.TwoSumExact
open Kalyx.Proofs.Binary64Directed.Operations

/-- A pair with the data of two patterns is the pair of these data. -/
private theorem pair_is {r : Prod Datum Datum} {p : Prod (BitVec 64) (BitVec 64)}
    {u v : Fp binary64}
    (hr : (ofBits (bitsOf r.1), ofBits (bitsOf r.2)) = (ofBits p.1, ofBits p.2))
    (hp : ofBits p.1 = u /\ ofBits p.2 = v) : PairIs r u v :=
  ⟨(congrArg Prod.fst hr).trans hp.1, (congrArg Prod.snd hr).trans hp.2⟩

/-- A pair with the data of two patterns encloses what these patterns enclose. -/
private theorem pair_encloses {r : Prod Datum Datum} {p : Prod (BitVec 64) (BitVec 64)}
    {x : Real} (hr : (ofBits (bitsOf r.1), ofBits (bitsOf r.2)) = (ofBits p.1, ofBits p.2))
    (hp : exists u v : EReal, (ofBits p.1).toEReal = some u /\ (ofBits p.2).toEReal = some v /\
      u <= (x : EReal) /\ (x : EReal) <= v) : Encloses r x := by
  obtain ⟨u, v, hu, hv, h⟩ := hp
  exact ⟨u, v, (congrArg (fun d => d.1.toEReal) hr).trans hu,
    (congrArg (fun d => d.2.toEReal) hr).trans hv, h⟩

/-- A property of the values of two data holds of any reading of them. -/
private theorem of_readings {a b : Fp binary64} {x y : Real} {p : Real -> Real -> Prop}
    (hx : a.toReal = some x) (hy : b.toReal = some y) (h : p x y) (x' y' : Real)
    (hx' : a.toReal = some x') (hy' : b.toReal = some y') : p x' y' := by
  rw [Option.some.inj (hx'.symm.trans hx), Option.some.inj (hy'.symm.trans hy)]
  exact h

/-- Proves `DirectedCodeRoundings`. -/
public theorem directedCodeRoundings : DirectedCodeRoundings := by
  intro P hP hadd hmul hdiv hsqrt hfma hsum
  obtain ⟨dmul, ddiv, dsqrt, dadd, dsub, denc, dcorner⟩ := directedPairs P hP
  have hex := twoSum_exact binary64
  refine ⟨fun a b => ?_, fun a b hb => ?_, fun a ha => ?_, fun a b x y hx hy => ⟨?_, ?_, ?_⟩⟩
  . exact spec_mono (mulRefines P hP hmul hfma a b) fun r hr => pair_is hr (dmul _ _)
  . exact spec_mono (divRefines P hP hdiv hfma a b) fun r hr => pair_is hr (ddiv _ _ hb)
  . exact spec_mono (sqrtRefines P hP hsqrt hfma a) fun r hr => pair_is hr (dsqrt _ ha)
  . refine spec_mono (addRefines P hP hadd hsum a b) fun r hr => ⟨fun hc h0 => ?_,
      fun hc h0 => ?_, pair_encloses hr (denc hex _ _ x y hx hy).1⟩
    . exact pair_is hr ((dadd hex _ _ hc).1
        (of_readings (p := fun x y => Ne (x + y) 0) hx hy h0))
    . exact pair_is hr ((dadd hex _ _ hc).2 x y hx hy h0)
  . refine spec_mono (subRefines P hP hadd hsum a b) fun r hr => ⟨fun hc h0 => ?_,
      fun hc h0 => ?_, pair_encloses hr (denc hex _ _ x y hx hy).2⟩
    . exact pair_is hr ((dsub hex _ _ hc).1
        (of_readings (p := fun x y => Ne (x - y) 0) hx hy h0))
    . exact pair_is hr ((dsub hex _ _ hc).2 x y hx hy h0)
  . exact dcorner _ _ x y hx hy

end Kalyx.Proofs.Binary64Directed.Roundings
