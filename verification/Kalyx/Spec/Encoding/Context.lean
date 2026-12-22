module

public import Kalyx.Spec.Encoding.Codec
public import Kalyx.Spec.Context.Core

/-!
# Stable value encoding: context-accounted entry points

Context-taking encoding and decoding entry points (`ENC-R11`, `ENC-R12`) over
`Kalyx.Spec.Context.CoreState` for Part 1 data values and stored values.
Snapshot entry points are deferred to release 1.0 and excluded here.

Every entry point runs its `maxWork`-independent work schedule through
`Context.CoreState.charge` first (propagating the first `Cancelled`,
`DeadlineExceeded`, or `ResourceLimit` context failure immediately), and
otherwise reports the pure checked encoder or decoder outcome.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits)

/-! ## Bridging Context limits and sequential charging -/

/-- Project the nine-field `Context.Limits` onto the identical nine-field
`Value.Limits` record. -/
def contextLimitsToValue (l : Kalyx.Spec.Context.Limits) : Limits where
  maxWork := l.maxWork
  maxInputBytes := l.maxInputBytes
  maxOutputBytes := l.maxOutputBytes
  maxDepth := l.maxDepth
  maxNodes := l.maxNodes
  maxStorageBytes := l.maxStorageBytes
  maxIntegerBits := l.maxIntegerBits
  maxExponent := l.maxExponent
  maxFrames := l.maxFrames

/-- Apply a sequence of `(amount, observations)` work charges to a
`Context.CoreState`, stopping at the first failure. -/
def chargeMany (s : Kalyx.Spec.Context.CoreState) :
    List (Prod Nat Kalyx.Spec.Context.Observations) ->
      Prod (Option Kalyx.Spec.Context.Failure) Kalyx.Spec.Context.CoreState
  | [] => (none, s)
  | (amt, obs) :: rest =>
    match s.charge amt obs with
    | (some f, s') => (some f, s')
    | (none, s') => chargeMany s' rest

/-- Quiet charge observations: neither cancelled nor expired. -/
def quietObs : Kalyx.Spec.Context.Observations where
  cancelled := false
  firstReading := false
  secondReading := false

/-- Pair each scheduled work amount with the `i`-th observation. -/
def withObs : List Nat -> (Nat -> Kalyx.Spec.Context.Observations) ->
    List (Prod Nat Kalyx.Spec.Context.Observations)
  | [], _ => []
  | a :: rest, obs => (a, obs 0) :: withObs rest fun i => obs (i + 1)

/-- Work schedule of an encoding or decoding entry point: a deterministic
sequence of charge amounts depending on limits and input, independent of
`maxWork`. -/
structure Schedule (A : Type) where
  amounts : Limits -> A -> List Nat
  work_independent :
    forall (L : Limits) (w : Nat) (x : A),
      amounts { L with maxWork := w } x = amounts L x

/-! ## Context-accounted outcomes and checked encoders -/

/-- Outcome of a context-accounted encoding or decoding entry point: a value,
a wire-format fault (`invalid`, `unverified`, `unsupported`), a receiving
`resourceLimit`, or a request-context failure (`cancelled`, `deadlineExceeded`,
or context `resourceLimit`). -/
inductive EncOutcome (A : Type) where
  | value (a : A)
  | invalid
  | unverified
  | unsupported
  | resourceLimit (field : LimitField)
  | contextFailure (f : Kalyx.Spec.Context.Failure)
  deriving DecidableEq, Repr

/-- Lift a pure `Dec` result into `EncOutcome`. -/
def EncOutcome.ofDec {A : Type} : Dec A -> EncOutcome A
  | .ok a => .value a
  | .error .invalid => .invalid
  | .error .unverified => .unverified
  | .error .unsupported => .unsupported
  | .error (.resourceLimit f) => .resourceLimit f

/-- Execute scheduled charges on `s` first; if all charges succeed, report
`EncOutcome.ofDec r`. -/
def runIn {A : Type} (s : Kalyx.Spec.Context.CoreState) (amounts : List Nat)
    (obs : Nat -> Kalyx.Spec.Context.Observations) (r : Dec A) :
    Prod (EncOutcome A) Kalyx.Spec.Context.CoreState :=
  match chargeMany s (withObs amounts obs) with
  | (some f, s') => (.contextFailure f, s')
  | (none, s') => (EncOutcome.ofDec r, s')

/-- Checked Part 1 data-value encoder: checks that the fields and the depth of
`v.canonicalize` fit `L`, that the storage cost `held` of the value at hand fits
the node and storage budgets (reporting the exact exceeded `LimitField`), and
that the emitted byte length fits `L.maxOutputBytes` before returning `encode v`.

`held` is a parameter since the value at hand and the decoded value may be
isolated by different intervals, whose endpoints are charged but not encoded; for
every other kind it is the cost of `v.canonicalize`. The limits of validating the
value again are not checked: the encoder does not repeat that computation. -/
def encodeChecked (M : Reval) (held : Storage) (L : Limits) (v : Part1Value) :
    Dec (List Byte) :=
  match v.canonicalize.checkClassFits M (wireLimits L) with
  | some f => .error (.resourceLimit f)
  | none =>
    if L.maxNodes < held.nodes then .error (.resourceLimit .nodes)
    else if L.maxStorageBytes < held.bytes then .error (.resourceLimit .storageBytes)
    else
      let out := encode v
      if L.maxOutputBytes < out.length then .error (.resourceLimit .outputBytes)
      else .ok out

/-- Checked stored-value encoder: the checks of `encodeChecked` on the payload,
whose value at hand costs `held`, and `L.maxOutputBytes` before returning
`encodeStored s`. -/
def encodeStoredChecked (M : Reval) (held : Storage) (L : Limits) (s : Stored) :
    Dec (List Byte) :=
  match s.payload.canonicalize.checkClassFits M (wireLimits L) with
  | some f => .error (.resourceLimit f)
  | none =>
    if L.maxNodes < held.nodes then .error (.resourceLimit .nodes)
    else if L.maxStorageBytes < held.bytes then .error (.resourceLimit .storageBytes)
    else
      let out := encodeStored s
      if L.maxOutputBytes < out.length then .error (.resourceLimit .outputBytes)
      else .ok out

/-- Context-accounted Part 1 data-value encoder of a value at hand that costs
`held`. -/
def encodeIn (M : Reval) (held : Storage) (sig : Schedule Part1Value)
    (s : Kalyx.Spec.Context.CoreState)
    (obs : Nat -> Kalyx.Spec.Context.Observations) (v : Part1Value) :
    Prod (EncOutcome (List Byte)) Kalyx.Spec.Context.CoreState :=
  let L := contextLimitsToValue s.limits
  runIn s (sig.amounts L v) obs (encodeChecked M held L v)

/-- Context-accounted stored-value encoder of a payload at hand that costs
`held`. -/
def encodeStoredIn (M : Reval) (held : Storage) (sig : Schedule Stored)
    (s : Kalyx.Spec.Context.CoreState)
    (obs : Nat -> Kalyx.Spec.Context.Observations) (x : Stored) :
    Prod (EncOutcome (List Byte)) Kalyx.Spec.Context.CoreState :=
  let L := contextLimitsToValue s.limits
  runIn s (sig.amounts L x) obs (encodeStoredChecked M held L x)

/-- Context-accounted Part 1 data-value decoder. -/
def decodeIn (M : Reval) (sig : Schedule (List Byte)) (s : Kalyx.Spec.Context.CoreState)
    (obs : Nat -> Kalyx.Spec.Context.Observations) (bs : List Byte) :
    Prod (EncOutcome Part1Value) Kalyx.Spec.Context.CoreState :=
  let L := contextLimitsToValue s.limits
  runIn s (sig.amounts L bs) obs (decode M L bs)

/-- Context-accounted stored-value decoder. -/
def decodeStoredIn (M : Reval) (sig : Schedule (List Byte)) (s : Kalyx.Spec.Context.CoreState)
    (obs : Nat -> Kalyx.Spec.Context.Observations) (verify : Part1Value -> Bool)
    (bs : List Byte) :
    Prod (EncOutcome Stored) Kalyx.Spec.Context.CoreState :=
  let L := contextLimitsToValue s.limits
  runIn s (sig.amounts L bs) obs (decodeStored M L verify bs)

end Kalyx.Spec.Encoding

end
