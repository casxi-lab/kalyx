module

public meta import Kalyx.Statements.Binary64.NormalizeRefinement

/-!
# Executable tests of the extracted normalization

Evaluates the 12 vectors of `normalizationVectors` on `normalize_positive`, as
Aeneas extracts it from `src/binary64/normalize.rs`, and on `normalizePositive`
of the specification, and compares both on further patterns: every power of two in
the subnormal range with its two neighbours, and boundaries of the normal one. All
operands are positive and finite: the function has no meaning for the others.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.Binary64Normalization
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Statements.Binary64.NormalizeCode

namespace Kalyx.SpecTests.Binary64.NormalizationVectorTests

/-- The pattern and the exponent that `normalize_positive` returns for the
positive finite pattern `w`; `none` for other patterns and for a panic. -/
meta def normalized (w : BitVec 64) : Option (Prod (BitVec 64) Int) :=
  if isPositiveFiniteBits w then
    match (binary64.normalize.normalize_positive (patternOf w)).match with
    | .ok r => some (resultOf r)
    | _ => none
  else none

/-! ## The vectors -/

#guard normalizationVectors.length == 12
#guard normalizationVectors.all fun v => normalized v.1 == some v.2
#guard normalizationVectors.all fun v => normalizePositive v.1 == v.2

/-! ## Both sides on further patterns -/

#guard (List.range 52).all fun k =>
  let w := BitVec.ofNat 64 (2 ^ k)
  [w, w + 1, w + w - 1].all fun v => normalized v == some (normalizePositive v)
#guard [0x000ffffffffffffe#64, 0x0010000000000001#64, 0x001fffffffffffff#64, 0x0020000000000000#64,
    0x3fefffffffffffff#64, 0x3fffffffffffffff#64, 0x4000000000000000#64, 0x7fe0000000000000#64].all
  fun v => normalized v == some (normalizePositive v)

/-! ## The reading loses nothing -/

example (w : BitVec 64) : bitsOf (patternOf w) = w := rfl
example (a : Datum) : patternOf (bitsOf a) = a := rfl
example (r s : Prod Datum I32) (h : resultOf r = resultOf s) : r = s := by
  obtain ⟨⟨⟨v⟩⟩, ⟨e⟩⟩ := r
  obtain ⟨⟨⟨w⟩⟩, ⟨f⟩⟩ := s
  have hv : v = w := congrArg Prod.fst h
  have he : e.toInt = f.toInt := congrArg Prod.snd h
  rw [hv, BitVec.toInt_inj.1 he]

end Kalyx.SpecTests.Binary64.NormalizationVectorTests
