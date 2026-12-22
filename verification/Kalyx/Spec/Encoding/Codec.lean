module

public import Kalyx.Spec.Encoding.Acceptance

/-!
# Stable value encoding: Part 1 codec, content digests, and stored values

This module defines the total canonical encoder, strict budget-checking
decoder, parameterized content digest, and stored-value codec (`0xD0`, `0xD1`,
`0xD2`) for all 44 Part 1 constructible value kinds plus the 4 reserved
non-constructible slots (`0xC0..=0xC3` -> `FaultKind::Unsupported`), matching
`docs/components/encoding/contract.md` (`ENC-R01` through `ENC-R09`, `ENC-R12`).
Snapshots (`0xE0`) and exact matrices (`0x60..=0xBF`) are excluded.

Decoding takes a `Reval` for the parts outside this specification and works in
one order: the length of the input, the fields of the value under the receiving
limits and the fixed widths, the limits of validating it again, its storage cost,
trailing bytes, and last whether the library can hold it (`Accepted`). A
polynomial (`0x4E`) charges as it reads: first the header of its coefficient
ring, with the limits of validating the header again before its cost, then the
variable, and then each term before the next one is read.

A condition that the fields show by themselves, such as ordered endpoints, a
modulus of at least 2 or a residue below its modulus, fails with `invalid` where
the fields are read. `Accepted` holds the other conditions, and a value that
exceeds a limit fails with `ResourceLimit` even when it is also not `Accepted`. A
larger limit never turns an accepted input into a rejected one.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value
  (BaseScalarRing Limits MathState Truth ValueKind isFiniteBinary64Bits
   storageAdd storageZero stringLt compareString)

/-! ## Generic sorted polynomial term codec -/

/-- Encode a sorted list of `(degree, coeff)` terms: term count followed by
each `(degree, coeff)` pair. -/
def encodePolyTerms {C : Type} (encC : C -> List Byte) (ts : List (Prod Nat C)) : List Byte :=
  encodeNat ts.length ++ ts.flatMap fun t => encodeNat t.1 ++ encC t.2

/-- Strict increasing check on optional previous degree. -/
def degreeAbove : Option Nat -> Nat -> Bool
  | none, _ => true
  | some p, d => decide (p < d)

/-- Addition-join storage cost `(1, 4)` for terms after the first. -/
def joinCost : Option Nat -> Storage
  | none => storageZero
  | some _ => Storage.mk 1 4

/-- Decode `n` strictly ascending polynomial terms using coefficient decoder
`decC` (receiving the remaining node budget `b.nodes`) and cost function
`costC`, charging each term's operator, coefficient, and join cost before
accepting it. -/
def decodePolyTerms {C : Type} (L : Limits) (len : Nat)
    (decC : Nat -> List Byte -> Dec (Prod C (List Byte))) (costC : C -> Storage) :
    Option Nat -> Nat -> Storage -> List Byte ->
      Dec (Prod (List (Prod Nat C)) (Prod Storage (List Byte)))
  | _, 0, b, bs => .ok ([], b, bs)
  | prev, n + 1, b, bs =>
    (readSize .exponent L.maxExponent bs).bind fun pd =>
      (need (degreeAbove prev pd.1 = true) .invalid).bind fun _ =>
        (decC b.nodes pd.2).bind fun pc =>
          let step := storageAdd (polyTermCost len (costC pc.1) pd.1) (joinCost prev)
          (charge step b).bind fun b1 =>
            (decodePolyTerms L len decC costC (some pd.1) n b1 pc.2).map fun q =>
              ((pd.1, pc.1) :: q.1, q.2)

/-- Checked constructor verifying strict degree order on a decoded term list. -/
def checkSortedTerms {C : Type} (ts : List (Prod Nat C)) :
    Dec (Subtype fun l : List (Prod Nat C) => l.Pairwise fun a b => a.1 < b.1) :=
  if h : ts.Pairwise fun a b => a.1 < b.1 then .ok (Subtype.mk ts h) else .error .invalid

/-! ## Algebraic minimal polynomial and number-field coefficient codecs -/

/-- Wire encoding of a canonical `AlgMinPoly`: `deg`, count of lower terms,
then each `(k, c)` lower term. -/
def encodeAlgMinPoly (p : AlgMinPoly) : List Byte :=
  encodeNat p.deg ++ encodePolyTerms encodeFraction p.lower

/-- Wire encoding of a number-field coefficient `NfCoeff`. -/
def encodeNfCoeff {deg : Nat} (c : NfCoeff deg) : List Byte :=
  encodePolyTerms encodeFraction c.terms

/-- Decode `k` strictly ascending rational terms `< deg` of a number-field
coefficient or of the lower part of a minimal polynomial. -/
def decodeNfTerms (L : Limits) (deg : Nat) :
    Option Nat -> Nat -> List Byte -> Dec (Prod (List (Prod Nat RawFraction)) (List Byte))
  | _, 0, rest => .ok ([], rest)
  | prev, k + 1, rest =>
    (readSize .exponent L.maxExponent rest).bind fun pd =>
      (need (degreeAbove prev pd.1 = true /\ pd.1 < deg) .invalid).bind fun _ =>
        (decodeFraction L.maxIntegerBits true pd.2).bind fun pf =>
          (decodeNfTerms L deg (some pd.1) k pf.2).map fun q =>
            ((pd.1, pf.1) :: q.1, q.2)

/-- Decode a canonical `AlgMinPoly` under `L`. The declared count of lower terms
is bounded by `cap`, reporting `field`; the caller charges the storage of the
value that holds the polynomial. -/
def decodeAlgMinPoly (L : Limits) (field : LimitField) (cap : Nat) (bs : List Byte) :
    Dec (Prod AlgMinPoly (List Byte)) :=
  (readSize .exponent L.maxExponent bs).bind fun pdeg =>
    if hpos : 1 <= pdeg.1 then
      (readSize field cap pdeg.2).bind fun pn =>
        (decodeNfTerms L pdeg.1 none pn.1 pn.2).bind fun q =>
          if hs : q.1.Pairwise fun a b => a.1 < b.1 then
            if hbd : forall t, List.Mem t q.1 -> t.1 < pdeg.1 then
              .ok (AlgMinPoly.mk pdeg.1 hpos q.1 hs hbd, q.2)
            else .error .invalid
          else .error .invalid
    else .error .invalid

/-- Decode a nonzero canonical `NfCoeff deg` capped by remaining node budget
`nodeLimit` (the caller charges `nfCoeffCost` inside `decodePolyTerms`). -/
def decodeNfCoeff (L : Limits) (nodeLimit deg : Nat) (bs : List Byte) :
    Dec (Prod (NfCoeff deg) (List Byte)) :=
  (readSize .nodes nodeLimit bs).bind fun pn =>
    (need (pn.1 != 0) .invalid).bind fun _ =>
      (decodeNfTerms L deg none pn.1 pn.2).bind fun q =>
        if hs : q.1.Pairwise fun a b => a.1 < b.1 then
          if hbd : forall t, List.Mem t q.1 -> t.1 < deg then
            .ok (NfCoeff.mk q.1 hs hbd, q.2)
          else .error .invalid
        else .error .invalid

/-! ## Erased polynomial (`0x4E`) codec -/

/-- Fail with `ResourceLimit` naming the exceeded limit, if any. -/
def within : Option LimitField -> Dec Unit
  | none => .ok ()
  | some f => .error (.resourceLimit f)

/-- Wire encoding of the optional embedding of a number field: `0x00` when it has
none, or `0x01` followed by the root index. -/
def encodeEmbedding : Option Nat -> List Byte
  | none => [0x00]
  | some k => 0x01 :: encodeNat k

/-- Decode the optional embedding of a number field; a flag byte above `0x01`
fails with `invalid`. -/
def decodeEmbedding (L : Limits) : List Byte -> Dec (Prod (Option Nat) (List Byte))
  | 0x00 :: rest => .ok (none, rest)
  | 0x01 :: rest => (readSize .exponent L.maxExponent rest).map fun p => (some p.1, p.2)
  | _ => .error .invalid

/-- Wire encoding of an `ErasedPoly` body (after tag `0x4E`). -/
def encodeErasedPoly : ErasedPoly -> List Byte
  | .rationals v ts _ =>
    baseRingByte .rationals :: encodeIdent v ++ encodePolyTerms encodeFraction ts
  | .primeField p _ v ts _ =>
    baseRingByte .primeField :: encodeNat p ++ encodeIdent v ++ encodePolyTerms encodeNat ts
  | .numberField mp emb v ts _ =>
    baseRingByte .numberField :: encodeAlgMinPoly mp ++ encodeEmbedding emb ++
      encodeIdent v ++ encodePolyTerms encodeNfCoeff ts
  | .integers v ts _ =>
    baseRingByte .integers :: encodeIdent v ++ encodePolyTerms encodeInt ts
  | .residueRing m _ v ts _ =>
    baseRingByte .residueRing :: encodeNat m ++ encodeIdent v ++ encodePolyTerms encodeNat ts

/-- Empty-polynomial term cost `(1, 4)` when `n = 0`, zero otherwise. -/
def emptyPolyCost (n : Nat) : Storage :=
  if n = 0 then Storage.mk 1 4 else storageZero

/-- Decode the body of a polynomial after its parent ring header has been
decoded and charged: variable identifier, term count, terms, and the
variable-name cost (`nameCost`, charging `v.bytes.length` for both zero and
constant polynomials). -/
def decodePolyTail {C : Type} (L : Limits)
    (decC : Nat -> List Byte -> Dec (Prod C (List Byte))) (costC : C -> Storage)
    (b : Storage) (bs : List Byte) :
    Dec (Prod (Prod Ident (Subtype fun l : List (Prod Nat C) => l.Pairwise fun a b => a.1 < b.1))
          (Prod Storage (List Byte))) :=
  (decodeIdent .inputBytes L.maxInputBytes bs).bind fun pv =>
    (readSize .nodes b.nodes pv.2).bind fun pn =>
      (charge (emptyPolyCost pn.1) b).bind fun b0 =>
        (decodePolyTerms L pv.1.bytes.length decC costC none pn.1 b0 pn.2).bind fun q =>
          (charge (nameCost pv.1.bytes.length q.1) q.2.1).bind fun b1 =>
            (checkSortedTerms q.1).map fun st => ((pv.1, st), b1, q.2.2)

/-- Decode a canonical modular residue `0 < r < m` within `maxIntegerBits`. -/
def decodeModCoeff (B m : Nat) (bs : List Byte) : Dec (Prod Nat (List Byte)) :=
  (readNatBits B bs).bind fun p =>
    (need (0 < p.1 /\ p.1 < m) .invalid).bind fun _ => .ok p

/-- Decode an `ErasedPoly` (`0x4E`) body under `W` and remaining budget `b`. A
prime modulus and the minimal polynomial of a number field pass the limits of
validating them again before the header is charged. -/
def decodeErasedPoly (M : Reval) (W : WireLimits) (b : Storage) (bs : List Byte) :
    Dec (Prod ErasedPoly (Prod Storage (List Byte))) :=
  let L := W.fields
  (readEnumByte decodeBaseRingByte bs).bind fun pr =>
    match pr.1 with
    | .rationals =>
      (decodePolyTail L (fun _ => decodeFraction L.maxIntegerBits true) ratCost b pr.2).map fun q =>
        (.rationals q.1.1 q.1.2.1 q.1.2.2, q.2)
    | .primeField =>
      (readNatBits W.primeBits pr.2).bind fun pm =>
        if hm : 2 <= pm.1 then
          (within (M.recheck W.toLimits (.prime pm.1))).bind fun _ =>
            (charge (Storage.mk 1 (natBytes pm.1)) b).bind fun b0 =>
              (decodePolyTail L (fun _ => decodeModCoeff L.maxIntegerBits pm.1)
                (fun r => Storage.mk 1 (natBytes r)) b0 pm.2).map fun q =>
                (.primeField pm.1 hm q.1.1 q.1.2.1 q.1.2.2, q.2)
        else .error .invalid
    | .numberField =>
      (decodeAlgMinPoly L .nodes b.nodes pr.2).bind fun pmp =>
        (decodeEmbedding L pmp.2).bind fun pe =>
          (within (M.recheck W.toLimits (.field pmp.1))).bind fun _ =>
            (charge (fieldCost pmp.1 pe.1) b).bind fun b0 =>
              (decodePolyTail L (fun remNodes => decodeNfCoeff L remNodes pmp.1.deg)
                nfCoeffCost b0 pe.2).map fun q =>
                (.numberField pmp.1 pe.1 q.1.1 q.1.2.1 q.1.2.2, q.2)
    | .integers =>
      (decodePolyTail L (fun _ => decodeInt L.maxIntegerBits true)
        (fun z => Storage.mk 1 (intBytes z)) b pr.2).map fun q =>
        (.integers q.1.1 q.1.2.1 q.1.2.2, q.2)
    | .residueRing =>
      (readNatBits L.maxIntegerBits pr.2).bind fun pm =>
        if hm : 1 <= pm.1 then
          (charge (Storage.mk 1 (natBytes pm.1)) b).bind fun b0 =>
            (decodePolyTail L (fun _ => decodeModCoeff L.maxIntegerBits pm.1)
              (fun r => Storage.mk 1 (natBytes r)) b0 pm.2).map fun q =>
              (.residueRing pm.1 hm q.1.1 q.1.2.1 q.1.2.2, q.2)
        else .error .invalid

/-! ## Assumption scope (`0x4F`) codec -/

/-- Wire encoding of an assumption scope: entry count followed by strictly
UTF-8-ascending entries, each an identifier and its 1-byte class mask. -/
def encodeScopeEntries (es : List (Prod Ident PropertyMask)) : List Byte :=
  encodeNat es.length ++ es.flatMap fun e => encodeIdent e.1 ++ [e.2.bits]

/-- Strict UTF-8 identifier ordering check against an optional previous key. -/
def identAbove : Option Ident -> Ident -> Bool
  | none, _ => true
  | some p, x => compareString p.name x.name == .lt

/-- Decode `n` strictly UTF-8-ascending assumption-scope entries. -/
def decodeScopeEntries (L : Limits) :
    Option Ident -> Nat -> List Byte ->
      Dec (Prod (List (Prod Ident PropertyMask)) (List Byte))
  | _, 0, bs => .ok ([], bs)
  | prev, n + 1, bs =>
    (decodeIdent .inputBytes L.maxInputBytes bs).bind fun px =>
      (need (identAbove prev px.1 = true) .invalid).bind fun _ =>
        (readEnumByte PropertyMask.ofByte px.2).bind fun pm =>
          (decodeScopeEntries L (some px.1) n pm.2).map fun q => ((px.1, pm.1) :: q.1, q.2)

/-! ## Part 1 data-value encoder and decoder -/

/-- Wire encoding of the body of a canonical Part 1 value (starting with its
1-byte tag, without the leading version byte `0x01`). -/
def encodeBody (v : Part1Value) : List Byte :=
  v.tag ::
  match v with
  | .number f => encodeFraction f
  | .polynomial p => encodeErasedPoly p
  | .binary64 b => encodeU64BE b.bits
  | .algebraic _ a => encodeAlgMinPoly a.minPoly ++ encodeNat a.rootIndex
  | .symbol x => encodeIdent x
  | .constant c => [c.byte]
  | .truth t => [encodeTruth t]
  | .evidence e => [encodeEvidence e]
  | .query t e bs => encodeTruth t :: encodeEvidence e :: encodeByteSeq bs
  | .relation c bs => encodeCompleteness c :: encodeByteSeq bs
  | .precision bits _ mode atol rtol ig mg it =>
    encodeNat bits ++ [mode.byte] ++ encodeFraction atol ++ encodeFraction rtol ++
      encodeNat ig ++ encodeNat mg ++ encodeNat it
  | .realBall lo hi _ g bits wb bb _ _ m =>
    encodeFraction lo ++ encodeFraction hi ++ [encodeGuarantee g] ++
      encodeNat bits ++ encodeNat wb ++ encodeNat bb ++ [m.byte]
  | .complexBall rlo rhi ilo ihi _ _ g bits wb rb ib _ _ m =>
    encodeFraction rlo ++ encodeFraction rhi ++ encodeFraction ilo ++ encodeFraction ihi ++
      [encodeGuarantee g] ++ encodeNat bits ++ encodeNat wb ++ encodeNat rb ++ encodeNat ib ++
      [m.byte]
  | .roundedReal val mode bits _ r =>
    encodeFraction val ++ [mode.byte] ++ encodeNat bits ++ [relationByte r]
  | .assumptionScope es _ => encodeScopeEntries es
  | .structured _ bs => encodeByteSeq bs

/-- Total canonical data-value encoder (`ENC-R02`): canonicalizes `v` first,
then prepends the fixed version byte `0x01`. -/
def encode (v : Part1Value) : List Byte :=
  version :: encodeBody v.canonicalize

/-- Read an algebraic number of flavor `fl`: minimal polynomial and root index. The
count of lower terms is bounded by the remaining `nodes` for the two kinds that
charge the polynomial by terms, and by `maxInputBytes` for the two constants,
which are one node each. -/
def readAlgebraic (W : WireLimits) (nodes : Nat) (fl : AlgFlavor) (bs : List Byte) :
    Dec (Prod Part1Value (List Byte)) :=
  let L := W.fields
  let poly : Dec (Prod AlgMinPoly (List Byte)) :=
    match fl with
    | .realAlgebraic | .complexAlgebraic => decodeAlgMinPoly L .nodes nodes bs
    | .algebraicConstant | .complexAlgebraicConstant =>
      decodeAlgMinPoly L .inputBytes L.maxInputBytes bs
  poly.bind fun pmp =>
    (readSize .exponent L.maxExponent pmp.2).map fun pri =>
      (.algebraic fl (AlgNumber.mk pmp.1 pri.1 none), pri.2)

/-- Read a precision in bits, which is positive and bounded by `W.bitCount`. -/
def readBits (W : WireLimits) (bs : List Byte) :
    Dec (Prod (Subtype fun n : Nat => 1 <= n) (List Byte)) :=
  (readSize .integerBits W.bitCount bs).bind fun p =>
    if h : 1 <= p.1 then .ok (Subtype.mk p.1 h, p.2) else .error .invalid

/-- Read the seven fields of `precision` (`0x40`) in declaration order. The largest
guard is bounded by what the bits leave of `W.bitCount`. -/
def readPrecision (W : WireLimits) (bs : List Byte) : Dec (Prod Part1Value (List Byte)) :=
  let B := W.maxIntegerBits
  (readBits W bs).bind fun pb =>
    (readEnumByte RoundingMode.ofByte pb.2).bind fun pm =>
      (decodeFraction B false pm.2).bind fun pa =>
        (decodeFraction B false pa.2).bind fun pr =>
          (readSize .integerBits W.guardBits pr.2).bind fun pig =>
            (readSize .integerBits (W.bitCount - pb.1.1) pig.2).bind fun pmg =>
              (readSize .integerBits W.iterations pmg.2).map fun pit =>
                (.precision pb.1.1 pb.1.2 pm.1 pa.1 pr.1 pig.1 pmg.1 pit.1, pit.2)

/-- Read a `real-ball` (`0x41`): ordered endpoints, guarantee, requested, working
and ball bits, and method. -/
def readRealBall (W : WireLimits) (bs : List Byte) : Dec (Prod Part1Value (List Byte)) :=
  let B := W.maxIntegerBits
  (decodeFraction B false bs).bind fun plo =>
    (decodeFraction B false plo.2).bind fun phi =>
      if hle : plo.1.toRat <= phi.1.toRat then
        (readEnumByte decodeGuaranteeByte phi.2).bind fun pg =>
          (readBits W pg.2).bind fun pb =>
            (readSize .integerBits W.bitCount pb.2).bind fun pw =>
              if hwb : pb.1.1 <= pw.1 then
                (readSize .integerBits W.bitCount pw.2).bind fun pbb =>
                  (readEnumByte NumericMethod.ofByte pbb.2).map fun pm =>
                    (.realBall plo.1 phi.1 hle pg.1 pb.1.1 pw.1 pbb.1 pb.1.2 hwb pm.1, pm.2)
              else .error .invalid
      else .error .invalid

/-- Read a `complex-ball` (`0x42`): ordered endpoints of the real and of the
imaginary part, guarantee, requested and working bits, the bits of the two balls,
and method. -/
def readComplexBall (W : WireLimits) (bs : List Byte) : Dec (Prod Part1Value (List Byte)) :=
  let B := W.maxIntegerBits
  (decodeFraction B false bs).bind fun prlo =>
    (decodeFraction B false prlo.2).bind fun prhi =>
      (decodeFraction B false prhi.2).bind fun pilo =>
        (decodeFraction B false pilo.2).bind fun pihi =>
          if h : prlo.1.toRat <= prhi.1.toRat /\ pilo.1.toRat <= pihi.1.toRat then
            (readEnumByte decodeGuaranteeByte pihi.2).bind fun pg =>
              (readBits W pg.2).bind fun pb =>
                (readSize .integerBits W.bitCount pb.2).bind fun pw =>
                  if hwb : pb.1.1 <= pw.1 then
                    (readSize .integerBits W.bitCount pw.2).bind fun prb =>
                      (readSize .integerBits W.bitCount prb.2).bind fun pib =>
                        (readEnumByte NumericMethod.ofByte pib.2).map fun pm =>
                          (.complexBall prlo.1 prhi.1 pilo.1 pihi.1 h.1 h.2 pg.1
                            pb.1.1 pw.1 prb.1 pib.1 pb.1.2 hwb pm.1, pm.2)
                  else .error .invalid
          else .error .invalid

/-- Read a `rounded-real` (`0x43`): value, rounding mode, bits, and the relation of
the rounded value to the exact one. -/
def readRoundedReal (W : WireLimits) (bs : List Byte) : Dec (Prod Part1Value (List Byte)) :=
  (decodeFraction W.maxIntegerBits false bs).bind fun pval =>
    (readEnumByte RoundingMode.ofByte pval.2).bind fun pm =>
      (readBits W pm.2).bind fun pb =>
        (readEnumByte decodeRelationByte pb.2).map fun pr =>
          (.roundedReal pval.1 pm.1 pb.1.1 pb.1.2 pr.1, pr.2)

/-- Read an `assumption-scope` (`0x4F`); the entry count is bounded by the remaining
`nodes`, since every entry costs a node. -/
def readScope (W : WireLimits) (nodes : Nat) (bs : List Byte) :
    Dec (Prod Part1Value (List Byte)) :=
  (readSize .nodes nodes bs).bind fun pn =>
    (decodeScopeEntries W.fields none pn.1 pn.2).bind fun q =>
      if hs : q.1.Pairwise fun a b => stringLt a.1.name b.1.name then
        .ok (.assumptionScope q.1 hs, q.2)
      else .error .invalid

/-- Read the fields of one Part 1 value other than `0x4E` after its tag, under the
field limits of `W` and a remaining node budget that only bounds declared counts.
A tag outside Part 1 fails with `invalid`. -/
def readFields (W : WireLimits) (nodes : Nat) (tag : Byte) (bs : List Byte) :
    Dec (Prod Part1Value (List Byte)) :=
  let input := decodeByteSeq .inputBytes W.maxInputBytes
  if tag = 0x17 then
    (decodeFraction W.maxIntegerBits false bs).map fun p => (.number p.1, p.2)
  else if tag = 0x4C then
    (decodeU64BE bs).bind fun p =>
      if hf : isFiniteBinary64Bits p.1 = true then .ok (.binary64 (FiniteBinary64.mk p.1 hf), p.2)
      else .error .invalid
  else if tag = 0x1B then
    (decodeIdent .inputBytes W.maxInputBytes bs).map fun p => (.symbol p.1, p.2)
  else if tag = 0x18 then
    (readEnumByte NamedConstant.ofByte bs).map fun p => (.constant p.1, p.2)
  else if tag = 0x23 then
    (readEnumByte decodeTruthByte bs).map fun p => (.truth p.1, p.2)
  else if tag = 0x24 then
    (readEnumByte decodeEvidenceByte bs).map fun p => (.evidence p.1, p.2)
  else if tag = 0x0A then
    (readEnumByte decodeTruthByte bs).bind fun pt =>
      (readEnumByte decodeEvidenceByte pt.2).bind fun pe =>
        (input pe.2).map fun p => (.query pt.1 pe.1 p.1, p.2)
  else if tag = 0x14 then
    (readEnumByte decodeCompletenessByte bs).bind fun pc =>
      (input pc.2).map fun p => (.relation pc.1 p.1, p.2)
  else if tag = 0x40 then readPrecision W bs
  else if tag = 0x41 then readRealBall W bs
  else if tag = 0x42 then readComplexBall W bs
  else if tag = 0x43 then readRoundedReal W bs
  else if tag = 0x4F then readScope W nodes bs
  else
    match AlgFlavor.ofTag? tag with
    | some fl => readAlgebraic W nodes fl bs
    | none =>
      match StructuredKind.ofTag? tag with
      | some sk => (input bs).map fun p => (.structured sk p.1, p.2)
      | none => .error .invalid

/-- Admit a value that was read under the field limits: the remaining class checks
(depth and the limits inside a payload), the limits of validating it again, and
its storage cost against the budget `b`. -/
def admit (M : Reval) (W : WireLimits) (b : Storage) (v : Part1Value) : Dec Storage :=
  (within (v.checkClassFits M W)).bind fun _ =>
    (within (v.checkRecheck M W.toLimits)).bind fun _ => charge (v.cost M) b

/-- Decode one Part 1 value body (starting at its 1-byte tag) under `W` and
remaining budget `b`. Reserved tags `0xC0..=0xC3` fail with `unsupported`;
empty input or any other tag outside Part 1 fails with `invalid`. The result is
canonical; whether the library can hold it is left to the caller. -/
def decodeValue (M : Reval) (W : WireLimits) (b : Storage) :
    List Byte -> Dec (Prod Part1Value (Prod Storage (List Byte)))
  | [] => .error .invalid
  | tag :: bs =>
    match ReservedSlot.ofTag? tag with
    | some _ => .error .unsupported
    | none =>
      if tag = 0x4E then
        (decodeErasedPoly M W b bs).map fun q => (.polynomial q.1, q.2)
      else
        (readFields W b.nodes tag bs).bind fun p =>
          (admit M W b p.1).map fun b1 => (p.1, b1, p.2)

/-- Decode a complete data-value body under `L`, rejecting trailing bytes and then
a value that the library cannot hold (`Accepted`) with `invalid`. -/
def decodeBody (M : Reval) (L : Limits) (bs : List Byte) : Dec Part1Value :=
  (decodeValue M (wireLimits L) (Storage.mk L.maxNodes L.maxStorageBytes) bs).bind fun p =>
    (need (p.2.2 = []) .invalid).bind fun _ =>
      (need (Accepted M p.1) .invalid).bind fun _ => .ok p.1

/-- Strict top-level data-value decoder (`ENC-R04` through `ENC-R07`,
`ENC-R12`):
1. Rejects empty input or version `!= 0x01` with `invalid` under all limits.
2. Rejects reserved tags `0xC0..=0xC3` with `unsupported` and non-Part-1 tags
   with `invalid` under all limits.
3. Enforces total input byte length `<= L.maxInputBytes` before decoding.
4. Decodes the body strictly under `L` with no trailing bytes, and rejects a value
   that is not `Accepted` with `invalid`.

A root index is the index of the wire: for `complex-algebraic` it counts all roots
in ascending `(Re, Im)` order, also when the value is real. -/
def decode (M : Reval) (L : Limits) : List Byte -> Dec Part1Value
  | [] => .error .invalid
  | [_] => .error .invalid
  | v :: tag :: rest =>
    (need (v = version) .invalid).bind fun _ =>
      match ReservedSlot.ofTag? tag with
      | some _ => .error .unsupported
      | none =>
        (need (isPart1DataTag tag = true) .invalid).bind fun _ =>
          (need (rest.length + 2 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
            decodeBody M L (tag :: rest)

/-- Parameterized content digest (`ENC-R09`): applies `hash` solely to the
canonical data-value encoding bytes. Collision resistance is an external
cryptographic assumption, never proved here. -/
def digest {D : Type} (hash : List Byte -> D) (v : Part1Value) : D :=
  hash (encode v)

/-! ## Stored values (`0xD0`, `0xD1`, `0xD2`, `ENC-R08`) -/

/-- A stored value pairing a stored class (`Data`, `VerifiableResult`, or
`ExpensiveResult`) with its Part 1 data payload. -/
structure Stored where
  kind : StoredKind
  payload : Part1Value
  deriving DecidableEq, Repr

/-- Whether a stored value counts as verified (`Data` and `VerifiableResult`
do; `ExpensiveResult` does not). -/
def Stored.verified (s : Stored) : Bool :=
  s.kind != .expensive

/-- Sameness of stored values: same stored class and same canonical payload. -/
def Stored.Same (s t : Stored) : Prop :=
  s.kind = t.kind /\ s.payload.Same t.payload

/-- Canonical wire encoding of a stored value: version `0x01`, class byte
(`0xD0..=0xD2`), and canonical payload body. -/
def encodeStored (s : Stored) : List Byte :=
  version :: s.kind.byte :: encodeBody s.payload.canonicalize

/-- Strict stored-value decoder (`ENC-R08`): checks version `0x01`, class byte
in `0xD0..=0xD2`, payload tag classification (`0xC0..=0xC3` -> `unsupported`),
total `maxInputBytes`, full body decoding with no trailing bytes, and only then
runs `verify` on `VerifiableResult` payloads (`false` -> `unverified`). -/
def decodeStored (M : Reval) (L : Limits) (verify : Part1Value -> Bool) : List Byte -> Dec Stored
  | v :: k :: tag :: rest =>
    (need (v = version) .invalid).bind fun _ =>
      match StoredKind.ofByte k with
      | none => .error .invalid
      | some kind =>
        match ReservedSlot.ofTag? tag with
        | some _ => .error .unsupported
        | none =>
          (need (isPart1DataTag tag = true) .invalid).bind fun _ =>
            (need (rest.length + 3 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
              (decodeBody M L (tag :: rest)).bind fun val =>
                (need (kind = .verifiable -> verify val = true) .unverified).bind fun _ =>
                  .ok (Stored.mk kind val)
  | _ => .error .invalid

/-! ## Complete receiving-limit fit predicates -/

/-- A Part 1 value fits `L` for top-level decoding when it fits the body limits,
those of validating it again included, and its canonical wire encoding length
fits `L.maxInputBytes`. -/
def Fits (M : Reval) (L : Limits) (v : Part1Value) : Prop :=
  v.FitsBody M L /\ (encodeBody v).length + 1 <= L.maxInputBytes

/-- A stored value fits `L` for top-level stored decoding when its payload fits
the body limits and its stored wire length fits `L.maxInputBytes`. -/
def StoredFits (M : Reval) (L : Limits) (s : Stored) : Prop :=
  s.payload.FitsBody M L /\ (encodeBody s.payload).length + 2 <= L.maxInputBytes

end Kalyx.Spec.Encoding

end
