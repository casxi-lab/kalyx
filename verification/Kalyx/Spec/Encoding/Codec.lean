module

public import Kalyx.Spec.Encoding.Values

/-!
# Stable value encoding: Part 1 codec, content digests, and stored values

This module defines the total canonical encoder, strict budget-checking
decoder, parameterized content digest, and stored-value codec (`0xD0`, `0xD1`,
`0xD2`) for all 44 Part 1 constructible value kinds plus the 4 reserved
non-constructible slots (`0xC0..=0xC3` -> `FaultKind::Unsupported`), matching
`docs/components/encoding/contract.md` (`ENC-R01` through `ENC-R09`, `ENC-R12`).
Snapshots (`0xE0`) and exact matrices (`0x60..=0xBF`) are excluded.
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

/-- Decode `k` strictly ascending rational lower terms `< deg` of an
`AlgMinPoly`, charging each term plus `(1, 4)` join cost. -/
def decodeAlgLower (L : Limits) (deg : Nat) :
    Option Nat -> Nat -> Storage -> List Byte ->
      Dec (Prod (List (Prod Nat RawFraction)) (Prod Storage (List Byte)))
  | _, 0, rem, rest => .ok ([], rem, rest)
  | prev, k + 1, rem, rest =>
    (readSize .exponent L.maxExponent rest).bind fun pd =>
      (need (degreeAbove prev pd.1 = true /\ pd.1 < deg) .invalid).bind fun _ =>
        (decodeFraction L.maxIntegerBits true pd.2).bind fun pf =>
          let step := storageAdd (polyTermCost 1 (ratCost pf.1) pd.1) (Storage.mk 1 4)
          (charge step rem).bind fun rem1 =>
            (decodeAlgLower L deg (some pd.1) k rem1 pf.2).map fun q =>
              ((pd.1, pf.1) :: q.1, q.2)

/-- Decode a canonical `AlgMinPoly` under `L` and remaining budget `b`. -/
def decodeAlgMinPoly (L : Limits) (b : Storage) (bs : List Byte) :
    Dec (Prod AlgMinPoly (Prod Storage (List Byte))) :=
  (readSize .exponent L.maxExponent bs).bind fun pdeg =>
    if hpos : 1 <= pdeg.1 then
      let lead := polyTermCost 1 (Storage.mk 1 5) pdeg.1
      (charge lead b).bind fun b0 =>
        (readSize .nodes b0.nodes pdeg.2).bind fun pn =>
          (decodeAlgLower L pdeg.1 none pn.1 b0 pn.2).bind fun q =>
            if hs : q.1.Pairwise fun a b => a.1 < b.1 then
              if hbd : forall t, List.Mem t q.1 -> t.1 < pdeg.1 then
                .ok (AlgMinPoly.mk pdeg.1 hpos q.1 hs hbd, q.2)
              else .error .invalid
            else .error .invalid
    else .error .invalid

/-- Wire encoding of a number-field coefficient `NfCoeff`. -/
def encodeNfCoeff {deg : Nat} (c : NfCoeff deg) : List Byte :=
  encodePolyTerms encodeFraction c.terms

/-- Decode `k` strictly ascending rational terms `< deg` of a number-field
coefficient. -/
def decodeNfTerms (L : Limits) (deg : Nat) :
    Option Nat -> Nat -> List Byte -> Dec (Prod (List (Prod Nat RawFraction)) (List Byte))
  | _, 0, rest => .ok ([], rest)
  | prev, k + 1, rest =>
    (readSize .exponent L.maxExponent rest).bind fun pd =>
      (need (degreeAbove prev pd.1 = true /\ pd.1 < deg) .invalid).bind fun _ =>
        (decodeFraction L.maxIntegerBits true pd.2).bind fun pf =>
          (decodeNfTerms L deg (some pd.1) k pf.2).map fun q =>
            ((pd.1, pf.1) :: q.1, q.2)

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

/-- Wire encoding of an `ErasedPoly` body (after tag `0x4E`). -/
def encodeErasedPoly : ErasedPoly -> List Byte
  | .rationals v ts _ =>
    baseRingByte .rationals :: encodeIdent v ++ encodePolyTerms encodeFraction ts
  | .primeField p _ v ts _ =>
    baseRingByte .primeField :: encodeNat p ++ encodeIdent v ++ encodePolyTerms encodeNat ts
  | .numberField g mp ri v ts _ =>
    baseRingByte .numberField :: encodeIdent g ++ encodeAlgMinPoly mp ++ encodeNat ri ++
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

/-- Decode an `ErasedPoly` (`0x4E`) body under `L` and remaining budget `b`. -/
def decodeErasedPoly (L : Limits) (b : Storage) (bs : List Byte) :
    Dec (Prod ErasedPoly (Prod Storage (List Byte))) :=
  (readEnumByte decodeBaseRingByte bs).bind fun pr =>
    match pr.1 with
    | .rationals =>
      (charge (Storage.mk 1 4) b).bind fun b0 =>
        (decodePolyTail L (fun _ => decodeFraction L.maxIntegerBits true) ratCost b0 pr.2).map fun q =>
          (.rationals q.1.1 q.1.2.1 q.1.2.2, q.2)
    | .primeField =>
      (readNatBits L.maxIntegerBits pr.2).bind fun pm =>
        if hm : 2 <= pm.1 then
          (charge (Storage.mk 1 (natBytes pm.1)) b).bind fun b0 =>
            (decodePolyTail L (fun _ => decodeModCoeff L.maxIntegerBits pm.1)
              (fun r => Storage.mk 1 (natBytes r)) b0 pm.2).map fun q =>
              (.primeField pm.1 hm q.1.1 q.1.2.1 q.1.2.2, q.2)
        else .error .invalid
    | .numberField =>
      (decodeIdent .inputBytes L.maxInputBytes pr.2).bind fun pg =>
        (decodeAlgMinPoly L b pg.2).bind fun pmp =>
          (readSize .exponent L.maxExponent pmp.2.2).bind fun pri =>
            (charge (Storage.mk 1 (4 + pg.1.bytes.length + pri.1.size)) pmp.2.1).bind fun b0 =>
              (decodePolyTail L (fun remNodes => decodeNfCoeff L remNodes pmp.1.deg)
                nfCoeffCost b0 pri.2).map fun q =>
                (.numberField pg.1 pmp.1 pri.1 q.1.1 q.1.2.1 q.1.2.2, q.2)
    | .integers =>
      (charge (Storage.mk 1 4) b).bind fun b0 =>
        (decodePolyTail L (fun _ => decodeInt L.maxIntegerBits true)
          (fun z => Storage.mk 1 (intBytes z)) b0 pr.2).map fun q =>
          (.integers q.1.1 q.1.2.1 q.1.2.2, q.2)
    | .residueRing =>
      (readNatBits L.maxIntegerBits pr.2).bind fun pm =>
        if hm : 2 <= pm.1 then
          (charge (Storage.mk 1 (natBytes pm.1)) b).bind fun b0 =>
            (decodePolyTail L (fun _ => decodeModCoeff L.maxIntegerBits pm.1)
              (fun r => Storage.mk 1 (natBytes r)) b0 pm.2).map fun q =>
              (.residueRing pm.1 hm q.1.1 q.1.2.1 q.1.2.2, q.2)
        else .error .invalid

/-! ## Assumption scope (`0x4F`) codec -/

/-- Wire encoding of an assumption scope: entry count followed by strictly
UTF-8-ascending `(Ident, ByteSeq)` pairs. -/
def encodeScopeEntries (es : List (Prod Ident (List UInt8))) : List Byte :=
  encodeNat es.length ++ es.flatMap fun e => encodeIdent e.1 ++ encodeByteSeq e.2

/-- Strict UTF-8 identifier ordering check against an optional previous key. -/
def identAbove : Option Ident -> Ident -> Bool
  | none, _ => true
  | some p, x => compareString p.name x.name == .lt

/-- Decode `n` strictly UTF-8-ascending assumption-scope entries. -/
def decodeScopeEntries (L : Limits) :
    Option Ident -> Nat -> Storage -> List Byte ->
      Dec (Prod (List (Prod Ident (List UInt8))) (Prod Storage (List Byte)))
  | _, 0, b, bs => .ok ([], b, bs)
  | prev, n + 1, b, bs =>
    (decodeIdent .inputBytes L.maxInputBytes bs).bind fun px =>
      (need (identAbove prev px.1 = true) .invalid).bind fun _ =>
        (decodeByteSeq .inputBytes L.maxInputBytes px.2).bind fun pb =>
          (charge (Storage.mk 1 (8 + px.1.bytes.length + pb.1.length)) b).bind fun b1 =>
            (decodeScopeEntries L (some px.1) n b1 pb.2).map fun q =>
              ((px.1, pb.1) :: q.1, q.2)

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
  | .precision bits _ mode gb => encodeNat bits ++ [mode.byte] ++ encodeNat gb
  | .realBall lo hi _ g bits wb _ _ =>
    encodeFraction lo ++ encodeFraction hi ++ [encodeGuarantee g] ++
      encodeNat bits ++ encodeNat wb
  | .complexBall rlo rhi ilo ihi _ _ g bits wb _ _ =>
    encodeFraction rlo ++ encodeFraction rhi ++ encodeFraction ilo ++ encodeFraction ihi ++
      [encodeGuarantee g] ++ encodeNat bits ++ encodeNat wb
  | .roundedReal val mode bits _ =>
    encodeFraction val ++ [mode.byte] ++ encodeNat bits
  | .assumptionScope es _ => encodeScopeEntries es
  | .structured _ bs => encodeByteSeq bs

/-- Total canonical data-value encoder (`ENC-R02`): canonicalizes `v` first,
then prepends the fixed version byte `0x01`. -/
def encode (v : Part1Value) : List Byte :=
  version :: encodeBody v.canonicalize

/-- Decode one Part 1 value body (starting at its 1-byte tag) under `L` and
remaining budget `b`. Reserved tags `0xC0..=0xC3` fail with `unsupported`;
empty input or any other tag fails with `invalid`. -/
def decodeValue (L : Limits) (b : Storage) :
    List Byte -> Dec (Prod Part1Value (Prod Storage (List Byte)))
  | [] => .error .invalid
  | tag :: bs =>
    match ReservedSlot.ofTag? tag with
    | some _ => .error .unsupported
    | none =>
      if tag = 0x17 then
        (decodeFraction L.maxIntegerBits false bs).bind fun pf =>
          (charge (ratCost pf.1) b).map fun b1 => (.number pf.1, b1, pf.2)
      else if tag = 0x4E then
        (decodeErasedPoly L b bs).map fun q => (.polynomial q.1, q.2)
      else if tag = 0x4C then
        (decodeU64BE bs).bind fun pu =>
          if hf : isFiniteBinary64Bits pu.1 = true then
            (charge (Storage.mk 1 8) b).map fun b1 =>
              (.binary64 (FiniteBinary64.mk pu.1 hf), b1, pu.2)
          else .error .invalid
      else if tag = 0x1B then
        (decodeIdent .inputBytes L.maxInputBytes bs).bind fun px =>
          (charge (Storage.mk 1 (8 + px.1.bytes.length)) b).map fun b1 => (.symbol px.1, b1, px.2)
      else if tag = 0x18 then
        (charge (Storage.mk 1 4) b).bind fun b1 =>
          (readEnumByte NamedConstant.ofByte bs).map fun pc => (.constant pc.1, b1, pc.2)
      else if tag = 0x23 then
        (charge (Storage.mk 1 4) b).bind fun b1 =>
          (readEnumByte decodeTruthByte bs).map fun pt => (.truth pt.1, b1, pt.2)
      else if tag = 0x24 then
        (charge (Storage.mk 1 4) b).bind fun b1 =>
          (readEnumByte decodeEvidenceByte bs).map fun pe => (.evidence pe.1, b1, pe.2)
      else if tag = 0x0A then
        (readEnumByte decodeTruthByte bs).bind fun pt =>
          (readEnumByte decodeEvidenceByte pt.2).bind fun pe =>
            (decodeByteSeq .inputBytes L.maxInputBytes pe.2).bind fun pb =>
              (charge (Storage.mk 1 (8 + pb.1.length)) b).map fun b1 =>
                (.query pt.1 pe.1 pb.1, b1, pb.2)
      else if tag = 0x14 then
        (readEnumByte decodeCompletenessByte bs).bind fun pc =>
          (decodeByteSeq .inputBytes L.maxInputBytes pc.2).bind fun pb =>
            (charge (Storage.mk 1 (8 + pb.1.length)) b).map fun b1 =>
              (.relation pc.1 pb.1, b1, pb.2)
      else if tag = 0x40 then
        (readSize .exponent L.maxExponent bs).bind fun pbits =>
          if hpos : 1 <= pbits.1 then
            (readEnumByte RoundingMode.ofByte pbits.2).bind fun pm =>
              (readSize .exponent L.maxExponent pm.2).bind fun pgb =>
                (charge (Storage.mk 1 (8 + pbits.1.size + pgb.1.size)) b).map fun b1 =>
                  (.precision pbits.1 hpos pm.1 pgb.1, b1, pgb.2)
          else .error .invalid
      else if tag = 0x41 then
        (decodeFraction L.maxIntegerBits false bs).bind fun plo =>
          (decodeFraction L.maxIntegerBits false plo.2).bind fun phi =>
            if hle : plo.1.toRat <= phi.1.toRat then
              (readEnumByte decodeGuaranteeByte phi.2).bind fun pg =>
                (readSize .exponent L.maxExponent pg.2).bind fun pbits =>
                  if hpos : 1 <= pbits.1 then
                    (readSize .exponent L.maxExponent pbits.2).bind fun pwb =>
                      if hwb : pbits.1 <= pwb.1 then
                        let c := storageAdd (Storage.mk 1 (8 + pbits.1.size + pwb.1.size))
                          (storageAdd (ratCost plo.1) (ratCost phi.1))
                        (charge c b).map fun b1 =>
                          (.realBall plo.1 phi.1 hle pg.1 pbits.1 pwb.1 hpos hwb, b1, pwb.2)
                      else .error .invalid
                  else .error .invalid
            else .error .invalid
      else if tag = 0x42 then
        (decodeFraction L.maxIntegerBits false bs).bind fun prlo =>
          (decodeFraction L.maxIntegerBits false prlo.2).bind fun prhi =>
            if hre : prlo.1.toRat <= prhi.1.toRat then
              (decodeFraction L.maxIntegerBits false prhi.2).bind fun pilo =>
                (decodeFraction L.maxIntegerBits false pilo.2).bind fun pihi =>
                  if him : pilo.1.toRat <= pihi.1.toRat then
                    (readEnumByte decodeGuaranteeByte pihi.2).bind fun pg =>
                      (readSize .exponent L.maxExponent pg.2).bind fun pbits =>
                        if hpos : 1 <= pbits.1 then
                          (readSize .exponent L.maxExponent pbits.2).bind fun pwb =>
                            if hwb : pbits.1 <= pwb.1 then
                              let c := storageAdd (Storage.mk 1 (8 + pbits.1.size + pwb.1.size))
                                (storageAdd (storageAdd (ratCost prlo.1) (ratCost prhi.1))
                                  (storageAdd (ratCost pilo.1) (ratCost pihi.1)))
                              (charge c b).map fun b1 =>
                                (.complexBall prlo.1 prhi.1 pilo.1 pihi.1 hre him
                                  pg.1 pbits.1 pwb.1 hpos hwb, b1, pwb.2)
                            else .error .invalid
                        else .error .invalid
                  else .error .invalid
            else .error .invalid
      else if tag = 0x43 then
        (decodeFraction L.maxIntegerBits false bs).bind fun pval =>
          (readEnumByte RoundingMode.ofByte pval.2).bind fun pm =>
            (readSize .exponent L.maxExponent pm.2).bind fun pbits =>
              if hpos : 1 <= pbits.1 then
                let c := storageAdd (Storage.mk 1 (8 + pbits.1.size)) (ratCost pval.1)
                (charge c b).map fun b1 =>
                  (.roundedReal pval.1 pm.1 pbits.1 hpos, b1, pbits.2)
              else .error .invalid
      else if tag = 0x4F then
        (charge (Storage.mk 1 8) b).bind fun b0 =>
          (readSize .nodes b0.nodes bs).bind fun pn =>
            (decodeScopeEntries L none pn.1 b0 pn.2).bind fun q =>
              if hs : q.1.Pairwise fun a b => stringLt a.1.name b.1.name then
                .ok (.assumptionScope q.1 hs, q.2)
              else .error .invalid
      else
        match AlgFlavor.ofTag? tag with
        | some fl =>
          (decodeAlgMinPoly L b bs).bind fun pmp =>
            (readSize .exponent L.maxExponent pmp.2.2).bind fun pri =>
              (charge (Storage.mk 1 (4 + pri.1.size)) pmp.2.1).map fun b1 =>
                (.algebraic fl (AlgNumber.mk pmp.1 pri.1 none), b1, pri.2)
        | none =>
          match StructuredKind.ofTag? tag with
          | some sk =>
            (decodeByteSeq .inputBytes L.maxInputBytes bs).bind fun pb =>
              (charge (Storage.mk 1 (8 + pb.1.length)) b).map fun b1 =>
                (.structured sk pb.1, b1, pb.2)
          | none => .error .invalid

/-- Decode a complete data-value body under `L`, rejecting trailing bytes with
`invalid`. -/
def decodeBody (L : Limits) (bs : List Byte) : Dec Part1Value :=
  (decodeValue L (Storage.mk L.maxNodes L.maxStorageBytes) bs).bind fun p =>
    (need (p.2.2 = []) .invalid).bind fun _ => .ok p.1

/-- Strict top-level data-value decoder (`ENC-R04` through `ENC-R07`,
`ENC-R12`):
1. Rejects empty input or version `!= 0x01` with `invalid` under all limits.
2. Rejects reserved tags `0xC0..=0xC3` with `unsupported` and non-Part-1 tags
   with `invalid` under all limits.
3. Enforces total input byte length `<= L.maxInputBytes` before decoding.
4. Decodes the body strictly under `L` with no trailing bytes. -/
def decode (L : Limits) : List Byte -> Dec Part1Value
  | [] => .error .invalid
  | [_] => .error .invalid
  | v :: tag :: rest =>
    (need (v = version) .invalid).bind fun _ =>
      match ReservedSlot.ofTag? tag with
      | some _ => .error .unsupported
      | none =>
        (need (isPart1DataTag tag = true) .invalid).bind fun _ =>
          (need (rest.length + 2 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
            decodeBody L (tag :: rest)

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
def decodeStored (L : Limits) (verify : Part1Value -> Bool) : List Byte -> Dec Stored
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
              (decodeBody L (tag :: rest)).bind fun val =>
                (need (kind = .verifiable -> verify val = true) .unverified).bind fun _ =>
                  .ok (Stored.mk kind val)
  | _ => .error .invalid

/-! ## Complete receiving-limit fit predicates -/

/-- A Part 1 value fits `L` for top-level decoding when it fits the body limits
and its canonical wire encoding length fits `L.maxInputBytes`. -/
def Fits (L : Limits) (v : Part1Value) : Prop :=
  v.FitsBody L /\ (encodeBody v).length + 1 <= L.maxInputBytes

/-- A stored value fits `L` for top-level stored decoding when its payload fits
the body limits and its stored wire length fits `L.maxInputBytes`. -/
def StoredFits (L : Limits) (s : Stored) : Prop :=
  s.payload.FitsBody L /\ (encodeBody s.payload).length + 2 <= L.maxInputBytes

end Kalyx.Spec.Encoding

end
