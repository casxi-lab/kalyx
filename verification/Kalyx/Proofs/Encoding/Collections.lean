module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Kalyx.Proofs.Encoding.Truncation
import Kalyx.Proofs.Encoding.MapKeys
import Kalyx.Proofs.Encoding.CompositeMonotonicity
import Kalyx.Proofs.Encoding.CompositePartOne
import Kalyx.Proofs.Encoding.CompositeCosts
import Kalyx.Proofs.Encoding.Stepping
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: proofs for collection values

One theorem for each registered statement of `Kalyx.Statements.Encoding.Collections`, put
together from the modules that prove it.
-/

namespace Kalyx.Proofs.Encoding.Collections

open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.CompositeRoundTrip
open Kalyx.Proofs.Encoding.MapKeys

/-- Proves `CompositeCanonicalization`. -/
public theorem compositeCanonicalization : CompositeCanonicalization :=
  KeyOrder.compositeCanonicalization

/-- Proves `CompositeRoundTripAndSoundness`. -/
public theorem compositeRoundTripAndSoundness : CompositeRoundTripAndSoundness :=
  CompositeRoundTrip.compositeRoundTripAndSoundness

/-- Proves `CompositeInjectivityAndDigests`. -/
public theorem compositeInjectivityAndDigests : CompositeInjectivityAndDigests :=
  CompositeRoundTrip.compositeInjectivityAndDigests

/-- Proves `CompositeStrictRejection`. -/
public theorem compositeStrictRejection : CompositeStrictRejection :=
  Truncation.compositeStrictRejection

/-- Proves `MapKeyTagAndCanonicalOrder`. -/
public theorem mapKeyTagAndCanonicalOrder : MapKeyTagAndCanonicalOrder :=
  ⟨fun _ _ => ⟨_, rfl⟩, decodeMapKey_encodeMapKey,
    fun W bs rest k => decodeMapKey_sound W k bs rest, encodeMapKey_inj, decodeMapKey_tag_invalid,
    decodeMapKey_bool_invalid, decode_map_key_invalid, mapKey_ltDec_of_tag_lt, compareString_lt_iff,
    encode_map_perm, encode_record_perm, decode_map_ascends, decode_record_ascends,
    decode_unordered⟩

/-- Proves `CompositeLimitMonotonicity`. -/
public theorem compositeLimitMonotonicity : CompositeLimitMonotonicity :=
  CompositeMonotonicity.compositeLimitMonotonicity

/-- Proves `CompositeDepthBoundary`. -/
public theorem compositeDepthBoundary : CompositeDepthBoundary :=
  CompositeRoundTrip.compositeDepthBoundary

/-- Proves `CompositeExtendsPartOne`. -/
public theorem compositeExtendsPartOne : CompositeExtendsPartOne :=
  CompositePartOne.compositeExtendsPartOne

/-- Proves `CompositeCostAgreement`. -/
public theorem compositeCostAgreement : CompositeCostAgreement :=
  ⟨CompositeCosts.toVal_agrees, CompositeCosts.exists_costing, CompositeCosts.exists_toVal,
    CompositeCosts.cost_kinds, fun _ n => Stepping.forecast_eq_exact_iff n,
    fun _ n => Stepping.yields_of_never n⟩

end Kalyx.Proofs.Encoding.Collections
