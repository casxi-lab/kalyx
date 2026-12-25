module

public import Kalyx.Statements.Encoding.SessionWitnesses
import Kalyx.Proofs.Encoding.CollectionWitnesses
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: proof of the witnesses of programs, functions and streams

Proves `SessionKindWitnesses` with the lemmas of
`Kalyx.Proofs.Encoding.CollectionWitnesses`: a witness by its parts (`witnessed`), a value
that decodes to itself by the round trip (`reads`), and a refusal by evaluation in the kernel
(`of_endsWith`). What user functions give is worked out here (`applyLaws_squares`).
-/

namespace Kalyx.Proofs.Encoding.SessionWitnesses

open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.CollectionWitnesses

/-- Every result of `squares` is an integer in the form of `DataValue.ofInt`, and it does not
depend on the order of the entries of its argument. -/
private theorem applyLaws_squares : ApplyLaws witnessReval commandWitness squares := by
  have hi {f : Func DataValue} {v w : DataValue} (h : squares f v = some w) :
      exists z, w = .ofInt z := by
    obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, rfl⟩
  have atoms (z : Int) (a : Part1Value) (h : List.Mem a (DataValue.ofInt z).atoms) :
      a = .structured .term (integerTerm z) := List.mem_singleton.mp h
  refine ⟨fun f v w _ _ h => ?_, fun f v w _ _ h => ?_, fun f v w _ _ h => ?_, fun f v => ?_⟩
  · obtain ⟨z, rfl⟩ := hi h; exact rfl
  · obtain ⟨z, rfl⟩ := hi h; exact ⟨fun a h => atoms z a h ▸ trivial, rfl⟩
  · obtain ⟨z, rfl⟩ := hi h; exact ⟨fun a h => atoms z a h ▸ rfl, rfl⟩
  · have hv : integerOf v.canonicalize = integerOf v := by
      cases v with
      | atom a => cases a <;> rfl
      | _ => rfl
    rw [squares, squares, hv, Option.map_map]
    rfl

/-- The `map` of the witnesses behind its first step. -/
private def mapBehind : Stage DataValue := .apply .map (.leaf (.range 1 2 1)) squareFunction

/-- The `zip` of the witnesses behind two steps. -/
private def zipBehind : Stage DataValue :=
  .zip (.leaf (.range 1 2 1)) (.apply .filter (.leaf (.range 1 2 1)) squareFunction)
    (some (.ofInt 0))

/-- Proves `SessionKindWitnesses`. -/
public theorem sessionKindWitnesses : SessionKindWitnesses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨rfl, ?_⟩, applyLaws_squares,
    ⟨rfl, mapBehind, ?_, rfl⟩, ⟨rfl, rfl⟩, fun _ => rfl, ⟨rfl, ?_⟩⟩
  -- The sixteen witnesses: ten programs, two functions, a stream and three iterators.
  iterate 16 exact witnessed (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩
    -- The two programs that are accepted: with a word `pi`, and with a symbol `true`.
    all_goals exact reads rfl rfl rfl (by decide +kernel) rfl rfl (by decide +kernel)
  -- The two lists of what is `invalid`: eleven values, then six bodies.
  iterate 2
    · repeat refine List.forall_mem_cons.mpr ⟨of_endsWith (by decide +kernel), ?_⟩
      exact List.forall_mem_nil _
  -- A repeated key, a repeated name, a reserved tag, a stage of another row, a tagged function.
  iterate 5 exact of_endsWith (by decide +kernel)
  · exact reads rfl rfl rfl rfl rfl rfl (by decide +kernel)
  -- The limits of the depth, of an integer after `let pi`, of the operands and of a counter.
  iterate 4 exact of_endsWith (by decide +kernel)
  · exact reads rfl rfl rfl rfl rfl rfl (by decide +kernel)
  · exact of_endsWith (by decide +kernel)
  · unfold DataValue.WellFormed; decide +kernel
  · exact reads (v := .iterator mapBehind) rfl rfl rfl rfl rfl rfl (by decide +kernel)
  · exact witnessed (v := .iterator zipBehind) (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide)

end Kalyx.Proofs.Encoding.SessionWitnesses
