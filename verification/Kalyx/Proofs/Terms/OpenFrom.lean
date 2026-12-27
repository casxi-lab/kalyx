module

public import Kalyx.Statements.Terms.Constructors
public import Kalyx.Proofs.Terms.Definedness

/-!
# Properties that pass from the operands to the result

A sum, a product and a power are built from their operands by taking terms
apart into bases, factors, cores, radicands and open poles, and by putting
numbers, powers, products and sums together. `Kept Q` says that these steps
keep the property `Q`, and `OpenFrom ts u` that the term `u` has every such
property that the terms `ts` have. That the result of a constructor comes from
its operands in this sense is not proved here; it is left to the proofs about
the constructors.

Two consequences of `OpenFrom ts u`: every node of `u` is built or a node of
one of `ts` (`NodesFrom`); and where the terms `ts` are values with their
conditions in their places (`Valued`), as canonical values are, and every
`piecewise` without a negative power that they read is defined, every one that
`u` reads is defined (`PlainDefinedAt`). The property that the steps keep there
is `Valued` and `PlainDefinedAt` together, not `PlainDefinedAt` alone.
-/

namespace Kalyx.Proofs.Terms

open Kalyx.Spec.Terms
open Kalyx.Spec.Terms.OpenPoles (Term.poles)
open Kalyx.Statements.Terms.OpenPoles

variable {ts : List Term} {u : Term}

/-- A property that the steps of a construction keep: numbers have it, a power, a product and a
sum have it exactly when their parts have it, and it passes from a root to its radicand and from
a term to its open poles. -/
public structure Kept (Q : Term → Prop) : Prop where
  /-- Numbers have the property. -/
  number : ∀ q, Q (.number q)
  /-- A power has it when its base has. -/
  power : ∀ {b k}, Q (.power b k) ↔ Q b
  /-- A product has it when its factors have. -/
  product : ∀ {c fs}, Q (.product c fs) ↔ ∀ f ∈ fs, Q f
  /-- A sum has it when its cores have. -/
  sum : ∀ {c ms}, Q (.sum c ms) ↔ ∀ m ∈ ms, Q m.2
  /-- It passes from a root to its radicand. -/
  radicand : ∀ {b u n}, rootOf b = some (u, n) → Q b → Q u
  /-- It passes from a term to its open poles. -/
  pole : ∀ {t w}, w ∈ Term.poles t → Q t → Q w

/-- The term `u` has every property that the steps of a construction keep and that the terms `ts`
have. -/
@[expose] public def OpenFrom (ts : List Term) (u : Term) : Prop :=
  ∀ Q, Kept Q → (∀ t ∈ ts, Q t) → Q u

/-- To come from `ts` is itself such a property. -/
public theorem kept_openFrom (ts : List Term) : Kept (OpenFrom ts) where
  number q _ hQ _ := hQ.number q
  power := ⟨fun h Q hQ ht => hQ.power.1 (h Q hQ ht), fun h Q hQ ht => hQ.power.2 (h Q hQ ht)⟩
  product := ⟨fun h f hf Q hQ ht => hQ.product.1 (h Q hQ ht) f hf,
    fun h Q hQ ht => hQ.product.2 fun f hf => h f hf Q hQ ht⟩
  sum := ⟨fun h m hm Q hQ ht => hQ.sum.1 (h Q hQ ht) m hm,
    fun h Q hQ ht => hQ.sum.2 fun m hm => h m hm Q hQ ht⟩
  radicand hr h Q hQ ht := hQ.radicand hr (h Q hQ ht)
  pole hw h Q hQ ht := hQ.pole hw (h Q hQ ht)

/-- A term of `ts` comes from `ts`. -/
public theorem OpenFrom.self {t : Term} (ht : t ∈ ts) : OpenFrom ts t := fun _ _ h => h t ht
/-- What comes from terms that come from `ts` comes from `ts`. -/
public theorem OpenFrom.trans {ss : List Term} (hu : OpenFrom ss u)
    (hs : ∀ s ∈ ss, OpenFrom ts s) : OpenFrom ts u :=
  fun Q hQ ht => hu Q hQ fun s h => hs s h Q hQ ht
/-- What comes from `ts` comes from more terms. -/
public theorem OpenFrom.mono {ts' : List Term} (hu : OpenFrom ts u) (h : ∀ t ∈ ts, t ∈ ts') :
    OpenFrom ts' u := hu.trans fun t ht => .self (h t ht)

/-- The nodes of a term that comes from `ts` are built or nodes of one of `ts`. -/
public theorem OpenFrom.nodesFrom (h : OpenFrom ts u) : NodesFrom ts u := by
  refine h (NodesFrom ts) ⟨.number, ⟨fun h => h.sub ?_, .power _⟩, ⟨fun h f hf => h.sub ?_,
    .product _⟩, ⟨fun h m hm => h.sub ?_, .sum _⟩, fun hr h => h.sub ?_, fun hw h => ?_⟩
    fun _ => .self
  · simp [Term.nodes, mem_nodes_self]
  · exact mem_nodes_factor hf
  · rw [Term.nodes]; exact .tail _ (mem_nodesPairs.2 ⟨m, hm, mem_nodes_self _⟩)
  · obtain ⟨-, hd, rest, rfl, -⟩ := rootOf_some hr
    simp [Term.nodes, Term.nodesList, mem_nodes_self]
  · obtain ⟨s, hs, ⟨_, _, -, -, rfl⟩ | ⟨b, k, -, -, rfl, rfl⟩⟩ := poles_node hw
    exacts [h.sub hs, ((h.sub hs).sub (by simp [Term.nodes, mem_nodes_self])).power _]

/-- The `piecewise` without a negative power that a term from `ts` reads are defined where those
that the values `ts` read are. -/
public theorem OpenFrom.plainDefinedAt {I : Interp} {ρ : Assignment} (h : OpenFrom ts u)
    (hv : ∀ t ∈ ts, Valued t) (hp : PlainDefinedList I ρ ts) : PlainDefinedAt I ρ u := by
  refine (h (fun t => Valued t ∧ PlainDefinedAt I ρ t) ⟨fun q => ⟨valued_number q, ?_⟩, ?_, ?_, ?_,
    fun {b u n} hr h => ?_, fun hw h => plainDefinedAt_pole hw h.1 h.2⟩
    fun t ht => ⟨hv t ht, plainDefinedList_iff.1 hp t ht⟩).2
  · simp [PlainDefinedAt]
  · intro b k; rw [valued_power, PlainDefinedAt]
  · intro c fs; rw [valued_product, PlainDefinedAt, plainDefinedList_iff, forall₂_and]
  · intro c ms; rw [valued_sum, PlainDefinedAt, plainDefinedPairs_iff, forall₂_and]
  · obtain ⟨hd, rest, rfl, hc, -⟩ := root_registered hr
    exact ⟨(valued_call fun e => by rw [e] at hc; cases hc).1 h.1 u (.head _),
      (plainDefinedAt_registered hc).1 h.2 u (.head _)⟩

end Kalyx.Proofs.Terms
