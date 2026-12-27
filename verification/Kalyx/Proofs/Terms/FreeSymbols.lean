module

public import Kalyx.Statements.Terms.Constructors
import Kalyx.Proofs.Terms.Sums
import Kalyx.Proofs.Terms.Products
import Kalyx.Proofs.Terms.Grouping

/-!
# Terms: merging, free-symbol scoping, evaluation scope and fixed logical bytes

Proofs of `MergingAddsCoefficientsAndExponents`, `FreeSymbolsRespectBindings`,
`EvalRespectsFreeScope`, and `LogicalBytesOfConstantsAndCalls` from
`Kalyx.Statements.Terms`.
-/

namespace Kalyx.Proofs.Terms

open Kalyx.Spec.Terms Kalyx.Statements.Terms

/-! ## Merging -/

/-- Proves `MergingAddsCoefficientsAndExponents`. -/
public theorem mergingAddsCoefficientsAndExponents : MergingAddsCoefficientsAndExponents :=
  fun o me R ho _ =>
  And.intro (Sums.sumsMergeCoefficients o me R ho)
    (And.intro (fun _ _ _ _ hc hp hr h0 hu hq => Products.mkProduct_parts o ho hc hp hr h0 hu hq)
      (And.intro (fun _ _ _ h => Products.mkProduct_zero o ho me h)
        (And.intro (fun _ _ _ hw => Products.mkProduct_one o ho me hw)
          (And.intro (fun _ hk => Products.mkPower_imaginaryUnit o me hk)
            (And.intro (fun _ _ hw hk => Products.mkPower_one ho hw hk)
              (And.intro (Grouping.powersOfRoots o me R ho)
                (Grouping.productsOfRootPowers o me R ho)))))))

/-! ## Free-symbol scoping helpers -/

private theorem contains_append_false {a b : List String} {s : String}
    (ha : a.contains s = false) (hb : b.contains s = false) : (a ++ b).contains s = false := by
  rw [List.contains_append, ha, hb]; rfl

mutual

private theorem freeSymbolsIn_not_mem_bound (bound : List String) (s : String)
    (hb : bound.contains s = true) : (t : Term) -> (t.freeSymbolsIn bound).contains s = false
  | .number _ | .constant _ => rfl
  | .symbol name => by
    simp only [Term.freeSymbolsIn]
    by_cases h : bound.contains name = true
    . rw [h]; rfl
    . have hne : Not (name = s) := fun heq => h (by rw [heq]; exact hb)
      rw [Bool.eq_false_iff.2 h]
      simp only [Bool.false_eq_true, ite_false, List.contains_cons, List.contains_nil,
        Bool.or_false, beq_eq_false_iff_ne.2 (Ne.symm hne)]
  | .call h args => by
    simp only [Term.freeSymbolsIn]
    split
    . exact freeSymbolsDerivIn_not_mem_bound bound s hb args
    . split
      . cases hsub : substituteCallBoundNames? args with
        | none => exact freeSymbolsListIn_not_mem_bound bound s hb args
        | some xs => exact freeSymbolsSubIn_not_mem_bound bound xs s hb args
      . exact freeSymbolsListIn_not_mem_bound bound s hb args
  | .power b _ => freeSymbolsIn_not_mem_bound bound s hb b
  | .product _ fs => freeSymbolsListIn_not_mem_bound bound s hb fs
  | .sum _ ms => freeSymbolsPairsIn_not_mem_bound bound s hb ms
  | .condition _ ops => freeSymbolsListIn_not_mem_bound bound s hb ops
  termination_by structural t => t

private theorem freeSymbolsListIn_not_mem_bound (bound : List String) (s : String)
    (hb : bound.contains s = true) : (ts : List Term) ->
    (Term.freeSymbolsListIn bound ts).contains s = false
  | [] => rfl
  | t :: ts =>
    contains_append_false (freeSymbolsIn_not_mem_bound bound s hb t)
      (freeSymbolsListIn_not_mem_bound bound s hb ts)
  termination_by structural ts => ts

private theorem freeSymbolsDerivIn_not_mem_bound (bound : List String) (s : String)
    (hb : bound.contains s = true) : (ts : List Term) ->
    (Term.freeSymbolsDerivIn bound ts).contains s = false
  | [u, _, n] =>
    contains_append_false (freeSymbolsIn_not_mem_bound bound s hb u)
      (freeSymbolsIn_not_mem_bound bound s hb n)
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  termination_by structural ts => ts

private theorem freeSymbolsSubIn_not_mem_bound (bound xs : List String) (s : String)
    (hb : bound.contains s = true) : (ts : List Term) ->
    (Term.freeSymbolsSubIn bound xs ts).contains s = false
  | [] => rfl
  | u :: rest =>
    contains_append_false
      (freeSymbolsIn_not_mem_bound (xs ++ bound) s (by rw [List.contains_append, hb, Bool.or_true]) u)
      (freeSymbolsValuesIn_not_mem_bound bound s hb rest)
  termination_by structural ts => ts

private theorem freeSymbolsValuesIn_not_mem_bound (bound : List String) (s : String)
    (hb : bound.contains s = true) : (ts : List Term) ->
    (Term.freeSymbolsValuesIn bound ts).contains s = false
  | _ :: v :: rest =>
    contains_append_false (freeSymbolsIn_not_mem_bound bound s hb v)
      (freeSymbolsValuesIn_not_mem_bound bound s hb rest)
  | [] | [_] => rfl
  termination_by structural ts => ts

private theorem freeSymbolsPairsIn_not_mem_bound (bound : List String) (s : String)
    (hb : bound.contains s = true) : (ms : List (Prod Rat Term)) ->
    (Term.freeSymbolsPairsIn bound ms).contains s = false
  | [] => rfl
  | (_, t) :: ms =>
    contains_append_false (freeSymbolsIn_not_mem_bound bound s hb t)
      (freeSymbolsPairsIn_not_mem_bound bound s hb ms)
  termination_by structural ms => ms

end

mutual

private theorem freeSymbolsIn_congr (b1 b2 : List String)
    (heq : forall s, b1.contains s = b2.contains s) :
    (t : Term) -> t.freeSymbolsIn b1 = t.freeSymbolsIn b2
  | .number _ | .constant _ => rfl
  | .symbol name => by simp only [Term.freeSymbolsIn]; rw [heq name]
  | .call h args => by
    simp only [Term.freeSymbolsIn]
    split
    . exact freeSymbolsDerivIn_congr b1 b2 heq args
    . split
      . cases hsub : substituteCallBoundNames? args with
        | none => exact freeSymbolsListIn_congr b1 b2 heq args
        | some xs => exact freeSymbolsSubIn_congr b1 b2 xs heq args
      . exact freeSymbolsListIn_congr b1 b2 heq args
  | .power b _ => freeSymbolsIn_congr b1 b2 heq b
  | .product _ fs => freeSymbolsListIn_congr b1 b2 heq fs
  | .sum _ ms => freeSymbolsPairsIn_congr b1 b2 heq ms
  | .condition _ ops => freeSymbolsListIn_congr b1 b2 heq ops
  termination_by structural t => t

private theorem freeSymbolsListIn_congr (b1 b2 : List String)
    (heq : forall s, b1.contains s = b2.contains s) :
    (ts : List Term) -> Term.freeSymbolsListIn b1 ts = Term.freeSymbolsListIn b2 ts
  | [] => rfl
  | t :: ts => by
    simp only [Term.freeSymbolsListIn, freeSymbolsIn_congr b1 b2 heq t,
      freeSymbolsListIn_congr b1 b2 heq ts]
  termination_by structural ts => ts

private theorem freeSymbolsDerivIn_congr (b1 b2 : List String)
    (heq : forall s, b1.contains s = b2.contains s) :
    (ts : List Term) -> Term.freeSymbolsDerivIn b1 ts = Term.freeSymbolsDerivIn b2 ts
  | [u, _, n] => by
    simp only [Term.freeSymbolsDerivIn, freeSymbolsIn_congr b1 b2 heq u,
      freeSymbolsIn_congr b1 b2 heq n]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  termination_by structural ts => ts

private theorem freeSymbolsSubIn_congr (b1 b2 xs : List String)
    (heq : forall s, b1.contains s = b2.contains s) :
    (ts : List Term) -> Term.freeSymbolsSubIn b1 xs ts = Term.freeSymbolsSubIn b2 xs ts
  | [] => rfl
  | u :: rest => by
    have heq' : forall s, (xs ++ b1).contains s = (xs ++ b2).contains s := fun s => by
      rw [List.contains_append, List.contains_append, heq s]
    simp only [Term.freeSymbolsSubIn, freeSymbolsIn_congr (xs ++ b1) (xs ++ b2) heq' u,
      freeSymbolsValuesIn_congr b1 b2 heq rest]
  termination_by structural ts => ts

private theorem freeSymbolsValuesIn_congr (b1 b2 : List String)
    (heq : forall s, b1.contains s = b2.contains s) :
    (ts : List Term) -> Term.freeSymbolsValuesIn b1 ts = Term.freeSymbolsValuesIn b2 ts
  | _ :: v :: rest => by
    simp only [Term.freeSymbolsValuesIn, freeSymbolsIn_congr b1 b2 heq v,
      freeSymbolsValuesIn_congr b1 b2 heq rest]
  | [] | [_] => rfl
  termination_by structural ts => ts

private theorem freeSymbolsPairsIn_congr (b1 b2 : List String)
    (heq : forall s, b1.contains s = b2.contains s) :
    (ms : List (Prod Rat Term)) -> Term.freeSymbolsPairsIn b1 ms = Term.freeSymbolsPairsIn b2 ms
  | [] => rfl
  | (_, t) :: ms => by
    simp only [Term.freeSymbolsPairsIn, freeSymbolsIn_congr b1 b2 heq t,
      freeSymbolsPairsIn_congr b1 b2 heq ms]
  termination_by structural ms => ms

end

/-- Proves `FreeSymbolsRespectBindings`. -/
public theorem freeSymbolsRespectBindings : FreeSymbolsRespectBindings :=
  And.intro (fun _ _ => rfl)
  (And.intro (fun _ _ => rfl)
  (And.intro (fun _ _ => rfl)
  (And.intro (fun h args bound hd hs => by simp [Term.freeSymbolsIn, hd, hs])
  (And.intro (fun _ _ _ => rfl)
  (And.intro (fun _ _ _ _ => rfl)
  (And.intro (fun u rest xs bound h => by
    simp [Term.freeSymbolsIn, substituteCallBoundNames?, h, Term.freeSymbolsSubIn,
      Head.derivative, Head.substitute])
  (And.intro (fun u v x bound => by
    simp [Term.freeSymbolsIn, substituteCallBoundNames?, substituteBoundNames?,
      substituteBoundNamesAux, Term.freeSymbolsSubIn, Term.freeSymbolsValuesIn,
      Head.derivative, Head.substitute])
  (And.intro (fun u rest bound h => by
    simp [Term.freeSymbolsIn, substituteCallBoundNames?, h, Head.derivative, Head.substitute])
  (And.intro (fun t bound s hb => freeSymbolsIn_not_mem_bound bound s hb t)
  (fun t b1 b2 heq => freeSymbolsIn_congr b1 b2 heq t))))))))))

/-! ## Evaluation scope -/

private theorem append_isEmpty_false {a b : List String}
    (h : a.isEmpty = false \/ b.isEmpty = false) : (a ++ b).isEmpty = false := by
  cases a with
  | nil =>
    cases h with
    | inl ha => cases ha
    | inr hb => simpa using hb
  | cons _ _ => rfl

/-- Proves `EvalRespectsFreeScope`. -/
public theorem evalRespectsFreeScope : EvalRespectsFreeScope := by
  refine And.intro (fun cf t h => by simp [Term.eval, h]) ?_
  refine And.intro (fun t h => by simp [Term.eval, h]) ?_
  refine And.intro (fun t h hf => by simp [Term.eval, h, hf]) ?_
  refine And.intro (fun u rest xs hsub hu hv => ?_) ?_
  . have hfree : (Term.call Head.substitute (u :: rest)).freeSymbols = [] := by
      simp [Term.freeSymbols, Term.freeSymbolsIn, substituteCallBoundNames?, hsub,
        Term.freeSymbolsSubIn, Head.derivative, Head.substitute, hu, hv]
    have hform : (Term.call Head.substitute (u :: rest)).holdsFormal = true := rfl
    exact And.intro (by simp [Term.eval, hfree]) (by simp [Term.eval, hfree, hform])
  refine And.intro (fun cf u rest xs hsub hor => ?_) ?_
  . have hfree : (Term.call Head.substitute (u :: rest)).freeSymbols.isEmpty = false := by
      simp only [Term.freeSymbols, Term.freeSymbolsIn, substituteCallBoundNames?, hsub,
        Term.freeSymbolsSubIn, Head.derivative, Head.substitute, List.append_nil,
        beq_self_eq_true, ite_true]
      exact append_isEmpty_false hor
    simp [Term.eval, hfree]
  refine And.intro (fun u x n hu hn => ?_) ?_
  . have hfree : (Term.call Head.derivative [u, x, n]).freeSymbols = [] := by
      simp only [Term.freeSymbols, Term.freeSymbolsIn, Term.freeSymbolsDerivIn,
        List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_self, ite_true]
      rw [show Term.freeSymbolsIn [] u = [] from hu, show Term.freeSymbolsIn [] n = [] from hn]
      rfl
    have hform : (Term.call Head.derivative [u, x, n]).holdsFormal = true := rfl
    exact And.intro (by simp [Term.eval, hfree]) (by simp [Term.eval, hfree, hform])
  . intro cf u x n hor
    have hfree : (Term.call Head.derivative [u, x, n]).freeSymbols.isEmpty = false := by
      simp only [Term.freeSymbols, Term.freeSymbolsIn, Term.freeSymbolsDerivIn,
        List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_self, ite_true]
      exact append_isEmpty_false hor
    simp [Term.eval, hfree]

/-! ## Fixed logical bytes -/

/-- Proves `LogicalBytesOfConstantsAndCalls`. -/
public theorem logicalBytesOfConstantsAndCalls : LogicalBytesOfConstantsAndCalls :=
  And.intro (fun _ _ => rfl) (And.intro (fun _ => And.intro rfl rfl) (fun _ _ _ => rfl))

end Kalyx.Proofs.Terms
