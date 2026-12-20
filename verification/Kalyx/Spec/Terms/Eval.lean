module

public import Kalyx.Spec.Terms.Call

/-!
# Terms: what `eval` reads

The operation `eval` reads the canonical term of its input (terms contract,
"Evaluation of a request", TRM-R12): an input whose canonical term cannot be
built fails with the error of building it, a canonical term that holds a free
symbol fails with `UnknownSymbol`, and any other canonical term is the
answer, which need not be a number. On the terms of release 0.1, without
constants, calls and conditions, this is the rule of that release as the
terms contract states it: a canonical number gives itself, and a canonical
term that is not a number holds a symbol and fails.

The free symbols of a term respect the binding rules of the formal special
forms (`Term.freeSymbolsIn`): `derivative(u, x, n)` skips argument slot 1
(`x`) only and visits `u` and `n` under the current bound set; a well-formed
`substitute(u, x1, v1, ..., xk, vk)` (odd argument count `>= 3` with distinct
symbol nodes at the odd positions `1, 3, ...`) binds `x1..xk` while visiting
`u` and visits `v1..vk` under the outer bound set; all other calls (including
`piecewise`, registered calls and non-well-formed calls), powers, products,
sums and conditions visit all children under the current bound set; numbers
and constants hold none. The answer for a term without free symbols that holds
a formal call is a parameter: the term as it is, or the state `Unevaluated`
(`ClosedFormal`), which the design leaves open. Reading the input, the roles
of a request and the answer lines are not part of the term core and not of
this specification.
-/

@[expose] public section

namespace Kalyx.Spec.Terms

/-! ## Free symbols and formal calls -/

/-- Extracts the distinct bound symbol names from the alternating
`(symbol, value)` tail `[x1, v1, ..., xk, vk]` of a formal `substitute` call,
tracking already-seen names in `seen`. Returns `none` if any odd position is
not a symbol, if a name repeats, or if the tail has odd length. -/
def substituteBoundNamesAux (seen : List String) : List Term -> Option (List String)
  | [] => some []
  | .symbol x :: _ :: rest =>
    if seen.contains x then none
    else (substituteBoundNamesAux (x :: seen) rest).map (fun xs => x :: xs)
  | _ => none
  termination_by structural rest => rest

/-- Extracts the non-empty list of distinct bound symbol names from the binding
tail of a well-formed formal `substitute` call `[u, x1, v1, ..., xk, vk]`
(`k >= 1`). Returns `none` for an empty or malformed tail. -/
def substituteBoundNames? : List Term -> Option (List String)
  | [] => none
  | rest => substituteBoundNamesAux [] rest

/-- Extracts the bound symbol names from the full argument list
`u :: rest` of a well-formed formal `substitute` call. -/
def substituteCallBoundNames? : List Term -> Option (List String)
  | _ :: rest => substituteBoundNames? rest
  | [] => none

mutual

/-- The free symbols of a term under the bound symbol names `bound`, in the
order of their occurrences and with repeats:
* numbers and constants hold none;
* a symbol `s` is free unless `bound` contains `s`;
* `derivative(u, x, n)` (`Head.derivative` with 3 arguments) skips slot 1 (`x`)
  only and visits `u` and `n` under `bound`;
* a well-formed `substitute(u, x1, v1, ..., xk, vk)` (`Head.substitute` with
  `substituteBoundNames? rest = some xs`) binds `xs` while visiting `u` and
  visits `v1..vk` under `bound`;
* all other calls, powers, products, sums and conditions visit all children
  under `bound`. -/
def Term.freeSymbolsIn (bound : List String) : Term -> List String
  | .number _ | .constant _ => []
  | .symbol s => if bound.contains s then [] else [s]
  | .call h args =>
    if h == Head.derivative && args.length == 3 then
      Term.freeSymbolsDerivIn bound args
    else if h == Head.substitute then
      match substituteCallBoundNames? args with
      | some xs => Term.freeSymbolsSubIn bound xs args
      | none => Term.freeSymbolsListIn bound args
    else Term.freeSymbolsListIn bound args
  | .power b _ => Term.freeSymbolsIn bound b
  | .product _ fs => Term.freeSymbolsListIn bound fs
  | .sum _ ms => Term.freeSymbolsPairsIn bound ms
  | .condition _ ops => Term.freeSymbolsListIn bound ops
  termination_by structural t => t

/-- The free symbols of a list of terms under `bound`, concatenated in order. -/
def Term.freeSymbolsListIn (bound : List String) : List Term -> List String
  | [] => []
  | t :: ts => Term.freeSymbolsIn bound t ++ Term.freeSymbolsListIn bound ts
  termination_by structural ts => ts

/-- The free symbols of the 3-argument formal `derivative(u, x, n)` argument
list `[u, x, n]`, skipping slot 1 (`x`) only. -/
def Term.freeSymbolsDerivIn (bound : List String) : List Term -> List String
  | [u, _, n] => Term.freeSymbolsIn bound u ++ Term.freeSymbolsIn bound n
  | _ => []
  termination_by structural ts => ts

/-- The free symbols of a well-formed formal `substitute` argument list
`u :: rest` with bound names `xs`, binding `xs` in `u` and visiting the
right-hand values in `rest` under `bound`. -/
def Term.freeSymbolsSubIn (bound : List String) (xs : List String) : List Term -> List String
  | u :: rest => Term.freeSymbolsIn (xs ++ bound) u ++ Term.freeSymbolsValuesIn bound rest
  | [] => []
  termination_by structural ts => ts

/-- The free symbols of the right-hand value terms `v1..vk` in an alternating
`substitute` binding tail `[x1, v1, ..., xk, vk]`, visited under `bound`. -/
def Term.freeSymbolsValuesIn (bound : List String) : List Term -> List String
  | _ :: v :: rest => Term.freeSymbolsIn bound v ++ Term.freeSymbolsValuesIn bound rest
  | _ => []
  termination_by structural ts => ts

/-- The free symbols of the cores of a list of monomials under `bound`. -/
def Term.freeSymbolsPairsIn (bound : List String) : List (Prod Rat Term) -> List String
  | [] => []
  | (_, t) :: ms => Term.freeSymbolsIn bound t ++ Term.freeSymbolsPairsIn bound ms
  termination_by structural ms => ms

end

/-- The free symbols of a term at top level (empty bound set), in the order of
their occurrences and with repeats. -/
def Term.freeSymbols (t : Term) : List String := Term.freeSymbolsIn [] t

mutual

/-- Whether a term holds a call of the class `Formal`, a special form, at any
depth. -/
def Term.holdsFormal : Term → Bool
  | .number _ | .constant _ | .symbol _ => false
  | .call h args => h.callClass == .formal || Term.holdsFormalList args
  | .power b _ => Term.holdsFormal b
  | .product _ fs => Term.holdsFormalList fs
  | .sum _ ms => Term.holdsFormalPairs ms
  | .condition _ ops => Term.holdsFormalList ops
  termination_by structural t => t

/-- Whether a term of a list holds a formal call. -/
def Term.holdsFormalList : List Term → Bool
  | [] => false
  | t :: ts => Term.holdsFormal t || Term.holdsFormalList ts
  termination_by structural ts => ts

/-- Whether the core of a monomial of a list holds a formal call. -/
def Term.holdsFormalPairs : List (ℚ × Term) → Bool
  | [] => false
  | (_, t) :: ms => Term.holdsFormal t || Term.holdsFormalPairs ms
  termination_by structural ms => ms

end

/-! ## `eval` -/

/-- The answer of `eval` for a term without free symbols that holds a formal
call, such as a `substitute` or a `piecewise` whose condition is not a truth
value: the two answers that the design leaves open. -/
inductive ClosedFormal where
  /-- The canonical term, as for any other term. -/
  | asIs
  /-- The state `Unevaluated`. -/
  | unevaluated
  deriving DecidableEq, Repr

/-- An answer of `eval`: a canonical term as the value, or the state
`Unevaluated` with the term that was not evaluated. -/
inductive EvalAnswer where
  /-- The canonical term as the value of the answer. -/
  | value (t : Term)
  /-- The state `Unevaluated`. -/
  | unevaluated (t : Term)
  deriving DecidableEq

/-- `eval` of a canonical term (TRM-R12): `UnknownSymbol` when it holds a free
symbol; otherwise the term itself, except that a term holding a formal call
gives what `closedFormal` names. For an input, `eval` is this function bound
to the result of building the canonical term, so an error of building is the
answer. -/
def Term.eval (closedFormal : ClosedFormal) (t : Term) : Result EvalAnswer :=
  if t.freeSymbols.isEmpty then
    if t.holdsFormal && closedFormal == .unevaluated then .value (.unevaluated t)
    else .value (.value t)
  else .fault .unknownSymbol

end Kalyx.Spec.Terms

end
