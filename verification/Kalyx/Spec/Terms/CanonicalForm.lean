module

public import Kalyx.Spec.Terms.Constructors

/-!
# Terms: the canonical form

The canonical-form predicate (TRM-R02) says which trees are the terms that the
constructors return, and `Term.rebuild` builds a term again through the
constructors from its parts (terms contract, "Canonical shape" and
"Idempotence"). The nodes of a term, the terms that can be a factor or a core
and the shape of a call are those of `Canonical.lean`. The shapes of a power, a
product and a sum say which witnesses of open poles a node may hold: a one
`w⁰`, the zero witness `0 · ∏ w` and the witness monomial name keepers `w`, none
of them an open pole of another one of the same node; and a one and a witness
monomial name only open poles that the rest of the node does not have.

The predicate has two parts: the shape (`Term.shapeOk`), decided node by node
(`Term.nodeOk`) from the order of terms `o`, the limit `maxExponent` and the
rules of calls `R`, and the validity of the identities of algebraic constants
(`Term.ConstantsValid`), a proposition.
-/

@[expose] public section

namespace Kalyx.Spec.Terms.OpenPoles

/-! ## Powers and products -/

/-- The shape of a power node `b ^ k`: `b` can be a factor and is not `i`; the
exponent is not 1; when `b` is a root of the literal degree `n`, `k < n`; when
`b` is a power `cʲ`, the merge condition does not hold for `j` and `k`; and the
exponent is 0 only in a one, whose base is a keeper. -/
def canonicalPower (b : Term) (k : ℤ) : Bool :=
  b.factorOk && b != Term.imaginaryUnit && k != 1 &&
    (match rootOf b with
      | some (_, n) => decide (k < (n : ℤ))
      | none => true) &&
    (match b with
      | .power _ j => !mergeCondition j k
      | _ => true) &&
    (k != 0 || Term.isKeeper b)

/-- Whether no keeper of `ws` is an open pole of another one, so that the
keepers are their own maximal elements (`maxPoles`). -/
def unnested (ws : List Term) : Bool :=
  ws.all fun w => !ws.any fun c => decide (c ≠ w) && (Term.poles c).contains w

/-- The shape of a product node `c · fs`: at least one factor, and a single
factor only with a coefficient other than 1 and only when that factor is not
a sum; every factor can be a factor; and the keys of the factors increase
strictly (`Key.cmp`), so a constant gives at most one factor. With the
coefficient 0, every factor is a keeper, and none is an open pole of another.
With another coefficient, no factor other than a one has the keeper of a one
as an open pole, and no keeper of a one is an open pole of that of another
one. -/
def canonicalProduct (o : Orders) (c : ℚ) (fs : List Term) : Bool :=
  fs.all Term.factorOk && strictlyIncreasing (Key.cmp o) (fs.map Term.key) &&
    (match fs with
      | [] => false
      | [f] => c != 1 && !(f matches .sum ..)
      | _ => true) &&
    if c = 0 then fs.all Term.isKeeper && unnested fs
    else
      let ws := fs.filterMap Term.oneKeeper?
      let held := Term.polesList (fs.filter fun f => (Term.oneKeeper? f).isNone)
      unnested ws && ws.all fun w => !held.contains w

/-! ## Sums -/

/-- The keepers of the core of a witness monomial: a keeper itself, and the
factors of a product of keepers with the coefficient 1; none for any other
core. -/
def witnessKeepers? : Term → Option (List Term)
  | .product a fs => if a = 1 ∧ fs.all Term.isKeeper then some fs else none
  | t => if Term.isKeeper t then some [t] else none

/-- The shape of a sum node of the constant `c` and the monomials `ms`: at
least two parts, its monomials and its constant when that is not 0; every
core can be a core; the cores increase strictly in the order of terms; and
at most one monomial has the coefficient 0, the witness monomial, whose core
is a keeper or a product of keepers with the coefficient 1, none of them an
open pole of another one or of another core. -/
def canonicalSum (o : Orders) (c : ℚ) (ms : List (ℚ × Term)) : Bool :=
  decide (2 ≤ ms.length + (if c = 0 then 0 else 1)) && ms.all (fun m => m.2.coreOk) &&
    strictlyIncreasing (Term.cmp o) (ms.map Prod.snd) &&
    match ms.filter fun m => decide (m.1 = 0) with
    | [] => true
    | [(_, w)] =>
      match witnessKeepers? w with
      | some ws =>
        let held := Term.polesPairs (ms.filter fun m => decide (m.1 ≠ 0))
        unnested ws && ws.all fun w => !held.contains w
      | none => false
    | _ => false

/-! ## The canonical form and rebuilding -/

/-- The shape of the node at the root of a term, its children aside: any
number, whose rational is reduced by construction; a constant that no closed
form covers (`Constant.hasClosedForm`); a symbol whose name has the form of a
name and is not reserved; a call, a power, a product and a sum as above; and a
condition whose operands are of the number and the classes of its shape. -/
def Term.nodeOk (o : Orders) (maxExponent : ℕ) (R : RegistryRules) : Term → Bool
  | .number _ => true
  | .constant c => !c.hasClosedForm
  | .symbol s => (nameFault s).isNone && !reservedNames.contains s
  | .call h args => canonicalCall maxExponent R h args
  | .power b k => canonicalPower b k
  | .product c fs => canonicalProduct o c fs
  | .sum c ms => canonicalSum o c ms
  | .condition s ops => s.takes ops

/-- The shape part of the canonical form: every node has its canonical
shape. -/
def Term.shapeOk (o : Orders) (maxExponent : ℕ) (R : RegistryRules) (t : Term) : Bool :=
  t.nodes.all (Term.nodeOk o maxExponent R)

/-- The canonical form of a term (TRM-R02) under the order `o`, the limit
`maxExponent` and the rules of calls `R`: its shape, decided, and the
validity of its constants. -/
def Term.Canonical (o : Orders) (maxExponent : ℕ) (R : RegistryRules) (t : Term) : Prop :=
  Term.shapeOk o maxExponent R t = true ∧ t.ConstantsValid

/-- A term rebuilt through the constructors from its parts, as the accessors
give them, the parts taken as they are (terms contract, "Idempotence"): a
number is itself; a constant is the term of its number (`Constant.embed`); a
symbol, a call, a power and a product are built by `mkSymbol`, `mkCall`,
`mkPower` and `mkProduct` from the name, the head and the arguments, the base
and the exponent, and the coefficient and the factors; a sum by `mkSum` from
its constant and its monomials, each the product (`mkProduct`) of its
coefficient and its core; and a condition by the constructor of conditions,
which checks the number and the classes of its operands. -/
def Term.rebuild (o : Orders) (maxExponent : ℕ) (R : RegistryRules) : Term → Result Term
  | .number q => .value (.number q)
  | .constant c => .value c.embed
  | .symbol s => mkSymbol s
  | .call h args => mkCall maxExponent R h args
  | .power b k => mkPower o maxExponent b k
  | .product c fs => mkProduct o maxExponent (.number c :: fs)
  | .sum c ms => do
    let ts ← ms.mapM fun m => mkProduct o maxExponent [.number m.1, m.2]
    mkSum o (.number c :: ts)
  | .condition s ops => if s.takes ops then .value (.condition s ops) else .fault (.syntax none)

end Kalyx.Spec.Terms.OpenPoles

end
