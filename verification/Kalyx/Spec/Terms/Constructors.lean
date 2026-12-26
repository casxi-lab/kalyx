module

public import Kalyx.Spec.Terms.OpenPoles

/-!
# Terms: the constructors

The canonical sum, product and power (terms contract, "Sums", "Products",
"Powers"; TRM-R01, TRM-R04 to TRM-R07, TRM-R13, TRM-R14), and the negation, the
difference and the quotient that are built from them. The flattening, the
merging and the assembly of `Sum.lean`, `Product.lean` and `Power.lean` keep
every open pole. A sum, a product or a power could lose one in four places, and
in each the maximal elements of the open poles that would be lost (`maxPoles`)
are kept by a witness:

* a sum removes the monomials whose coefficient is 0 (`cancelMonomials`), and
  keeps the witness monomial;
* a product with the coefficient 0 drops its factors (`buildProduct`), and is
  the zero witness;
* a product sets its ones aside (`buildProduct`), and keeps the ones of the
  open poles that its other factors do not have;
* a power with the exponent 0 drops its base (`mkPower`, `mergedPower`), and is
  `powerZero`.
-/

@[expose] public section

namespace Kalyx.Spec.Terms.OpenPoles

open Kalyx.Spec.Fields (ratPowOp)

/-! ## Sums -/

/-- The merged monomials without those whose coefficient is 0, and with the
witness monomial `(0, witnessCore o ws)` at its place among the cores, where
`ws` are the maximal elements of the open poles that the removed monomials
have and the remaining cores do not; no witness when there are none. -/
def cancelMonomials (o : Orders) (ms : List (ℚ × Term)) : List (ℚ × Term) :=
  let rest := ms.filter fun m => decide (m.1 ≠ 0)
  let zero := ms.filter fun m => decide (m.1 = 0)
  match maxPoles o (uncovered (Term.polesPairs zero) (Term.polesPairs rest)) with
  | [] => rest
  | ws => insertBy (monomialCmp o) (0, witnessCore o ws) rest

/-- The canonical sum of the terms `ts` (`Term::sum`), whose order is `o`:
flattened, merged by core, cancelled and assembled. A condition among the
operands fails with `Syntax`. -/
def mkSum (o : Orders) (ts : List Term) : Result Term :=
  if ts.any Term.isCondition then .fault (.syntax none)
  else
    let parts := sumParts ts
    .value (assembleSum parts.1 (cancelMonomials o (mergeMonomials o parts.2)))

/-! ## Products -/

/-- The canonical product of the parts `p`: the rounds of merging and
reduction; then for the coefficient 0 the zero witness of the open poles of
the factors and the ones; and otherwise the ones that keep the open poles the
factors do not have, the factors sorted by key, and the assembly. -/
def buildProduct (o : Orders) (maxExponent : ℕ) (p : ProductParts) : Result Term := do
  let p ← settleItems o maxExponent (Term.depthList (p.items.map Prod.fst) + 1) p
  let factors := p.items.map itemFactor
  if p.coefficient = 0 then
    pure (zeroWitness o (maxPoles o (Term.polesList (factors ++ p.ones))))
  else
    let kept := maxPoles o (uncovered (Term.polesList p.ones) (Term.polesList factors))
    pure (assembleProduct p.coefficient (sortFactors o (factors ++ kept.map Term.oneOf)))

/-- The canonical product of the terms `ts` (`Term::product`), whose order
is `o`, under `maxExponent`. A condition among the operands fails with
`Syntax`; an exponent beyond the bound fails with `ResourceLimit` naming
`max_exponent`.

Operands that hold both errors can fail with different ones here and in kalyx.
kalyx takes the operands in their order and reports the first error that it
meets; this function looks for a condition among all of them first. Under the
limit 3, `x^5` followed by `true` fails with `ResourceLimit` in kalyx and with
`Syntax` here, and `true` followed by `x^5` fails with `Syntax` in both. Such
operands fail in either case, so whether a product is built and its value do
not depend on this, and no statement says which of the two errors they give. -/
def mkProduct (o : Orders) (maxExponent : ℕ) (ts : List Term) : Result Term :=
  if ts.any Term.isCondition then .fault (.syntax none)
  else do
    let p ← productParts maxExponent ts
    buildProduct o maxExponent p

/-! ## Powers, negation, differences and quotients

The rules of powers are numbered as in `Power.lean`. -/

/-- Rule 7: the power `b ^ k` of a base `b` other than a number or a
product, with `k` already checked and other than 0 and 1, where a sum is a
primitive factor of a product: after the merges, the base for the exponent
1, `powerZero` for 0, and otherwise the item assembled as a product. -/
def mergedPower (o : Orders) (maxExponent : ℕ) (b : Term) (k : ℤ) : Result Term := do
  let (c, j) ← mergePowers maxExponent b k
  if j = 1 then pure c
  else if j = 0 then pure (powerZero o c)
  else buildProduct o maxExponent ⟨1, [(c, j)], []⟩

/-- Rules 5 to 7: the power `b ^ k` of a base that is not a number, with `k`
already checked and other than 0 and 1. -/
def distributedPower (o : Orders) (maxExponent : ℕ) : Term → ℤ → Result Term
  | .product c fs, k => do
    let ck ← Result.ofOutcome (ratPowOp c k)
    let rs ← fs.mapM fun f => mergedPower o maxExponent f k
    mkProduct o maxExponent (.number ck :: rs)
  | .sum c ms, k => do
    let ck ← Result.ofOutcome (ratPowOp (sumContent c ms) k)
    buildProduct o maxExponent ⟨ck, [(primitivePart c ms, k)], []⟩
  | b, k => mergedPower o maxExponent b k

/-- The canonical power `b ^ k` (`Term::power`), whose order is `o`, under
`maxExponent`: the exponent checked first, a condition rejected, then rules
2 to 7. -/
def mkPower (o : Orders) (maxExponent : ℕ) (b : Term) (k : ℤ) : Result Term :=
  checkExponent maxExponent k fun _ =>
    if b.isCondition then .fault (.syntax none)
    else match b with
      | .number r => (Result.ofOutcome (ratPowOp r k)).map .number
      | b =>
        if k = 1 then .value b
        else if k = 0 then .value (powerZero o b)
        else distributedPower o maxExponent b k

/-- The negation of `t` (`negate`): the product of `-1` and `t`. -/
def mkNegate (o : Orders) (maxExponent : ℕ) (t : Term) : Result Term :=
  mkProduct o maxExponent [.number (-1), t]

/-- The difference `a - b` (`subtract`): the sum of `a` and the negation of
`b`. -/
def mkSubtract (o : Orders) (maxExponent : ℕ) (a b : Term) : Result Term := do
  let nb ← mkNegate o maxExponent b
  mkSum o [a, nb]

/-- The quotient `a / b` (`divide`): the power `-1` of `b`, built first,
and then the product of `a` and that power. -/
def mkDivide (o : Orders) (maxExponent : ℕ) (a b : Term) : Result Term := do
  let r ← mkPower o maxExponent b (-1)
  mkProduct o maxExponent [a, r]

end Kalyx.Spec.Terms.OpenPoles

end
