module

public import Kalyx.Statements.Terms
public import Kalyx.Spec.Terms.CanonicalForm
public import Kalyx.Spec.Terms.Meaning

/-!
# Statements about the constructors of the term core

Four properties of the canonical sum, product and power, the negation, the
difference and the quotient of `Kalyx.Spec.Terms`, whose witnesses keep the
open poles of a term, a scoped call as a whole (`Term.poles`; terms contract,
"Negative exponents and witnesses"):

* `CanonicalFormsAreClosedAndIdempotent`: the constructors return canonical
  terms, which rebuild into themselves;
* `MergingAddsCoefficientsAndExponents`: merging adds coefficients and
  exponents, and what cancels leaves the witness of its maximal open poles;
* `ConstructorsKeepNegativeBases`: the result has every base of a negative
  power of its operands, and exactly the open poles of its operands and those
  that a negative power introduces, the structural form of the
  negative-exponent invariant;
* `ConstructorsKeepMeanings`: the result of one construction has the value of
  its input wherever the input has one, and the same meaning as its input
  wherever every `piecewise` without a negative power that the operands read is
  defined, the semantic form of the invariant.

As in `Statements/Terms.lean`, a property holds for every total choice of the
orders that are parameters (`Orders.Total`), for rules of calls that return
canonical terms and keep the bases of negative powers
(`RegistryRules.Closed`), and for every limit `maxExponent`, on operands that
are canonical under them (`Term.Canonical`). The rules are not assumed to keep
the open poles: `derivative(u, x, 0) = u` is a rule of kalyx, and where `u`
holds a scoped call `p`, the `derivative` is its own only open pole, which `u`,
with the open pole `p`, does not have.
-/

@[expose] public section

namespace Kalyx.Statements.Terms.OpenPoles

open Kalyx.Spec.Terms hiding cancelMonomials mkSum buildProduct mkProduct mergedPower
  distributedPower mkPower mkNegate mkSubtract mkDivide zeroWitness witnessCore powerZero
  canonicalPower unnested canonicalProduct canonicalSum Term.oneOf Term.nodeOk Term.shapeOk
  Term.Canonical Term.rebuild Term.denote Term.holds Term.denoteList Term.meanings
  Term.denotePairs
open Kalyx.Spec.Terms.OpenPoles

/-! ## Notions of the statements -/

/-- The open poles of the result `u` of a construction are those of its
operands `ts`, with the reciprocals of the bases `bs` that the construction
introduces, and no others: none is lost and none is added. -/
def PolesKept (ts bs : List Term) (u : Term) : Prop :=
  ∀ w, w ∈ Term.poles u ↔ w ∈ Term.polesList ts ∨ ∃ b ∈ bs, w = b.reciprocal

/-- The calls that a witness keeps whole, spelled out: a `piecewise` with a
negative power in its condition or in a branch, a `substitute` with one in its
target, and a `derivative` whose first operand holds such a `piecewise` or
`substitute` at any depth. The specification says the same by a walk of the
tree (`scopedCall`). -/
def KeptWhole (h : Head) (args : List Term) : Prop :=
  let branching := fun (g : Head) (bs : List Term) =>
    g = Head.piecewise ∧ Term.negBasesList bs ≠ [] ∨
      g = Head.substitute ∧ Term.negBasesList (bs.take 1) ≠ []
  branching h args ∨
    h = Head.derivative ∧ ∃ g bs, Term.call g bs ∈ Term.nodesList (args.take 1) ∧ branching g bs

mutual

/-- Every `piecewise` without a negative power that the value of a term at the
assignment `ρ` reads is defined there. A call that the witnesses keep whole
(`scopedCall`) is not entered. A `piecewise` without a negative power has to be
defined itself, so its condition has to be true or false; its condition and its
branches are not entered. A condition alone is asked for nothing: it has no
value, and is read only inside a call. A `substitute` that is entered is read
as `Term.denote` reads it: its bound values at `ρ`, and its target at the
assignment that they update. Every other term is read through its children at
`ρ`. -/
def PlainDefinedAt (I : Interp) (ρ : Assignment) : Term → Prop
  | .number _ | .constant _ | .symbol _ | .condition .. => True
  | .call h args =>
    if scopedCall h args then True
    else if h = Head.piecewise then Term.denote I ρ (.call h args) ≠ none
    else
      match h, args with
      | ⟨"substitute", .formal⟩, u :: bs =>
        PlainDefinedList I ρ bs ∧
          ∀ vs, Term.denoteList I ρ bs = some vs → PlainDefinedAt I (updated ρ bs vs) u
      | _, args => PlainDefinedList I ρ args
  | .power b _ => PlainDefinedAt I ρ b
  | .product _ fs => PlainDefinedList I ρ fs
  | .sum _ ms => PlainDefinedPairs I ρ ms
  termination_by structural t => t

/-- `PlainDefinedAt` for each term of a list. -/
def PlainDefinedList (I : Interp) (ρ : Assignment) : List Term → Prop
  | [] => True
  | t :: ts => PlainDefinedAt I ρ t ∧ PlainDefinedList I ρ ts
  termination_by structural ts => ts

/-- `PlainDefinedAt` for each core of a list of monomials. -/
def PlainDefinedPairs (I : Interp) (ρ : Assignment) : List (ℚ × Term) → Prop
  | [] => True
  | (_, t) :: ms => PlainDefinedAt I ρ t ∧ PlainDefinedPairs I ρ ms
  termination_by structural ms => ms

end

/-- The meaning of the result `u` of a construction against the strict meaning
`f` of its input, whose operands are `ts`. Wherever the input has a value, `u`
has the same value, without a hypothesis. And at an assignment where every
`piecewise` without a negative power that the operands read is defined
(`PlainDefinedList`), `u` has a value exactly where the input has one, and the
same one. Elsewhere `u` can have a value where the input has none: a
`piecewise` without a negative power that is cancelled leaves no witness, so a
point where its condition is undefined can be lost. -/
def MeaningKept (I : Interp) (ts : List Term) (u : Term) (f : Assignment → Option ℂ) : Prop :=
  (∀ ρ v, f ρ = some v → Term.denote I ρ u = some v) ∧
    ∀ ρ, PlainDefinedList I ρ ts → Term.denote I ρ u = f ρ

/-- How the special forms `piecewise` and `substitute` read their arguments,
without the functions that compute the meaning of `substitute` (`updated`):

* `piecewise(c, a, b)` is `a` where `c` is true and `b` where `c` is false, and
  has no value where `c` has no truth;
* `substitute(u, x1 = v1, …)`, for any number of distinct names, is `u` at the
  assignment `σ` that gives each name the value of its term at the assignment
  `ρ` of the call and every other name its value in `ρ`. So every bound value
  is read at `ρ`, also one that holds a bound name, and the names are bound
  together;
* it has no value where an argument after `u` has none, also when `u` does not
  hold the name;
* bindings that are not well formed (`substituteBoundNames?`), a name twice or
  a term that is no symbol in the place of a name, bind nothing. -/
def SpecialFormsRead (I : Interp) : Prop :=
  (∀ (ρ : Assignment) (c a b : Term), Term.denote I ρ (.call Head.piecewise [c, a, b]) =
      (Term.holds I ρ c).bind fun v => Term.denote I ρ (if v then a else b)) ∧
    (∀ (ρ σ : Assignment) (u : Term) (bs : List (String × Term)), (bs.map Prod.fst).Nodup →
      (∀ b ∈ bs, Term.denote I ρ b.2 = some (σ b.1)) → (∀ y ∉ bs.map Prod.fst, σ y = ρ y) →
      Term.denote I ρ (.call Head.substitute (u :: bs.flatMap fun b => [.symbol b.1, b.2])) =
        Term.denote I σ u) ∧
    (∀ (ρ : Assignment) (u : Term) (bs : List Term), (∃ t ∈ bs, Term.denote I ρ t = none) →
      Term.denote I ρ (.call Head.substitute (u :: bs)) = none) ∧
    ∀ (ρ : Assignment) (u : Term) (bs : List Term), substituteBoundNames? bs = none →
      (∀ t ∈ bs, Term.denote I ρ t ≠ none) →
      Term.denote I ρ (.call Head.substitute (u :: bs)) = Term.denote I ρ u

/-! ## Properties -/

/-- The constructors return canonical terms, and a canonical term rebuilds
into itself (TRM-R02, TRM-R05, TRM-R06, TRM-R13 to TRM-R15). On canonical
operands, every constructor of the term core, the sum, the product, the
power, the negation, the difference, the quotient, the condition and the
symbol, returns a canonical term or fails with a fault other than `Internal`
or with `ResourceLimit`; the call constructor returns a canonical term or
fails, and fails with `Internal` only where the rules do. The canonical terms
include the witnesses that keep a call whole: `p^0`, `0 * p` and a witness
monomial with `p` among its factors, for a scoped call `p`, a `piecewise`, a
`substitute` or a `derivative`. Under a positive limit, a canonical term whose
exponents the limit admits is rebuilt from its parts through the constructors
into itself (`Term.rebuild`). The limit 0 is left out: rebuilding a product, or
a monomial of a sum, checks the exponents of its factors against the limit, the
exponent 1 of a factor that is not a power included, which
`Term.exponentsWithin` does not read; so under the limit 0 a term such as
`8 * x` or `x + y` fails with `ResourceLimit`. -/
def CanonicalFormsAreClosedAndIdempotent : Prop :=
  ∀ (o : Orders) (maxExponent : ℕ) (R : RegistryRules), o.Total →
    R.Closed (fun me => Term.Canonical o me R) Term.negBases →
    let canonical := Term.Canonical o maxExponent R
    let built := CanonicalResult canonical
    (∀ ts, (∀ t ∈ ts, canonical t) → built (mkSum o ts)) ∧
    (∀ ts, (∀ t ∈ ts, canonical t) → built (mkProduct o maxExponent ts)) ∧
    (∀ b k, canonical b → built (mkPower o maxExponent b k)) ∧
    (∀ t, canonical t → built (mkNegate o maxExponent t)) ∧
    (∀ a b, canonical a → canonical b → built (mkSubtract o maxExponent a b)) ∧
    (∀ a b, canonical a → canonical b → built (mkDivide o maxExponent a b)) ∧
    (∀ s ops, (∀ t ∈ ops, canonical t) → built (mkCondition s ops)) ∧
    (∀ name, built (mkSymbol name)) ∧
    (∀ h args, (∀ a ∈ args, canonical a) →
      (∀ u, mkCall maxExponent R h args = .value u → canonical u) ∧
      (mkCall maxExponent R h args = .fault .internal →
        R.apply maxExponent h args = .fault .internal)) ∧
    ∀ t, canonical t → 0 < maxExponent → t.exponentsWithin maxExponent = true →
      Term.rebuild o maxExponent R t = .value t

/-- Merging adds coefficients and exponents (TRM-R04, TRM-R05, TRM-R13). On
canonical operands:

* the sum keeps the constant of its operands and, for every core, their
  total coefficient, the parts read from the result as `sumParts` reads an
  operand; its monomials with the coefficient 0 are at most the witness
  monomial over the maximal elements of the open poles that the cores of
  total 0 have and the other cores do not;
* the product of operands whose merged root items have exponent below their
  degree, with a coefficient other than 0, keeps the coefficient and, for
  every key other than that of `i`, the total exponent of its operands; a
  constant has one key for both signs; and the total exponent `e` of `i`
  returns to `i ^ (e mod 4)`: the sign `-1` in the coefficient when `e mod 4`
  is 2 or 3, and `i` with the exponent 1 when `e` is odd;
* the product with the coefficient 0 is the zero witness of the maximal
  elements of the open poles of its operands;
* a one `w^0` whose `w`, a reciprocal `b^-1` or a scoped call, is an open pole
  of the other operands does not change the product. A base that the other
  operands hold only inside a scoped call is no open pole of them, so its one
  can change the product;
* `i ^ k` is `i` to the power `k` modulo 4, the sign in the coefficient;
* every power `(w^0)^k` of a one, `k` within the limit, is the one itself;
* for a root `s` of radicand `u` and literal degree `n` and `k >= n`,
  `s^k = u ^ (k / n) * s ^ (k % n)` when both sides succeed;
* for a root `s` of radicand `u` and literal degree `n` and positive
  exponents `j`, `k` with `j + k >= n`, a product holding factors `s^j` and
  `s^k` equals the product replacing them by `u ^ ((j + k) / n)` and
  `s ^ ((j + k) % n)` when both sides succeed. -/
def MergingAddsCoefficientsAndExponents : Prop :=
  ∀ (o : Orders) (maxExponent : ℕ) (R : RegistryRules), o.Total →
    R.Closed (fun me => Term.Canonical o me R) Term.negBases →
    let canonical := Term.Canonical o maxExponent R
    (∀ ts u, (∀ t ∈ ts, canonical t) → mkSum o ts = .value u →
      let ms := (sumParts ts).2
      let cancelled := ms.filter fun m => coefficientOf m.2 ms = 0
      let kept := ms.filter fun m => coefficientOf m.2 ms ≠ 0
      let ws := maxPoles o (uncovered (Term.polesPairs cancelled) (Term.polesPairs kept))
      (sumParts [u]).1 = (sumParts ts).1 ∧
        (∀ t, coefficientOf t (sumParts [u]).2 = coefficientOf t ms) ∧
        (sumParts [u]).2.filter (fun m => m.1 = 0) =
          if ws = [] then [] else [(0, witnessCore o ws)]) ∧
    (∀ ts u p q, (∀ t ∈ ts, canonical t) → productParts maxExponent ts = .value p →
      (forall K r n, rootOf K.base = some (r, n) -> exponentOf K p.items < (n : Int)) ->
      Not (p.coefficient = 0) ->
      mkProduct o maxExponent ts = .value u → productParts maxExponent [u] = .value q →
      let e := exponentOf (Key.of Term.imaginaryUnit 1) p.items
      q.coefficient = p.coefficient * (if e % 4 = 2 ∨ e % 4 = 3 then -1 else 1) ∧
        exponentOf (Key.of Term.imaginaryUnit 1) q.items = (if e % 2 = 1 then 1 else 0) ∧
        ∀ K, K.base ≠ Term.imaginaryUnit → exponentOf K q.items = exponentOf K p.items) ∧
    (∀ ts u, (∀ t ∈ ts, canonical t) → mkProduct o maxExponent (.number 0 :: ts) = .value u →
      u = zeroWitness o (maxPoles o (Term.polesList ts))) ∧
    (∀ w ts, (∀ t ∈ ts, canonical t) → w ∈ Term.polesList ts →
      mkProduct o maxExponent (.power w 0 :: ts) = mkProduct o maxExponent ts) ∧
    (∀ k, k.natAbs ≤ exponentBound maxExponent →
      mkPower o maxExponent Term.imaginaryUnit k = .value (iPower k)) ∧
    (∀ w k, canonical (.power w 0) → k.natAbs ≤ exponentBound maxExponent →
      mkPower o maxExponent (.power w 0) k = .value (.power w 0)) ∧
    (forall s u n k v w, canonical s -> rootOf s = some (u, n) -> (n : Int) <= k ->
      mkPower o maxExponent s k = .value v ->
      (do
        let a <- mkPower o maxExponent u (k / n)
        let b <- mkPower o maxExponent s (k % n)
        mkProduct o maxExponent [a, b] : Result Term) = .value w ->
      v = w) /\
    (forall ts s u n j k a b v w,
      (forall t, List.Mem t ts -> canonical t) -> canonical s -> rootOf s = some (u, n) ->
      0 < j -> 0 < k -> (n : Int) <= j + k ->
      mkPower o maxExponent s j = .value a ->
      mkPower o maxExponent s k = .value b ->
      mkProduct o maxExponent (a :: b :: ts) = .value v ->
      (do
        let p <- mkPower o maxExponent u ((j + k) / n)
        let r <- mkPower o maxExponent s ((j + k) % n)
        mkProduct o maxExponent (p :: r :: ts) : Result Term) = .value w ->
      v = w)

/-- The constructors of values keep the bases of negative powers (TRM-R05,
TRM-R06, TRM-R13, TRM-R14), the structural form of the negative-exponent
invariant. On canonical operands:

* `N` of every operand is contained in `N` of the result of the sum, the
  product, the power, the negation, the difference, the quotient and the call,
  except the rule of `piecewise` on a truth value, which selects a branch;
* the open poles of the result of the first six are those of the operands and
  the reciprocals of the bases that a negative power introduces, of the base
  of a power with a negative exponent and of the divisor of a quotient
  (`Term.introducedBases`): none is lost and no other is added;
* the bases that a negative power introduces are in `N` of the result;
* `hasNegativePower` holds exactly when `N` is not empty;
* the witnesses name the maximal elements of the open poles: `t - t` is the
  zero witness of the maximal open poles of `t`, and `t ^ 0` for a value `t`
  that is not a number is 1 or the ones of them (`powerZero`);
* a term has an open pole exactly when `N` is not empty; and a call is its own
  only open pole, which a witness keeps whole, exactly when `KeptWhole` says so.

For a call only `N` is stated. A call of a registered function that stays a
node has the open poles of its arguments. A special form need not have them: a
scoped call takes the place of the open poles inside it, and
`derivative(u, x, 0) = u`, which keeps `N` and the meaning, gives them back in
the place of the call. -/
def ConstructorsKeepNegativeBases : Prop :=
  ∀ (o : Orders) (maxExponent : ℕ) (R : RegistryRules), o.Total →
    R.Closed (fun me => Term.Canonical o me R) Term.negBases →
    let canonical := Term.Canonical o maxExponent R
    (∀ ts u, (∀ t ∈ ts, canonical t) → mkSum o ts = .value u →
      BasesKept ts u ∧ PolesKept ts [] u) ∧
    (∀ ts u, (∀ t ∈ ts, canonical t) → mkProduct o maxExponent ts = .value u →
      BasesKept ts u ∧ PolesKept ts [] u) ∧
    (∀ b k u, canonical b → mkPower o maxExponent b k = .value u →
      BasesKept [b] u ∧ PolesKept [b] (if k < 0 then b.introducedBases else []) u) ∧
    (∀ t u, canonical t → mkNegate o maxExponent t = .value u →
      BasesKept [t] u ∧ PolesKept [t] [] u) ∧
    (∀ a b u, canonical a → canonical b → mkSubtract o maxExponent a b = .value u →
      BasesKept [a, b] u ∧ PolesKept [a, b] [] u) ∧
    (∀ a b u, canonical a → canonical b → mkDivide o maxExponent a b = .value u →
      BasesKept [a, b] u ∧ PolesKept [a, b] b.introducedBases u) ∧
    (∀ h args u, (∀ a ∈ args, canonical a) → (h = Head.piecewise → piecewiseBranch args = none) →
      mkCall maxExponent R h args = .value u → BasesKept args u) ∧
    (∀ b k u, canonical b → k < 0 → mkPower o maxExponent b k = .value u →
      ∀ c ∈ b.introducedBases, c ∈ u.negBases) ∧
    (∀ a b u, canonical a → canonical b → mkDivide o maxExponent a b = .value u →
      ∀ c ∈ b.introducedBases, c ∈ u.negBases) ∧
    (∀ t : Term, t.hasNegativePower = true ↔ t.negBases ≠ []) ∧
    (∀ t u, canonical t → mkSubtract o maxExponent t t = .value u →
      u = zeroWitness o (maxPoles o (Term.poles t))) ∧
    (∀ t : Term, t.isCondition = false → (∀ q, t ≠ .number q) →
      mkPower o maxExponent t 0 = .value (powerZero o t)) ∧
    (∀ t : Term, Term.poles t = [] ↔ t.negBases = []) ∧
    ∀ h args, Term.poles (.call h args) = [.call h args] ↔ KeptWhole h args

/-- The constructors of values keep the meaning of their inputs (TRM-R04 to
TRM-R06, TRM-R13 to TRM-R15), the semantic form of the negative-exponent
invariant. Each clause but the last is about one construction, its operands and
its result, and not about an expression that is built in several steps; the
last states how `piecewise` and `substitute` read their arguments
(`SpecialFormsRead`), which the others use but do not fix. The meaning of a
term is a partial function from assignments to the complex numbers
(`Term.denote`), in which `substitute` takes its target at the assignment that
its bound values update. Under an interpretation whose laws hold
(`Interp.Lawful`: the truth values, the identities of roots, nonzero values of
valid constants), for rules of calls that keep the meaning of a call
(`RegistryRules.Keeps`), on canonical operands, the result of the sum, the
product, the power, the negation, the difference and the quotient has the value
of its input wherever the input has one; and at an assignment where every
`piecewise` without a negative power that the operands read is defined, also
inside the target of a `substitute` at the updated assignment
(`PlainDefinedAt`), it has a value exactly where its input has one
(`MeaningKept`). So the result and its input have the same meaning at every
assignment when each `piecewise` of the operands holds a negative power, or
there is none. A call constructed by the call constructor has the meaning of
the call at every assignment. `derivative` is a total function of the values of
its arguments here (`Interp.call`), so the statement does not speak of the
points where the derivative itself does not exist. -/
def ConstructorsKeepMeanings : Prop :=
  ∀ (o : Orders) (maxExponent : ℕ) (R : RegistryRules) (I : Interp), o.Total →
    R.Closed (fun me => Term.Canonical o me R) Term.negBases →
    R.Keeps (fun t ρ => Term.denote I ρ t) → I.Lawful →
    let canonical := Term.Canonical o maxExponent R
    (∀ ts u, (∀ t ∈ ts, canonical t) → mkSum o ts = .value u →
      MeaningKept I ts u fun ρ => (Term.denoteList I ρ ts).map List.sum) ∧
    (∀ ts u, (∀ t ∈ ts, canonical t) → mkProduct o maxExponent ts = .value u →
      MeaningKept I ts u fun ρ => (Term.denoteList I ρ ts).map List.prod) ∧
    (∀ b k u, canonical b → mkPower o maxExponent b k = .value u →
      MeaningKept I [b] u fun ρ => (Term.denote I ρ b).bind fun v => zpowMeaning v k) ∧
    (∀ t u, canonical t → mkNegate o maxExponent t = .value u →
      MeaningKept I [t] u fun ρ => (Term.denote I ρ t).map fun v => -v) ∧
    (∀ a b u, canonical a → canonical b → mkSubtract o maxExponent a b = .value u →
      MeaningKept I [a, b] u fun ρ =>
        (Term.denote I ρ a).bind fun v => (Term.denote I ρ b).map fun w => v - w) ∧
    (∀ a b u, canonical a → canonical b → mkDivide o maxExponent a b = .value u →
      MeaningKept I [a, b] u fun ρ =>
        (Term.denote I ρ a).bind fun v => (Term.denote I ρ b).bind fun w =>
          (zpowMeaning w (-1)).map fun r => v * r) ∧
    (∀ h args u, (∀ a ∈ args, canonical a) → mkCall maxExponent R h args = .value u →
      ∀ ρ, Term.denote I ρ u = Term.denote I ρ (.call h args)) ∧
    SpecialFormsRead I

end Kalyx.Statements.Terms.OpenPoles

end
