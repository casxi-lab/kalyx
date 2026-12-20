module

public meta import Kalyx.Spec.Multivariate.Orders
public meta import Kalyx.Statements.MonomialOrders.Representation

/-!
# Monomial orders: executable cross-check on the five frozen vectors

Executable `#guard` checks verifying that the pure refinement comparators in
`Kalyx.Statements.MonomialOrders.Representation` (`orderCmp` and `keyCmp`)
agree pairwise with `Kalyx.Spec.Multivariate.OrderKind.compare` and select
the exact expected ordering and leading monomial on all five frozen
monomial-order vectors:

1. `ex1-lex` (`Q[x,y,z]`, `lex`, `x^2 + x*z^2 + y^2*z` -> leading `x^2`);
2. `ex1-grlex` (`Q[x,y,z]`, `grlex`, `x^2 + x*z^2 + y^2*z` -> leading `x*z^2`);
3. `ex1-grevlex` (`Q[x,y,z]`, `grevlex`, `x^2 + x*z^2 + y^2*z` -> leading `y^2*z`);
4. `ex7-block1` (`Q[x,y,z]`, `block(1)`, `x*y + x*z^2 + y^4` -> leading `x*z^2`);
5. `algebra/mpoly-expands-square` (`Q[x,y]`, `lex`, `(x+y)^2` ->
   `y^2 < x*y < x^2`, leading `x^2`).
-/

namespace Kalyx.SpecTests.MonomialOrders.Vectors

open Kalyx.Spec.Multivariate
open Kalyx.Statements.MonomialOrders

/-- Checks that `orderCmp` and `keyCmp` agree with `o.compare` on every
ordered pair drawn from `vs`. -/
meta def allPairsAgree {n : Nat} (o : OrderKind n) (vs : List (Exponents n)) : Bool :=
  vs.all fun a =>
    vs.all fun b =>
      let specRes := o.compare a b
      orderCmp (tagOfOrderKind o) (List.ofFn a) (List.ofFn b) == specRes &&
      keyCmp (keyOfExponents o a) (keyOfExponents o b) == specRes

/-- Strictly ascending chain check under `o.compare`, `orderCmp` and `keyCmp`. -/
meta def strictlyAscending {n : Nat} (o : OrderKind n) (a b c : Exponents n) : Bool :=
  let checkPair (u v : Exponents n) : Bool :=
    o.compare u v == .lt &&
    orderCmp (tagOfOrderKind o) (List.ofFn u) (List.ofFn v) == .lt &&
    keyCmp (keyOfExponents o u) (keyOfExponents o v) == .lt
  checkPair a b && checkPair b c && checkPair a c

meta def e200 : Exponents 3 := ![2, 0, 0]
meta def e102 : Exponents 3 := ![1, 0, 2]
meta def e021 : Exponents 3 := ![0, 2, 1]
meta def ex1Terms : List (Exponents 3) := [e200, e102, e021]

meta def e040 : Exponents 3 := ![0, 4, 0]
meta def e110 : Exponents 3 := ![1, 1, 0]
meta def ex7Terms : List (Exponents 3) := [e110, e102, e040]

meta def e02 : Exponents 2 := ![0, 2]
meta def e11 : Exponents 2 := ![1, 1]
meta def e20 : Exponents 2 := ![2, 0]
meta def squareTerms : List (Exponents 2) := [e02, e11, e20]

-- Vector 1: ex1-lex (`Q[x,y,z]`, lex) -> `[0,2,1] < [1,0,2] < [2,0,0]` (leading `x^2`)
#guard allPairsAgree (OrderKind.lex : OrderKind 3) ex1Terms
#guard strictlyAscending (OrderKind.lex : OrderKind 3) e021 e102 e200

-- Vector 2: ex1-grlex (`Q[x,y,z]`, grlex) -> `[2,0,0] < [0,2,1] < [1,0,2]` (leading `x*z^2`)
#guard allPairsAgree (OrderKind.grlex : OrderKind 3) ex1Terms
#guard strictlyAscending (OrderKind.grlex : OrderKind 3) e200 e021 e102

-- Vector 3: ex1-grevlex (`Q[x,y,z]`, grevlex) -> `[2,0,0] < [1,0,2] < [0,2,1]` (leading `y^2*z`)
#guard allPairsAgree (OrderKind.grevlex : OrderKind 3) ex1Terms
#guard strictlyAscending (OrderKind.grevlex : OrderKind 3) e200 e102 e021

-- Vector 4: ex7-block1 (`Q[x,y,z]`, block(1)) -> `[0,4,0] < [1,1,0] < [1,0,2]` (leading `x*z^2`)
#guard allPairsAgree (OrderKind.block 1 : OrderKind 3) ex7Terms
#guard strictlyAscending (OrderKind.block 1 : OrderKind 3) e040 e110 e102

-- Vector 5: algebra/mpoly-expands-square (`Q[x,y]`, lex) -> `[0,2] < [1,1] < [2,0]` (leading `x^2`)
#guard allPairsAgree (OrderKind.lex : OrderKind 2) squareTerms
#guard strictlyAscending (OrderKind.lex : OrderKind 2) e02 e11 e20

-- Boundary splits for block orders on 3 variables: block(0) and block(3) agree with grevlex
#guard allPairsAgree (OrderKind.block 0 : OrderKind 3) ex1Terms
#guard allPairsAgree (OrderKind.block 3 : OrderKind 3) ex1Terms
#guard strictlyAscending (OrderKind.block 0 : OrderKind 3) e200 e102 e021
#guard strictlyAscending (OrderKind.block 3 : OrderKind 3) e200 e102 e021

end Kalyx.SpecTests.MonomialOrders.Vectors
