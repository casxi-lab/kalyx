module

public import Kalyx.Statements.MonomialOrders.Representation

/-!
# Monomial orders: refinement statements

Refinement statements for the monomial-order comparison core in
`src/multivariate/order.rs`, relating every extracted function of
`KalyxGen.MonomialOrders` to the pure total key order in
`Kalyx.Statements.MonomialOrders.Representation` and directly to the
multivariate monomial-order specification in `Kalyx.Spec.Multivariate.Orders`
(`OrderKind.compare`, `OrderKind.Lt`, `LexLT`, `GrLexLT`, `GrevLexLT` and
`BlockLT`) and its six proved order properties in
`Kalyx.Statements.Multivariate`.

All four monomial orders are in scope: `lex`, `grlex`, `grevlex` and the
two-block elimination orders `block(first)` whose first and second blocks
are each ordered by `grevlex`. The last statement (`FrozenVectorWitnesses`)
instantiates the extracted functions on concrete exponent vectors for the
five frozen monomial-order vectors (`ex1-lex`, `ex1-grlex`, `ex1-grevlex`,
`ex7-block1` and `algebra/mpoly-expands-square`), establishing non-vacuity
of the validity and overflow hypotheses and exact agreement on every vector.

The theorems in `Kalyx.Proofs.MonomialOrders.Orders` prove these statements.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result Error
open KalyxGen.MonomialOrders
open Kalyx.Spec.Multivariate

namespace Kalyx.Statements.MonomialOrders

/-! ## Pure key order laws and 0.2 specification correspondence -/

/-- `keyCmp` is an oriented, transitive comparison on all monomial keys, and
identifies two valid keys (whose cached degree equals the sum of their
exponents) if and only if they are equal. -/
def KeyCmpIsTotalOrder : Prop :=
  (forall a b : Key, (keyCmp a b).swap = keyCmp b a) /\
  (forall a b c : Key,
    Not (keyCmp a b = .gt) -> Not (keyCmp b c = .gt) -> Not (keyCmp a c = .gt)) /\
  (forall a b : Key, a.Valid -> b.Valid -> (keyCmp a b = .eq <-> a = b))

/-- On same-length exponent vectors of `n` variables under any 0.2
specification order `o : OrderKind n` (`lex`, `grlex`, `grevlex` or
`block k` with `k <= n`), both `orderCmp` and `keyCmp` (on valid keys) equal
`o.compare` and therefore agree with `o.Lt`. -/
def OrderCmpRefinesSpec : Prop :=
  forall (n : Nat) (o : OrderKind n) (a b : Exponents n),
    orderCmp (tagOfOrderKind o) (List.ofFn a) (List.ofFn b) = o.compare a b /\
    keyCmp (keyOfExponents o a) (keyOfExponents o b) = o.compare a b /\
    (orderCmp (tagOfOrderKind o) (List.ofFn a) (List.ofFn b) = .lt <-> o.Lt a b) /\
    (orderCmp (tagOfOrderKind o) (List.ofFn a) (List.ofFn b) = .eq <-> a = b) /\
    (orderCmp (tagOfOrderKind o) (List.ofFn a) (List.ofFn b) = .gt <-> o.Lt b a)

/-! ## Constructors, accessors and derived `Ord` on `MonomialOrder` -/

/-- `MonomialOrder::block(first)` returns `MonomialOrder::Block { first }`
for every `first : usize`. -/
def MonomialOrderBlock : Prop :=
  Usize64 ->
  forall first : Usize,
    spec (multivariate.order.MonomialOrder.block first) fun o =>
      o = multivariate.order.MonomialOrder.Block first /\
      tagOf o = .block first.val

/-- The derived `Ord::cmp` on `MonomialOrder` always returns `tagCmp` of the
tags of its operands (declaration order `Lex < GradedLex < GradedReverseLex
< Block`, then `first` for `Block`). -/
def MonomialOrderOrdCmp : Prop :=
  Usize64 ->
  forall a b : multivariate.order.MonomialOrder,
    spec (multivariate.order.MonomialOrder.Insts.CoreCmpOrd.cmp a b) fun r =>
      r = tagCmp (tagOf a) (tagOf b)

/-- `Monomial::new(powers, degree, order)` returns the monomial holding
those exact fields. -/
def MonomialNew : Prop :=
  Usize64 ->
  forall (powers : alloc.vec.Vec U32) (degree : U32)
    (order : multivariate.order.MonomialOrder),
    spec (multivariate.order.Monomial.new powers degree order) fun m =>
      m = { powers := powers, degree := degree, order := order }

/-- `Monomial::powers(&self)` returns the slice view of `self.powers`. -/
def MonomialPowers : Prop :=
  Usize64 ->
  forall m : multivariate.order.Monomial,
    spec (multivariate.order.Monomial.impl.powers m) fun s =>
      s = alloc.vec.Vec.deref m.powers

/-- `Monomial::degree(&self)` returns the cached total degree `self.degree`. -/
def MonomialDegree : Prop :=
  Usize64 ->
  forall m : multivariate.order.Monomial,
    spec (multivariate.order.Monomial.impl.degree m) fun d =>
      d = m.degree

/-! ## The six comparison helper functions -/

/-- `compare_lex(a, b)` succeeds for all `u32` slices and returns `lexCmp`
of their exponents: at the first differing index the smaller exponent is
less, and on a common prefix the shorter slice is less. -/
def CompareLexRefines : Prop :=
  Usize64 ->
  forall a b : Slice U32,
    spec (multivariate.order.compare_lex a b) fun r =>
      r = lexCmp (powersOf a) (powersOf b)

/-- `compare_reverse(a, b)` succeeds for all `u32` slices and returns
`revCmp` of their exponents: aligned at their last entries, at the last
differing position the smaller exponent belongs to the greater slice, and on
a common suffix the shorter slice is greater. -/
def CompareReverseRefines : Prop :=
  Usize64 ->
  forall a b : Slice U32,
    spec (multivariate.order.compare_reverse a b) fun r =>
      r = revCmp (powersOf a) (powersOf b)

/-- `compare_reverse_range(a, b, start, end)`:
- on an empty range (`end <= start`), returns `Ordering.eq` without reading
  `a` or `b`;
- on an in-bounds range (`start <= end`, `end <= a.len`, `end <= b.len`),
  returns `revCmp` of the exponents in `[start, end)`;
- on a nonempty out-of-bounds range, fails with `arrayOutOfBounds`. -/
def CompareReverseRangeRefines : Prop :=
  Usize64 ->
  forall (a b : Slice U32) (start stop : Usize),
    (stop.val <= start.val ->
      spec (multivariate.order.compare_reverse_range a b start stop) fun r =>
        r = .eq) /\
    (start.val <= stop.val -> stop.val <= a.val.length -> stop.val <= b.val.length ->
      spec (multivariate.order.compare_reverse_range a b start stop) fun r =>
        r = revCmp (sliceRange a start.val stop.val) (sliceRange b start.val stop.val)) /\
    (start.val < stop.val -> (a.val.length < stop.val \/ b.val.length < stop.val) ->
      multivariate.order.compare_reverse_range a b start stop =
        Result.fail Error.arrayOutOfBounds)

/-- `partial_degree(a, start, end)`:
- on an empty range (`end <= start`), returns `0`;
- on an in-bounds range whose sum fits in `u64`, returns that exact sum;
- on an in-bounds range whose sum exceeds `u64::MAX`, fails with
  `integerOverflow`;
- on a nonempty out-of-bounds range, fails. -/
def PartialDegreeRefines : Prop :=
  Usize64 ->
  forall (a : Slice U32) (start stop : Usize),
    (stop.val <= start.val ->
      spec (multivariate.order.partial_degree a start stop) fun d =>
        d.val = 0) /\
    (start.val <= stop.val -> stop.val <= a.val.length ->
      (sliceRange a start.val stop.val).sum <= U64.max ->
      spec (multivariate.order.partial_degree a start stop) fun d =>
        d.val = (sliceRange a start.val stop.val).sum) /\
    (start.val <= stop.val -> stop.val <= a.val.length ->
      U64.max < (sliceRange a start.val stop.val).sum ->
      multivariate.order.partial_degree a start stop =
        Result.fail Error.integerOverflow) /\
    (start.val < stop.val -> a.val.length < stop.val ->
      exists e, multivariate.order.partial_degree a start stop = Result.fail e)

/-- `compare_graded_reverse(a, b, start, end)`:
- on an empty range (`end <= start`), returns `Ordering.eq`;
- on an in-bounds range where both partial degrees fit in `u64`, returns
  `grevCmp` of the exponents in `[start, end)`;
- on a nonempty range that is out of bounds or where either partial degree
  exceeds `u64::MAX`, fails. -/
def CompareGradedReverseRefines : Prop :=
  Usize64 ->
  forall (a b : Slice U32) (start stop : Usize),
    (stop.val <= start.val ->
      spec (multivariate.order.compare_graded_reverse a b start stop) fun r =>
        r = .eq) /\
    (start.val <= stop.val -> stop.val <= a.val.length -> stop.val <= b.val.length ->
      (sliceRange a start.val stop.val).sum <= U64.max ->
      (sliceRange b start.val stop.val).sum <= U64.max ->
      spec (multivariate.order.compare_graded_reverse a b start stop) fun r =>
        r = grevCmp (sliceRange a start.val stop.val) (sliceRange b start.val stop.val)) /\
    (start.val < stop.val ->
      (a.val.length < stop.val \/ b.val.length < stop.val \/
        U64.max < (sliceRange a start.val stop.val).sum \/
        U64.max < (sliceRange b start.val stop.val).sum) ->
      exists e, multivariate.order.compare_graded_reverse a b start stop = Result.fail e)

/-- `compare_blocks(a, b, first)` returns `blockCmp first (powersOf a)
(powersOf b)` whenever the block partial degrees it actually evaluates fit
in `u64` (`BlockSumsFit`, including short-circuiting when lengths differ or
the first block decides), and fails otherwise. -/
def CompareBlocksRefines : Prop :=
  Usize64 ->
  forall (a b : Slice U32) (first : Usize),
    (BlockSumsFit a b first.val ->
      spec (multivariate.order.compare_blocks a b first) fun r =>
        r = blockCmp first.val (powersOf a) (powersOf b)) /\
    (Not (BlockSumsFit a b first.val) ->
      exists e, multivariate.order.compare_blocks a b first = Result.fail e)

/-! ## Public entry points and end-to-end 0.2 specification refinement -/

/-- `MonomialOrder::compare_exponents(&self, a, b)` refines `orderCmp` on
all slices (returning `orderCmp` exactly when `CompareExponentsFits` holds
and failing otherwise), and for any ring of `n` variables (`a.len = n`,
`b.len = n`, valid order `o` including `Block { first }` with `first <= n`)
whenever `CompareExponentsFits` holds (in particular whenever `n <= 2 ^ 32`)
it returns `(orderKindOf o ho).compare` and agrees with the 0.2 strict
monomial order `(orderKindOf o ho).Lt`. -/
def CompareExponentsRefines : Prop :=
  Usize64 ->
  (forall (o : multivariate.order.MonomialOrder) (a b : Slice U32),
    (CompareExponentsFits o a b ->
      spec (multivariate.order.MonomialOrder.compare_exponents o a b) fun r =>
        r = orderCmp (tagOf o) (powersOf a) (powersOf b)) /\
    (Not (CompareExponentsFits o a b) ->
      exists e, multivariate.order.MonomialOrder.compare_exponents o a b = Result.fail e)) /\
  (forall (n : Nat) (o : multivariate.order.MonomialOrder) (ho : OrderValid n o)
    (a b : Slice U32) (ha : a.val.length = n) (hb : b.val.length = n),
    (n <= 2 ^ 32 \/ CompareExponentsFits o a b) ->
    spec (multivariate.order.MonomialOrder.compare_exponents o a b) fun r =>
      let specOrd := orderKindOf o ho
      let ea := sliceExponents a ha
      let eb := sliceExponents b hb
      r = specOrd.compare ea eb /\
      (r = .lt <-> specOrd.Lt ea eb) /\
      (r = .eq <-> ea = eb) /\
      (r = .gt <-> specOrd.Lt eb ea))

/-- `Ord::cmp` for `Monomial` refines `keyCmp` on all monomials (returning
`keyCmp` exactly when `MonomialCmpFits` holds and failing otherwise), and
for any two valid monomials of one ring (same valid order on `n` variables,
including `Block { first }` with `first <= n`) it succeeds unconditionally
and returns `(orderKindOf a.order ho).compare`, agreeing with the 0.2 strict
monomial order `(orderKindOf a.order ho).Lt`. -/
def MonomialOrdCmpRefines : Prop :=
  Usize64 ->
  (forall a b : multivariate.order.Monomial,
    (MonomialCmpFits a b ->
      spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp a b) fun r =>
        r = keyCmp (keyOf a) (keyOf b)) /\
    (Not (MonomialCmpFits a b) ->
      exists e, multivariate.order.Monomial.Insts.CoreCmpOrd.cmp a b = Result.fail e)) /\
  (forall (n : Nat) (a b : multivariate.order.Monomial)
    (ho : OrderValid n a.order)
    (ha : a.powers.val.length = n) (hb : b.powers.val.length = n),
    a.order = b.order -> MonomialValid a -> MonomialValid b ->
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp a b) fun r =>
      let specOrd := orderKindOf a.order ho
      let ea := vecExponents a.powers ha
      let eb := vecExponents b.powers hb
      r = specOrd.compare ea eb /\
      (r = .lt <-> specOrd.Lt ea eb) /\
      (r = .eq <-> ea = eb) /\
      (r = .gt <-> specOrd.Lt eb ea))

/-- `PartialOrd::partial_cmp` for `Monomial` returns `some (keyCmp (keyOf a)
(keyOf b))` whenever `MonomialCmpFits a b` holds, fails otherwise, and for
any two valid monomials of one ring unconditionally returns `some` of the
0.2 specification comparison `(orderKindOf a.order ho).compare`. -/
def MonomialPartialOrdCmpRefines : Prop :=
  Usize64 ->
  (forall a b : multivariate.order.Monomial,
    (MonomialCmpFits a b ->
      spec (multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp a b)
        fun r => r = some (keyCmp (keyOf a) (keyOf b))) /\
    (Not (MonomialCmpFits a b) ->
      exists e,
        multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp a b =
          Result.fail e)) /\
  (forall (n : Nat) (a b : multivariate.order.Monomial)
    (ho : OrderValid n a.order)
    (ha : a.powers.val.length = n) (hb : b.powers.val.length = n),
    a.order = b.order -> MonomialValid a -> MonomialValid b ->
    spec (multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp a b)
      fun r =>
        r = some ((orderKindOf a.order ho).compare
          (vecExponents a.powers ha) (vecExponents b.powers hb)))

/-! ## Concrete witnesses for the five frozen monomial-order vectors -/

/-- Helper predicate: a slice holds the exact `u32` exponents listed in `l`. -/
def SliceMatches (s : Slice U32) (l : List Nat) : Prop :=
  powersOf s = l

/-- Helper predicate: a valid monomial holds the order `o` and exponents `l`
with cached degree `l.sum`. -/
def MonomialMatches (m : multivariate.order.Monomial)
    (o : multivariate.order.MonomialOrder) (l : List Nat) : Prop :=
  m.order = o /\ vecPowersOf m.powers = l /\ MonomialValid m

/-- Concrete witnesses on the extracted Rust functions for the five frozen
monomial-order vectors, confirming non-vacuity of the refinement hypotheses
and exact agreement with the specification:
1. `ex1-lex` (`Q[x,y,z]`, `lex`, `x^2 + x*z^2 + y^2*z`): `[0,2,1] < [1,0,2] < [2,0,0]`,
   leading `x^2`;
2. `ex1-grlex` (`Q[x,y,z]`, `grlex`, `x^2 + x*z^2 + y^2*z`): `[2,0,0] < [0,2,1] < [1,0,2]`,
   leading `x*z^2`;
3. `ex1-grevlex` (`Q[x,y,z]`, `grevlex`, `x^2 + x*z^2 + y^2*z`): `[2,0,0] < [1,0,2] < [0,2,1]`,
   leading `y^2*z`;
4. `ex7-block1` (`Q[x,y,z]`, `block(1)`, `x*y + x*z^2 + y^4`): `[0,4,0] < [1,1,0] < [1,0,2]`,
   leading `x*z^2`;
5. `algebra/mpoly-expands-square` (`Q[x,y]`, `lex`, `(x+y)^2`): `[0,2] < [1,1] < [2,0]`,
   leading `x^2`. -/
def FrozenVectorWitnesses : Prop :=
  Usize64 ->
  (exists (s200 s102 s021 : Slice U32)
    (m200gl m102gl m021gl m200grl m102grl m021grl : multivariate.order.Monomial),
    SliceMatches s200 [2, 0, 0] /\
    SliceMatches s102 [1, 0, 2] /\
    SliceMatches s021 [0, 2, 1] /\
    -- ex1-lex: [0,2,1] < [1,0,2] < [2,0,0]
    spec (multivariate.order.MonomialOrder.compare_exponents .Lex s021 s102)
      (fun r => r = .lt) /\
    spec (multivariate.order.MonomialOrder.compare_exponents .Lex s102 s200)
      (fun r => r = .lt) /\
    -- ex1-grlex: [2,0,0] < [0,2,1] < [1,0,2]
    spec (multivariate.order.MonomialOrder.compare_exponents .GradedLex s200 s021)
      (fun r => r = .lt) /\
    spec (multivariate.order.MonomialOrder.compare_exponents .GradedLex s021 s102)
      (fun r => r = .lt) /\
    MonomialMatches m200gl .GradedLex [2, 0, 0] /\
    MonomialMatches m021gl .GradedLex [0, 2, 1] /\
    MonomialMatches m102gl .GradedLex [1, 0, 2] /\
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m200gl m021gl)
      (fun r => r = .lt) /\
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m021gl m102gl)
      (fun r => r = .lt) /\
    -- ex1-grevlex: [2,0,0] < [1,0,2] < [0,2,1]
    spec (multivariate.order.MonomialOrder.compare_exponents .GradedReverseLex s200 s102)
      (fun r => r = .lt) /\
    spec (multivariate.order.MonomialOrder.compare_exponents .GradedReverseLex s102 s021)
      (fun r => r = .lt) /\
    MonomialMatches m200grl .GradedReverseLex [2, 0, 0] /\
    MonomialMatches m102grl .GradedReverseLex [1, 0, 2] /\
    MonomialMatches m021grl .GradedReverseLex [0, 2, 1] /\
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m200grl m102grl)
      (fun r => r = .lt) /\
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m102grl m021grl)
      (fun r => r = .lt)) /\
  (exists (b1 : multivariate.order.MonomialOrder) (s040 s110 s102 : Slice U32)
    (m040 m110 m102 : multivariate.order.Monomial),
    -- ex7-block1: [0,4,0] < [1,1,0] < [1,0,2] under MonomialOrder::block(1)
    spec (multivariate.order.MonomialOrder.block 1#usize) (fun o => o = b1) /\
    OrderValid 3 b1 /\
    SliceMatches s040 [0, 4, 0] /\
    SliceMatches s110 [1, 1, 0] /\
    SliceMatches s102 [1, 0, 2] /\
    spec (multivariate.order.MonomialOrder.compare_exponents b1 s040 s110)
      (fun r => r = .lt) /\
    spec (multivariate.order.MonomialOrder.compare_exponents b1 s110 s102)
      (fun r => r = .lt) /\
    MonomialMatches m040 b1 [0, 4, 0] /\
    MonomialMatches m110 b1 [1, 1, 0] /\
    MonomialMatches m102 b1 [1, 0, 2] /\
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m040 m110)
      (fun r => r = .lt) /\
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m110 m102)
      (fun r => r = .lt) /\
    spec (multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp m110 m102)
      (fun r => r = some .lt)) /\
  (exists (s02 s11 s20 : Slice U32) (m02 m11 m20 : multivariate.order.Monomial),
    -- algebra/mpoly-expands-square: [0,2] < [1,1] < [2,0] under Lex
    SliceMatches s02 [0, 2] /\
    SliceMatches s11 [1, 1] /\
    SliceMatches s20 [2, 0] /\
    spec (multivariate.order.MonomialOrder.compare_exponents .Lex s02 s11)
      (fun r => r = .lt) /\
    spec (multivariate.order.MonomialOrder.compare_exponents .Lex s11 s20)
      (fun r => r = .lt) /\
    MonomialMatches m02 .Lex [0, 2] /\
    MonomialMatches m11 .Lex [1, 1] /\
    MonomialMatches m20 .Lex [2, 0] /\
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m02 m11)
      (fun r => r = .lt) /\
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m11 m20)
      (fun r => r = .lt))

end Kalyx.Statements.MonomialOrders
