module

public import KalyxGen.MonomialOrders.Funs
public import Kalyx.Spec.Multivariate.Orders
public import Kalyx.Statements.Multivariate

/-!
# Monomial orders: representation and reference comparators

How the values of the monomial-order comparison core
(`src/multivariate/order.rs`), as Aeneas translates them into
`KalyxGen.MonomialOrders`, stand for values of the multivariate polynomial
specification (`Kalyx.Spec.Multivariate`) and of the total key order used by
ordered polynomial maps.

- `lexCmp`, `revCmp`, `grevCmp`, `blockCmp` and `orderCmp` state the
  comparison of arbitrary exponent lists in pure Lean, matching the edge
  cases on unequal lengths and splits beyond the vector length that
  `src/multivariate/order.rs` defines so that every comparison is a total
  order on all slices.
- `Tag`, `tagCmp`, `Key`, `Key.Valid`, `sameTag` and `keyCmp` state the
  total key comparison implemented by `Ord` for `Monomial`, comparing the
  order tag first (by variant declaration order, then by the split of a
  block order) and then comparing exponents (or cached total degrees for
  `GradedLex` and `GradedReverseLex`) under that tag.
- `powersOf`, `vecPowersOf`, `sliceExponents`, `vecExponents`, `OrderValid`
  and `orderKindOf` bridge the machine types of `KalyxGen.MonomialOrders`
  (`Slice U32`, `alloc.vec.Vec U32`, `MonomialOrder`, `Monomial`) directly
  to `Kalyx.Spec.Multivariate.Exponents` and `OrderKind` (including block
  elimination orders `OrderKind.block`).
- `BlockSumsFit`, `CompareExponentsFits` and `MonomialCmpFits` state the
  exact 64-bit partial-degree overflow conditions under which the Rust
  comparison functions succeed without arithmetic overflow, preserving the
  short-circuiting behavior of `compare_blocks` when the first block already
  decides the comparison.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Error
open KalyxGen.MonomialOrders
open Kalyx.Spec.Multivariate

namespace Kalyx.Statements.MonomialOrders

/-! ## Platform width -/

/-- The platform of the refinement statements: `usize` is 64 bits wide,
matching the `aarch64-unknown-linux-gnu` extraction target. -/
def Usize64 : Prop := System.Platform.numBits = 64

/-! ## Pure reference comparators on exponent lists -/

/-- Lexicographic comparison of exponent lists from the first entry; on a
common prefix the shorter list is less. -/
def lexCmp : List Nat -> List Nat -> Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (compare x y).then (lexCmp xs ys)

/-- Reverse lexicographic comparison with the lists aligned at their last
entries: at the last position where they differ, the smaller exponent
belongs to the greater list; on a common suffix the shorter list is
greater. -/
def revCmp (a b : List Nat) : Ordering :=
  lexCmp b.reverse a.reverse

/-- Graded reverse lexicographic comparison: total sums first, then
`revCmp`. -/
def grevCmp (a b : List Nat) : Ordering :=
  (compare a.sum b.sum).then (revCmp a b)

/-- Two-block elimination comparison with split `k`: lengths first, then the
first `k` entries by `grevCmp`, then the remaining entries by `grevCmp`.
When `k` exceeds the vector length, `take k` is the entire list and `drop k`
is empty, matching the split clamp in `compare_blocks`. -/
def blockCmp (k : Nat) (a b : List Nat) : Ordering :=
  (compare a.length b.length).then
    ((grevCmp (a.take k) (b.take k)).then (grevCmp (a.drop k) (b.drop k)))

/-! ## Order tags and monomial keys -/

/-- The order tag of a monomial or comparison, mirroring `MonomialOrder`. -/
inductive Tag where
  | lex
  | grlex
  | grevlex
  | block (first : Nat)
  deriving DecidableEq, Repr

/-- Variant declaration order of `MonomialOrder`. -/
def Tag.rank : Tag -> Nat
  | .lex => 0
  | .grlex => 1
  | .grevlex => 2
  | .block _ => 3

/-- The block split of a tag (`0` for non-block tags). -/
def Tag.split : Tag -> Nat
  | .block first => first
  | _ => 0

/-- Tag comparison matching the derived `Ord` on `MonomialOrder`: variant
discriminant first, then the block split for `Block`. -/
def tagCmp (a b : Tag) : Ordering :=
  (compare a.rank b.rank).then (compare a.split b.split)

/-- Pure exponent-slice comparison under tag `t`, computing total degrees
directly from the exponent sums (matching `MonomialOrder::compare_exponents`). -/
def orderCmp : Tag -> List Nat -> List Nat -> Ordering
  | .lex, a, b => lexCmp a b
  | .grlex, a, b => (compare a.sum b.sum).then (lexCmp a b)
  | .grevlex, a, b => grevCmp a b
  | .block k, a, b => blockCmp k a b

/-- A monomial key in pure Lean: its order tag, exponent list and cached
total degree. -/
structure Key where
  tag : Tag
  powers : List Nat
  degree : Nat
  deriving DecidableEq, Repr

/-- A monomial key is valid when its cached total degree equals the sum of
its exponents. -/
def Key.Valid (k : Key) : Prop :=
  k.degree = k.powers.sum

/-- Key comparison under a shared tag `t`, reading cached degrees for
`grlex` and `grevlex` (matching `Ord::cmp` for `Monomial`). -/
def sameTag : Tag -> Key -> Key -> Ordering
  | .lex, a, b => lexCmp a.powers b.powers
  | .grlex, a, b => (compare a.degree b.degree).then (lexCmp a.powers b.powers)
  | .grevlex, a, b => (compare a.degree b.degree).then (revCmp a.powers b.powers)
  | .block k, a, b => blockCmp k a.powers b.powers

/-- Total key comparison: tags first, then `sameTag` under the first key's
tag. -/
def keyCmp (a b : Key) : Ordering :=
  (tagCmp a.tag b.tag).then (sameTag a.tag a b)

/-! ## Bridges to the extracted code and the 0.2 specification -/

/-- The natural-number exponent list of a Rust `u32` slice. -/
def powersOf (a : Slice U32) : List Nat :=
  a.val.map fun x => x.val

/-- The natural-number exponent list of a Rust `Vec<u32>`. -/
def vecPowersOf (v : alloc.vec.Vec U32) : List Nat :=
  powersOf (alloc.vec.Vec.deref v)

/-- The sub-list of exponents in the half-open index range `[start, stop)`. -/
def sliceRange (a : Slice U32) (start stop : Nat) : List Nat :=
  ((powersOf a).drop start).take (stop - start)

/-- The pure tag of a Rust `MonomialOrder`. -/
def tagOf : multivariate.order.MonomialOrder -> Tag
  | .Lex => .lex
  | .GradedLex => .grlex
  | .GradedReverseLex => .grevlex
  | .Block first => .block first.val

/-- The pure tag of a 0.2 specification `OrderKind n`. -/
def tagOfOrderKind {n : Nat} : OrderKind n -> Tag
  | .lex => .lex
  | .grlex => .grlex
  | .grevlex => .grevlex
  | .block k => .block k.val

/-- The pure key of a Rust `Monomial`. -/
def keyOf (m : multivariate.order.Monomial) : Key :=
  { tag := tagOf m.order
    powers := vecPowersOf m.powers
    degree := m.degree.val }

/-- A Rust `Monomial` is valid when its cached `u32` total degree equals the
sum of its exponents. -/
def MonomialValid (m : multivariate.order.Monomial) : Prop :=
  (keyOf m).Valid

/-- A list of length `n` viewed as a 0.2 specification exponent vector
`Exponents n`. -/
def listExponents {n : Nat} (l : List Nat) (h : l.length = n) : Exponents n :=
  fun i => l[i.val]'(by omega)

/-- A Rust `u32` slice of length `n` viewed as a 0.2 specification exponent
vector `Exponents n`. -/
def sliceExponents {n : Nat} (a : Slice U32) (h : a.val.length = n) : Exponents n :=
  listExponents (powersOf a) (by simp [powersOf, h])

/-- A Rust `Vec<u32>` of length `n` viewed as a 0.2 specification exponent
vector `Exponents n`. -/
def vecExponents {n : Nat} (v : alloc.vec.Vec U32) (h : v.val.length = n) : Exponents n :=
  listExponents (vecPowersOf v)
    (by simpa [vecPowersOf, powersOf, alloc.vec.Vec.deref, alloc.vec.Vec.val] using h)

/-- A Rust `MonomialOrder` is valid for a ring of `n` variables when any block
split is at most `n` (the invariant enforced by `MultivariateRing::new`). -/
def OrderValid (n : Nat) : multivariate.order.MonomialOrder -> Prop
  | .Block first => first.val <= n
  | _ => True

/-- The 0.2 specification `OrderKind n` denoted by a valid Rust
`MonomialOrder` on `n` variables. -/
def orderKindOf {n : Nat} :
    (o : multivariate.order.MonomialOrder) -> OrderValid n o -> OrderKind n
  | .Lex, _ => .lex
  | .GradedLex, _ => .grlex
  | .GradedReverseLex, _ => .grevlex
  | .Block first, h => .block (Fin.mk first.val (Nat.lt_succ_of_le h))

/-- The valid pure key representing a 0.2 specification exponent vector under
`o`. -/
def keyOfExponents {n : Nat} (o : OrderKind n) (a : Exponents n) : Key :=
  { tag := tagOfOrderKind o
    powers := List.ofFn a
    degree := a.degree }

/-! ## Exact 64-bit partial-degree overflow conditions -/

/-- Whether the 64-bit block partial degrees actually evaluated by
`compare_blocks a b first` fit in `u64`. When the slice lengths differ, no
block sums are computed; when they match, the first block sums must fit and,
if the first block ties, the second block sums must also fit. -/
def BlockSumsFit (a b : Slice U32) (first : Nat) : Prop :=
  a.val.length = b.val.length ->
    let pa := powersOf a
    let pb := powersOf b
    (pa.take first).sum <= U64.max /\
    (pb.take first).sum <= U64.max /\
    (grevCmp (pa.take first) (pb.take first) = .eq ->
      (pa.drop first).sum <= U64.max /\ (pb.drop first).sum <= U64.max)

/-- Whether the 64-bit partial-degree sums evaluated by
`MonomialOrder::compare_exponents o a b` fit in `u64`. -/
def CompareExponentsFits :
    multivariate.order.MonomialOrder -> Slice U32 -> Slice U32 -> Prop
  | .Lex, _, _ => True
  | .GradedLex, a, b => (powersOf a).sum <= U64.max /\ (powersOf b).sum <= U64.max
  | .GradedReverseLex, a, b => (powersOf a).sum <= U64.max /\ (powersOf b).sum <= U64.max
  | .Block first, a, b => BlockSumsFit a b first.val

/-- Whether the 64-bit partial-degree sums evaluated by `Ord::cmp` (and
`PartialOrd::partial_cmp`) on `Monomial` fit in `u64`. Only comparing two
monomials with the same `Block` order computes `partial_degree`. -/
def MonomialCmpFits (a b : multivariate.order.Monomial) : Prop :=
  match a.order, b.order with
  | .Block fa, .Block fb =>
    fa = fb ->
      BlockSumsFit (alloc.vec.Vec.deref a.powers) (alloc.vec.Vec.deref b.powers) fa.val
  | _, _ => True

end Kalyx.Statements.MonomialOrders
