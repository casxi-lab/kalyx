module

public import Kalyx.Statements.MonomialOrders.Orders
import Kalyx.Proofs.Multivariate.Orders
import Mathlib.Util.CountHeartbeats
import all Aeneas.Std.Scalar.Ops.Add

/-!
# Monomial orders: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.MonomialOrders.Orders`, whose type is exactly that
statement.

The first two theorems prove that the pure reference comparator `keyCmp` is a
total order on valid keys and that `orderCmp` and `keyCmp` agree with
`Kalyx.Spec.Multivariate.OrderKind.compare` and `OrderKind.Lt` on all fixed-width
exponent vectors. The remaining theorems show that each extracted function of
`KalyxGen.MonomialOrders` refines its pure comparator (including exact overflow
and bounds-failure conditions) and instantiate the extracted functions on the
five frozen monomial-order vectors.
-/

namespace Kalyx.Proofs.MonomialOrders.Orders

open Aeneas Aeneas.Std Aeneas.Std.WP Result Error
open KalyxGen.MonomialOrders
open Kalyx.Spec.Multivariate
open Kalyx.Statements.MonomialOrders

/-! ## Pure Ordering helpers -/

private theorem ordering_then_swap (o1 o2 : Ordering) :
    (o1.then o2).swap = o1.swap.then o2.swap := by
  cases o1 <;> cases o2 <;> rfl

private theorem nat_compare_swap (a b : Nat) :
    (compare a b).swap = compare b a := by
  simp only [compare, compareOfLessAndEq]
  split_ifs <;> first | rfl | omega

private theorem nat_compare_trans_not_gt {a b c : Nat}
    (h1 : Not (compare a b = .gt)) (h2 : Not (compare b c = .gt)) :
    Not (compare a c = .gt) := by
  rw [Nat.compare_eq_gt] at h1 h2
  rw [Nat.compare_eq_gt]
  omega

private theorem ordering_then_trans_not_gt
    {f1 f2 g1 g2 h1 h2 : Ordering}
    (htrans1_le : Not (f1 = .gt) -> Not (g1 = .gt) -> Not (h1 = .gt))
    (htrans1_lt_le : f1 = .lt -> Not (g1 = .gt) -> h1 = .lt)
    (htrans1_le_lt : Not (f1 = .gt) -> g1 = .lt -> h1 = .lt)
    (htrans2 : f1 = .eq -> g1 = .eq -> Not (f2 = .gt) -> Not (g2 = .gt) -> Not (h2 = .gt))
    (hab : Not (f1.then f2 = .gt)) (hbc : Not (g1.then g2 = .gt)) :
    Not (h1.then h2 = .gt) := by
  cases hf1 : f1 <;> cases hg1 : g1
  . have hh1 := htrans1_lt_le hf1 (by simp [hg1])
    simp [hh1]
  . have hh1 := htrans1_lt_le hf1 (by simp [hg1])
    simp [hh1]
  . simp [hg1] at hbc
  . have hh1 := htrans1_le_lt (by simp [hf1]) hg1
    simp [hh1]
  . simp [hf1] at hab
    simp [hg1] at hbc
    have hh1 := htrans1_le (by simp [hf1]) (by simp [hg1])
    have hh2 := htrans2 hf1 hg1 hab hbc
    cases hh1' : h1
    . simp
    . simp [hh2]
    . exact absurd hh1' hh1
  . simp [hg1] at hbc
  . simp [hf1] at hab
  . simp [hf1] at hab
  . simp [hf1] at hab

private theorem nat_compare_lt_of_lt_not_gt {a b c : Nat}
    (h1 : compare a b = .lt) (h2 : Not (compare b c = .gt)) :
    compare a c = .lt := by
  rw [Nat.compare_eq_lt] at h1
  rw [Nat.compare_eq_gt] at h2
  rw [Nat.compare_eq_lt]
  omega

private theorem nat_compare_lt_of_not_gt_lt {a b c : Nat}
    (h1 : Not (compare a b = .gt)) (h2 : compare b c = .lt) :
    compare a c = .lt := by
  rw [Nat.compare_eq_gt] at h1
  rw [Nat.compare_eq_lt] at h2
  rw [Nat.compare_eq_lt]
  omega

private theorem lexCmp_swap : forall a b : List Nat, (lexCmp a b).swap = lexCmp b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [lexCmp, ordering_then_swap, nat_compare_swap, lexCmp_swap xs ys]

private theorem lexCmp_eq_iff : forall a b : List Nat, lexCmp a b = .eq <-> a = b
  | [], [] => by simp [lexCmp]
  | [], _ :: _ => by simp [lexCmp]
  | _ :: _, [] => by simp [lexCmp]
  | x :: xs, y :: ys => by
    simp only [lexCmp, Ordering.then_eq_eq, Nat.compare_eq_eq, lexCmp_eq_iff xs ys, List.cons.injEq]

private theorem lexCmp_trans_not_gt :
    forall a b c : List Nat,
      Not (lexCmp a b = .gt) -> Not (lexCmp b c = .gt) -> Not (lexCmp a c = .gt)
  | [], [], c => fun _ _ => by cases c <;> simp [lexCmp]
  | [], _ :: _, [] => fun _ hbc => by simp [lexCmp] at hbc
  | [], _ :: _, _ :: _ => fun _ _ => by simp [lexCmp]
  | _ :: _, [], _ => fun hab _ => by simp [lexCmp] at hab
  | _ :: _, _ :: _, [] => fun _ hbc => by simp [lexCmp] at hbc
  | x :: xs, y :: ys, z :: zs => fun hab hbc => by
    simp only [lexCmp] at hab hbc
    simp only [lexCmp]
    exact ordering_then_trans_not_gt
      nat_compare_trans_not_gt
      nat_compare_lt_of_lt_not_gt
      nat_compare_lt_of_not_gt_lt
      (fun _ _ => lexCmp_trans_not_gt xs ys zs)
      hab hbc

private theorem revCmp_swap (a b : List Nat) : (revCmp a b).swap = revCmp b a :=
  lexCmp_swap b.reverse a.reverse

private theorem revCmp_eq_iff (a b : List Nat) : revCmp a b = .eq <-> a = b := by
  unfold revCmp
  rw [lexCmp_eq_iff, List.reverse_inj, eq_comm]

private theorem revCmp_trans_not_gt {a b c : List Nat}
    (hab : Not (revCmp a b = .gt)) (hbc : Not (revCmp b c = .gt)) :
    Not (revCmp a c = .gt) :=
  lexCmp_trans_not_gt c.reverse b.reverse a.reverse hbc hab

private theorem grevCmp_swap (a b : List Nat) : (grevCmp a b).swap = grevCmp b a := by
  simp only [grevCmp, ordering_then_swap, nat_compare_swap, revCmp_swap]

private theorem grevCmp_eq_iff (a b : List Nat) : grevCmp a b = .eq <-> a = b := by
  simp only [grevCmp, Ordering.then_eq_eq, Nat.compare_eq_eq, revCmp_eq_iff]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (by rw [h]) h)

private theorem grevCmp_trans_not_gt {a b c : List Nat}
    (hab : Not (grevCmp a b = .gt)) (hbc : Not (grevCmp b c = .gt)) :
    Not (grevCmp a c = .gt) := by
  simp only [grevCmp] at hab hbc
  simp only [grevCmp]
  exact ordering_then_trans_not_gt
    nat_compare_trans_not_gt
    nat_compare_lt_of_lt_not_gt
    nat_compare_lt_of_not_gt_lt
    (fun _ _ => revCmp_trans_not_gt)
    hab hbc

private theorem lt_of_lt_not_gt_of_total {T : Type} {cmp : T -> T -> Ordering}
    (hswap : forall x y, (cmp x y).swap = cmp y x)
    (heq : forall x y, cmp x y = .eq <-> x = y)
    (htrans : forall x y z, Not (cmp x y = .gt) -> Not (cmp y z = .gt) -> Not (cmp x z = .gt))
    {a b c : T} (hab : cmp a b = .lt) (hbc : Not (cmp b c = .gt)) :
    cmp a c = .lt := by
  have hac_ng : Not (cmp a c = .gt) := htrans a b c (by simp [hab]) hbc
  cases hac : cmp a c
  . rfl
  . have hca_eq : a = c := (heq a c).mp hac
    subst hca_eq
    have hba : cmp b a = .gt := by rw [<- hswap a b, hab]; rfl
    exact absurd hba hbc
  . exact absurd hac hac_ng

private theorem lt_of_not_gt_lt_of_total {T : Type} {cmp : T -> T -> Ordering}
    (hswap : forall x y, (cmp x y).swap = cmp y x)
    (heq : forall x y, cmp x y = .eq <-> x = y)
    (htrans : forall x y z, Not (cmp x y = .gt) -> Not (cmp y z = .gt) -> Not (cmp x z = .gt))
    {a b c : T} (hab : Not (cmp a b = .gt)) (hbc : cmp b c = .lt) :
    cmp a c = .lt := by
  have hac_ng : Not (cmp a c = .gt) := htrans a b c hab (by simp [hbc])
  cases hac : cmp a c
  . rfl
  . have hca_eq : a = c := (heq a c).mp hac
    subst hca_eq
    have hcb : cmp a b = .gt := by rw [<- hswap b a, hbc]; rfl
    exact absurd hcb hab
  . exact absurd hac hac_ng

private theorem blockCmp_swap (k : Nat) (a b : List Nat) :
    (blockCmp k a b).swap = blockCmp k b a := by
  simp only [blockCmp, ordering_then_swap, nat_compare_swap, grevCmp_swap]

private theorem blockCmp_eq_iff (k : Nat) (a b : List Nat) :
    blockCmp k a b = .eq <-> a = b := by
  simp only [blockCmp, Ordering.then_eq_eq, Nat.compare_eq_eq, grevCmp_eq_iff]
  constructor
  . intro h
    rw [<- List.take_append_drop k a, <- List.take_append_drop k b, h.2.1, h.2.2]
  . intro h
    subst h
    exact And.intro rfl (And.intro rfl rfl)

private theorem blockCmp_trans_not_gt (k : Nat) {a b c : List Nat}
    (hab : Not (blockCmp k a b = .gt)) (hbc : Not (blockCmp k b c = .gt)) :
    Not (blockCmp k a c = .gt) := by
  simp only [blockCmp] at hab hbc
  simp only [blockCmp]
  refine ordering_then_trans_not_gt
    nat_compare_trans_not_gt
    nat_compare_lt_of_lt_not_gt
    nat_compare_lt_of_not_gt_lt
    (fun _ _ h1 h2 => ?_)
    hab hbc
  exact ordering_then_trans_not_gt
    (fun h3 h4 => grevCmp_trans_not_gt h3 h4)
    (fun h3 h4 => lt_of_lt_not_gt_of_total grevCmp_swap grevCmp_eq_iff
      (fun _ _ _ => grevCmp_trans_not_gt) h3 h4)
    (fun h3 h4 => lt_of_not_gt_lt_of_total grevCmp_swap grevCmp_eq_iff
      (fun _ _ _ => grevCmp_trans_not_gt) h3 h4)
    (fun _ _ => grevCmp_trans_not_gt)
    h1 h2

private theorem tagCmp_swap (a b : Tag) : (tagCmp a b).swap = tagCmp b a := by
  simp only [tagCmp, ordering_then_swap, nat_compare_swap]

private theorem tagCmp_eq_iff (a b : Tag) : tagCmp a b = .eq <-> a = b := by
  cases a <;> cases b <;>
    simp [tagCmp, Tag.rank, Tag.split, Ordering.then_eq_eq]

private theorem tagCmp_trans_not_gt {a b c : Tag}
    (hab : Not (tagCmp a b = .gt)) (hbc : Not (tagCmp b c = .gt)) :
    Not (tagCmp a c = .gt) := by
  simp only [tagCmp] at hab hbc
  simp only [tagCmp]
  exact ordering_then_trans_not_gt
    nat_compare_trans_not_gt
    nat_compare_lt_of_lt_not_gt
    nat_compare_lt_of_not_gt_lt
    (fun _ _ => nat_compare_trans_not_gt)
    hab hbc

private theorem sameTag_swap (t : Tag) (a b : Key) :
    (sameTag t a b).swap = sameTag t b a := by
  cases t with
  | lex => exact lexCmp_swap a.powers b.powers
  | grlex => simp only [sameTag, ordering_then_swap, nat_compare_swap, lexCmp_swap]
  | grevlex => simp only [sameTag, ordering_then_swap, nat_compare_swap, revCmp_swap]
  | block k => exact blockCmp_swap k a.powers b.powers

private theorem sameTag_trans_not_gt (t : Tag) {a b c : Key}
    (hab : Not (sameTag t a b = .gt)) (hbc : Not (sameTag t b c = .gt)) :
    Not (sameTag t a c = .gt) := by
  cases t with
  | lex => exact lexCmp_trans_not_gt a.powers b.powers c.powers hab hbc
  | grlex =>
    simp only [sameTag] at hab hbc
    simp only [sameTag]
    exact ordering_then_trans_not_gt
      nat_compare_trans_not_gt
      nat_compare_lt_of_lt_not_gt
      nat_compare_lt_of_not_gt_lt
      (fun _ _ => lexCmp_trans_not_gt a.powers b.powers c.powers)
      hab hbc
  | grevlex =>
    simp only [sameTag] at hab hbc
    simp only [sameTag]
    exact ordering_then_trans_not_gt
      nat_compare_trans_not_gt
      nat_compare_lt_of_lt_not_gt
      nat_compare_lt_of_not_gt_lt
      (fun _ _ => revCmp_trans_not_gt)
      hab hbc
  | block k => exact blockCmp_trans_not_gt k hab hbc

private theorem sameTag_eq_iff_valid (t : Tag) {a b : Key} (ha : a.Valid) (hb : b.Valid) :
    sameTag t a b = .eq <-> a.powers = b.powers := by
  cases t with
  | lex => exact lexCmp_eq_iff a.powers b.powers
  | grlex =>
    simp only [sameTag, Ordering.then_eq_eq, Nat.compare_eq_eq, lexCmp_eq_iff]
    exact Iff.intro (fun h => h.2) (fun h => And.intro (by rw [ha, hb, h]) h)
  | grevlex =>
    simp only [sameTag, Ordering.then_eq_eq, Nat.compare_eq_eq, revCmp_eq_iff]
    exact Iff.intro (fun h => h.2) (fun h => And.intro (by rw [ha, hb, h]) h)
  | block k => exact blockCmp_eq_iff k a.powers b.powers

/-- Proves `KeyCmpIsTotalOrder`. -/
public theorem keyCmpIsTotalOrder : KeyCmpIsTotalOrder := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro a b
    simp only [keyCmp, ordering_then_swap, tagCmp_swap]
    cases h : tagCmp b.tag a.tag
    . rfl
    . have htag : b.tag = a.tag := (tagCmp_eq_iff b.tag a.tag).mp h
      rw [htag, sameTag_swap]
    . rfl
  . intro a b c hab hbc
    simp only [keyCmp] at hab hbc
    simp only [keyCmp]
    refine ordering_then_trans_not_gt
      tagCmp_trans_not_gt
      (fun h1 h2 => lt_of_lt_not_gt_of_total tagCmp_swap tagCmp_eq_iff
        (fun _ _ _ => tagCmp_trans_not_gt) h1 h2)
      (fun h1 h2 => lt_of_not_gt_lt_of_total tagCmp_swap tagCmp_eq_iff
        (fun _ _ _ => tagCmp_trans_not_gt) h1 h2)
      (fun he1 _ h1 h2 => ?_)
      hab hbc
    have htag_ab : a.tag = b.tag := (tagCmp_eq_iff a.tag b.tag).mp he1
    rw [<- htag_ab] at h2
    exact sameTag_trans_not_gt a.tag h1 h2
  . intro a b ha hb
    simp only [keyCmp, Ordering.then_eq_eq, tagCmp_eq_iff]
    constructor
    . intro h
      have hp : a.powers = b.powers := (sameTag_eq_iff_valid a.tag ha hb).mp h.2
      have hd : a.degree = b.degree := by rw [ha, hb, hp]
      cases a; cases b
      simp_all
    . intro h
      subst h
      exact And.intro rfl ((sameTag_eq_iff_valid a.tag ha hb).mpr rfl)

/-! ## Correspondence with the multivariate specification -/

private theorem list_ofFn_sum : forall {n : Nat} (a : Exponents n), (List.ofFn a).sum = a.degree
  | 0, a => by simp [Exponents.degree]
  | _ + 1, a => by
    rw [List.ofFn_succ, List.sum_cons]
    change a 0 + (List.ofFn (Fin.tail a)).sum = a.degree
    rw [list_ofFn_sum (Fin.tail a)]
    simp only [Exponents.degree, Fin.sum_univ_succ, Fin.tail]

private theorem lexCmp_ofFn :
    forall {n : Nat} (a b : Exponents n),
      lexCmp (List.ofFn a) (List.ofFn b) = Kalyx.Spec.Multivariate.compareLex a b
  | 0, _, _ => rfl
  | _ + 1, a, b => by
    rw [List.ofFn_succ, List.ofFn_succ]
    change lexCmp (a 0 :: List.ofFn (Fin.tail a)) (b 0 :: List.ofFn (Fin.tail b)) =
      Kalyx.Spec.Multivariate.compareLex a b
    simp only [lexCmp, Kalyx.Spec.Multivariate.compareLex, lexCmp_ofFn (Fin.tail a) (Fin.tail b)]

private theorem revCmp_ofFn :
    forall {n : Nat} (a b : Exponents n),
      revCmp (List.ofFn a) (List.ofFn b) = compareRevLex a b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    have hrev : forall x : Exponents (n + 1),
        (List.ofFn x).reverse = x (Fin.last n) :: (List.ofFn (Fin.init x)).reverse := by
      intro x
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      rfl
    simp only [revCmp, hrev a, hrev b, lexCmp, compareRevLex]
    congr 1
    exact revCmp_ofFn (Fin.init a) (Fin.init b)

private theorem grevCmp_ofFn {n : Nat} (a b : Exponents n) :
    grevCmp (List.ofFn a) (List.ofFn b) = compareGrevLex a b := by
  simp only [grevCmp, compareGrevLex, list_ofFn_sum, revCmp_ofFn]

private theorem list_ofFn_take_firstBlock {n : Nat} (k : Fin (n + 1)) (a : Exponents n) :
    (List.ofFn a).take k.val = List.ofFn (a.firstBlock k) := by
  apply List.ext_getElem
  . simp [Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)]
  . intro i h1 h2
    simp [Exponents.firstBlock]

private theorem list_ofFn_drop_secondBlock {n : Nat} (k : Fin (n + 1)) (a : Exponents n) :
    (List.ofFn a).drop k.val = List.ofFn (a.secondBlock k) := by
  apply List.ext_getElem
  . simp
  . intro i h1 h2
    simp [Exponents.secondBlock]

private theorem blockCmp_ofFn {n : Nat} (k : Fin (n + 1)) (a b : Exponents n) :
    blockCmp k.val (List.ofFn a) (List.ofFn b) = compareBlock k a b := by
  simp only [blockCmp, List.length_ofFn, compare, compareOfLessAndEq, lt_self_iff_false,
    ite_false, ite_true, Ordering.eq_then, list_ofFn_take_firstBlock,
    list_ofFn_drop_secondBlock, grevCmp_ofFn, compareBlock]

private theorem orderCmp_ofFn {n : Nat} (o : OrderKind n) (a b : Exponents n) :
    orderCmp (tagOfOrderKind o) (List.ofFn a) (List.ofFn b) = o.compare a b := by
  cases o with
  | lex => exact lexCmp_ofFn a b
  | grlex => simp only [tagOfOrderKind, orderCmp, OrderKind.compare, compareGrLex,
      list_ofFn_sum, lexCmp_ofFn]
  | grevlex => exact grevCmp_ofFn a b
  | block k => exact blockCmp_ofFn k a b

private theorem keyCmp_ofExponents {n : Nat} (o : OrderKind n) (a b : Exponents n) :
    keyCmp (keyOfExponents o a) (keyOfExponents o b) = o.compare a b := by
  have htag : tagCmp (tagOfOrderKind o) (tagOfOrderKind o) = .eq :=
    (tagCmp_eq_iff _ _).mpr rfl
  simp only [keyCmp, keyOfExponents, htag, Ordering.eq_then]
  cases o with
  | lex => exact lexCmp_ofFn a b
  | grlex => simp only [tagOfOrderKind, sameTag, OrderKind.compare, compareGrLex, lexCmp_ofFn]
  | grevlex => simp only [tagOfOrderKind, sameTag, OrderKind.compare, compareGrevLex, revCmp_ofFn]
  | block k => exact blockCmp_ofFn k a b

/-- Proves `OrderCmpRefinesSpec`. -/
public theorem orderCmpRefinesSpec : OrderCmpRefinesSpec := by
  intro n o a b
  have hord := orderCmp_ofFn o a b
  have hkey := keyCmp_ofExponents o a b
  have hagree := (Kalyx.Proofs.Multivariate.monomialOrdersAreStrictTotalOrders n o).2.2.2 a b
  refine And.intro hord (And.intro hkey (And.intro ?_ (And.intro ?_ ?_)))
  . rw [hord]; exact hagree.1
  . rw [hord]; exact hagree.2.1
  . rw [hord]; exact hagree.2.2

/-! ## Constructors, accessors and `Ord` on `MonomialOrder` -/

/-- Proves `MonomialOrderBlock`. -/
public theorem monomialOrderBlock : MonomialOrderBlock := by
  intro _ first
  simp [multivariate.order.MonomialOrder.block, tagOf]

/-- Proves `MonomialOrderOrdCmp`. -/
public theorem monomialOrderOrdCmp : MonomialOrderOrdCmp := by
  intro _ a b
  unfold multivariate.order.MonomialOrder.Insts.CoreCmpOrd.cmp
  cases a <;> cases b <;>
    (simp [multivariate.order.MonomialOrder.read_discriminant,
      tagCmp, tagOf, Tag.rank, Tag.split, lift, compare, compareOfLessAndEq]; try rfl)

/-- Proves `MonomialNew`. -/
public theorem monomialNew : MonomialNew := by
  intro _ powers degree order
  simp [multivariate.order.Monomial.new]

/-- Proves `MonomialPowers`. -/
public theorem monomialPowers : MonomialPowers := by
  intro _ m
  simp [multivariate.order.Monomial.impl.powers]

/-- Proves `MonomialDegree`. -/
public theorem monomialDegree : MonomialDegree := by
  intro _ m
  simp [multivariate.order.Monomial.impl.degree]

/-! ## List, `sliceRange` and Aeneas `Result` helper lemmas -/

private theorem result_eq_ok_of_spec {T : Type} {m : Result T} {p : T -> Prop}
    (h : spec m p) : exists x, m = ok x /\ p x := by
  cases m using Result.cases with
  | ret x => exact Exists.intro x (And.intro rfl (by simpa using h))
  | vis _ _ => simp at h
  | div => simp at h

private theorem powersOf_length (a : Slice U32) : (powersOf a).length = a.val.length := by
  simp [powersOf]

private theorem powersOf_getElem (a : Slice U32) (i : Nat) (h : i < a.val.length) :
    (powersOf a)[i]'(by simp [powersOf, h]) = (a.val[i]'h).val := by
  simp [powersOf]

private theorem list_drop_eq_cons {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      exact ih hi

private theorem list_take_succ_eq_append {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      rw [List.take_succ_cons, List.take_succ_cons, ih hi]
      rfl

private theorem sliceRange_empty (a : Slice U32) {start stop : Nat} (h : stop <= start) :
    sliceRange a start stop = [] := by
  have h0 : stop - start = 0 := Nat.sub_eq_zero_of_le h
  simp [sliceRange, h0]

private theorem sliceRange_snoc (a : Slice U32) {start i : Nat}
    (h1 : start <= i) (h2 : i < a.val.length) :
    sliceRange a start (i + 1) = sliceRange a start i ++ [(a.val[i]'h2).val] := by
  unfold sliceRange
  have hsub : i + 1 - start = (i - start) + 1 := by omega
  have hlt : i - start < ((powersOf a).drop start).length := by
    simp [powersOf_length]; omega
  rw [hsub, list_take_succ_eq_append hlt]
  congr 1
  simp only [List.getElem_drop]
  have heq : start + (i - start) = i := by omega
  simp only [heq]
  exact congrArg (fun v => [v]) (powersOf_getElem a i h2)

private theorem sliceRange_cons (a : Slice U32) {i stop : Nat}
    (h1 : i < stop) (h2 : i < a.val.length) :
    sliceRange a i stop = (a.val[i]'h2).val :: sliceRange a (i + 1) stop := by
  unfold sliceRange
  have hi : i < (powersOf a).length := by simp [powersOf_length, h2]
  rw [list_drop_eq_cons hi]
  have hsub : stop - i = (stop - (i + 1)) + 1 := by omega
  rw [hsub, List.take_succ_cons, powersOf_getElem a i h2]

private theorem sliceRange_split (a : Slice U32) {start mid stop : Nat}
    (h1 : start <= mid) (h2 : mid <= stop) :
    sliceRange a start stop = sliceRange a start mid ++ sliceRange a mid stop := by
  unfold sliceRange
  have hsub : stop - start = (mid - start) + (stop - mid) := by omega
  rw [hsub, List.take_add, List.drop_drop]
  have hadd : start + (mid - start) = mid := by omega
  rw [hadd]

private theorem sliceRange_full (a : Slice U32) :
    sliceRange a 0 a.val.length = powersOf a := by
  simp [sliceRange, powersOf_length]

private theorem sliceRange_zero_take (a : Slice U32) (k : Nat) :
    sliceRange a 0 (min k a.val.length) = (powersOf a).take k := by
  unfold sliceRange
  simp only [List.drop_zero, Nat.sub_zero]
  by_cases h : k <= a.val.length
  . simp [Nat.min_eq_left h]
  . have hge : a.val.length <= k := by omega
    rw [Nat.min_eq_right hge, List.take_of_length_le (by simp [powersOf_length]),
      List.take_of_length_le (by simp [powersOf_length, hge])]

private theorem sliceRange_split_end (a : Slice U32) (k : Nat) :
    sliceRange a (min k a.val.length) a.val.length = (powersOf a).drop k := by
  unfold sliceRange
  by_cases h : k <= a.val.length
  . rw [Nat.min_eq_left h]
    exact List.take_of_length_le (by simp [powersOf_length])
  . have hge : a.val.length <= k := by omega
    rw [Nat.min_eq_right hge, Nat.sub_self, List.take_zero,
      List.drop_eq_nil_of_le (by simp [powersOf_length, hge])]

private theorem list_sum_take_le (l : List Nat) (k : Nat) : (l.take k).sum <= l.sum := by
  have h : (l.take k ++ l.drop k).sum = l.sum := by rw [List.take_append_drop]
  rw [List.sum_append] at h
  omega

private theorem list_sum_drop_le (l : List Nat) (k : Nat) : (l.drop k).sum <= l.sum := by
  have h : (l.take k ++ l.drop k).sum = l.sum := by rw [List.take_append_drop]
  rw [List.sum_append] at h
  omega

private theorem u32_val_le_max (x : U32) : x.val <= U32.max := by
  have hx := x.hBounds
  simp only [UScalarTy.numBits] at hx
  rw [U32.max_eq]
  omega

private theorem u64_val_le_max (x : U64) : x.val <= U64.max := by
  have hx := x.hBounds
  simp only [UScalarTy.numBits] at hx
  rw [U64.max_eq]
  omega

private theorem u64_cast_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx := u32_val_le_max x
  rw [U32.max_eq] at hx
  have hlt : x.val < 2 ^ 64 := by omega
  simpa [UScalarTy.numBits] using Nat.mod_eq_of_lt hlt

private theorem u64_add_spec_of_le (x y : U64) (h : x.val + y.val <= U64.max) :
    spec (x + y) fun z => z.val = x.val + y.val := by
  have hlt : x.val + y.val < 2 ^ 64 := by
    rw [U64.max_eq] at h
    omega
  change spec (UScalar.add x y) fun z => z.val = x.val + y.val
  unfold UScalar.add UScalar.tryMk
  have hq := UScalar.tryMkOpt_eq .U64 (x.val + y.val)
  cases ho : UScalar.tryMkOpt .U64 (x.val + y.val) with
  | some z =>
    rw [ho] at hq
    simp [Result.ofOption, hq.1]
  | none =>
    rw [ho] at hq
    exfalso
    apply hq
    simpa [UScalar.inBounds, UScalarTy.numBits] using hlt

private theorem u64_add_fail_of_gt (x y : U64) (h : U64.max < x.val + y.val) :
    x + y = Result.fail Error.integerOverflow := by
  change UScalar.add x y = Result.fail Error.integerOverflow
  unfold UScalar.add UScalar.tryMk
  have hnone : UScalar.tryMkOpt .U64 (x.val + y.val) = none := by
    have hq := UScalar.tryMkOpt_eq .U64 (x.val + y.val)
    cases ho : UScalar.tryMkOpt .U64 (x.val + y.val) with
    | none => rfl
    | some z =>
      rw [ho] at hq
      have hib := hq.2
      simp only [UScalar.inBounds, UScalarTy.numBits] at hib
      rw [U64.max_eq] at h
      omega
  rw [hnone]
  rfl

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 <= Usize.max) :
    spec (i + 1#usize) fun i' => i'.val = i.val + 1 := by
  have hlt : i.val + 1 < 2 ^ System.Platform.numBits := by
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at h
    have hp : 1 <= 2 ^ System.Platform.numBits := Nat.one_le_two_pow
    omega
  change spec (UScalar.add i 1#usize) fun i' => i'.val = i.val + 1
  unfold UScalar.add UScalar.tryMk
  have hq := UScalar.tryMkOpt_eq .Usize (i.val + (1#usize).val)
  cases ho : UScalar.tryMkOpt .Usize (i.val + (1#usize).val) with
  | some z =>
    rw [ho] at hq
    simp [Result.ofOption, hq.1]
  | none =>
    rw [ho] at hq
    exfalso
    apply hq
    simpa [UScalar.inBounds, UScalarTy.numBits] using hlt

private theorem usize_sub_one_spec (i : Usize) (h : 1 <= i.val) :
    spec (i - 1#usize) fun i' => i'.val = i.val - 1 := by
  have hs := UScalar.sub_spec (x := i) (y := 1#usize) (by simpa using h)
  exact WP.spec_mono hs (fun z hz => by simpa using hz.1)

private theorem slice_index_ok {T : Type} (a : Slice T) (i : Usize)
    (h : i.val < a.val.length) :
    Slice.index_usize a i = ok (a.val[i.val]'h) := by
  unfold Slice.index_usize
  simp [h]

private theorem slice_index_fail_of_ge {T : Type} (a : Slice T) (i : Usize)
    (h : a.val.length <= i.val) :
    Slice.index_usize a i = Result.fail Error.arrayOutOfBounds := by
  unfold Slice.index_usize
  simp [List.getElem?_eq_none h]

/-! ## The six comparison helper functions -/

/-- Proves `CompareLexRefines`. -/
public theorem compareLexRefines : CompareLexRefines := by
  intro _ a b
  unfold multivariate.order.compare_lex multivariate.order.compare_lex_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => a.val.length - i.val)
    (inv := fun i : Usize =>
      i.val <= a.val.length /\ i.val <= b.val.length /\
      lexCmp (powersOf a) (powersOf b) =
        lexCmp ((powersOf a).drop i.val) ((powersOf b).drop i.val))
  . intro i hinv_all
    have hia : i.val <= a.val.length := hinv_all.1
    have hib : i.val <= b.val.length := hinv_all.2.1
    have hinv := hinv_all.2.2
    unfold multivariate.order.compare_lex_loop.body
    by_cases hltA : i.val < a.val.length
    . have hltA' : i < Slice.len a := by simp [UScalar.lt_equiv, hltA]
      simp only [hltA', ite_true]
      by_cases hltB : i.val < b.val.length
      . have hltB' : i < Slice.len b := by simp [UScalar.lt_equiv, hltB]
        simp only [hltB', ite_true]
        rw [slice_index_ok a i hltA, slice_index_ok b i hltB]
        simp only [bind_ok]
        set x : U32 := a.val[i.val]'hltA
        set y : U32 := b.val[i.val]'hltB
        have hda : (powersOf a).drop i.val = x.val :: (powersOf a).drop (i.val + 1) := by
          rw [list_drop_eq_cons (by simp [powersOf_length, hltA]), powersOf_getElem a i.val hltA]
        have hdb : (powersOf b).drop i.val = y.val :: (powersOf b).drop (i.val + 1) := by
          rw [list_drop_eq_cons (by simp [powersOf_length, hltB]), powersOf_getElem b i.val hltB]
        by_cases heq : x = y
        . have hne : (x != y) = false := by simp [heq]
          simp only [hne, Bool.false_eq_true, ite_false]
          have hbound : i.val + 1 <= Usize.max := by
            have := a.length_ineq
            omega
          apply WP.spec_bind (usize_add_one_spec i hbound)
          intro i' hi'
          simp only [spec_ok]
          refine And.intro (And.intro (by omega) (And.intro (by omega) ?_)) (by omega)
          rw [hinv, hda, hdb, lexCmp, heq]
          simp [hi']
        . have hne : (x != y) = true := by simp [bne, heq]
          simp only [hne, ite_true, lift, bind_ok, spec_ok]
          have hne_val : Not (x.val = y.val) := fun h => heq (UScalar.eq_of_val_eq h)
          rw [hinv, hda, hdb, lexCmp]
          cases hcmp : compare x.val y.val
          . simp [hcmp]
          . exact absurd (Nat.compare_eq_eq.mp hcmp) hne_val
          . simp [hcmp]
      . have hltB' : Not (i < Slice.len b) := by simp [UScalar.lt_equiv, hltB]
        simp only [hltB', ite_false, lift, bind_ok, spec_ok]
        have hib_eq : i.val = b.val.length := by omega
        have hda : (powersOf a).drop i.val =
            (a.val[i.val]'hltA).val :: (powersOf a).drop (i.val + 1) := by
          rw [list_drop_eq_cons (by simp [powersOf_length, hltA]), powersOf_getElem a i.val hltA]
        have hdb : (powersOf b).drop i.val = [] := by
          rw [List.drop_eq_nil_of_le (by simp [powersOf_length, hib_eq])]
        rw [hinv, hda, hdb, lexCmp]
        have hgt : b.val.length < a.val.length := by omega
        simpa [Slice.len_val] using (Nat.compare_eq_gt.mpr hgt)
    . have hltA' : Not (i < Slice.len a) := by simp [UScalar.lt_equiv, hltA]
      simp only [hltA', ite_false, lift, bind_ok, spec_ok]
      have hia_eq : i.val = a.val.length := by omega
      have hda : (powersOf a).drop i.val = [] := by
        rw [List.drop_eq_nil_of_le (by simp [powersOf_length, hia_eq])]
      by_cases hltB : i.val < b.val.length
      . have hdb : (powersOf b).drop i.val =
            (b.val[i.val]'hltB).val :: (powersOf b).drop (i.val + 1) := by
          rw [list_drop_eq_cons (by simp [powersOf_length, hltB]), powersOf_getElem b i.val hltB]
        rw [hinv, hda, hdb, lexCmp]
        have hlt : a.val.length < b.val.length := by omega
        simpa [Slice.len_val] using (Nat.compare_eq_lt.mpr hlt)
      . have hib_eq : i.val = b.val.length := by omega
        have hdb : (powersOf b).drop i.val = [] := by
          rw [List.drop_eq_nil_of_le (by simp [powersOf_length, hib_eq])]
        rw [hinv, hda, hdb, lexCmp]
        have heq : a.val.length = b.val.length := by omega
        simpa [Slice.len_val] using (Nat.compare_eq_eq.mpr heq)
  . simp

/-- Proves `CompareReverseRefines`. -/
public theorem compareReverseRefines : CompareReverseRefines := by
  intro _ a b
  unfold multivariate.order.compare_reverse multivariate.order.compare_reverse_loop
  apply loop.spec_decr_nat
    (measure := fun p : Prod Usize Usize => p.1.val)
    (inv := fun p : Prod Usize Usize =>
      p.1.val <= a.val.length /\ p.2.val <= b.val.length /\
      a.val.length - p.1.val = b.val.length - p.2.val /\
      revCmp (powersOf a) (powersOf b) =
        lexCmp ((powersOf b).take p.2.val).reverse ((powersOf a).take p.1.val).reverse)
  . intro p
    cases p with
    | mk i j =>
      intro hinv_all
      dsimp only at hinv_all
      have hia : i.val <= a.val.length := hinv_all.1
      have hjb : j.val <= b.val.length := hinv_all.2.1
      have hdiff : a.val.length - i.val = b.val.length - j.val := hinv_all.2.2.1
      have hinv := hinv_all.2.2.2
      unfold multivariate.order.compare_reverse_loop.body
      by_cases hi0 : 0 < i.val
      . have hi0' : i > 0#usize := by simp [UScalar.lt_equiv, hi0]
        simp only [hi0', ite_true]
        by_cases hj0 : 0 < j.val
        . have hj0' : j > 0#usize := by simp [UScalar.lt_equiv, hj0]
          simp only [hj0', ite_true]
          apply WP.spec_bind (usize_sub_one_spec i (by omega))
          intro i1 hi1
          apply WP.spec_bind (usize_sub_one_spec j (by omega))
          intro j1 hj1
          have hi1_lt : i1.val < a.val.length := by omega
          have hj1_lt : j1.val < b.val.length := by omega
          rw [slice_index_ok a i1 hi1_lt, slice_index_ok b j1 hj1_lt]
          simp only [bind_ok]
          set x : U32 := a.val[i1.val]'hi1_lt
          set y : U32 := b.val[j1.val]'hj1_lt
          have hta : ((powersOf a).take i.val).reverse =
              x.val :: ((powersOf a).take i1.val).reverse := by
            have hi_eq : i.val = i1.val + 1 := by omega
            rw [hi_eq, list_take_succ_eq_append (by simp [powersOf_length, hi1_lt]),
              List.reverse_append, List.reverse_singleton, List.singleton_append,
              powersOf_getElem a i1.val hi1_lt]
          have htb : ((powersOf b).take j.val).reverse =
              y.val :: ((powersOf b).take j1.val).reverse := by
            have hj_eq : j.val = j1.val + 1 := by omega
            rw [hj_eq, list_take_succ_eq_append (by simp [powersOf_length, hj1_lt]),
              List.reverse_append, List.reverse_singleton, List.singleton_append,
              powersOf_getElem b j1.val hj1_lt]
          by_cases heq : x = y
          . have hne : (x != y) = false := by simp [heq]
            simp only [hne, Bool.false_eq_true, ite_false, spec_ok]
            refine And.intro (And.intro (by omega) (And.intro (by omega)
              (And.intro (by omega) ?_))) (by omega)
            rw [hinv, hta, htb, lexCmp, heq]
            simp
          . have hne : (x != y) = true := by simp [bne, heq]
            simp only [hne, ite_true, lift, bind_ok, spec_ok]
            have hne_val : Not (y.val = x.val) := fun h => heq (UScalar.eq_of_val_eq h.symm)
            rw [hinv, hta, htb, lexCmp]
            cases hcmp : compare y.val x.val
            . simp [hcmp]
            . exact absurd (Nat.compare_eq_eq.mp hcmp) hne_val
            . simp [hcmp]
        . have hj0' : Not (j > 0#usize) := by simp [UScalar.lt_equiv, hj0]
          simp only [hj0', ite_false, lift, bind_ok, spec_ok]
          have hj_eq : j.val = 0 := by omega
          have hi1_lt : i.val - 1 < a.val.length := by omega
          have hta : ((powersOf a).take i.val).reverse =
              (a.val[i.val - 1]'hi1_lt).val :: ((powersOf a).take (i.val - 1)).reverse := by
            have hi_eq : (powersOf a).take i.val = (powersOf a).take ((i.val - 1) + 1) :=
              congrArg (fun k => (powersOf a).take k) (by omega)
            rw [hi_eq, list_take_succ_eq_append (by simp [powersOf_length, hi1_lt]),
              List.reverse_append, List.reverse_singleton, List.singleton_append,
              powersOf_getElem a (i.val - 1) hi1_lt]
          have htb : ((powersOf b).take j.val).reverse = [] := by
            simp [hj_eq]
          rw [hinv, hta, htb, lexCmp]
          have hlt : b.val.length < a.val.length := by omega
          simpa [Slice.len_val] using (Nat.compare_eq_lt.mpr hlt)
      . have hi0' : Not (i > 0#usize) := by simp [UScalar.lt_equiv, hi0]
        simp only [hi0', ite_false, lift, bind_ok, spec_ok]
        have hi_eq : i.val = 0 := by omega
        have hta : ((powersOf a).take i.val).reverse = [] := by
          simp [hi_eq]
        by_cases hj0 : 0 < j.val
        . have hj1_lt : j.val - 1 < b.val.length := by omega
          have htb : ((powersOf b).take j.val).reverse =
              (b.val[j.val - 1]'hj1_lt).val :: ((powersOf b).take (j.val - 1)).reverse := by
            have hj_eq : (powersOf b).take j.val = (powersOf b).take ((j.val - 1) + 1) :=
              congrArg (fun k => (powersOf b).take k) (by omega)
            rw [hj_eq, list_take_succ_eq_append (by simp [powersOf_length, hj1_lt]),
              List.reverse_append, List.reverse_singleton, List.singleton_append,
              powersOf_getElem b (j.val - 1) hj1_lt]
          rw [hinv, hta, htb, lexCmp]
          have hgt : a.val.length < b.val.length := by omega
          simpa [Slice.len_val] using (Nat.compare_eq_gt.mpr hgt)
        . have hj_eq : j.val = 0 := by omega
          have htb : ((powersOf b).take j.val).reverse = [] := by
            simp [hj_eq]
          rw [hinv, hta, htb, lexCmp]
          have heq : b.val.length = a.val.length := by omega
          simpa [Slice.len_val] using (Nat.compare_eq_eq.mpr heq)
  . refine And.intro (by simp) (And.intro (by simp) (And.intro (by simp) ?_))
    simp [revCmp, List.take_of_length_le, powersOf_length]

/-- Proves `CompareReverseRangeRefines`. -/
public theorem compareReverseRangeRefines : CompareReverseRangeRefines := by
  intro _ a b start stop
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hle
    unfold multivariate.order.compare_reverse_range multivariate.order.compare_reverse_range_loop
    unfold loop
    unfold multivariate.order.compare_reverse_range_loop.body
    have hng : Not (stop > start) := by simp [UScalar.lt_equiv]; omega
    simp [hng]
  . intro hle ha hb
    unfold multivariate.order.compare_reverse_range multivariate.order.compare_reverse_range_loop
    apply loop.spec_decr_nat
      (measure := fun i : Usize => i.val - start.val)
      (inv := fun i : Usize =>
        start.val <= i.val /\ i.val <= stop.val /\
        revCmp (sliceRange a start.val stop.val) (sliceRange b start.val stop.val) =
          revCmp (sliceRange a start.val i.val) (sliceRange b start.val i.val))
    . intro i hinv_all
      have hsi : start.val <= i.val := hinv_all.1
      have his : i.val <= stop.val := hinv_all.2.1
      have hinv := hinv_all.2.2
      unfold multivariate.order.compare_reverse_range_loop.body
      by_cases hgt : start.val < i.val
      . have hgt' : i > start := by simp [UScalar.lt_equiv, hgt]
        simp only [hgt', ite_true]
        apply WP.spec_bind (usize_sub_one_spec i (by omega))
        intro i1 hi1
        have hi1_a : i1.val < a.val.length := by omega
        have hi1_b : i1.val < b.val.length := by omega
        rw [slice_index_ok a i1 hi1_a, slice_index_ok b i1 hi1_b]
        simp only [bind_ok]
        set x : U32 := a.val[i1.val]'hi1_a
        set y : U32 := b.val[i1.val]'hi1_b
        have hra : (sliceRange a start.val i.val).reverse =
            x.val :: (sliceRange a start.val i1.val).reverse := by
          have hi_eq : i.val = i1.val + 1 := by omega
          rw [hi_eq, sliceRange_snoc a (by omega) hi1_a, List.reverse_append,
            List.reverse_singleton, List.singleton_append]
        have hrb : (sliceRange b start.val i.val).reverse =
            y.val :: (sliceRange b start.val i1.val).reverse := by
          have hi_eq : i.val = i1.val + 1 := by omega
          rw [hi_eq, sliceRange_snoc b (by omega) hi1_b, List.reverse_append,
            List.reverse_singleton, List.singleton_append]
        by_cases heq : x = y
        . have hne : (x != y) = false := by simp [heq]
          simp only [hne, Bool.false_eq_true, ite_false, spec_ok]
          refine And.intro (And.intro (by omega) (And.intro (by omega) ?_)) (by omega)
          rw [hinv, revCmp, hra, hrb, lexCmp, heq]
          simp [revCmp]
        . have hne : (x != y) = true := by simp [bne, heq]
          simp only [hne, ite_true, lift, bind_ok, spec_ok]
          have hne_val : Not (y.val = x.val) := fun h => heq (UScalar.eq_of_val_eq h.symm)
          rw [hinv, revCmp, hra, hrb, lexCmp]
          cases hcmp : compare y.val x.val
          . simp [hcmp]
          . exact absurd (Nat.compare_eq_eq.mp hcmp) hne_val
          . simp [hcmp]
      . have hgt' : Not (i > start) := by simp [UScalar.lt_equiv, hgt]
        simp only [hgt', ite_false, spec_ok]
        have his_eq : i.val = start.val := by omega
        rw [hinv, his_eq, sliceRange_empty a (Nat.le_refl _),
          sliceRange_empty b (Nat.le_refl _)]
        rfl
    . exact And.intro hle (And.intro (Nat.le_refl _) rfl)
  . intro hlt hoob
    unfold multivariate.order.compare_reverse_range multivariate.order.compare_reverse_range_loop
    unfold loop
    unfold multivariate.order.compare_reverse_range_loop.body
    have hgt' : stop > start := by simp [UScalar.lt_equiv, hlt]
    simp only [hgt', ite_true]
    cases result_eq_ok_of_spec (usize_sub_one_spec stop (by omega)) with
    | intro i1 hi1_all =>
      have hi1_eq := hi1_all.1
      have hi1_val := hi1_all.2
      rw [hi1_eq]
      simp only [bind_ok]
      rcases hoob with ha | hb
      . rw [slice_index_fail_of_ge a i1 (by omega)]
        simp
      . by_cases ha : a.val.length <= i1.val
        . rw [slice_index_fail_of_ge a i1 ha]
          simp
        . have ha_lt : i1.val < a.val.length := by omega
          rw [slice_index_ok a i1 ha_lt]
          simp only [bind_ok]
          rw [slice_index_fail_of_ge b i1 (by omega)]
          simp

private theorem partial_degree_loop_step (a : Slice U32) (stop : Usize)
    (total : U64) (i : Usize) :
    multivariate.order.partial_degree_loop a stop total i =
      Aeneas.Std.bind (multivariate.order.partial_degree_loop.body a stop total i)
        (fun r => match r with
          | ControlFlow.cont p => multivariate.order.partial_degree_loop a stop p.1 p.2
          | ControlFlow.done v => ok v) := by
  conv_lhs => unfold multivariate.order.partial_degree_loop; unfold loop
  congr 1
  funext r
  cases r with
  | cont p =>
    cases p
    rfl
  | done _ => rfl

private theorem partial_degree_loop_overflow (a : Slice U32) (stop : Usize)
    (hstop : stop.val <= a.val.length) :
    forall (d : Nat) (total : U64) (i : Usize),
      stop.val - i.val = d ->
      i.val <= stop.val ->
      U64.max < total.val + (sliceRange a i.val stop.val).sum ->
      multivariate.order.partial_degree_loop a stop total i =
        Result.fail Error.integerOverflow := by
  intro d
  induction d with
  | zero =>
    intro total i hd hi hover
    rw [sliceRange_empty a (by omega)] at hover
    have htb := u64_val_le_max total
    simp at hover
    omega
  | succ d ih =>
    intro total i hd hi hover
    have hlt : i.val < stop.val := by omega
    have hlt_a : i.val < a.val.length := by omega
    rw [partial_degree_loop_step]
    unfold multivariate.order.partial_degree_loop.body
    have hlt' : i < stop := by simp [UScalar.lt_equiv, hlt]
    simp only [hlt', ite_true]
    rw [slice_index_ok a i hlt_a]
    simp only [bind_ok, lift]
    set x : U32 := a.val[i.val]'hlt_a
    set x64 : U64 := UScalar.cast .U64 x
    have hx64_val : x64.val = (a.val[i.val]'hlt_a).val := u64_cast_val x
    by_cases hsum : U64.max < total.val + x64.val
    . rw [u64_add_fail_of_gt total x64 hsum]
      simp
    . have hsum_le : total.val + x64.val <= U64.max := by omega
      cases result_eq_ok_of_spec (u64_add_spec_of_le total x64 hsum_le) with
      | intro total1 htotal1_all =>
        rw [htotal1_all.1]
        simp only [bind_ok]
        have hi_bound : i.val + 1 <= Usize.max := by
          have := a.length_ineq
          omega
        cases result_eq_ok_of_spec (usize_add_one_spec i hi_bound) with
        | intro i3 hi3_all =>
          rw [hi3_all.1]
          simp only [bind_ok]
          have hcons := sliceRange_cons a hlt hlt_a
          rw [hcons, List.sum_cons] at hover
          exact ih total1 i3 (by have := hi3_all.2; omega) (by have := hi3_all.2; omega) (by
            rw [hi3_all.2, htotal1_all.2, hx64_val]
            omega)

private theorem partial_degree_loop_oob (a : Slice U32) (stop : Usize)
    (hoob : a.val.length < stop.val) :
    forall (d : Nat) (total : U64) (i : Usize),
      stop.val - i.val = d ->
      i.val < stop.val ->
      exists e, multivariate.order.partial_degree_loop a stop total i = Result.fail e := by
  intro d
  induction d with
  | zero =>
    intro total i hd hlt
    omega
  | succ d ih =>
    intro total i hd hlt
    rw [partial_degree_loop_step]
    unfold multivariate.order.partial_degree_loop.body
    have hlt' : i < stop := by simp [UScalar.lt_equiv, hlt]
    simp only [hlt', ite_true]
    by_cases hge : a.val.length <= i.val
    . rw [slice_index_fail_of_ge a i hge]
      exact Exists.intro Error.arrayOutOfBounds (by simp)
    . have hlt_a : i.val < a.val.length := by omega
      rw [slice_index_ok a i hlt_a]
      simp only [bind_ok, lift]
      set x : U32 := a.val[i.val]'hlt_a
      set x64 : U64 := UScalar.cast .U64 x
      by_cases hsum : U64.max < total.val + x64.val
      . rw [u64_add_fail_of_gt total x64 hsum]
        exact Exists.intro Error.integerOverflow (by simp)
      . have hsum_le : total.val + x64.val <= U64.max := by omega
        cases result_eq_ok_of_spec (u64_add_spec_of_le total x64 hsum_le) with
        | intro total1 htotal1_all =>
          rw [htotal1_all.1]
          simp only [bind_ok]
          have hi_bound : i.val + 1 <= Usize.max := by
            have hsb := stop.hBounds
            simp only [UScalarTy.numBits] at hsb
            simp only [Usize.max, Usize.numBits, UScalarTy.numBits]
            omega
          cases result_eq_ok_of_spec (usize_add_one_spec i hi_bound) with
          | intro i3 hi3_all =>
            rw [hi3_all.1]
            simp only [bind_ok]
            exact ih total1 i3 (by have := hi3_all.2; omega) (by have := hi3_all.2; omega)

/-- Proves `PartialDegreeRefines`. -/
public theorem partialDegreeRefines : PartialDegreeRefines := by
  intro _ a start stop
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro hle
    unfold multivariate.order.partial_degree multivariate.order.partial_degree_loop
    unfold loop
    unfold multivariate.order.partial_degree_loop.body
    have hnlt : Not (start < stop) := by simp [UScalar.lt_equiv]; omega
    simp [hnlt]
  . intro hle ha hsum
    unfold multivariate.order.partial_degree multivariate.order.partial_degree_loop
    apply loop.spec_decr_nat
      (measure := fun p : Prod U64 Usize => stop.val - p.2.val)
      (inv := fun p : Prod U64 Usize =>
        start.val <= p.2.val /\ p.2.val <= stop.val /\
        p.1.val = (sliceRange a start.val p.2.val).sum)
    . intro p
      cases p with
      | mk total i =>
        intro hinv_all
        dsimp only at hinv_all
        have hsi : start.val <= i.val := hinv_all.1
        have his : i.val <= stop.val := hinv_all.2.1
        have htot : total.val = (sliceRange a start.val i.val).sum := hinv_all.2.2
        unfold multivariate.order.partial_degree_loop.body
        by_cases hlt : i.val < stop.val
        . have hlt' : i < stop := by simp [UScalar.lt_equiv, hlt]
          simp only [hlt', ite_true]
          have hlt_a : i.val < a.val.length := by omega
          rw [slice_index_ok a i hlt_a]
          simp only [bind_ok, lift]
          set x : U32 := a.val[i.val]'hlt_a
          set x64 : U64 := UScalar.cast .U64 x
          have hx64_val : x64.val = (a.val[i.val]'hlt_a).val := u64_cast_val x
          have hpart_le : total.val + x64.val <= U64.max := by
            have hsnoc := sliceRange_snoc a hsi hlt_a
            have hsp := sliceRange_split a (start := start.val) (mid := i.val + 1) (stop := stop.val)
              (by omega) (by omega)
            have hsum_eq : (sliceRange a start.val stop.val).sum =
                (sliceRange a start.val i.val).sum + (a.val[i.val]'hlt_a).val +
                  (sliceRange a (i.val + 1) stop.val).sum := by
              rw [hsp, hsnoc, List.sum_append, List.sum_append, List.sum_singleton]
            rw [htot, hx64_val]
            omega
          apply WP.spec_bind (u64_add_spec_of_le total x64 hpart_le)
          intro total1 htotal1
          have hi_bound : i.val + 1 <= Usize.max := by
            have := a.length_ineq
            omega
          apply WP.spec_bind (usize_add_one_spec i hi_bound)
          intro i3 hi3
          simp only [spec_ok]
          refine And.intro (And.intro (by omega) (And.intro (by omega) ?_)) (by omega)
          rw [hi3, sliceRange_snoc a hsi hlt_a, List.sum_append, List.sum_singleton,
            htotal1, htot, hx64_val]
        . have hlt' : Not (i < stop) := by simp [UScalar.lt_equiv, hlt]
          simp only [hlt', ite_false, spec_ok]
          have heq : i.val = stop.val := by omega
          rw [htot, heq]
    . refine And.intro (Nat.le_refl _) (And.intro hle ?_)
      simp [sliceRange_empty a (Nat.le_refl _)]
  . intro hle ha hover
    unfold multivariate.order.partial_degree
    exact partial_degree_loop_overflow a stop ha (stop.val - start.val) 0#u64 start rfl hle (by
      simpa using hover)
  . intro hlt hoob
    unfold multivariate.order.partial_degree
    exact partial_degree_loop_oob a stop hoob (stop.val - start.val) 0#u64 start rfl hlt

/-- Proves `CompareGradedReverseRefines`. -/
public theorem compareGradedReverseRefines : CompareGradedReverseRefines := by
  intro hu a b start stop
  have hpd_a := partialDegreeRefines hu a start stop
  have hpd_b := partialDegreeRefines hu b start stop
  have hcrr := compareReverseRangeRefines hu a b start stop
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hle
    unfold multivariate.order.compare_graded_reverse
    apply WP.spec_bind (hpd_a.1 hle)
    intro da hda
    apply WP.spec_bind (hpd_b.1 hle)
    intro db hdb
    simp only [lift, bind_ok]
    have hcmp : core.cmp.impls.OrdU64.cmp da db = .eq := by
      simp [hda, hdb]
    rw [hcmp]
    exact hcrr.1 hle
  . intro hle ha hb hsa hsb
    unfold multivariate.order.compare_graded_reverse
    apply WP.spec_bind (hpd_a.2.1 hle ha hsa)
    intro da hda
    apply WP.spec_bind (hpd_b.2.1 hle hb hsb)
    intro db hdb
    simp only [lift, bind_ok]
    have hcmp : core.cmp.impls.OrdU64.cmp da db =
        compare (sliceRange a start.val stop.val).sum (sliceRange b start.val stop.val).sum := by
      simp [hda, hdb]
    rw [hcmp]
    unfold grevCmp
    cases compare (sliceRange a start.val stop.val).sum (sliceRange b start.val stop.val).sum
    . simp
    . simp only [Ordering.eq_then]
      exact hcrr.2.1 hle ha hb
    . simp
  . intro hlt hbad
    unfold multivariate.order.compare_graded_reverse
    by_cases ha : a.val.length < stop.val
    . cases hpd_a.2.2.2 hlt ha with
      | intro e he =>
        rw [he]
        exact Exists.intro e (by simp)
    . have ha_le : stop.val <= a.val.length := by omega
      by_cases hsa : U64.max < (sliceRange a start.val stop.val).sum
      . rw [hpd_a.2.2.1 (by omega) ha_le hsa]
        exact Exists.intro Error.integerOverflow (by simp)
      . have hsa_le : (sliceRange a start.val stop.val).sum <= U64.max := by omega
        cases result_eq_ok_of_spec (hpd_a.2.1 (by omega) ha_le hsa_le) with
        | intro da hra_all =>
          rw [hra_all.1]
          simp only [bind_ok]
          by_cases hb : b.val.length < stop.val
          . cases hpd_b.2.2.2 hlt hb with
            | intro e he =>
              rw [he]
              exact Exists.intro e (by simp)
          . have hb_le : stop.val <= b.val.length := by omega
            have hsb : U64.max < (sliceRange b start.val stop.val).sum := by
              rcases hbad with h1 | h2 | h3 | h4
              . exact absurd h1 ha
              . exact absurd h2 hb
              . exact absurd h3 hsa
              . exact h4
            rw [hpd_b.2.2.1 (by omega) hb_le hsb]
            exact Exists.intro Error.integerOverflow (by simp)

/-- Proves `CompareBlocksRefines`. -/
public theorem compareBlocksRefines : CompareBlocksRefines := by
  intro hu a b first
  refine And.intro ?_ ?_
  . intro hfit
    unfold multivariate.order.compare_blocks
    simp only [lift, bind_ok, core.cmp.impls.OrdUsize.cmp, Slice.len_val]
    unfold blockCmp
    simp only [powersOf_length]
    cases hlen : compare a.val.length b.val.length
    . simp
    . simp only [Ordering.eq_then]
      have heq_len : a.val.length = b.val.length := Nat.compare_eq_eq.mp hlen
      have hfit' := hfit heq_len
      have hsa1 := hfit'.1
      have hsb1 := hfit'.2.1
      have hfit2 := hfit'.2.2
      have hsplit_cases : exists split : Usize,
          (if first < Slice.len a then ok first else ok (Slice.len a)) = ok split /\
          split.val = min first.val a.val.length := by
        by_cases hlt : first.val < a.val.length
        . have hlt' : first < Slice.len a := by simp [UScalar.lt_equiv, hlt]
          exact Exists.intro first (And.intro (by simp [hlt'])
            (by rw [Nat.min_eq_left (by omega)]))
        . have hlt' : Not (first < Slice.len a) := by simp [UScalar.lt_equiv, hlt]
          exact Exists.intro (Slice.len a) (And.intro (by simp [hlt'])
            (by rw [Slice.len_val, Nat.min_eq_right (by omega)]))
      cases hsplit_cases with
      | intro split hsplit_all =>
        have hsplit_eq := hsplit_all.1
        have hsplit_val := hsplit_all.2
        rw [hsplit_eq]
        simp only [bind_ok]
        have hsr_a1 : sliceRange a 0 split.val = (powersOf a).take first.val := by
          rw [hsplit_val, sliceRange_zero_take]
        have hsr_b1 : sliceRange b 0 split.val = (powersOf b).take first.val := by
          rw [hsplit_val, heq_len, sliceRange_zero_take]
        have hsr_a2 : sliceRange a split.val a.val.length = (powersOf a).drop first.val := by
          rw [hsplit_val, sliceRange_split_end]
        have hsr_b2 : sliceRange b split.val a.val.length = (powersOf b).drop first.val := by
          rw [hsplit_val, heq_len, sliceRange_split_end]
        have hcgr1 := (compareGradedReverseRefines hu a b 0#usize split).2.1
          (by simp) (by omega) (by omega)
          (by simpa [hsr_a1] using hsa1) (by simpa [hsr_b1] using hsb1)
        apply WP.spec_bind hcgr1
        intro r1 hr1
        simp only [UScalar.ofNatCore_val_eq, hsr_a1, hsr_b1] at hr1
        rw [hr1]
        cases hr1_eq : grevCmp ((powersOf a).take first.val) ((powersOf b).take first.val)
        . simp
        . simp only [Ordering.eq_then]
          have hfit2' := hfit2 hr1_eq
          have hcgr2 := (compareGradedReverseRefines hu a b split (Slice.len a)).2.1
            (by simp; omega) (by simp) (by simp [heq_len])
            (by simpa [Slice.len_val, hsr_a2] using hfit2'.1)
            (by simpa [Slice.len_val, hsr_b2] using hfit2'.2)
          apply WP.spec_mono hcgr2
          intro r2 hr2
          simpa [Slice.len_val, hsr_a2, hsr_b2] using hr2
        . simp
    . simp
  . intro hnfit
    have heq_len : a.val.length = b.val.length := by
      by_contra hne
      exact hnfit (fun h => absurd h hne)
    unfold multivariate.order.compare_blocks
    simp only [lift, bind_ok, core.cmp.impls.OrdUsize.cmp, Slice.len_val]
    have hcmp : compare a.val.length b.val.length = .eq := Nat.compare_eq_eq.mpr heq_len
    rw [hcmp]
    have hsplit_cases : exists split : Usize,
        (if first < Slice.len a then ok first else ok (Slice.len a)) = ok split /\
        split.val = min first.val a.val.length := by
      by_cases hlt : first.val < a.val.length
      . have hlt' : first < Slice.len a := by simp [UScalar.lt_equiv, hlt]
        exact Exists.intro first (And.intro (by simp [hlt'])
          (by rw [Nat.min_eq_left (by omega)]))
      . have hlt' : Not (first < Slice.len a) := by simp [UScalar.lt_equiv, hlt]
        exact Exists.intro (Slice.len a) (And.intro (by simp [hlt'])
          (by rw [Slice.len_val, Nat.min_eq_right (by omega)]))
    cases hsplit_cases with
    | intro split hsplit_all =>
      have hsplit_eq := hsplit_all.1
      have hsplit_val := hsplit_all.2
      rw [hsplit_eq]
      simp only [bind_ok]
      have hsr_a1 : sliceRange a 0 split.val = (powersOf a).take first.val := by
        rw [hsplit_val, sliceRange_zero_take]
      have hsr_b1 : sliceRange b 0 split.val = (powersOf b).take first.val := by
        rw [hsplit_val, heq_len, sliceRange_zero_take]
      have hsr_a2 : sliceRange a split.val a.val.length = (powersOf a).drop first.val := by
        rw [hsplit_val, sliceRange_split_end]
      have hsr_b2 : sliceRange b split.val a.val.length = (powersOf b).drop first.val := by
        rw [hsplit_val, heq_len, sliceRange_split_end]
      by_cases hsa1 : U64.max < ((powersOf a).take first.val).sum
      . have hpos : 0 < split.val := by
          by_contra h0
          have hs0 : split.val = 0 := by omega
          rw [<- hsr_a1, hs0, sliceRange_empty a (Nat.le_refl 0)] at hsa1
          simp at hsa1
        cases (compareGradedReverseRefines hu a b 0#usize split).2.2
          (by simpa using hpos) (Or.inr (Or.inr (Or.inl (by simpa [hsr_a1] using hsa1)))) with
        | intro e he =>
          rw [he]
          exact Exists.intro e (by simp)
      . by_cases hsb1 : U64.max < ((powersOf b).take first.val).sum
        . have hpos : 0 < split.val := by
            by_contra h0
            have hs0 : split.val = 0 := by omega
            rw [<- hsr_b1, hs0, sliceRange_empty b (Nat.le_refl 0)] at hsb1
            simp at hsb1
          cases (compareGradedReverseRefines hu a b 0#usize split).2.2
            (by simpa using hpos) (Or.inr (Or.inr (Or.inr (by simpa [hsr_b1] using hsb1)))) with
          | intro e he =>
            rw [he]
            exact Exists.intro e (by simp)
        . have hsa1_le : ((powersOf a).take first.val).sum <= U64.max := by omega
          have hsb1_le : ((powersOf b).take first.val).sum <= U64.max := by omega
          have hgrev_eq : grevCmp ((powersOf a).take first.val) ((powersOf b).take first.val) = .eq := by
            by_contra hne
            exact hnfit (fun _ => And.intro hsa1_le (And.intro hsb1_le (fun h => absurd h hne)))
          have hbad2 : U64.max < ((powersOf a).drop first.val).sum \/
              U64.max < ((powersOf b).drop first.val).sum := by
            by_contra hok2
            push Not at hok2
            exact hnfit (fun _ => And.intro hsa1_le (And.intro hsb1_le (fun _ => hok2)))
          have hcgr1 := (compareGradedReverseRefines hu a b 0#usize split).2.1
            (by simp) (by omega) (by omega)
            (by simpa [hsr_a1] using hsa1_le) (by simpa [hsr_b1] using hsb1_le)
          cases result_eq_ok_of_spec hcgr1 with
          | intro r1 hr1_all =>
            have hr1_eq := hr1_all.1
            have hr1_val := hr1_all.2
            rw [hr1_eq]
            simp only [UScalar.ofNatCore_val_eq, hsr_a1, hsr_b1, hgrev_eq] at hr1_val
            subst hr1_val
            simp only [bind_ok]
            have hpos2 : split.val < a.val.length := by
              by_contra hle2
              have hge2 : a.val.length <= split.val := by omega
              have ha0 : sliceRange a split.val a.val.length = [] := sliceRange_empty a hge2
              have hb0 : sliceRange b split.val a.val.length = [] := sliceRange_empty b hge2
              rw [<- hsr_a2, ha0, <- hsr_b2, hb0] at hbad2
              simp at hbad2
            have hbad2' : a.val.length < (Slice.len a).val \/
                b.val.length < (Slice.len a).val \/
                U64.max < (sliceRange a split.val (Slice.len a).val).sum \/
                U64.max < (sliceRange b split.val (Slice.len a).val).sum := by
              rcases hbad2 with h1 | h2
              . exact Or.inr (Or.inr (Or.inl (by simpa [Slice.len_val, hsr_a2] using h1)))
              . exact Or.inr (Or.inr (Or.inr (by simpa [Slice.len_val, hsr_b2] using h2)))
            exact (compareGradedReverseRefines hu a b split (Slice.len a)).2.2
              (by simpa [Slice.len_val] using hpos2) hbad2'

/-! ## Public entry points and end-to-end specification refinement -/

private theorem powersOf_sum_le_mul (l : List U32) :
    (l.map fun x : U32 => x.val).sum <= l.length * U32.max := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := u32_val_le_max x
    omega

private theorem powersOf_sum_le_u64_of_len (a : Slice U32) (h : a.val.length <= 2 ^ 32) :
    (powersOf a).sum <= U64.max := by
  have h1 := powersOf_sum_le_mul a.val
  have h2 : a.val.length * U32.max <= 2 ^ 32 * U32.max := Nat.mul_le_mul_right U32.max h
  have h3 : 2 ^ 32 * U32.max <= U64.max := by
    rw [U32.max_eq, U64.max_eq]
    omega
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

private theorem compareExponentsFits_of_len {n : Nat}
    (o : multivariate.order.MonomialOrder) (a b : Slice U32)
    (ha : a.val.length = n) (hb : b.val.length = n) (hn : n <= 2 ^ 32) :
    CompareExponentsFits o a b := by
  have hsa : (powersOf a).sum <= U64.max := powersOf_sum_le_u64_of_len a (by omega)
  have hsb : (powersOf b).sum <= U64.max := powersOf_sum_le_u64_of_len b (by omega)
  cases o with
  | Lex => trivial
  | GradedLex => exact And.intro hsa hsb
  | GradedReverseLex => exact And.intro hsa hsb
  | Block first =>
    intro _
    exact And.intro (Nat.le_trans (list_sum_take_le _ _) hsa)
      (And.intro (Nat.le_trans (list_sum_take_le _ _) hsb)
        (fun _ => And.intro (Nat.le_trans (list_sum_drop_le _ _) hsa)
          (Nat.le_trans (list_sum_drop_le _ _) hsb)))

private theorem tagOf_eq_tagOfOrderKind {n : Nat}
    (o : multivariate.order.MonomialOrder) (ho : OrderValid n o) :
    tagOf o = tagOfOrderKind (orderKindOf o ho) := by
  cases o <;> rfl

private theorem list_ofFn_listExponents {n : Nat} (l : List Nat) (h : l.length = n) :
    List.ofFn (listExponents l h) = l := by
  apply List.ext_getElem
  . simp [h]
  . intro i h1 h2
    simp [listExponents]

private theorem tagOf_inj {a b : multivariate.order.MonomialOrder}
    (h : tagOf a = tagOf b) : a = b := by
  cases a <;> cases b <;> simp [tagOf] at h
  all_goals try rfl
  exact congrArg multivariate.order.MonomialOrder.Block (UScalar.eq_of_val_eq h)

/-- Proves `CompareExponentsRefines`. -/
public theorem compareExponentsRefines : CompareExponentsRefines := by
  intro hu
  have hpart1 : forall (o : multivariate.order.MonomialOrder) (a b : Slice U32),
      (CompareExponentsFits o a b ->
        spec (multivariate.order.MonomialOrder.compare_exponents o a b) fun r =>
          r = orderCmp (tagOf o) (powersOf a) (powersOf b)) /\
      (Not (CompareExponentsFits o a b) ->
        exists e, multivariate.order.MonomialOrder.compare_exponents o a b = Result.fail e) := by
    intro o a b
    cases o with
    | Lex =>
      refine And.intro (fun _ => ?_) (fun h => absurd trivial h)
      unfold multivariate.order.MonomialOrder.compare_exponents
      simpa [tagOf, orderCmp] using compareLexRefines hu a b
    | GradedLex =>
      refine And.intro ?_ ?_
      . intro hfit
        unfold multivariate.order.MonomialOrder.compare_exponents
        have hpd_a := (partialDegreeRefines hu a 0#usize (Slice.len a)).2.1
          (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hfit.1)
        have hpd_b := (partialDegreeRefines hu b 0#usize (Slice.len b)).2.1
          (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hfit.2)
        apply WP.spec_bind hpd_a
        intro da hda
        apply WP.spec_bind hpd_b
        intro db hdb
        simp only [UScalar.ofNatCore_val_eq, Slice.len_val, sliceRange_full] at hda hdb
        simp only [lift, bind_ok]
        have hcmp : core.cmp.impls.OrdU64.cmp da db =
            compare (powersOf a).sum (powersOf b).sum := by
          simp [hda, hdb]
        rw [hcmp]
        simp only [tagOf, orderCmp]
        cases compare (powersOf a).sum (powersOf b).sum
        . simp
        . simp only [Ordering.eq_then]
          exact compareLexRefines hu a b
        . simp
      . intro hnfit
        unfold multivariate.order.MonomialOrder.compare_exponents
        dsimp only
        by_cases hsa : U64.max < (powersOf a).sum
        . rw [(partialDegreeRefines hu a 0#usize (Slice.len a)).2.2.1
            (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hsa)]
          exact Exists.intro Error.integerOverflow (by simp)
        . have hsa_le : (powersOf a).sum <= U64.max := by omega
          have hsb : U64.max < (powersOf b).sum := by
            by_contra hle
            exact hnfit (And.intro hsa_le (by omega))
          have hpd_a := (partialDegreeRefines hu a 0#usize (Slice.len a)).2.1
            (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hsa_le)
          cases result_eq_ok_of_spec hpd_a with
          | intro da hra_all =>
            rw [hra_all.1]
            simp only [bind_ok]
            rw [(partialDegreeRefines hu b 0#usize (Slice.len b)).2.2.1
              (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hsb)]
            exact Exists.intro Error.integerOverflow (by simp)
    | GradedReverseLex =>
      refine And.intro ?_ ?_
      . intro hfit
        unfold multivariate.order.MonomialOrder.compare_exponents
        have hpd_a := (partialDegreeRefines hu a 0#usize (Slice.len a)).2.1
          (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hfit.1)
        have hpd_b := (partialDegreeRefines hu b 0#usize (Slice.len b)).2.1
          (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hfit.2)
        apply WP.spec_bind hpd_a
        intro da hda
        apply WP.spec_bind hpd_b
        intro db hdb
        simp only [UScalar.ofNatCore_val_eq, Slice.len_val, sliceRange_full] at hda hdb
        simp only [lift, bind_ok]
        have hcmp : core.cmp.impls.OrdU64.cmp da db =
            compare (powersOf a).sum (powersOf b).sum := by
          simp [hda, hdb]
        rw [hcmp]
        simp only [tagOf, orderCmp, grevCmp]
        cases compare (powersOf a).sum (powersOf b).sum
        . simp
        . simp only [Ordering.eq_then]
          exact compareReverseRefines hu a b
        . simp
      . intro hnfit
        unfold multivariate.order.MonomialOrder.compare_exponents
        dsimp only
        by_cases hsa : U64.max < (powersOf a).sum
        . rw [(partialDegreeRefines hu a 0#usize (Slice.len a)).2.2.1
            (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hsa)]
          exact Exists.intro Error.integerOverflow (by simp)
        . have hsa_le : (powersOf a).sum <= U64.max := by omega
          have hsb : U64.max < (powersOf b).sum := by
            by_contra hle
            exact hnfit (And.intro hsa_le (by omega))
          have hpd_a := (partialDegreeRefines hu a 0#usize (Slice.len a)).2.1
            (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hsa_le)
          cases result_eq_ok_of_spec hpd_a with
          | intro da hra_all =>
            rw [hra_all.1]
            simp only [bind_ok]
            rw [(partialDegreeRefines hu b 0#usize (Slice.len b)).2.2.1
              (by simp) (by simp) (by simpa [Slice.len_val, sliceRange_full] using hsb)]
            exact Exists.intro Error.integerOverflow (by simp)
    | Block first =>
      unfold multivariate.order.MonomialOrder.compare_exponents
      simpa [CompareExponentsFits, tagOf, orderCmp] using compareBlocksRefines hu a b first
  refine And.intro hpart1 ?_
  intro n o ho a b ha hb hcond
  have hfit : CompareExponentsFits o a b := by
    rcases hcond with hn | hfit
    . exact compareExponentsFits_of_len o a b ha hb hn
    . exact hfit
  apply WP.spec_mono ((hpart1 o a b).1 hfit)
  intro r hr
  have hspec := orderCmpRefinesSpec n (orderKindOf o ho) (sliceExponents a ha) (sliceExponents b hb)
  have hpa : List.ofFn (sliceExponents a ha) = powersOf a :=
    list_ofFn_listExponents (powersOf a) (by simp [powersOf, ha])
  have hpb : List.ofFn (sliceExponents b hb) = powersOf b :=
    list_ofFn_listExponents (powersOf b) (by simp [powersOf, hb])
  have htag : tagOf o = tagOfOrderKind (orderKindOf o ho) := tagOf_eq_tagOfOrderKind o ho
  rw [hpa, hpb, <- htag] at hspec
  rw [hr]
  exact And.intro hspec.1 (And.intro hspec.2.2.1 (And.intro hspec.2.2.2.1 hspec.2.2.2.2))

private theorem monomialCmpFits_of_valid (a b : multivariate.order.Monomial)
    (hva : MonomialValid a) (hvb : MonomialValid b) :
    MonomialCmpFits a b := by
  have hsa : (powersOf (alloc.vec.Vec.deref a.powers)).sum <= U64.max := by
    have h1 : (vecPowersOf a.powers).sum = a.degree.val := hva.symm
    have h2 : a.degree.val <= U32.max := u32_val_le_max a.degree
    have h3 : U32.max <= U64.max := by
      rw [U32.max_eq, U64.max_eq]
      omega
    change (vecPowersOf a.powers).sum <= U64.max
    omega
  have hsb : (powersOf (alloc.vec.Vec.deref b.powers)).sum <= U64.max := by
    have h1 : (vecPowersOf b.powers).sum = b.degree.val := hvb.symm
    have h2 : b.degree.val <= U32.max := u32_val_le_max b.degree
    have h3 : U32.max <= U64.max := by
      rw [U32.max_eq, U64.max_eq]
      omega
    change (vecPowersOf b.powers).sum <= U64.max
    omega
  unfold MonomialCmpFits
  cases a.order <;> cases b.order <;> try trivial
  intro _ _
  exact And.intro (Nat.le_trans (list_sum_take_le _ _) hsa)
    (And.intro (Nat.le_trans (list_sum_take_le _ _) hsb)
      (fun _ => And.intro (Nat.le_trans (list_sum_drop_le _ _) hsa)
        (Nat.le_trans (list_sum_drop_le _ _) hsb)))

/-- Proves `MonomialOrdCmpRefines`. -/
public theorem monomialOrdCmpRefines : MonomialOrdCmpRefines := by
  intro hu
  have hpart1 : forall a b : multivariate.order.Monomial,
      (MonomialCmpFits a b ->
        spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp a b) fun r =>
          r = keyCmp (keyOf a) (keyOf b)) /\
      (Not (MonomialCmpFits a b) ->
        exists e, multivariate.order.Monomial.Insts.CoreCmpOrd.cmp a b = Result.fail e) := by
    intro a b
    refine And.intro ?_ ?_
    . intro hfit
      unfold multivariate.order.Monomial.Insts.CoreCmpOrd.cmp
      apply WP.spec_bind (monomialOrderOrdCmp hu a.order b.order)
      intro r_ord hr_ord
      rw [hr_ord]
      unfold keyCmp
      simp only [keyOf]
      cases htag : tagCmp (tagOf a.order) (tagOf b.order)
      . simp
      . simp only [Ordering.eq_then]
        have hord_eq : a.order = b.order := tagOf_inj ((tagCmp_eq_iff _ _).mp htag)
        cases ha_ord : a.order with
        | Lex =>
          simpa [tagOf, sameTag, vecPowersOf] using
            compareLexRefines hu (alloc.vec.Vec.deref a.powers) (alloc.vec.Vec.deref b.powers)
        | GradedLex =>
          simp only [lift, bind_ok, tagOf, sameTag, core.cmp.impls.OrdU32.cmp]
          cases compare a.degree.val b.degree.val
          . simp
          . simp only [Ordering.eq_then]
            simpa [vecPowersOf] using
              compareLexRefines hu (alloc.vec.Vec.deref a.powers) (alloc.vec.Vec.deref b.powers)
          . simp
        | GradedReverseLex =>
          simp only [lift, bind_ok, tagOf, sameTag, core.cmp.impls.OrdU32.cmp]
          cases compare a.degree.val b.degree.val
          . simp
          . simp only [Ordering.eq_then]
            simpa [vecPowersOf] using
              compareReverseRefines hu (alloc.vec.Vec.deref a.powers) (alloc.vec.Vec.deref b.powers)
          . simp
        | Block first =>
          have hb_ord : b.order = .Block first := by rw [<- hord_eq, ha_ord]
          have hbfit : BlockSumsFit (alloc.vec.Vec.deref a.powers)
              (alloc.vec.Vec.deref b.powers) first.val := by
            unfold MonomialCmpFits at hfit
            rw [ha_ord, hb_ord] at hfit
            exact hfit rfl
          simpa [tagOf, sameTag, vecPowersOf] using
            (compareBlocksRefines hu (alloc.vec.Vec.deref a.powers)
              (alloc.vec.Vec.deref b.powers) first).1 hbfit
      . simp
    . intro hnfit
      unfold multivariate.order.Monomial.Insts.CoreCmpOrd.cmp
      have hblk : exists first : Usize,
          a.order = .Block first /\ b.order = .Block first /\
          Not (BlockSumsFit (alloc.vec.Vec.deref a.powers)
            (alloc.vec.Vec.deref b.powers) first.val) := by
        unfold MonomialCmpFits at hnfit
        cases ha_ord : a.order <;> cases hb_ord : b.order
        all_goals rw [ha_ord, hb_ord] at hnfit
        all_goals try exact absurd trivial hnfit
        rename_i fa fb
        have hfeq : fa = fb := by
          by_contra hne
          exact hnfit (fun h => absurd h hne)
        subst hfeq
        exact Exists.intro fa (And.intro rfl (And.intro rfl (fun h => hnfit (fun _ => h))))
      cases hblk with
      | intro first hblk_all =>
        have ha_ord := hblk_all.1
        have hb_ord := hblk_all.2.1
        have hnb := hblk_all.2.2
        have hord_spec := monomialOrderOrdCmp hu a.order b.order
        cases result_eq_ok_of_spec hord_spec with
        | intro r hr_all =>
          have hr_eq := hr_all.1
          have hr_val := hr_all.2
          rw [hr_eq]
          simp only [ha_ord, hb_ord, (tagCmp_eq_iff _ _).mpr rfl] at hr_val
          subst hr_val
          simp only [bind_ok, ha_ord]
          exact (compareBlocksRefines hu (alloc.vec.Vec.deref a.powers)
            (alloc.vec.Vec.deref b.powers) first).2 hnb
  refine And.intro hpart1 ?_
  intro n a b ho ha hb hord_eq hva hvb
  have hfit := monomialCmpFits_of_valid a b hva hvb
  apply WP.spec_mono ((hpart1 a b).1 hfit)
  intro r hr
  set specOrd := orderKindOf a.order ho
  set ea := vecExponents a.powers ha
  set eb := vecExponents b.powers hb
  have hpa : List.ofFn ea = vecPowersOf a.powers :=
    list_ofFn_listExponents (vecPowersOf a.powers)
      (by simpa [vecPowersOf, powersOf, alloc.vec.Vec.deref, alloc.vec.Vec.val] using ha)
  have hpb : List.ofFn eb = vecPowersOf b.powers :=
    list_ofFn_listExponents (vecPowersOf b.powers)
      (by simpa [vecPowersOf, powersOf, alloc.vec.Vec.deref, alloc.vec.Vec.val] using hb)
  have hva_deg : a.degree.val = (vecPowersOf a.powers).sum := hva
  have hvb_deg : b.degree.val = (vecPowersOf b.powers).sum := hvb
  have hka : keyOf a = keyOfExponents specOrd ea := by
    unfold keyOf keyOfExponents
    congr 1
    . exact tagOf_eq_tagOfOrderKind a.order ho
    . exact hpa.symm
    . rw [hva_deg, <- hpa, list_ofFn_sum]
  have hkb : keyOf b = keyOfExponents specOrd eb := by
    unfold keyOf keyOfExponents
    congr 1
    . rw [<- hord_eq]; exact tagOf_eq_tagOfOrderKind a.order ho
    . exact hpb.symm
    . rw [hvb_deg, <- hpb, list_ofFn_sum]
  have hspec := orderCmpRefinesSpec n specOrd ea eb
  rw [hr, hka, hkb, hspec.2.1]
  refine And.intro rfl (And.intro ?_ (And.intro ?_ ?_))
  . rw [<- hspec.1]; exact hspec.2.2.1
  . rw [<- hspec.1]; exact hspec.2.2.2.1
  . rw [<- hspec.1]; exact hspec.2.2.2.2

/-- Proves `MonomialPartialOrdCmpRefines`. -/
public theorem monomialPartialOrdCmpRefines : MonomialPartialOrdCmpRefines := by
  intro hu
  have hord := monomialOrdCmpRefines hu
  refine And.intro ?_ ?_
  . intro a b
    refine And.intro ?_ ?_
    . intro hfit
      unfold multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp
      apply WP.spec_bind ((hord.1 a b).1 hfit)
      intro r hr
      simp [hr]
    . intro hnfit
      unfold multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp
      cases (hord.1 a b).2 hnfit with
      | intro e he =>
        rw [he]
        exact Exists.intro e (by simp)
  . intro n a b ho ha hb hord_eq hva hvb
    unfold multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp
    apply WP.spec_bind (hord.2 n a b ho ha hb hord_eq hva hvb)
    intro r hr
    simp [hr.1]

/-! ## Concrete witnesses for the five frozen monomial-order vectors -/

private theorem usize_max_ge_three (hu : Usize64) : 3 <= Usize.max := by
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits, Usize64] at *
  rw [hu]
  omega

private def mkSlice3 (hu : Usize64) (a b c : U32) : Slice U32 :=
  Slice.from [a, b, c] (by simpa using usize_max_ge_three hu)

private def mkSlice2 (hu : Usize64) (a b : U32) : Slice U32 :=
  Slice.from [a, b] (by have := usize_max_ge_three hu; simp; omega)

private def mkMonomial3 (hu : Usize64) (o : multivariate.order.MonomialOrder)
    (a b c d : U32) : multivariate.order.Monomial :=
  { powers := alloc.vec.Vec.from [a, b, c] (by simpa using usize_max_ge_three hu)
    degree := d
    order := o }

private def mkMonomial2 (hu : Usize64) (o : multivariate.order.MonomialOrder)
    (a b d : U32) : multivariate.order.Monomial :=
  { powers := alloc.vec.Vec.from [a, b] (by have := usize_max_ge_three hu; simp; omega)
    degree := d
    order := o }

private theorem slice_spec_lt (hu : Usize64) (o : multivariate.order.MonomialOrder)
    (s1 s2 : Slice U32) (l1 l2 : List Nat)
    (h1 : SliceMatches s1 l1) (h2 : SliceMatches s2 l2)
    (hfit : CompareExponentsFits o s1 s2)
    (hlt : orderCmp (tagOf o) l1 l2 = .lt) :
    spec (multivariate.order.MonomialOrder.compare_exponents o s1 s2) (fun r => r = .lt) := by
  apply WP.spec_mono (((compareExponentsRefines hu).1 o s1 s2).1 hfit)
  intro r hr
  rw [hr, h1, h2, hlt]

private theorem monomial_spec_lt (hu : Usize64)
    (m1 m2 : multivariate.order.Monomial)
    (o : multivariate.order.MonomialOrder) (l1 l2 : List Nat)
    (h1 : MonomialMatches m1 o l1) (h2 : MonomialMatches m2 o l2)
    (hlt : keyCmp { tag := tagOf o, powers := l1, degree := l1.sum }
      { tag := tagOf o, powers := l2, degree := l2.sum } = .lt) :
    spec (multivariate.order.Monomial.Insts.CoreCmpOrd.cmp m1 m2) (fun r => r = .lt) := by
  have hfit := monomialCmpFits_of_valid m1 m2 h1.2.2 h2.2.2
  apply WP.spec_mono (((monomialOrdCmpRefines hu).1 m1 m2).1 hfit)
  intro r hr
  have hk1 : keyOf m1 = { tag := tagOf o, powers := l1, degree := l1.sum } := by
    unfold keyOf
    have hd1 : m1.degree.val = l1.sum := by
      have := h1.2.2
      unfold MonomialValid Key.Valid keyOf at this
      rw [h1.2.1] at this
      exact this
    rw [h1.1, h1.2.1, hd1]
  have hk2 : keyOf m2 = { tag := tagOf o, powers := l2, degree := l2.sum } := by
    unfold keyOf
    have hd2 : m2.degree.val = l2.sum := by
      have := h2.2.2
      unfold MonomialValid Key.Valid keyOf at this
      rw [h2.2.1] at this
      exact this
    rw [h2.1, h2.2.1, hd2]
  rw [hr, hk1, hk2, hlt]

/-- Proves `FrozenVectorWitnesses`. -/
public theorem frozenVectorWitnesses : FrozenVectorWitnesses := by
  intro hu
  have hfit3 : forall (o : multivariate.order.MonomialOrder) (s1 s2 : Slice U32),
      s1.val.length = 3 -> s2.val.length = 3 -> CompareExponentsFits o s1 s2 :=
    fun o s1 s2 h1 h2 => compareExponentsFits_of_len o s1 s2 h1 h2 (by decide)
  have hfit2 : forall (o : multivariate.order.MonomialOrder) (s1 s2 : Slice U32),
      s1.val.length = 2 -> s2.val.length = 2 -> CompareExponentsFits o s1 s2 :=
    fun o s1 s2 h1 h2 => compareExponentsFits_of_len o s1 s2 h1 h2 (by decide)
  refine And.intro ?_ (And.intro ?_ ?_)
  . let s200 := mkSlice3 hu 2#u32 0#u32 0#u32
    let s102 := mkSlice3 hu 1#u32 0#u32 2#u32
    let s021 := mkSlice3 hu 0#u32 2#u32 1#u32
    let m200gl := mkMonomial3 hu .GradedLex 2#u32 0#u32 0#u32 2#u32
    let m102gl := mkMonomial3 hu .GradedLex 1#u32 0#u32 2#u32 3#u32
    let m021gl := mkMonomial3 hu .GradedLex 0#u32 2#u32 1#u32 3#u32
    let m200grl := mkMonomial3 hu .GradedReverseLex 2#u32 0#u32 0#u32 2#u32
    let m102grl := mkMonomial3 hu .GradedReverseLex 1#u32 0#u32 2#u32 3#u32
    let m021grl := mkMonomial3 hu .GradedReverseLex 0#u32 2#u32 1#u32 3#u32
    have hs200 : SliceMatches s200 [2, 0, 0] := by simp [SliceMatches, powersOf, s200, mkSlice3]
    have hs102 : SliceMatches s102 [1, 0, 2] := by simp [SliceMatches, powersOf, s102, mkSlice3]
    have hs021 : SliceMatches s021 [0, 2, 1] := by simp [SliceMatches, powersOf, s021, mkSlice3]
    have hm200gl : MonomialMatches m200gl .GradedLex [2, 0, 0] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m200gl, mkMonomial3]
    have hm021gl : MonomialMatches m021gl .GradedLex [0, 2, 1] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m021gl, mkMonomial3]
    have hm102gl : MonomialMatches m102gl .GradedLex [1, 0, 2] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m102gl, mkMonomial3]
    have hm200grl : MonomialMatches m200grl .GradedReverseLex [2, 0, 0] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m200grl, mkMonomial3]
    have hm102grl : MonomialMatches m102grl .GradedReverseLex [1, 0, 2] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m102grl, mkMonomial3]
    have hm021grl : MonomialMatches m021grl .GradedReverseLex [0, 2, 1] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m021grl, mkMonomial3]
    exists s200, s102, s021, m200gl, m102gl, m021gl, m200grl, m102grl, m021grl
    refine And.intro hs200 (And.intro hs102 (And.intro hs021 ?_))
    refine And.intro (slice_spec_lt hu .Lex s021 s102 [0, 2, 1] [1, 0, 2] hs021 hs102
      (hfit3 .Lex s021 s102 (by simp [s021, mkSlice3]) (by simp [s102, mkSlice3])) (by decide)) ?_
    refine And.intro (slice_spec_lt hu .Lex s102 s200 [1, 0, 2] [2, 0, 0] hs102 hs200
      (hfit3 .Lex s102 s200 (by simp [s102, mkSlice3]) (by simp [s200, mkSlice3])) (by decide)) ?_
    refine And.intro (slice_spec_lt hu .GradedLex s200 s021 [2, 0, 0] [0, 2, 1] hs200 hs021
      (hfit3 .GradedLex s200 s021 (by simp [s200, mkSlice3]) (by simp [s021, mkSlice3])) (by decide)) ?_
    refine And.intro (slice_spec_lt hu .GradedLex s021 s102 [0, 2, 1] [1, 0, 2] hs021 hs102
      (hfit3 .GradedLex s021 s102 (by simp [s021, mkSlice3]) (by simp [s102, mkSlice3])) (by decide)) ?_
    refine And.intro hm200gl (And.intro hm021gl (And.intro hm102gl ?_))
    refine And.intro (monomial_spec_lt hu m200gl m021gl .GradedLex [2, 0, 0] [0, 2, 1] hm200gl hm021gl (by decide)) ?_
    refine And.intro (monomial_spec_lt hu m021gl m102gl .GradedLex [0, 2, 1] [1, 0, 2] hm021gl hm102gl (by decide)) ?_
    refine And.intro (slice_spec_lt hu .GradedReverseLex s200 s102 [2, 0, 0] [1, 0, 2] hs200 hs102
      (hfit3 .GradedReverseLex s200 s102 (by simp [s200, mkSlice3]) (by simp [s102, mkSlice3])) (by decide)) ?_
    refine And.intro (slice_spec_lt hu .GradedReverseLex s102 s021 [1, 0, 2] [0, 2, 1] hs102 hs021
      (hfit3 .GradedReverseLex s102 s021 (by simp [s102, mkSlice3]) (by simp [s021, mkSlice3])) (by decide)) ?_
    refine And.intro hm200grl (And.intro hm102grl (And.intro hm021grl ?_))
    exact And.intro
      (monomial_spec_lt hu m200grl m102grl .GradedReverseLex [2, 0, 0] [1, 0, 2] hm200grl hm102grl (by decide))
      (monomial_spec_lt hu m102grl m021grl .GradedReverseLex [1, 0, 2] [0, 2, 1] hm102grl hm021grl (by decide))
  . let b1 : multivariate.order.MonomialOrder := .Block 1#usize
    let s040 := mkSlice3 hu 0#u32 4#u32 0#u32
    let s110 := mkSlice3 hu 1#u32 1#u32 0#u32
    let s102 := mkSlice3 hu 1#u32 0#u32 2#u32
    let m040 := mkMonomial3 hu b1 0#u32 4#u32 0#u32 4#u32
    let m110 := mkMonomial3 hu b1 1#u32 1#u32 0#u32 2#u32
    let m102 := mkMonomial3 hu b1 1#u32 0#u32 2#u32 3#u32
    have hs040 : SliceMatches s040 [0, 4, 0] := by simp [SliceMatches, powersOf, s040, mkSlice3]
    have hs110 : SliceMatches s110 [1, 1, 0] := by simp [SliceMatches, powersOf, s110, mkSlice3]
    have hs102 : SliceMatches s102 [1, 0, 2] := by simp [SliceMatches, powersOf, s102, mkSlice3]
    have hm040 : MonomialMatches m040 b1 [0, 4, 0] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m040, mkMonomial3]
    have hm110 : MonomialMatches m110 b1 [1, 1, 0] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m110, mkMonomial3]
    have hm102 : MonomialMatches m102 b1 [1, 0, 2] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m102, mkMonomial3]
    have htag_b1 : tagOf b1 = .block 1 := by simp [b1, tagOf]
    have hpcmp : spec (multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp m110 m102)
        (fun r => r = some .lt) := by
      unfold multivariate.order.Monomial.Insts.CoreCmpPartialOrdMonomial.partial_cmp
      apply WP.spec_bind (monomial_spec_lt hu m110 m102 b1 [1, 1, 0] [1, 0, 2] hm110 hm102
        (by rw [htag_b1]; decide))
      intro r hr
      simp [hr]
    exists b1, s040, s110, s102, m040, m110, m102
    refine And.intro (by simp [multivariate.order.MonomialOrder.block, b1]) ?_
    refine And.intro (by simp [OrderValid, b1]) ?_
    refine And.intro hs040 (And.intro hs110 (And.intro hs102 ?_))
    refine And.intro (slice_spec_lt hu b1 s040 s110 [0, 4, 0] [1, 1, 0] hs040 hs110
      (hfit3 b1 s040 s110 (by simp [s040, mkSlice3]) (by simp [s110, mkSlice3]))
      (by rw [htag_b1]; decide)) ?_
    refine And.intro (slice_spec_lt hu b1 s110 s102 [1, 1, 0] [1, 0, 2] hs110 hs102
      (hfit3 b1 s110 s102 (by simp [s110, mkSlice3]) (by simp [s102, mkSlice3]))
      (by rw [htag_b1]; decide)) ?_
    refine And.intro hm040 (And.intro hm110 (And.intro hm102 ?_))
    refine And.intro (monomial_spec_lt hu m040 m110 b1 [0, 4, 0] [1, 1, 0] hm040 hm110
      (by rw [htag_b1]; decide)) ?_
    exact And.intro
      (monomial_spec_lt hu m110 m102 b1 [1, 1, 0] [1, 0, 2] hm110 hm102 (by rw [htag_b1]; decide))
      hpcmp
  . let s02 := mkSlice2 hu 0#u32 2#u32
    let s11 := mkSlice2 hu 1#u32 1#u32
    let s20 := mkSlice2 hu 2#u32 0#u32
    let m02 := mkMonomial2 hu .Lex 0#u32 2#u32 2#u32
    let m11 := mkMonomial2 hu .Lex 1#u32 1#u32 2#u32
    let m20 := mkMonomial2 hu .Lex 2#u32 0#u32 2#u32
    have hs02 : SliceMatches s02 [0, 2] := by simp [SliceMatches, powersOf, s02, mkSlice2]
    have hs11 : SliceMatches s11 [1, 1] := by simp [SliceMatches, powersOf, s11, mkSlice2]
    have hs20 : SliceMatches s20 [2, 0] := by simp [SliceMatches, powersOf, s20, mkSlice2]
    have hm02 : MonomialMatches m02 .Lex [0, 2] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m02, mkMonomial2]
    have hm11 : MonomialMatches m11 .Lex [1, 1] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m11, mkMonomial2]
    have hm20 : MonomialMatches m20 .Lex [2, 0] := by
      refine And.intro rfl (And.intro ?_ ?_) <;>
        simp [MonomialValid, Key.Valid, keyOf, vecPowersOf, powersOf, alloc.vec.Vec.deref,
          m20, mkMonomial2]
    exists s02, s11, s20, m02, m11, m20
    refine And.intro hs02 (And.intro hs11 (And.intro hs20 ?_))
    refine And.intro (slice_spec_lt hu .Lex s02 s11 [0, 2] [1, 1] hs02 hs11
      (hfit2 .Lex s02 s11 (by simp [s02, mkSlice2]) (by simp [s11, mkSlice2])) (by decide)) ?_
    refine And.intro (slice_spec_lt hu .Lex s11 s20 [1, 1] [2, 0] hs11 hs20
      (hfit2 .Lex s11 s20 (by simp [s11, mkSlice2]) (by simp [s20, mkSlice2])) (by decide)) ?_
    refine And.intro hm02 (And.intro hm11 (And.intro hm20 ?_))
    exact And.intro
      (monomial_spec_lt hu m02 m11 .Lex [0, 2] [1, 1] hm02 hm11 (by decide))
      (monomial_spec_lt hu m11 m20 .Lex [1, 1] [2, 0] hm11 hm20 (by decide))

end Kalyx.Proofs.MonomialOrders.Orders
