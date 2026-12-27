//! The term core: one immutable representation of numbers, the named
//! constants $\pi$ and $i$, symbols, calls of registered functions and special
//! forms (`piecewise`, `derivative`, `substitute`), sums, products, integer
//! powers and conditions, which its constructors keep in canonical form.
//!
//! A [`Term`] is a shared, immutable tree: a reference-counted node that holds
//! its kind, its children and cached values: the tree size, the depth, the
//! logical bytes, whether $N$ of the term, the set of the bases of its negative
//! powers other than constants, is not empty, and whether the term holds a
//! `piecewise` or a `substitute` that a witness keeps as a whole. Cloning a term
//! is $O(1)$ and subterms may be shared, but sharing is invisible: equality and ordering
//! compare structure, and there is no intern table and no global state.
//!
//! Every constructor takes the request context last, checks the depth and
//! the storage of each node before allocating it, charges every step, and
//! returns a canonical term:
//!
//! - **Products** are flattened, multiply their numbers exactly into one
//!   coefficient, and merge factors with the same base and the same sign of
//!   exponent; factors with exponents of opposite sign are never merged,
//!   except over a named constant, an exact number other than 0, whose
//!   exponents add whatever their signs.
//! - **Powers** have integer exponents; a numeric base is evaluated
//!   strictly, an integer power distributes over a product, and a power of a
//!   sum is not expanded.
//! - **Sums** are flattened and add the coefficients of equal monomials. A
//!   number other than 0 and 1 times a sum multiplies its constant and its
//!   coefficients, $2 (x + y) = 2x + 2y$, so no monomial of a sum has a sum
//!   as its core.
//! - **Sums as factors and bases** are primitive: a sum $s$ is written as
//!   $c \cdot p$, with its content $c$, the coefficient of its first
//!   monomial whose coefficient is not 0 or its constant when there is
//!   none, and its primitive part $p = s / c$; $c$ joins the coefficient of
//!   the product, and $s^k = c^k p^k$. So $(2x + 2y) z = 2 (x + y) z$ and
//!   $(2x + 2y)^2 = 4 (x + y)^2$.
//! - **Negative exponents** are never lost: where a simplification would
//!   drop a base of $N$, a base that occurs with a negative exponent and is
//!   not a constant, the term keeps a witness of it, so $x^2 x^{-1}$,
//!   $x x^{-1}$, $0 \cdot x^{-1}$ and $(x^{-1})^0$ stay as written, while
//!   $\pi \pi^{-1} = 1$. A `piecewise` that holds a negative power, a
//!   `substitute` whose target holds one, and a `derivative` of a term that
//!   holds such a call are undefined at other points than the bases inside
//!   them are 0, so the witness keeps the whole call: 0 times
//!   `piecewise(x > 1, 1/x, 1)` stays as written.
//! - **Calls** of the functions of the function registry are atoms of sums,
//!   products and powers. The call constructor applies the rules that it
//!   reads from the registry, and a power $k \ge n$ of a root of a literal
//!   degree $n$ reduces, so $\sqrt{x} \sqrt{x} = x$.
//!
//! Comparison, display, the collection of negative-exponent bases and drop
//! each run as one loop over a stack on the heap, so the native stack use
//! does not grow with the depth of a term.
//!
//! ```
//! use kalyx::context::CancelFlag;
//! use kalyx::number::Rational;
//! use kalyx::term::Term;
//! use kalyx::{Context, Limits};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let x = Term::symbol("x", &mut context)?;
//! let y = Term::symbol("y", &mut context)?;
//! let two = Term::number(Rational::from(2_i64), &mut context)?;
//! let sum = Term::sum(&[y.clone(), x.clone(), two.clone()], &mut context)?;
//! assert_eq!(sum.display(&mut context)?, "2 + x + y");
//!
//! let square = sum.power(2, &mut context)?;
//! let product = Term::product(&[x.clone(), square, x.power(-1, &mut context)?], &mut context)?;
//! assert_eq!(product.display(&mut context)?, "x*x^(-1)*(2 + x + y)^2");
//!
//! let pair = Term::sum(&[x.clone(), y.clone()], &mut context)?;
//! let doubled = Term::product(&[two, pair.clone()], &mut context)?;
//! assert_eq!(doubled.display(&mut context)?, "2*x + 2*y");
//! let z = Term::symbol("z", &mut context)?;
//! let scaled = Term::product(&[doubled.clone(), z], &mut context)?;
//! assert_eq!(scaled.display(&mut context)?, "2*z*(x + y)");
//! let twice = Term::sum(&[pair.clone(), pair], &mut context)?;
//! assert_eq!(doubled.subtract(&twice, &mut context)?.display(&mut context)?, "0");
//! # Ok::<(), kalyx::Error>(())
//! ```
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/terms/contract.md`.

mod algebraic;
mod call;
mod condition;
mod display;
mod exponent;
mod formal;
mod free;
mod node;
mod order;
mod part;
mod power;
mod product;
mod root;
mod sort;
mod sum;
mod symbol;
#[cfg(test)]
mod tests;
mod witness;

use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::real_roots::{ComplexAlgebraic, RealAlgebraic};
use crate::{Context, Result};
use node::{ConstantShape, TermNode, TermShape};

// The encoding of values takes a term apart and builds it again through these.
pub(crate) use exponent::EXPONENT_WIDTH;
pub(crate) use node::NamedConstant;
pub(crate) use part::TermPart;
// The parser reads identifiers by the rule of symbol names, rejects the
// reserved names and reads the exponent of a power through these; the
// polynomial rings check the name of their variable with `check_name`.
pub(crate) use exponent::integer_exponent;
pub(crate) use symbol::{
    character_length, check_name, continues_name, is_digit, is_reserved, starts_name,
};

/// A canonical term: a shared handle to an immutable node.
///
/// Terms are built only by the constructors of this type, each of which
/// returns a canonical term, and read through its accessors. Cloning a term
/// only increments a count. A term is not `Send`; its `Debug` output is
/// shallow, and its text comes from the charged [`display`](Term::display).
///
/// A term cannot be compared with `==` or ordered with `<`: comparing two
/// terms walks both trees, so [`compare`](Term::compare) and
/// [`equals`](Term::equals) take the context and charge each step.
///
/// ```compile_fail,E0369
/// use kalyx::context::CancelFlag;
/// use kalyx::term::Term;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let x = Term::symbol("x", &mut context).unwrap();
/// let same = x == x.clone();
/// ```
///
/// Terms share their nodes through a count that is not atomic, so a term
/// does not move to another thread:
///
/// ```compile_fail,E0277
/// use kalyx::context::CancelFlag;
/// use kalyx::term::Term;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let x = Term::symbol("x", &mut context).unwrap();
/// std::thread::spawn(move || drop(x));
/// ```
#[derive(Clone)]
pub struct Term(Rc<TermNode>);

/// The kind of a term.
///
/// Terms are ordered by the rank of their kind first: number 0, constant 1,
/// symbol 2, call 3, power 4, product 5, sum 6 and condition 7; a new kind
/// takes a new rank and never changes the order of the existing kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum TermKind {
    /// An exact rational number.
    Number,
    /// A constant of rank 1: a named constant ($\pi$ or $i$), or a canonical
    /// real or complex algebraic constant, each an exact number other than 0.
    Constant,
    /// A symbol.
    Symbol,
    /// A call of a function of the function registry, which
    /// [`Term::call`](Term::call) builds, or a formal call such as
    /// `piecewise`, `derivative` or `substitute`.
    Call,
    /// An integer power of a base.
    Power,
    /// A product of a coefficient and factors.
    Product,
    /// A sum of a constant and monomials.
    Sum,
    /// A condition of rank 7.
    Condition,
}

impl TermKind {
    /// The rank of the kind in the total order of terms.
    #[must_use]
    pub const fn rank(self) -> u8 {
        match self {
            Self::Number => 0,
            Self::Constant => 1,
            Self::Symbol => 2,
            Self::Call => 3,
            Self::Power => 4,
            Self::Product => 5,
            Self::Sum => 6,
            Self::Condition => 7,
        }
    }
}

/// What the head of a call names.
///
/// Calls of one name order `Registered` before `Formal`.
///
/// ```compile_fail,E0004
/// use kalyx::term::CallClass;
///
/// fn label(class: CallClass) -> &'static str {
///     match class {
///         CallClass::Registered => "registered",
///         CallClass::Formal => "formal",
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum CallClass {
    /// A function of the function registry.
    Registered,
    /// A formal call, such as `piecewise`, `derivative` or `substitute`.
    Formal,
}

/// A comparison relation between two value terms.
///
/// ```compile_fail,E0004
/// use kalyx::term::Relation;
///
/// fn label(relation: Relation) -> &'static str {
///     match relation {
///         Relation::Eq => "==",
///         Relation::Ne => "!=",
///         Relation::Lt => "<",
///         Relation::Le => "<=",
///         Relation::Gt => ">",
///         Relation::Ge => ">=",
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Relation {
    /// Equality `==`.
    Eq,
    /// Inequality `!=`.
    Ne,
    /// Strict less-than `<`.
    Lt,
    /// Less-than-or-equal `<=`.
    Le,
    /// Strict greater-than `>`.
    Gt,
    /// Greater-than-or-equal `>=`.
    Ge,
}

impl Relation {
    /// The ASCII operator symbol of the relation.
    #[must_use]
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

/// The shape of a condition term (`TermKind::Condition`).
///
/// ```compile_fail,E0004
/// use kalyx::term::CondShape;
///
/// fn label(shape: &CondShape) -> &'static str {
///     match shape {
///         CondShape::Truth(_) => "truth",
///         CondShape::Comparison(_) => "comparison",
///         CondShape::Predicate(_) => "predicate",
///         CondShape::Defined => "defined",
///         CondShape::Not => "not",
///         CondShape::And => "and",
///         CondShape::Or => "or",
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum CondShape {
    /// A truth constant: `true` or `false` (no children).
    Truth(bool),
    /// A comparison of two values (`[left, right]`).
    Comparison(Relation),
    /// A property predicate `is_<name>(u)` (`[u]`).
    Predicate(String),
    /// Definedness predicate `defined(u)` (`[u]`).
    Defined,
    /// Strong Kleene negation `not(c)` (`[c]`).
    Not,
    /// Strong Kleene conjunction `and(c1, c2, ...)` (two or more conditions).
    And,
    /// Strong Kleene disjunction `or(c1, c2, ...)` (two or more conditions).
    Or,
}

impl Term {
    /// The number `value`.
    ///
    /// Checks the bits of `value` against `max_integer_bits`, then checks the
    /// node as every constructor does and charges one unit.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::IntegerBits` when `value` has more
    /// bits than `max_integer_bits`, with `LimitField::Depth`,
    /// `LimitField::Nodes` or `LimitField::StorageBytes` when the node does
    /// not fit, and the request failures of the charge.
    pub fn number(value: Rational, context: &mut Context) -> Result<Self> {
        node::number(value, context)
    }

    /// The symbol `name`.
    ///
    /// A name is an ASCII letter or `_`, followed by ASCII letters, digits
    /// and `_`. The names `pi` and `i` name constants, which
    /// [`constant`](Term::constant) builds, and `undefined` is not a term, so
    /// none of them is a symbol. Checks the name, then checks the node and
    /// charges one unit and one more per byte of the name.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::term::Term;
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits, Span};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// assert_eq!(Term::symbol("x_1", &mut context)?.as_symbol(), Some("x_1"));
    /// let error = Term::symbol("pi", &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    /// let error = Term::symbol("x-1", &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    /// assert_eq!(error.span(), Span::new(1, 2));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` for a name that is not of that form, with the span of
    /// its first character that the form does not allow, or an empty span at
    /// 0 for the empty name; `Fault(Unsupported)` for a reserved name, with
    /// the span of the name; `ResourceLimit` when the node does not fit; and
    /// the request failures of the charge.
    pub fn symbol(name: &str, context: &mut Context) -> Result<Self> {
        symbol::check_name(name)?;
        node::make_symbol(name, context)
    }

    /// The named constant `name`: $\pi$ for `pi` and $i$ for `i`.
    ///
    /// Constants have the rank 1 and are ordered by the bytes of their
    /// names, so $i$ comes before $\pi$. Each is an exact number other than
    /// 0: it never enters $N$, the exponents of its factors in a product add
    /// whatever their signs, so $\pi \cdot \pi^{-1} = 1$, and a power of $i$
    /// reduces by its exponent modulo 4, so $i \cdot i = -1$ and
    /// $i^{-3} = i$. A power of $\pi$ is not reduced. Checks the name, then
    /// checks the node and charges one unit.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::term::{Term, TermKind};
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let i = Term::constant("i", &mut context)?;
    /// assert_eq!(i.kind(), TermKind::Constant);
    /// let square = Term::product(&[i.clone(), i.clone()], &mut context)?;
    /// assert_eq!(square.display(&mut context)?, "-1");
    /// let pi = Term::constant("pi", &mut context)?;
    /// let inverse = pi.power(-1, &mut context)?;
    /// assert!(!inverse.has_negative_power());
    /// let product = Term::product(&[pi, i, inverse], &mut context)?;
    /// assert_eq!(product.display(&mut context)?, "i");
    /// let error = Term::constant("undefined", &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` for a name that is not of the form of a symbol name,
    /// as [`symbol`](Term::symbol) gives it; `Fault(Unsupported)` with the
    /// span of the name for any other name than `pi` and `i`, `undefined`
    /// included, which is not a term; `ResourceLimit` when the node does not
    /// fit; and the request failures of the charge.
    pub fn constant(name: &str, context: &mut Context) -> Result<Self> {
        let constant = symbol::constant(name)?;
        node::make_constant(constant, context)
    }

    /// Embeds a canonical [`RealAlgebraic`] number into a canonical [`Term`].
    ///
    /// Follows the closed-form embedding rules before constructing a rank-1
    /// algebraic constant:
    ///
    /// - degree $1$ (rational $q$) embeds as the number term $q$;
    /// - degree $2$ ($x^2 + p x + r$ with $a = -p/2$ and
    ///   $\Delta = p^2/4 - r > 0$) embeds as $a - \sqrt{\Delta}$ (index $0$)
    ///   or $a + \sqrt{\Delta}$ (index $1$);
    /// - degree $n \ge 3$ with an irreducible binomial $x^n - q$ embeds as
    ///   $-\mathrm{rootn}(q, n)$ (even $n$, $q > 0$, index $0$),
    ///   $\mathrm{rootn}(q, n)$ ($q > 0$, other real root), or
    ///   $-\mathrm{rootn}(-q, n)$ (odd $n$, $q < 0$, index $0$);
    /// - every other real algebraic number embeds as a rank-1 real algebraic
    ///   constant (`TermKind::Constant`) holding the dense ascending-degree
    ///   coefficients of its monic minimal polynomial and its 0-based
    ///   ascending real-root index, displaying as `root(m, k)`.
    ///
    /// A real algebraic constant is an exact nonzero number: it never enters
    /// $N(t)$, its exponents in a product merge across signs, and its powers
    /// and arithmetic are not folded into another constant.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when `max_integer_bits`, `max_exponent`, `max_depth`,
    /// `max_nodes`, `max_storage_bytes` or `max_work` is exceeded; `Cancelled`
    /// or `DeadlineExceeded` on request interruption; and `Fault(Internal)` if
    /// an internal invariant is broken.
    pub fn from_real_algebraic(value: &RealAlgebraic, context: &mut Context) -> Result<Self> {
        algebraic::from_real_algebraic(value, context)
    }

    /// Embeds a canonical [`ComplexAlgebraic`] number into a canonical [`Term`].
    ///
    /// Follows the five-rule embedding of the term core contract:
    ///
    /// - real values (degree 1 rationals and real irrationals) embed via
    ///   [`Term::from_real_algebraic`];
    /// - non-real degree 2 values ($m = x^2 + p x + r$, $a = -p/2$,
    ///   $\Delta = p^2/4 - r < 0$) embed as $a - i\sqrt{-\Delta}$ (index 0) or
    ///   $a + i\sqrt{-\Delta}$ (index 1);
    /// - non-real degree $n \ge 3$ principal roots of negative monic binomials
    ///   $m = x^n - q$ ($q < 0$, index $n - 1$) embed as `rootn(q, n)`;
    /// - every other non-real complex algebraic number embeds as a rank-1
    ///   complex algebraic constant carrying the dense ascending-degree
    ///   coefficients of $m$ and its 0-based ascending `(Re, Im)` all-root
    ///   index, displaying as `croot(m, k)`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn from_complex_algebraic(value: &ComplexAlgebraic, context: &mut Context) -> Result<Self> {
        algebraic::from_complex_algebraic(value, context)
    }

    /// The canonical term of the call of the registered function `name`
    /// with `arguments`, canonical terms in their given order.
    ///
    /// The functions are those of the function registry: `sin`, `cos`,
    /// `tan`, `asin`, `acos`, `atan`, `exp`, `log`, `sqrt`, `rootn`, whose
    /// arguments are the operand and the degree, and `abs`. The name is
    /// checked as a symbol name and then looked up; the number of arguments
    /// is checked next, then the degree of `rootn`, and then the rules of
    /// the contract apply in their order, each reading the record of the
    /// function: a literal degree 1 or 2 of `rootn`, the domain on exact
    /// arguments, parity and the reflection of `acos`, the point values,
    /// the quarter turns of `sin`, `cos` and `tan`, the principal roots of
    /// rationals, the absolute values and
    /// $\lvert \lvert u \rvert \rvert = \lvert u \rvert$. So the result is a
    /// call, or the number, product or sum that a rule gives:
    /// $\sin(-x) = -\sin(x)$, $\cos \pi = -1$, $\sqrt{-12} = i \sqrt{12}$
    /// and $\mathrm{rootn}(64, 6) = 2$. The rules match the shape of an
    /// argument, never a property, so $\lvert \sqrt{2} \rvert$ and
    /// $\arcsin \pi$ stay calls. The checks charge nothing, except the
    /// domain check of `asin` and `acos` at a negative number, which takes
    /// the magnitude of its numerator. The nodes are checked and charged as
    /// every constructor does, and a principal root charges one unit per
    /// trial-division step factoring its degree into distinct primes, one unit
    /// per division stripping a prime factor from the unfactored degree, one
    /// unit per prime-power test, and, for an integer root, per bit chosen and
    /// per step of Newton's method.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Rational;
    /// use kalyx::term::{Term, TermKind};
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let x = Term::symbol("x", &mut context)?;
    /// let sine = Term::call("sin", &[x.negate(&mut context)?], &mut context)?;
    /// assert_eq!(sine.display(&mut context)?, "-sin(x)");
    /// let root = Term::call("sqrt", &[x.clone()], &mut context)?;
    /// assert_eq!(root.kind(), TermKind::Call);
    /// assert_eq!(root.as_call(), Some("sqrt"));
    /// let square = Term::product(&[root.clone(), root], &mut context)?;
    /// assert!(square.equals(&x, &mut context)?);
    /// let minus_twelve = Term::number(Rational::from(-12_i64), &mut context)?;
    /// let imaginary = Term::call("sqrt", &[minus_twelve], &mut context)?;
    /// assert_eq!(imaginary.display(&mut context)?, "i*sqrt(12)");
    /// let zero = Term::number(Rational::from(0_i64), &mut context)?;
    /// let error = Term::call("log", &[zero], &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    /// let error = Term::call("f", &[x], &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` for a name that is not of the form of a symbol name,
    /// with the span of its first character that the form does not allow,
    /// or an empty span at 0 for the empty name, or that the registry does
    /// not hold, `pi`, `i` and `undefined` included, with the span of the
    /// whole name; `Fault(Syntax)` without a span for a number of arguments
    /// other than the arity of the function;
    /// `Fault(OutsideDomain)` without a span for a degree of `rootn` that is
    /// 0, a negative integer, a rational that is not an integer, $\pi$ or
    /// $i$, and for the exact arguments outside the domain of the function:
    /// $\log 0$, `tan` at an odd multiple of $\pi/2$, `asin` and `acos` at
    /// a rational beyond $\pm 1$, and `asin`, `acos` and `atan` at $c i$ for
    /// a rational $c \ne 0$, a zero witness counting as 0; `ResourceLimit`
    /// with `LimitField::Exponent` for a degree beyond `max_exponent` or
    /// $2^{63} - 1$; `ResourceLimit` when the call node does not fit, and
    /// with `LimitField::IntegerBits` when a number that a check or a rule
    /// computes, such as the magnitude of a negative argument of `asin` or
    /// `acos`, exceeds `max_integer_bits`, as it can for an argument built
    /// under wider limits; the errors of [`product`](Term::product) and
    /// [`sum`](Term::sum) for the terms that the rules build; and the
    /// request failures of the charges.
    pub fn call(name: &str, arguments: &[Self], context: &mut Context) -> Result<Self> {
        call::call(name, arguments, context)
    }

    /// The canonical sum of `terms`; the empty sum is the number 0.
    ///
    /// Nested sums are flattened and monomials with equal cores add their
    /// coefficients; no core of the result is a sum. Monomials that cancel keep
    /// the bases of $N$ that they hold, which are never constants, and the calls
    /// that a witness keeps as a whole, in a witness monomial with the
    /// coefficient 0, so $\pi^{-1} - \pi^{-1} = 0$.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::IntegerBits` when a constant or a
    /// coefficient needs more bits than `max_integer_bits`, with
    /// `LimitField::Depth`, `LimitField::Nodes` or `LimitField::StorageBytes`
    /// when a node does not fit, and with `LimitField::Work` when the work
    /// exceeds `max_work`; the other request failures of the charges; and
    /// `Fault(Internal)` when an internal invariant is broken.
    pub fn sum(terms: &[Self], context: &mut Context) -> Result<Self> {
        sum::sum(terms, context)
    }

    /// The canonical product of `terms`; the empty product is the number 1.
    ///
    /// A sum among the factors is taken by its primitive part: its content,
    /// the coefficient of its first monomial whose coefficient is not 0, or
    /// its constant when it has none, joins the coefficient, and the sum
    /// divided by its content is the factor. A coefficient other than 0 and
    /// 1 times a single sum is that sum with its constant and coefficients
    /// multiplied by the coefficient. Numbers and a single sum give that
    /// sum scaled by the product of the numbers directly, without its
    /// primitive part, which is therefore not checked against the limits:
    /// under a `max_integer_bits` of 64, $-(2^{63} y + z)$ is
    /// $-2^{63} y - z$. The products of the numbers are checked as every
    /// product of numbers is.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Rational;
    /// use kalyx::term::Term;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let x = Term::symbol("x", &mut context)?;
    /// let y = Term::symbol("y", &mut context)?;
    /// let z = Term::symbol("z", &mut context)?;
    /// let three = Term::number(Rational::from(3_i64), &mut context)?;
    /// let two = Term::number(Rational::from(2_i64), &mut context)?;
    /// let three_x = Term::product(&[three, x], &mut context)?;
    /// let two_y = Term::product(&[two.clone(), y], &mut context)?;
    /// let sum = Term::sum(&[two_y, three_x], &mut context)?;
    /// assert_eq!(sum.display(&mut context)?, "3*x + 2*y");
    /// let factor = Term::product(&[sum.clone(), z], &mut context)?;
    /// assert_eq!(factor.display(&mut context)?, "3*z*(x + 2/3*y)");
    /// let doubled = Term::product(&[two, sum], &mut context)?;
    /// assert_eq!(doubled.display(&mut context)?, "6*x + 4*y");
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`sum`](Term::sum), and `ResourceLimit` with
    /// `LimitField::Exponent` when an exponent of the product exceeds
    /// `max_exponent` or $2^{63} - 1$: the exponent of a power operand, the
    /// sum of the exponents of one base and one sign, for a named constant
    /// the total of its exponents of both signs, whose partial sums are not
    /// checked, or the exponent of any factor after merging, the exponent 1
    /// of a factor that is not a power included, so that under a
    /// `max_exponent` of 0 every product fails that has a factor other than
    /// a one, a power with the exponent 0, which is set aside.
    ///
    /// The factors of a power $k \ge n$ of a root of a literal degree $n$,
    /// `sqrt(u)` or `rootn(u, n)`, return to the merging:
    /// $(\sqrt[n]{u})^k = u^{\lfloor k/n \rfloor} (\sqrt[n]{u})^{k \bmod n}$,
    /// so $\sqrt{x} \sqrt{x} y = x y$, while a negative power of a root is
    /// not reduced. Each further round of merging is charged as the first,
    /// and so is each reduced root with the power of its radicand.
    pub fn product(terms: &[Self], context: &mut Context) -> Result<Self> {
        product::product(Rational::from(1), terms, context)
    }

    /// The canonical power $\mathrm{self}^k$ for the integer exponent
    /// `exponent`.
    ///
    /// The exponent is checked first, against `max_exponent` and the width
    /// of `i64`. A numeric base is evaluated strictly: $0^0 = 1$ and a
    /// negative power of 0 fails. The exponent 1 gives the base, and an
    /// integer power distributes over a product. A power of a sum is not
    /// expanded: the content $c$ of the sum $s = c \cdot p$ comes out as
    /// $c^k$, computed strictly, and the power is that of its primitive part
    /// $p$, so $(1 - x)^{-1} = -(x - 1)^{-1}$. Raising a power to a power
    /// multiplies the exponents only where no base that occurs with a
    /// negative exponent is lost.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Rational;
    /// use kalyx::term::Term;
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let x = Term::symbol("x", &mut context)?;
    /// let inverse = x.power(-1, &mut context)?;
    /// assert_eq!(inverse.power(0, &mut context)?.display(&mut context)?, "(x^(-1))^0");
    /// assert_eq!(inverse.power(-1, &mut context)?.display(&mut context)?, "(x^(-1))^(-1)");
    /// assert_eq!(inverse.power(3, &mut context)?.display(&mut context)?, "x^(-3)");
    /// let one = Term::number(Rational::from(1_i64), &mut context)?;
    /// let difference = one.subtract(&x, &mut context)?;
    /// assert_eq!(difference.display(&mut context)?, "1 - x");
    /// let reciprocal = difference.power(-1, &mut context)?;
    /// assert_eq!(reciprocal.display(&mut context)?, "-(-1 + x)^(-1)");
    /// let zero = Term::number(Rational::from(0_i64), &mut context)?;
    /// let error = zero.power(-1, &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::Exponent` when the magnitude of
    /// `exponent` exceeds `max_exponent` or $2^{63} - 1$, before any other
    /// check or charge, or when a product of exponents does;
    /// `Fault(DivisionByZero)` for a negative power of 0 or of a product
    /// with the coefficient 0; the bit limit of the power of a number; and
    /// the errors of [`product`](Term::product).
    pub fn power(&self, exponent: i64, context: &mut Context) -> Result<Self> {
        power::power(self, exponent, context)
    }

    /// The canonical negation $-\mathrm{self}$: the product of $-1$ and
    /// `self`, so the negation of a sum negates its constant and every
    /// coefficient, $-(x + y) = -x - y$.
    ///
    /// # Errors
    ///
    /// As [`product`](Term::product).
    pub fn negate(&self, context: &mut Context) -> Result<Self> {
        product::product(Rational::from(-1), std::slice::from_ref(self), context)
    }

    /// The canonical difference $\mathrm{self} - \mathrm{other}$: the sum of
    /// `self` and the negation of `other`.
    ///
    /// # Errors
    ///
    /// As [`product`](Term::product).
    pub fn subtract(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let negated = other.negate(context)?;
        sum::sum(&[self.clone(), negated], context)
    }

    /// The canonical quotient $\mathrm{self} / \mathrm{other}$: the product
    /// of `self` and $\mathrm{other}^{-1}$.
    ///
    /// # Errors
    ///
    /// As [`power`](Term::power) and [`product`](Term::product); in
    /// particular `Fault(DivisionByZero)` when `other` is 0 or a product with
    /// the coefficient 0, such as $0 \cdot x^{-1}$.
    pub fn divide(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let inverse = other.power(-1, context)?;
        product::product(Rational::from(1), &[self.clone(), inverse], context)
    }

    /// The truth condition `true` or `false`.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the node does not fit, and the request failures
    /// of the charge.
    pub fn truth(value: bool, context: &mut Context) -> Result<Self> {
        condition::truth(value, context)
    }

    /// The comparison `left relation right` of two value terms.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if `left` or `right` is a condition; `ResourceLimit`
    /// when the node does not fit; and the request failures of the charge.
    pub fn comparison(
        relation: Relation,
        left: &Self,
        right: &Self,
        context: &mut Context,
    ) -> Result<Self> {
        condition::comparison(relation, left, right, context)
    }

    /// The property predicate `is_<name>(operand)` on a value term.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if `name` is not a valid lowercase property name or if
    /// `operand` is a condition; `ResourceLimit` when the node does not fit;
    /// and the request failures of the charge.
    pub fn property(name: &str, operand: &Self, context: &mut Context) -> Result<Self> {
        condition::property(name, operand, context)
    }

    /// The definedness predicate `defined(operand)` on a value term.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if `operand` is a condition; `ResourceLimit` when the
    /// node does not fit; and the request failures of the charge.
    pub fn defined(operand: &Self, context: &mut Context) -> Result<Self> {
        condition::defined(operand, context)
    }

    /// Strong Kleene negation `not(operand)` on a condition term.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if `operand` is not a condition; `ResourceLimit` when
    /// the node does not fit; and the request failures of the charge.
    pub fn not(operand: &Self, context: &mut Context) -> Result<Self> {
        condition::not(operand, context)
    }

    /// Strong Kleene conjunction `and(operands...)` on condition terms.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if any operand is not a condition; `ResourceLimit` when
    /// a node does not fit; and the request failures of the charges.
    pub fn and(operands: &[Self], context: &mut Context) -> Result<Self> {
        condition::and(operands, context)
    }

    /// Strong Kleene disjunction `or(operands...)` on condition terms.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if any operand is not a condition; `ResourceLimit` when
    /// a node does not fit; and the request failures of the charges.
    pub fn or(operands: &[Self], context: &mut Context) -> Result<Self> {
        condition::or(operands, context)
    }

    /// The formal conditional `piecewise(condition, then_branch, else_branch)`.
    ///
    /// Reduces `true` to `then_branch` and `false` to `else_branch`, and
    /// otherwise builds a `Formal` `piecewise` call node.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if `condition` is not a condition or either branch is a
    /// condition; `ResourceLimit` when the node does not fit; and the request
    /// failures of the charges.
    pub fn piecewise(
        condition: &Self,
        then_branch: &Self,
        else_branch: &Self,
        context: &mut Context,
    ) -> Result<Self> {
        formal::piecewise(condition, then_branch, else_branch, context)
    }

    /// The formal derivative `derivative(expr, variable, order)`.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if `expr` or `order` is a condition or `variable` is
    /// malformed; `Fault(Unsupported)` if `variable` is a reserved name;
    /// `Fault(OutsideDomain)` if `order` is not a non-negative integer;
    /// `ResourceLimit` with `LimitField::Exponent` if `order` exceeds
    /// `max_exponent`, or when a node does not fit; and the request failures
    /// of the charges.
    pub fn derivative(
        expr: &Self,
        variable: &str,
        order: &Self,
        context: &mut Context,
    ) -> Result<Self> {
        formal::derivative(expr, variable, order, context)
    }

    /// The formal simultaneous substitution `substitute(expr, bindings...)`.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` if `expr` or any bound value is a condition, `bindings`
    /// is empty, any bound name is malformed, or a variable is bound more than
    /// once; `Fault(Unsupported)` if any bound name is reserved;
    /// `ResourceLimit` when a node does not fit; and the request failures of
    /// the charges.
    pub fn substitute(
        expr: &Self,
        bindings: &[(&str, Self)],
        context: &mut Context,
    ) -> Result<Self> {
        formal::substitute(expr, bindings, context)
    }

    /// The order of `self` and `other` in the total order of terms.
    ///
    /// Terms are ordered by the rank of their kind first; within a kind,
    /// numbers by value, named constants and symbols by the bytes of their
    /// names, calls by head name (UTF-8 bytes), class (`Registered` before
    /// `Formal`), arguments one by one and argument count, powers by base and
    /// then exponent, products by their factors one by one, the number of
    /// factors and then the coefficient, sums by their monomials one by one
    /// (core, then coefficient), the number of monomials and then the constant,
    /// and conditions by shape, relation or property name, operands one by one
    /// and operand count. The comparison is structural and never
    /// consults whether two terms share a node. It walks the children of two
    /// nodes one pair at a time and stops at the first pair that differs. It
    /// charges one unit per step, where the walk over the children of two nodes
    /// takes one step at each position it reaches and one past the last, one
    /// more per byte of the shorter of two compared names, and compares numbers
    /// with the charged `Rational::compare`.
    ///
    /// # Errors
    ///
    /// The errors of `Rational::compare`, which checks the bound of the cross
    /// products of two compared numbers against `max_integer_bits` only when
    /// it needs to form them, and never for equal numbers; the request
    /// failures of the charges; and `Fault(Internal)` when an internal
    /// invariant is broken.
    pub fn compare(&self, other: &Self, context: &mut Context) -> Result<Ordering> {
        order::compare(self, other, context)
    }

    /// Whether `self` and `other` are the same term: [`compare`](Term::compare)
    /// gives `Equal`. Canonical forms are unique, so structurally equal terms
    /// are the same value, and terms of different structure are different
    /// terms.
    ///
    /// # Errors
    ///
    /// As [`compare`](Term::compare).
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        Ok(order::compare(self, other, context)? == Ordering::Equal)
    }

    /// The display text of the term, with minimal parentheses, in the grammar
    /// that the contract states.
    ///
    /// The text depends only on the term, so it is the same for every way of
    /// building the term and in every run. Charges one unit per step and,
    /// with `charge_output`, each piece of text before it is written: a
    /// failure returns no text.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::OutputBytes` when the request's
    /// output exceeds `max_output_bytes`, with `LimitField::IntegerBits` when
    /// a number has more bits than `max_integer_bits`; the request failures
    /// of the charges; and `Fault(Internal)` when an internal invariant is
    /// broken.
    pub fn display(&self, context: &mut Context) -> Result<String> {
        display::display(self, context)
    }

    /// $N(\mathrm{self})$: the bases that occur with a negative exponent in
    /// the term and are not constants, sorted in the total order and without
    /// repetitions; a constant is an exact number other than 0. A base
    /// that is a sum is primitive, since a power of a sum raises its
    /// primitive part. Canonicalization never shrinks this set: the set of a
    /// term built from operands holds the sets of the operands.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Rational;
    /// use kalyx::term::Term;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let x = Term::symbol("x", &mut context)?;
    /// let zero = Term::number(Rational::from(0_i64), &mut context)?;
    /// let inverse = x.power(-1, &mut context)?;
    /// let product = Term::product(&[zero, inverse], &mut context)?;
    /// assert_eq!(product.display(&mut context)?, "0*x^(-1)");
    /// let bases = product.negative_bases(&mut context)?;
    /// assert_eq!(bases.len(), 1);
    /// assert!(bases[0].equals(&x, &mut context)?);
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`compare`](Term::compare), and the request failures of the
    /// charges.
    pub fn negative_bases(&self, context: &mut Context) -> Result<Vec<Self>> {
        witness::negative_bases(std::slice::from_ref(self), context)
    }

    /// Returns `true` if this term contains at least one free symbol.
    ///
    /// `derivative(u, x, n)` skips only its variable slot so occurrences of `x`
    /// inside `u` remain free; `substitute(u, x1 = v1, ...)` binds `x1..xk`
    /// inside `u` and visits `v1..vk` under the outer bindings.
    ///
    /// # Errors
    ///
    /// `Fault(Internal)` if an internal node invariant fails, and the request
    /// failures of the charges.
    pub fn has_free_symbol(&self, context: &mut Context) -> Result<bool> {
        free::has_free_symbol(self, context)
    }

    /// Returns the sorted, deduplicated names of all free symbols in `self`.
    ///
    /// `derivative(u, x, n)` skips only its variable slot so occurrences of `x`
    /// inside `u` remain free; `substitute(u, x1 = v1, ...)` binds `x1..xk`
    /// inside `u` and visits `v1..vk` under the outer bindings.
    ///
    /// # Errors
    ///
    /// `Fault(Internal)` if an internal node invariant fails, and the request
    /// failures of the charges.
    pub fn free_symbols(&self, context: &mut Context) -> Result<Vec<String>> {
        free::free_symbols(self, context)
    }

    /// The kind of the term.
    #[must_use]
    pub fn kind(&self) -> TermKind {
        match &self.0.shape {
            TermShape::Number(_) => TermKind::Number,
            TermShape::Constant(_) => TermKind::Constant,
            TermShape::Symbol(_) => TermKind::Symbol,
            TermShape::Call(_) => TermKind::Call,
            TermShape::Power(_) => TermKind::Power,
            TermShape::Product(_) => TermKind::Product,
            TermShape::Sum(_, _) => TermKind::Sum,
            TermShape::Condition(_) => TermKind::Condition,
        }
    }

    /// Whether the term is a condition (`TermKind::Condition`).
    #[must_use]
    pub fn is_condition(&self) -> bool {
        node::is_condition(self)
    }

    /// The class of a call node (`Registered` or `Formal`), or `None` for
    /// non-call terms.
    #[must_use]
    pub fn call_class(&self) -> Option<CallClass> {
        match &self.0.shape {
            TermShape::Call(head) => Some(head.class),
            TermShape::Number(_)
            | TermShape::Constant(_)
            | TermShape::Symbol(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The tree size of the term: its nodes, a shared subterm counted once
    /// for each occurrence. Coefficients, the constants of sums and exponents
    /// add no nodes; a named constant is a node.
    #[must_use]
    pub fn size(&self) -> u64 {
        self.0.size
    }

    /// The depth of the term: 1 for a number, a constant or a symbol, and one
    /// more than the largest depth of its children otherwise.
    #[must_use]
    pub fn depth(&self) -> u64 {
        self.0.depth
    }

    /// Whether the term holds a power with a negative exponent whose base is
    /// not a constant, that is, whether $N(\mathrm{self})$ is not empty: a
    /// constant is an exact number other than 0, so $\pi^{-1}$ holds none,
    /// while $x^{-1}$ and $(\pi^{-1})^{-1}$ do. A call is a total atom of the
    /// term core, whose domain adds no base, so `false` does not mean that
    /// the term is defined everywhere: $\log x$ holds none.
    #[must_use]
    pub fn has_negative_power(&self) -> bool {
        self.0.negative
    }

    /// Whether the term is a scoped call, which a witness keeps as a whole: a
    /// `piecewise` that holds a negative power, a `substitute` whose target
    /// holds one, or a `derivative` whose first operand holds a scoped call.
    pub(crate) fn is_scoped_call(&self) -> bool {
        formal::is_scoped_call(self)
    }

    /// The children of the term in their stored order: the base of a power,
    /// the factors of a product, the cores of the monomials of a sum, the
    /// arguments of a call in their given order (`[u, x1, v1, ...]` for
    /// `substitute`), the operands of a condition, and none for a number, a
    /// constant, a symbol, `true`, or `false`.
    #[must_use]
    pub fn children(&self) -> &[Self] {
        &self.0.children
    }

    /// The value of a number.
    #[must_use]
    pub fn as_number(&self) -> Option<&Rational> {
        match &self.0.shape {
            TermShape::Number(value) => Some(value),
            TermShape::Constant(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The name of a named constant: `pi` or `i`. Returns `None` for algebraic
    /// constants (see [`as_real_algebraic`](Term::as_real_algebraic) and
    /// [`as_complex_algebraic`](Term::as_complex_algebraic)).
    #[must_use]
    pub fn as_constant(&self) -> Option<&str> {
        match &self.0.shape {
            TermShape::Constant(ConstantShape::Named(constant)) => Some(constant.name()),
            TermShape::Constant(
                ConstantShape::RealAlgebraic(_) | ConstantShape::ComplexAlgebraic(_),
            )
            | TermShape::Number(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The canonical `(coefficients, index)` identity of a rank-1 real
    /// algebraic constant, where `coefficients` lists the dense
    /// ascending-degree coefficients `[c_0, c_1, ..., c_{d-1}, 1]` of its
    /// monic irreducible minimal polynomial ($d \ge 3$, non-binomial) and
    /// `index` is its 0-based ascending real-root index.
    #[must_use]
    pub fn as_real_algebraic(&self) -> Option<(&[Rational], u64)> {
        match &self.0.shape {
            TermShape::Constant(ConstantShape::RealAlgebraic(id)) => {
                Some((&id.coefficients, id.index))
            }
            TermShape::Constant(ConstantShape::Named(_) | ConstantShape::ComplexAlgebraic(_))
            | TermShape::Number(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The canonical `(coefficients, index)` identity of a rank-1 non-real
    /// complex algebraic constant, where `coefficients` lists the dense
    /// ascending-degree coefficients `[c_0, c_1, ..., c_{d-1}, 1]` of its
    /// monic irreducible minimal polynomial ($d \ge 3$, excluding principal
    /// roots of negative binomials $x^d - q$ with $q < 0$ and `index == d - 1`)
    /// and `index` is its 0-based ascending `(Re, Im)` all-root index.
    #[must_use]
    pub fn as_complex_algebraic(&self) -> Option<(&[Rational], u64)> {
        match &self.0.shape {
            TermShape::Constant(ConstantShape::ComplexAlgebraic(id)) => {
                Some((&id.coefficients, id.index))
            }
            TermShape::Constant(ConstantShape::Named(_) | ConstantShape::RealAlgebraic(_))
            | TermShape::Number(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The head name of a call, the name of its function; its arguments are
    /// its [`children`](Term::children).
    #[must_use]
    pub fn as_call(&self) -> Option<&str> {
        match &self.0.shape {
            TermShape::Call(head) => Some(&head.name),
            TermShape::Number(_)
            | TermShape::Constant(_)
            | TermShape::Symbol(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The name of a symbol.
    #[must_use]
    pub fn as_symbol(&self) -> Option<&str> {
        match &self.0.shape {
            TermShape::Symbol(name) => Some(name),
            TermShape::Number(_)
            | TermShape::Constant(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The base and the exponent of a power. The base is never a number or a
    /// product, a base that is a sum is primitive, and the exponent is never
    /// 1; the exponent 0 occurs only in a witness, whose base is a reciprocal
    /// $b^{-1}$ or a call that the witness keeps as a whole.
    #[must_use]
    pub fn as_power(&self) -> Option<(&Self, i64)> {
        match &self.0.shape {
            TermShape::Power(exponent) => match self.0.children.first() {
                Some(base) => Some((base, *exponent)),
                None => None,
            },
            TermShape::Number(_)
            | TermShape::Constant(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The coefficient and the factors of a product. There is at least one
    /// factor, and a single factor has a coefficient other than 1 and is not a
    /// sum. The factors are sorted by their base and the sign of their
    /// exponent, a power of a constant by its base alone, none of them is a
    /// number or a product, and a factor that is a sum is primitive; with the
    /// coefficient 0, every factor is a reciprocal $b^{-1}$ or a call that the
    /// witness keeps as a whole.
    #[must_use]
    pub fn as_product(&self) -> Option<(&Rational, &[Self])> {
        match &self.0.shape {
            TermShape::Product(coefficient) => Some((coefficient, &self.0.children)),
            TermShape::Number(_)
            | TermShape::Constant(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Sum(_, _)
            | TermShape::Condition(_) => None,
        }
    }

    /// The constant of a sum, the coefficients of its monomials and their
    /// cores. The two lists have the same length and are in the order of the
    /// cores, and the constant and the monomials are at least two parts. No
    /// core is a number or a sum, a core that is a product has the
    /// coefficient 1, and at most one monomial, the witness, has the
    /// coefficient 0.
    #[must_use]
    pub fn as_sum(&self) -> Option<(&Rational, &[Rational], &[Self])> {
        match &self.0.shape {
            TermShape::Sum(constant, coefficients) => {
                Some((constant, coefficients, &self.0.children))
            }
            TermShape::Number(_)
            | TermShape::Constant(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Condition(_) => None,
        }
    }

    /// The shape and children of a condition term.
    #[must_use]
    pub fn as_condition(&self) -> Option<(&CondShape, &[Self])> {
        match &self.0.shape {
            TermShape::Condition(shape) => Some((shape, &self.0.children)),
            TermShape::Number(_)
            | TermShape::Constant(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Sum(_, _) => None,
        }
    }

    /// `(expr, variable, order)` when `self` is a formal `derivative` call.
    #[must_use]
    pub fn as_derivative(&self) -> Option<(&Self, &str, &Self)> {
        formal::as_derivative(self)
    }

    /// The target `expr` when `self` is a formal `substitute` call.
    #[must_use]
    pub fn as_substitute_target(&self) -> Option<&Self> {
        formal::as_substitute_target(self)
    }

    /// The number of bindings when `self` is a formal `substitute` call.
    #[must_use]
    pub fn substitute_binding_count(&self) -> Option<usize> {
        formal::substitute_binding_count(self)
    }

    /// The `(variable, value)` pair at `index` when `self` is a formal
    /// `substitute` call.
    #[must_use]
    pub fn substitute_binding(&self, index: usize) -> Option<(&str, &Self)> {
        formal::substitute_binding(self, index)
    }
}

impl StorageCost for Term {
    /// The tree size of the term in nodes, and its logical bytes by the term
    /// formula of the contract, both cached in its node.
    fn storage(&self) -> Storage {
        Storage::new(self.0.size, self.0.bytes)
    }
}

impl fmt::Debug for Term {
    /// A shallow view of the node: its kind, the value of a number, the name of
    /// a constant or a symbol or the exponent of a power, the number of its
    /// children, its size and its depth; never the children themselves, so the
    /// output does not grow with the term.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut view = f.debug_struct("Term");
        view.field("kind", &self.kind());
        match &self.0.shape {
            TermShape::Number(value) => {
                view.field("value", &format_args!("{value}"));
            }
            TermShape::Constant(constant) => match constant {
                ConstantShape::Named(named) => {
                    view.field("name", &named.name());
                }
                ConstantShape::RealAlgebraic(id) => {
                    view.field("degree", &id.coefficients.len().saturating_sub(1));
                    view.field("index", &id.index);
                }
                ConstantShape::ComplexAlgebraic(id) => {
                    view.field("complex", &true);
                    view.field("degree", &id.coefficients.len().saturating_sub(1));
                    view.field("index", &id.index);
                }
            },
            TermShape::Symbol(name) => {
                view.field("name", name);
            }
            TermShape::Power(exponent) => {
                view.field("exponent", exponent);
            }
            TermShape::Condition(shape) => {
                view.field("shape", shape);
            }
            TermShape::Call(_) | TermShape::Product(_) | TermShape::Sum(_, _) => {}
        }
        view.field("children", &self.0.children.len())
            .field("size", &self.0.size)
            .field("depth", &self.0.depth)
            .finish_non_exhaustive()
    }
}

// A term is not `Send`: its nodes are shared through `Rc`. This fails to
// compile once `Term` implements `Send`, since the parameter `A` of
// `not_send` can then be inferred in two ways; moving the nodes to `Arc` is
// a deliberate change that removes it.
mod send_guard {
    pub(super) trait AmbiguousIfSend<A> {}
    impl<T: ?Sized> AmbiguousIfSend<()> for T {}
    impl<T: ?Sized + Send> AmbiguousIfSend<u8> for T {}

    pub(super) const fn not_send<T: ?Sized + AmbiguousIfSend<A>, A>() {}
}
const _: () = send_guard::not_send::<Term, _>();
