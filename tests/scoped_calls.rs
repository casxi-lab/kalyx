//! Scoped calls that a witness keeps as a whole: a `piecewise` that holds a
//! negative power, a `substitute` whose target holds one, and a `derivative`
//! whose first operand holds such a call. "Negative exponents and witnesses"
//! in `docs/components/terms/contract.md` states the rules.
//!
//! The first test writes 4,000 random expressions, most of which cancel a
//! scoped call, in two ways each, and compares their canonical forms. The
//! others measure nested scoped calls: how the work of an operation grows
//! with the layers, how many layers the default limits allow, and that the
//! time of a chain of derivatives does not double with each of them.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a failed premise, as the tests do"
)]

#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

#[path = "support/keepers.rs"]
mod keepers;

use kalyx::command::serialize;
use kalyx::context::CancelFlag;
use kalyx::number::Rational;
use kalyx::term::{CallClass, CondShape, Relation, Term, TermKind};
use kalyx::{Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, Request, Result, execute};
use keepers::{check_witnesses, is_scoped};
use support::{Sequence, case};

// ---------------------------------------------------------------------------
// Random expressions, written in two ways

/// The pairs of canonical forms that the test compares.
const PAIRS: usize = 4_000;

const SEED: u64 = 0x5EED_0000_0000_0301;

/// The scoped calls, and how many pairs at least have one of each in a
/// witness of their canonical form.
const KEPT: [(&str, usize); 3] = [
    ("piecewise", 2_000),
    ("substitute", 1_200),
    ("derivative", 400),
];

/// The relations of the comparisons.
const RELATIONS: [Relation; 6] = [
    Relation::Eq,
    Relation::Ne,
    Relation::Lt,
    Relation::Le,
    Relation::Gt,
    Relation::Ge,
];

/// What an [`Expression`] is, above its parts.
#[derive(Clone, Copy, Debug)]
enum Head {
    Number(i64),
    Symbol(&'static str),
    Sum,
    Product,
    Square,
    /// The reciprocal of its part.
    Inverse,
    /// 0 times its part.
    Zero,
    /// Its part with the exponent 0.
    One,
    Piecewise,
    /// The first part, with the second one for the name.
    Substitute(&'static str),
    Derivative(&'static str),
    Comparison(Relation),
    Defined,
    Not,
    And,
    Or,
}

/// An expression or a condition, for which [`Writer`] has several ways of
/// writing it.
#[derive(Clone, Debug)]
struct Expression {
    head: Head,
    parts: Vec<Self>,
}

fn node(head: Head, parts: Vec<Expression>) -> Expression {
    Expression { head, parts }
}

fn leaf(head: Head) -> Expression {
    node(head, Vec::new())
}

/// Draws expressions in the symbols `names`.
struct Generator<'a> {
    draws: &'a mut Sequence,
    names: Vec<&'static str>,
}

impl Generator<'_> {
    /// Whether a draw below 100 is below `percent`.
    fn chance(&mut self, percent: usize) -> bool {
        self.draws.index(100) < percent
    }

    fn symbol(&mut self) -> Expression {
        leaf(Head::Symbol(self.draws.pick(&self.names)))
    }

    /// `x`, `x - 1`, `x - 2`, `x + 1` or `x - y`.
    fn linear(&mut self) -> Expression {
        let symbol = self.symbol();
        match self.draws.index(5) {
            0 => symbol,
            1 => {
                let minus = node(
                    Head::Product,
                    vec![leaf(Head::Number(-1)), leaf(Head::Symbol("y"))],
                );
                node(Head::Sum, vec![symbol, minus])
            }
            _ => {
                let constant = *self.draws.pick(&[-1, -2, 1]);
                node(Head::Sum, vec![symbol, leaf(Head::Number(constant))])
            }
        }
    }

    /// A number, 0 among them, over [`Self::linear`].
    fn pole(&mut self) -> Expression {
        let inverse = node(Head::Inverse, vec![self.linear()]);
        match *self.draws.pick(&[1, 1, 2, 0]) {
            0 => node(Head::Zero, vec![inverse]),
            1 => inverse,
            number => node(Head::Product, vec![leaf(Head::Number(number)), inverse]),
        }
    }

    fn simple(&mut self) -> Expression {
        match self.draws.index(20) {
            0..12 => self.symbol(),
            12..15 => leaf(Head::Number(*self.draws.pick(&[0, 1, 1, 2, 3]))),
            15..19 => self.pole(),
            _ => self.linear(),
        }
    }

    /// An expression of at most `depth` levels above [`Self::simple`].
    fn expression(&mut self, depth: usize) -> Expression {
        if depth == 0 {
            return self.simple();
        }
        let part = |generator: &mut Self| generator.expression(depth - 1);
        match self.draws.index(20) {
            0..3 => node(Head::Sum, vec![part(self), part(self)]),
            3..5 => node(Head::Product, vec![part(self), part(self)]),
            5 => node(Head::Square, vec![part(self)]),
            6 => node(Head::Inverse, vec![part(self)]),
            7 => node(Head::Zero, vec![part(self)]),
            8 => node(Head::One, vec![part(self)]),
            9..12 => {
                let condition = self.condition(depth - 1);
                node(Head::Piecewise, vec![condition, part(self), part(self)])
            }
            12..15 => self.scoped(depth),
            15..17 => {
                let name = *self.draws.pick(&self.names);
                node(Head::Derivative(name), vec![part(self)])
            }
            _ => self.simple(),
        }
    }

    fn condition(&mut self, depth: usize) -> Expression {
        let relation = *self.draws.pick(&RELATIONS);
        if depth == 0 || self.chance(45) {
            let number = leaf(Head::Number(self.draws.next_in(0, 2)));
            return node(Head::Comparison(relation), vec![self.symbol(), number]);
        }
        match self.draws.index(11) {
            0..5 => node(Head::Defined, vec![self.expression(depth)]),
            5..7 => {
                let number = leaf(Head::Number(self.draws.next_in(0, 1)));
                let left = self.expression(depth - 1);
                node(Head::Comparison(relation), vec![left, number])
            }
            7 => node(Head::Not, vec![self.condition(depth - 1)]),
            index => {
                let head = if index < 10 { Head::And } else { Head::Or };
                let parts = vec![self.condition(depth - 1), self.condition(depth - 1)];
                node(head, parts)
            }
        }
    }

    /// A scoped call: a `piecewise` in five of nine draws, a `substitute` in
    /// three, and a `derivative` of one of them in the last.
    fn scoped(&mut self, depth: usize) -> Expression {
        let depth = depth.saturating_sub(1);
        match self.draws.index(9) {
            0..5 => {
                let mut parts = vec![self.condition(depth), self.pole(), self.expression(depth)];
                if self.chance(50) {
                    parts.swap(1, 2);
                }
                node(Head::Piecewise, parts)
            }
            5..8 => {
                let name = *self.draws.pick(&["x", "y", "v"]);
                let value = self.expression(depth);
                let outside = self.names.clone();
                if !outside.contains(&name) {
                    self.names.push(name);
                }
                let mut target = self.pole();
                if self.chance(40) {
                    let head = *self.draws.pick(&[Head::Sum, Head::Product]);
                    target = node(head, vec![target, self.expression(depth)]);
                }
                self.names = outside;
                node(Head::Substitute(name), vec![target, value])
            }
            _ => {
                let name = *self.draws.pick(&self.names);
                let mut operand = loop {
                    let call = self.scoped(depth);
                    if !matches!(call.head, Head::Derivative(_)) {
                        break call;
                    }
                };
                if self.chance(30) {
                    let head = *self.draws.pick(&[Head::Sum, Head::Product]);
                    operand = node(head, vec![operand, self.simple()]);
                }
                node(Head::Derivative(name), vec![operand])
            }
        }
    }

    /// A cancelled scoped call four times out of five, and otherwise any
    /// expression, alone or as a part of a larger one.
    fn cancelled(&mut self) -> Expression {
        let depth = *self.draws.pick(&[1, 2, 2, 3]);
        let inner = if self.chance(20) {
            self.expression(depth)
        } else {
            let head = *self.draws.pick(&[Head::Zero, Head::Zero, Head::One]);
            node(head, vec![self.scoped(depth)])
        };
        match self.draws.index(20) {
            0..7 => {
                let depth = *self.draws.pick(&[0, 0, 1]);
                node(Head::Sum, vec![inner, self.expression(depth)])
            }
            7..9 => node(Head::Product, vec![inner, self.simple()]),
            9 => {
                let condition = self.condition(1);
                node(Head::Piecewise, vec![condition, inner, self.simple()])
            }
            10 => node(Head::Substitute("x"), vec![inner, self.simple()]),
            11 => node(Head::Sum, vec![inner, self.scoped(1)]),
            _ => inner,
        }
    }
}

/// Builds the term of an expression through the constructors, in one of the
/// ways of writing it that the draws select. The ways of one expression have
/// the same canonical form.
struct Writer<'a> {
    draws: &'a mut Sequence,
    /// The ways that were taken, which tell two writings apart.
    ways: Vec<usize>,
}

impl Writer<'_> {
    /// One of `count` ways; the first one, the plain one, in most cases.
    fn way(&mut self, count: usize) -> usize {
        let way = if self.draws.index(2) == 0 {
            0
        } else {
            self.draws.index(count)
        };
        self.ways.push(way);
        way
    }

    /// 2, 3 or $-1$.
    fn scale(&mut self, c: &mut Context) -> Result<Term> {
        number(*self.draws.pick(&[2, 3, -1]), c)
    }

    /// The sum or the product of `terms` in a random order and grouping.
    fn join(&mut self, head: Head, mut terms: Vec<Term>, c: &mut Context) -> Result<Term> {
        let mut join = |terms: &[Term]| match head {
            Head::Sum => Term::sum(terms, c),
            _ => Term::product(terms, c),
        };
        for last in (1..terms.len()).rev() {
            let place = self.draws.index(last + 1);
            self.ways.push(place);
            terms.swap(last, place);
        }
        while terms.len() > 2 {
            let place = self.draws.index(terms.len() - 1);
            self.ways.push(place);
            let right = terms.remove(place + 1);
            terms[place] = join(&[terms[place].clone(), right])?;
        }
        join(&terms)
    }

    /// The operands of a sum that add up to `expression`: $e$ and $-e$ for 0
    /// times $e$, in one of the ways.
    fn summands(&mut self, expression: &Expression, c: &mut Context) -> Result<Vec<Term>> {
        if matches!(expression.head, Head::Zero) && self.way(3) == 1 {
            let part = &expression.parts[0];
            return Ok(vec![self.write(part, c)?, self.write(part, c)?.negate(c)?]);
        }
        Ok(vec![self.write(expression, c)?])
    }

    /// 0 times `part`.
    fn zero(&mut self, part: &Expression, c: &mut Context) -> Result<Term> {
        let zero = number(0, c)?;
        let ways = match part.head {
            Head::Sum | Head::Product => 7,
            _ => 6,
        };
        let way = self.way(ways);
        if way == 6 {
            let mut terms = Vec::new();
            for operand in &part.parts {
                terms.push(self.zero(operand, c)?);
            }
            return self.join(Head::Sum, terms, c);
        }
        let term = self.write(part, c)?;
        let product = Term::product(&[zero.clone(), term.clone()], c)?;
        match way {
            1 => term.subtract(&self.write(part, c)?, c),
            2 => Term::product(&[zero, product], c),
            3 => {
                let scaled = Term::product(&[self.scale(c)?, term], c)?;
                Term::product(&[zero, scaled], c)
            }
            4 => Term::sum(&[product.clone(), product], c),
            5 => Term::product(&[zero, term.power(2, c)?], c),
            _ => Ok(product),
        }
    }

    /// `part` with the exponent 0.
    fn one(&mut self, part: &Expression, c: &mut Context) -> Result<Term> {
        let ways = if matches!(part.head, Head::Product) {
            7
        } else {
            6
        };
        let way = self.way(ways);
        if way == 6 {
            let mut factors = Vec::new();
            for operand in &part.parts {
                factors.push(self.one(operand, c)?);
            }
            return self.join(Head::Product, factors, c);
        }
        let term = self.write(part, c)?;
        let one = term.power(0, c)?;
        match way {
            1 => Term::product(&[self.scale(c)?, term], c)?.power(0, c),
            2 => Term::product(&[one.clone(), one], c),
            3 => one.power(0, c),
            4 => Term::product(&[number(0, c)?, term], c)?.power(0, c),
            5 => one.power(-1, c),
            _ => Ok(one),
        }
    }

    /// The term of `expression`, or the failure of one of its constructors.
    fn write(&mut self, expression: &Expression, c: &mut Context) -> Result<Term> {
        let parts = &expression.parts;
        let term = match expression.head {
            Head::Number(value) => number(value, c)?,
            Head::Symbol(name) => Term::symbol(name, c)?,
            Head::Sum => {
                let mut terms = Vec::new();
                for part in parts {
                    terms.extend(self.summands(part, c)?);
                }
                self.join(Head::Sum, terms, c)?
            }
            Head::Product => {
                let factors = self.write_all(parts, c)?;
                self.join(Head::Product, factors, c)?
            }
            Head::Square => self.write(&parts[0], c)?.power(2, c)?,
            Head::Inverse => {
                let base = self.write(&parts[0], c)?;
                if self.way(2) == 1 {
                    let scale = self.scale(c)?;
                    let inverse = Term::product(&[scale.clone(), base], c)?.power(-1, c)?;
                    Term::product(&[scale, inverse], c)?
                } else {
                    base.power(-1, c)?
                }
            }
            Head::Zero => self.zero(&parts[0], c)?,
            Head::One => self.one(&parts[0], c)?,
            Head::Piecewise => {
                let parts = self.write_all(parts, c)?;
                Term::piecewise(&parts[0], &parts[1], &parts[2], c)?
            }
            Head::Substitute(name) => {
                let parts = self.write_all(parts, c)?;
                Term::substitute(&parts[0], &[(name, parts[1].clone())], c)?
            }
            Head::Derivative(name) => {
                let operand = self.write(&parts[0], c)?;
                Term::derivative(&operand, name, &number(1, c)?, c)?
            }
            _ => return self.write_condition(expression, c),
        };
        // Any term has these ways as well.
        if self.draws.index(8) > 0 {
            return Ok(term);
        }
        match self.way(4) {
            0 => {
                let zero = Term::product(&[number(0, c)?, term.clone()], c)?;
                Term::sum(&[term, zero], c)
            }
            1 => Term::product(&[term.clone(), term.power(0, c)?], c),
            2 => Term::product(&[number(2, c)?, term.clone()], c)?.subtract(&term, c),
            _ => {
                let same = Term::product(&[number(1, c)?, term], c)?;
                Term::sum(&[same, number(0, c)?], c)
            }
        }
    }

    fn write_condition(&mut self, condition: &Expression, c: &mut Context) -> Result<Term> {
        let parts = self.write_all(&condition.parts, c)?;
        match condition.head {
            Head::Comparison(relation) => Term::comparison(relation, &parts[0], &parts[1], c),
            Head::Defined => Term::defined(&parts[0], c),
            Head::Not => Term::not(&parts[0], c),
            Head::And => Term::and(&parts, c),
            Head::Or => Term::or(&parts, c),
            head => panic!("no condition: {head:?}"),
        }
    }

    fn write_all(&mut self, parts: &[Expression], c: &mut Context) -> Result<Vec<Term>> {
        parts.iter().map(|part| self.write(part, c)).collect()
    }
}

fn number(value: i64, c: &mut Context) -> Result<Term> {
    Term::number(Rational::from(value), c)
}

/// `expression` in one of its ways, and the ways that were taken.
fn write(
    expression: &Expression,
    draws: &mut Sequence,
    c: &mut Context,
) -> (Result<Term>, Vec<usize>) {
    let mut writer = Writer {
        draws,
        ways: Vec::new(),
    };
    let term = writer.write(expression, c);
    (term, writer.ways)
}

/// `term` built again from its parts through the constructors.
fn rebuild(term: &Term, c: &mut Context) -> Term {
    let parts: Vec<Term> = term
        .children()
        .iter()
        .map(|part| rebuild(part, c))
        .collect();
    let built = if let Some((_, exponent)) = term.as_power() {
        parts[0].power(exponent, c)
    } else if let Some((coefficient, _)) = term.as_product() {
        let mut factors = vec![Term::number(coefficient.clone(), c).unwrap()];
        factors.extend(parts);
        Term::product(&factors, c)
    } else if let Some((constant, coefficients, _)) = term.as_sum() {
        let mut terms = vec![Term::number(constant.clone(), c).unwrap()];
        for (coefficient, core) in coefficients.iter().zip(parts) {
            let coefficient = Term::number(coefficient.clone(), c).unwrap();
            terms.push(Term::product(&[coefficient, core], c).unwrap());
        }
        Term::sum(&terms, c)
    } else if let Some((shape, _)) = term.as_condition() {
        match shape {
            CondShape::Truth(value) => Term::truth(*value, c),
            CondShape::Comparison(relation) => Term::comparison(*relation, &parts[0], &parts[1], c),
            CondShape::Defined => Term::defined(&parts[0], c),
            CondShape::Not => Term::not(&parts[0], c),
            CondShape::And => Term::and(&parts, c),
            CondShape::Or => Term::or(&parts, c),
            other => panic!("not generated: {other:?}"),
        }
    } else if let Some((_, name, _)) = term.as_derivative() {
        Term::derivative(&parts[0], name, &parts[2], c)
    } else if let Some((name, _)) = term.substitute_binding(0) {
        Term::substitute(&parts[0], &[(name, parts[2].clone())], c)
    } else if term.as_call() == Some("piecewise") {
        Term::piecewise(&parts[0], &parts[1], &parts[2], c)
    } else {
        Ok(term.clone())
    };
    built.unwrap()
}

/// Checks the witnesses in `term` and notes in `found` which calls of [`KEPT`]
/// are factors of one: of a product with the coefficient 0, of the core of a monomial with
/// the coefficient 0, or the base of a power with the exponent 0.
fn note_kept(term: &Term, found: &mut [bool; 3], c: &mut Context) {
    check_witnesses(term, c).unwrap_or_else(|error| {
        let text = term.display(c).unwrap();
        panic!("{error}: {text}");
    });
    let mut keepers: Vec<&Term> = Vec::new();
    match (term.as_power(), term.as_product(), term.as_sum()) {
        (Some((base, 0)), ..) => keepers.push(base),
        (_, Some((coefficient, factors)), _) if coefficient.is_zero() => keepers.extend(factors),
        (.., Some((_, coefficients, cores))) => {
            for (coefficient, core) in coefficients.iter().zip(cores) {
                if coefficient.is_zero() {
                    match core.as_product() {
                        Some((_, factors)) => keepers.extend(factors),
                        None => keepers.push(core),
                    }
                }
            }
        }
        _ => {}
    }
    for keeper in keepers {
        for (index, (name, _)) in KEPT.iter().enumerate() {
            found[index] |= is_scoped(keeper) && keeper.as_call() == Some(name);
        }
    }
    for part in term.children() {
        note_kept(part, found, c);
    }
}

// The canonical form does not depend on how an expression is written: on the
// order and the grouping of sums and products, on whether 0 times a part, its
// difference with itself or a sum of such terms cancels it, and on how its
// exponent becomes 0. Built again from its parts, the form is the same. Its
// witnesses keep the maximal open poles that no other part has. The forms hold
// scoped calls of every kind in their witnesses.
#[test]
fn a_canonical_form_with_scoped_calls_does_not_depend_on_the_writing() {
    let draws = &mut Sequence::new(SEED);
    let mut kept = [0; KEPT.len()];
    let mut compared = 0;
    while compared < PAIRS {
        let names = vec!["x", "y"];
        let mut expression = Generator { draws, names }.cancelled();
        if draws.index(2) == 0 {
            let names = vec!["x", "y"];
            let second = Generator { draws, names }.cancelled();
            let head = *draws.pick(&[Head::Sum, Head::Product]);
            expression = node(head, vec![expression, second]);
        }
        let c = &mut Context::new(Limits::new().with_max_work(u64::MAX), CancelFlag::new());
        let (left, ways) = write(&expression, draws, c);
        let (right, others) = write(&expression, draws, c);
        if ways == others {
            continue;
        }
        case(format_args!("{expression:?}"), || match (&left, &right) {
            (Ok(left), Ok(right)) => {
                let text = left.display(c).unwrap();
                let other = right.display(c).unwrap();
                assert!(left.equals(right, c).unwrap(), "{text} and {other}");
                let again = rebuild(left, c);
                let shown = again.display(c).unwrap();
                assert!(again.equals(left, c).unwrap(), "{text} became {shown}");
                let mut found = [false; KEPT.len()];
                note_kept(left, &mut found, c);
                for (count, found) in kept.iter_mut().zip(found) {
                    *count += usize::from(found);
                }
                compared += 1;
            }
            (Err(left), Err(right)) => {
                let division = ErrorKind::Fault(FaultKind::DivisionByZero);
                assert_eq!((left.kind(), right.kind()), (division, division));
            }
            _ => panic!("{left:?} and {right:?}"),
        });
    }
    for ((name, least), count) in KEPT.iter().zip(kept) {
        assert!(count >= *least, "{name}: {count}");
    }
}

// ---------------------------------------------------------------------------
// Nested scoped calls

/// The text of `layers` layers around `core`; `layer` writes the layer with
/// the given index around a text.
fn nest(core: &str, layers: usize, layer: impl Fn(&str, usize) -> String) -> String {
    (0..layers).fold(String::from(core), |inner, index| layer(&inner, index))
}

/// The nested part is in a branch of a `piecewise`.
fn branch(inner: &str, i: usize) -> String {
    format!(
        "piecewise(x > {i}, {inner} + 1/(x - {}), 1/(y - {i}))",
        i + 1
    )
}

/// The nested part is in the condition of a `piecewise`.
fn condition(inner: &str, i: usize) -> String {
    format!("piecewise({inner} > {i}, 1/(x - {}), 1/(y - {i}))", i + 1)
}

/// The nested part is in the target of a `substitute`.
fn target(inner: &str, i: usize) -> String {
    format!("substitute({inner} + 1/(x - {}), x = y + {i})", i + 1)
}

/// The nested part is the value that a `substitute` binds.
fn value(inner: &str, i: usize) -> String {
    format!("substitute(1/(t - {i}), t = {inner})")
}

/// The nested part is in a `piecewise` below a `derivative`.
fn derivative(inner: &str, i: usize) -> String {
    format!(
        "derivative(piecewise(x > {i}, {inner}, 1/(x - {})), x, 1)",
        i + 1
    )
}

/// `layer` cancelled in each layer: 0 times it, beside `x`.
fn zero_in(layer: fn(&str, usize) -> String) -> impl Fn(&str, usize) -> String {
    move |inner, i| format!("(0*{} + x)", layer(inner, i))
}

/// `layer` cancelled in each layer: its power with the exponent 0, beside `x`.
fn one_in(layer: fn(&str, usize) -> String) -> impl Fn(&str, usize) -> String {
    move |inner, i| format!("({}^0 + x)", layer(inner, i))
}

/// A `piecewise` that holds a negative power, the core of nested derivatives.
const POLE: &str = "piecewise(x > 0, 1/x, 1)";

/// `0*derivative(derivative(...), x, 1)` of `layers` derivatives of `core`.
fn chain(core: &str, layers: usize) -> String {
    let derivatives = nest(core, layers, |inner, _| {
        format!("derivative({inner}, x, 1)")
    });
    format!("0*{derivatives}")
}

/// The text of a nested shape with the given number of layers.
type Text<'a> = &'a dyn Fn(usize) -> String;

/// The request `operation` on `input`, with its operands.
fn nested_request(operation: &str, input: &str) -> Request {
    let variable = match operation {
        "f-diff" | "f-series" => "x",
        _ => "",
    };
    let request = Request::new(operation, variable, input);
    match operation {
        "f-refine" => request.with_operand("scope", "x: positive"),
        "f-subs" => request.with_operand("binding", "y = 1/2"),
        "f-ask" => request
            .with_operand("property", "real")
            .with_operand("scope", "x: real"),
        "f-series" => request
            .with_operand("center", "1/2")
            .with_operand("order", "2"),
        _ => request,
    }
}

/// The work of `operation` on `input` with every limit relaxed.
fn work(operation: &str, input: &str) -> u64 {
    const RELAXED: u64 = 1 << 40;
    let limits = Limits::new()
        .with_max_work(RELAXED)
        .with_max_input_bytes(RELAXED)
        .with_max_output_bytes(RELAXED)
        .with_max_depth(RELAXED)
        .with_max_nodes(RELAXED)
        .with_max_storage_bytes(RELAXED)
        .with_max_frames(RELAXED);
    let c = &mut Context::new(limits, CancelFlag::new());
    let outcome = execute(&nested_request(operation, input), c);
    assert!(outcome.result().is_ok(), "{operation} {input}: {outcome:?}");
    c.work_used()
}

/// Asserts that the work of `operation` grows at most 16-fold, that of a
/// fourth power, whenever the layers of the shape double, up to 32.
fn assert_growth(operation: &str, name: &str, shape: Text) {
    let mut before = work(operation, &shape(2));
    for layers in [4, 8, 16, 32] {
        let after = work(operation, &shape(layers));
        assert!(
            after <= 16 * before,
            "{operation}, {name}: {before} for {} layers and {after} for {layers}",
            layers / 2
        );
        before = after;
    }
}

// `f-refine` needs the most work of all operations on nested scoped calls: each
// `piecewise` stands in the domain condition of the next one.
#[test]
fn the_work_of_the_heaviest_nesting_grows_at_most_like_a_fourth_power() {
    let below_zero = |layers| format!("0*{}", nest("1/x", layers, condition));
    assert_growth("f-refine", "conditions below 0", &below_zero);
}

// One nesting for each way in which the work grows: about 14-fold, 9-fold,
// 4-fold and 2-fold when the layers double, with every kind of scoped call and
// every kind of witness.
#[test]
fn the_work_of_nested_scoped_calls_grows_at_most_like_a_fourth_power() {
    let differences = |layers| {
        let call = nest("1/x", layers, branch);
        format!("{call} - {call}")
    };
    let rows: [(&str, &str, Text); 9] = [
        ("f-subs", "ones of conditions", &|layers| {
            nest("1/x", layers, one_in(condition))
        }),
        ("fexpr", "zeros of conditions", &|layers| {
            nest("1/x", layers, zero_in(condition))
        }),
        ("fexpr", "ones of bound values", &|layers| {
            nest(POLE, layers, one_in(value))
        }),
        ("fexpr", "zeros of derivatives", &|layers| {
            nest(POLE, layers, zero_in(derivative))
        }),
        ("simplify", "a difference of branches", &differences),
        ("simplify", "zeros of targets", &|layers| {
            nest("1/x", layers, zero_in(target))
        }),
        ("simplify", "ones of derivatives", &|layers| {
            nest(POLE, layers, one_in(derivative))
        }),
        ("simplify", "derivatives of a scoped call", &|layers| {
            chain(POLE, layers)
        }),
        ("simplify", "derivatives of a reciprocal", &|layers| {
            chain("1/x", layers)
        }),
    ];
    for (operation, name, shape) in rows {
        assert_growth(operation, name, shape);
    }
}

// With `and` or `or` in the condition of every layer, each layer multiplies the
// work of `f-refine` and `f-subs` by a factor: about 8 for one `and`, about 40
// for an `or` in an `and`. The factors are those of release 0.2, which needs
// less work for each layer. The bounds are the work at the time of writing and
// a tenth more.
#[test]
fn the_work_of_conditions_with_connectives_stays_below_a_bound() {
    let one = |inner: &str, i| format!("and({inner} > {i}, x > {i})");
    let two = |inner: &str, i| format!("and(or({inner} > {i}, y > {i}), x > {i})");
    let nested = |connect: &dyn Fn(&str, usize) -> String, layers| {
        let call = nest("1/x", layers, |inner, i| {
            let next = i + 1;
            let condition = connect(inner, i);
            format!("piecewise({condition}, 1/(x - {next}), 1/(y - {i}))")
        });
        format!("0*{call}")
    };
    let (one, two) = (nested(&one, 5), nested(&two, 3));
    for (operation, input, bound) in [
        ("f-refine", &one, 13_300_000),
        ("f-refine", &two, 2_950_000),
        ("f-subs", &one, 13_800_000),
        ("f-subs", &two, 2_550_000),
    ] {
        let work = work(operation, input);
        assert!(work <= bound, "{operation} {input}: {work}");
    }
}

/// The line of `operation` on `input` under the default limits, written with the
/// context of the request, or the limit that the request or its line exceeds.
fn line_or_limit(operation: &str, input: &str) -> std::result::Result<String, LimitField> {
    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    let outcome = execute(&nested_request(operation, input), c);
    let limit = |error: &kalyx::Error| match error.exceeded().map(kalyx::LimitExceeded::id) {
        Some(LimitId::Field(field)) => *field,
        _ => panic!("{operation} {input}: {error:?}"),
    };
    match outcome.result() {
        Ok(_) => serialize(&outcome, c)
            .map(|line| String::from_utf8(line).unwrap())
            .map_err(|error| limit(&error)),
        Err(error) => Err(limit(error)),
    }
}

// Whether a derivative is a scoped call depends on all that is below it. A
// walk that looked for that again in every derivative of a chain would take
// twice the steps for each layer and charge no work for them, so no limit and
// no measure of the work would show it. With 60 layers it would not end, and
// that these requests answer at all is the check.
#[test]
fn a_chain_of_derivatives_is_not_walked_again_in_every_layer() {
    let kept = nest("piecewise(x > 0, x^(-1), 1)", 60, |inner, _| {
        format!("derivative({inner}, x, 1)")
    });
    for (core, expected) in [
        (POLE, format!("0*{kept}")),
        ("1/x", String::from("0*x^(-1)")),
    ] {
        let line = line_or_limit("simplify", &chain(core, 60)).unwrap();
        assert_eq!(line, format!("value\t0\t0\t0\t{expected}\n"));
    }
}

// Some nestings that exceed the default `max_work`, `max_nodes` and
// `max_depth`, among them those that the contract names. With one layer less
// they have an answer.
#[test]
fn the_default_limits_allow_a_few_layers_of_conditions() {
    let below_zero = |layers| format!("0*{}", nest("1/x", layers, condition));
    let differences = |layers| {
        let nested = nest("1/x", layers, |inner, i| {
            let other = format!("piecewise(y > {i}, 1, 1/x)");
            condition(&format!("({inner} + ({other} - {other}))"), i)
        });
        format!("0*{nested}")
    };
    let ones = |layers| nest("1/x", layers, one_in(condition));
    let connected = |layers| {
        let nested = nest("1/x", layers, |inner, i| {
            let next = i + 1;
            format!(
                "piecewise(and(or({inner} > {i}, y > {i}), x > {i}), 1/(x - {next}), 1/(y - {i}))"
            )
        });
        format!("0*{nested}")
    };
    let rows: [(&str, Text, usize, LimitField); 14] = [
        ("f-refine", &below_zero, 5, LimitField::Work),
        ("f-subs", &below_zero, 5, LimitField::Work),
        ("fexpr", &below_zero, 16, LimitField::Work),
        ("f-ask", &below_zero, 16, LimitField::Work),
        ("f-diff", &below_zero, 14, LimitField::Work),
        ("f-series", &below_zero, 15, LimitField::Nodes),
        ("f-refine", &connected, 3, LimitField::Nodes),
        ("f-subs", &connected, 2, LimitField::Nodes),
        ("fexpr", &connected, 4, LimitField::Nodes),
        ("f-ask", &connected, 4, LimitField::Nodes),
        ("f-diff", &connected, 4, LimitField::Nodes),
        ("f-series", &connected, 4, LimitField::Nodes),
        ("f-subs", &differences, 5, LimitField::Nodes),
        ("simplify", &ones, 32, LimitField::Depth),
    ];
    for (operation, shape, layers, field) in rows {
        let before = line_or_limit(operation, &shape(layers - 1));
        assert!(before.is_ok(), "{operation}: {before:?}");
        let found = line_or_limit(operation, &shape(layers));
        assert_eq!(found, Err(field), "{operation}");
    }
}

// Where no term that an operation meets holds a scoped call, nothing is paid for
// them: each of these requests needs the work that it needed in release 0.2.
// Nothing cancels in the first one, which comes close to the default `max_work`
// of 100,000 units. In the others, a factor becomes 0 beside a function call or
// beside a power of a reciprocal, a power has the exponent 0, or two terms of a
// sum become equal. `f-diff` can write a `piecewise` of its own around a
// derivative with a negative power, and needs more work then.
#[test]
fn a_request_without_a_scoped_call_needs_the_work_of_release_0_2() {
    let factors: Vec<String> = (1..=15).map(|i| format!("(x + {i})")).collect();
    let quotient = format!("x/({})", factors.join("*"));
    for (operation, variable, input, work) in [
        ("f-diff", "x", quotient.as_str(), 98_466),
        ("fexpr", "", "sin(0/x)*log(y)", 151),
        ("fexpr", "", "y*sin(0/x)*log(1/(y + 1))*log(z) + z", 430),
        ("f-diff", "z", "z*(exp(0/x) - 1)*(1 + log(y))", 347),
        ("fexpr", "", "0/(x^(-2)*y^(-2))", 303),
        ("fexpr", "", "y + 0/(x^(-2)*z^(-2))", 448),
        ("fexpr", "", "0/log(y)^(-2)", 139),
        ("fexpr", "", "(0/x + 1/x^(-2))^0", 188),
        ("fexpr", "", "log(v)*(1/y + 0/z) - log(v)*(1/y)", 570),
        ("fexpr", "", "u + log(v)*(1/y + 0/z) - log(v)*(1/y)", 618),
        ("f-refine", "", "sin((sqrt(w^2) - w)/x)*log(y)", 577),
    ] {
        let c = &mut Context::new(Limits::new(), CancelFlag::new());
        let mut request = Request::new(operation, variable, input);
        if operation == "f-refine" {
            request = request.with_operand("scope", "w: positive");
        }
        let outcome = execute(&request, c);
        assert!(outcome.result().is_ok(), "{input}: {outcome:?}");
        assert_eq!(c.work_used(), work, "{operation} of {input}");
    }
}

// One cancelled call, not nested, in the condition of another call exceeds
// `max_nodes` when `f-subs` builds the domain of that condition, although the
// bound symbol does not occur.
#[test]
fn one_cancelled_call_in_a_condition_can_exceed_a_default_limit() {
    let input = "piecewise(or(0*piecewise(t > 0, 1, 1/t) > 0, y > 0), 3, 4)";
    let request = Request::new("f-subs", "", input).with_operand("binding", "x = 0");
    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    let outcome = execute(&request, c);
    let error = outcome.result().as_ref().unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(*exceeded.id(), LimitId::Field(LimitField::Nodes));
}
