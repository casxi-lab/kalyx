//! Unit tests of the free names of compiled units: the examples of the
//! contract, each node and each scope, the charges and the limits, deep
//! nesting, and random terms and programs.

use std::collections::BTreeSet;
use std::sync::atomic::Ordering;

use super::tests::{
    ENTRIES, Entry, Unit, Writer, cancelled_after, described, nested, on_a_small_stack, parse,
    parse_with, under,
};
use super::{
    CompiledCall, CompiledExpr, CompiledNode, CompiledProgram, FnBody, FunctionDefinition,
    LiteralExpr, ProgExpr, Stmt, SyntaxExpr,
};
use crate::context::Storage;
use crate::syntax::UserCallTable;
use crate::test_support::Sequence;
use crate::{
    Context, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits, Result,
};

use Entry::{Call, Expression, Function, Program};

// ---------------------------------------------------------------------------
// Helpers

/// The unit of `source`, which may call `f` and `x` of one parameter.
fn unit(entry: Entry, source: &str) -> Unit {
    let mut calls = UserCallTable::new();
    calls.insert("f", 1);
    calls.insert("x", 1);
    match parse_with(entry, &calls, source, &mut under(Limits::new())) {
        Ok(unit) => unit,
        Err(error) => panic!("{source}: {error}"),
    }
}

fn free_names(unit: &Unit, context: &mut Context) -> Result<Vec<String>> {
    match unit {
        Unit::Expression(unit) => unit.free_names(context),
        Unit::Function(unit) => unit.free_names(context),
        Unit::Program(unit) => unit.free_names(context),
        Unit::Call(unit) => unit.free_names(context),
    }
}

/// Checks that the free names of `source` are those of `expected`, in order and
/// with a space between them, and that [`Rules`] finds them too.
fn check(cases: &[(Entry, &str, &str)]) {
    for (entry, source, expected) in cases {
        let unit = unit(*entry, source);
        let found = free_names(&unit, &mut under(Limits::new())).unwrap();
        assert_eq!(found.join(" "), *expected, "{source}");
        assert_eq!(Rules::names(&unit).0, found, "{source}");
    }
}

type Names = BTreeSet<String>;

fn nodes(unit: &Unit) -> &[CompiledNode] {
    match unit {
        Unit::Expression(unit) => &unit.nodes,
        Unit::Function(unit) => &unit.nodes,
        Unit::Program(unit) => &unit.nodes,
        Unit::Call(unit) => &unit.nodes,
    }
}

/// Every symbol of `unit`, hidden or not.
fn symbols(unit: &Unit) -> Names {
    let names = nodes(unit).iter().filter_map(|node| match node {
        CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(SyntaxExpr::Symbol(name)))) => {
            Some(name.clone())
        }
        _ => None,
    });
    names.collect()
}

/// The rules of the contract, followed as it states them: by recursion, with a
/// copy of the names that hide others in every scope.
struct Rules<'a> {
    nodes: &'a [CompiledNode],
    /// Every symbol of the unit, to hide those of a polynomial.
    symbols: Names,
    /// The nodes visited, the parameters among them.
    visited: u64,
    /// The symbols and the functions that a name around them hides.
    hidden: u64,
}

impl<'a> Rules<'a> {
    /// The free names of `unit` in order, and the rules with their counts.
    fn names(unit: &'a Unit) -> (Vec<String>, Self) {
        let mut rules = Self {
            nodes: nodes(unit),
            symbols: symbols(unit),
            visited: 0,
            hidden: 0,
        };
        let none = &Names::new();
        let names = match unit {
            Unit::Expression(_) | Unit::Program(_) => rules.read(rules.nodes.len() - 1, none, none),
            Unit::Function(unit) => {
                rules.visited += 1;
                rules.function(&unit.definition, none, none)
            }
            Unit::Call(unit) => {
                rules.visited += 1;
                let mut names = rules.read_all(&unit.args, none, none);
                names.insert(unit.name.clone());
                names
            }
        };
        (names.into_iter().collect(), rules)
    }

    fn read_all(&mut self, nodes: &[usize], locals: &Names, variables: &Names) -> Names {
        let names = nodes.iter();
        names
            .flat_map(|node| self.read(*node, locals, variables))
            .collect()
    }

    fn function(
        &mut self,
        definition: &FunctionDefinition,
        locals: &Names,
        variables: &Names,
    ) -> Names {
        self.visited += definition.params.len() as u64;
        let mut inside = locals.clone();
        inside.extend(definition.params.iter().cloned());
        let body = match definition.body {
            FnBody::Immediate(body) => body,
            FnBody::Delayed(body) => {
                inside.insert(definition.name.clone());
                body
            }
        };
        self.read(body, &inside, variables)
    }

    /// The name `name` unless it is `hidden`.
    fn unless(&mut self, hidden: bool, name: &str) -> Option<String> {
        self.hidden += u64::from(hidden);
        (!hidden).then(|| name.to_owned())
    }

    /// The names of the node `node`, where `locals` hide symbols and functions
    /// and `variables` hide symbols.
    fn read(&mut self, node: usize, locals: &Names, variables: &Names) -> Names {
        const REGISTERED: [&str; 11] = [
            "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs",
        ];
        self.visited += 1;
        let nodes = self.nodes;
        let node = &nodes[node];
        let held = described(node).1;
        match node {
            CompiledNode::Value(ProgExpr::Call { name, .. }) => {
                let mut names = self.read_all(&held, locals, variables);
                names.extend(self.unless(locals.contains(name), name));
                names
            }
            CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(expr))) => match expr {
                SyntaxExpr::Symbol(name) => {
                    let hidden = locals.contains(name) || variables.contains(name);
                    self.unless(hidden, name).into_iter().collect()
                }
                SyntaxExpr::Call { name, .. } => {
                    let mut names = self.read_all(&held, locals, variables);
                    if !REGISTERED.contains(&name.as_str()) {
                        names.extend(self.unless(locals.contains(name), name));
                    }
                    names
                }
                SyntaxExpr::Substitute { bindings, .. } => {
                    let mut inside = variables.clone();
                    inside.extend(bindings.iter().map(|(name, _)| name.clone()));
                    let mut names = self.read(held[0], locals, &inside);
                    names.extend(self.read_all(&held[1..], locals, variables));
                    names
                }
                SyntaxExpr::RealRoot { .. } | SyntaxExpr::ComplexRoot { .. } => {
                    let mut names = self.read(held[0], locals, &self.symbols.clone());
                    names.extend(self.read(held[1], locals, variables));
                    names
                }
                _ => self.read_all(&held, locals, variables),
            },
            CompiledNode::Statement(Stmt::LocalFn(definition)) => {
                self.function(definition, locals, variables)
            }
            CompiledNode::Statement(Stmt::For { var, source, body }) => {
                let mut names = self.read(*source, locals, variables);
                let mut inside = locals.clone();
                inside.insert(var.clone());
                names.extend(self.read(*body, &inside, variables));
                names
            }
            CompiledNode::Block(_) => {
                let mut locals = locals.clone();
                let mut names = Names::new();
                for statement in held {
                    names.extend(self.read(statement, &locals, variables));
                    if let CompiledNode::Statement(
                        Stmt::Let { name, .. } | Stmt::LocalFn(FunctionDefinition { name, .. }),
                    ) = &nodes[statement]
                    {
                        locals.insert(name.clone());
                    }
                }
                names
            }
            _ => self.read_all(&held, locals, variables),
        }
    }
}

// ---------------------------------------------------------------------------
// Examples

#[test]
fn the_examples_of_the_contract_have_their_free_names() {
    check(&[
        (Expression, "a*x + b", "a b x"),
        (Program, r#"{ [1 + 2, "hi", true, pi] }"#, ""),
        (Program, "program { let a = a + 1; a * b }", "a b"),
        (Program, "program { let a = 10; a + 5 }", ""),
        (Program, "program { let unused = k + 1; 42 }", "k"),
        (Function, "fn f(x, y) = x^2 + y + a + sin(x)", "a"),
        (
            Program,
            "program { let acc = init; for j in xs do { let t = j + step }; \
             if j == 0 then { return acc } else { return fallback } }",
            "fallback init j step xs",
        ),
        (
            Function,
            "fn fac(n) := { if n == 0 then { return base } else \
             { let p = call fac(n - 1); return n * p } }",
            "base",
        ),
        (Call, "call affine(z)", "affine z"),
        (
            Program,
            "program { fn helper(u) = u + k; let r = call helper(2); return call g(r) }",
            "g k",
        ),
        (
            Program,
            "program { let n = run col-len(xs); run iter-range(0, n) }",
            "xs",
        ),
        (Function, "fn read() := { run col-field(r, field) }", "r"),
        (
            Program,
            "program { fn dec(x) = x - k; let s = run iter-map(xs, inc); run iter-map(s, dec) }",
            "inc k xs",
        ),
    ]);
}

// The terms whose free symbols the Lean specification checks. The order of the
// last `derivative` is a symbol, so it has no term.
#[test]
fn the_terms_of_the_specification_have_their_free_names() {
    check(&[
        (Expression, "pi", ""),
        (Expression, "root(x^3 - x - 1, 0)", ""),
        (Expression, "croot(x^3 + 2, 0)", ""),
        (Expression, "sin(x + y)", "x y"),
        (Expression, "piecewise(x > 0, y, z)", "x y z"),
        (Expression, "piecewise(pi > 0, 1, 2)", ""),
        (
            Program,
            "{ if and(true, defined(x)) then { 1 } else { 2 } }",
            "x",
        ),
        (
            Program,
            "{ if and(x < y, is_real(z)) then { 1 } else { 2 } }",
            "x y z",
        ),
        (
            Program,
            "{ if and(not(x == 0), or(is_positive(y), defined(z))) then { 1 } else { 2 } }",
            "x y z",
        ),
        (Expression, "derivative(pi, x, 1)", ""),
        (Expression, "derivative(x^2, x, 1)", "x"),
        (Expression, "derivative(pi, x, y)", "y"),
        (Expression, "substitute(x^2, x = 2)", ""),
        (Expression, "substitute(x + y, x = z)", "y z"),
        (Expression, "substitute(x^2, x = x + 1)", "x"),
        (
            Expression,
            "substitute(substitute(x + y + z, x = y), x = 2, y = z)",
            "z",
        ),
    ]);
}

#[test]
fn what_a_name_is_in_the_unit_decides_whether_it_is_free() {
    check(&[
        (Program, "{ let a = 1; a }", ""),
        (Function, "fn f(x) = x + y", "y"),
        (Program, "{ for j in xs do { j } }", "xs"),
        (Program, "{ fn h(u) = u; call h(k) }", "k"),
        (Function, "fn f(n) := { call f(n) }", ""),
        (Function, "fn f(x) = f + x", "f"),
        (Expression, "sin + list + true + not", "list not sin true"),
        (Expression, "true + 1", "true"),
        (
            Program,
            "{ if a == 0 then { let b = 1; b } else { b } }",
            "a b",
        ),
        (
            Program,
            "{ {record: record, field: field} }",
            "field record",
        ),
        (
            Program,
            r#"{ map("payload": {inner: payload}) }"#,
            "payload",
        ),
        (Program, r#"{ let s = "a s then"; s }"#, ""),
        (Expression, "root(f(x) - 2, k)", "f k"),
        (Program, "{ run precision(k, nearest) }", "k"),
        (Program, "{ run iter-map(xs, run) }", "run xs"),
        (
            Function,
            "fn has_key() := { run col-contains(m, key) }",
            "key m",
        ),
        (
            Function,
            "fn read_then() := { run col-field(r, then) }",
            "r",
        ),
    ]);
}

// ---------------------------------------------------------------------------
// The nodes and the scopes

// Every operand has a name of its own, so one that the walk leaves out is
// missed, and one that is no operand is found.
#[test]
fn every_node_gives_the_names_of_its_operands() {
    check(&[
        (Expression, "2*pi*i + undefined", ""),
        (Expression, "-a", "a"),
        (Expression, "a^b", "a b"),
        (Expression, "a + b - c", "a b c"),
        (Expression, "a*b/c", "a b c"),
        (Expression, "rootn(a, b)", "a b"),
        (Expression, "f(a)", "a f"),
        (Expression, "piecewise(true, a, b)", "a b"),
        (Expression, "piecewise(a < b, c, d)", "a b c d"),
        (
            Expression,
            "piecewise(and(is_real(a), not(defined(b)), false), c, d)",
            "a b c d",
        ),
        (
            Expression,
            "piecewise(or(a == 1, 2 != b, c >= 3), 1, 2)",
            "a b c",
        ),
        (Expression, "derivative(a, v, b)", "a b"),
        (Expression, "substitute(a + v, v = b, w = c)", "a b c"),
        (Expression, "root(v^3, a)", "a"),
        (Expression, "croot(v^3, a)", "a"),
        (Function, "fn a(b, c) = d", "d"),
        (Function, "fn a(b, c) := { d }", "d"),
        (Call, "call a(b, call c(d))", "a b c d"),
        (Call, "call a()", "a"),
        (Program, r#"{ true; "a" }"#, ""),
        (Program, "{ [a, b] }", "a b"),
        (Program, "{ (a, b) }", "a b"),
        (Program, "{ {a: b, c: d} }", "b d"),
        (Program, r#"{ {"a": b, 1: c, true: d} }"#, "b c d"),
        (Program, "{ a; b; return c }", "a b c"),
        (Program, "{ let a = b }", "b"),
        (Program, "{ fn a(b) = c; fn d(e) := { g } }", "c g"),
        (Program, "{ for a in b do { c } }", "b c"),
        (Program, "{ if a == b then { c } else { d } }", "a b c d"),
        (Program, "{ if a then { b } else { c } }", "a b c"),
        (Program, "{ call a(b, c) }", "a b c"),
        (Program, "{ run precision(a, nearest, b, c) }", "a b c"),
    ]);
}

// A name is a symbol in `u` and a function in `call u(1)`, and the scope of a
// local name holds both. After its end, and before its start, the name is that
// of something outside.
#[test]
fn a_local_name_hides_symbols_and_functions_in_its_scope() {
    check(&[
        // A `let`: from after its value to the end of the block.
        (Program, "{ let u = 1; u + 1; call u(1) }", ""),
        (Program, "{ u; let u = 1 }", "u"),
        (Program, "{ call u(1); let u = 1 }", "u"),
        (Program, "{ let u = u }", "u"),
        (Function, "fn f() := { let a = a + 1; a }", "a"),
        (Program, "{ let u = call u(1) }", "u"),
        (Program, "{ for k in l do { let u = 1; u }; u }", "l u"),
        (
            Program,
            "{ for k in l do { let u = 1; call u(1) }; call u(1) }",
            "l u",
        ),
        // A `for`: in its body alone.
        (Program, "{ for u in l do { u; call u(1) } }", "l"),
        (Program, "{ for u in u do { 1 } }", "u"),
        (Program, "{ for u in call u(1) do { 1 } }", "u"),
        (Program, "{ for u in l do { 1 }; u }", "l u"),
        (Program, "{ for u in l do { 1 }; call u(1) }", "l u"),
        // Every parameter, in the body of its function.
        (Program, "{ fn h(u, v, w) = u + v + w }", ""),
        (Program, "{ fn h(u, v) := { u; call v(1); call u(1) } }", ""),
        (Program, "{ fn h(u) = 1; u }", "u"),
        (Program, "{ fn h(u) := { 1 }; call u(1) }", "u"),
        // A local function: after its definition, and in its own body when
        // that is a block.
        (Program, "{ fn u(a) = a; u; call u(1) }", ""),
        (Program, "{ fn u(a) := { u; call u(1) } }", ""),
        (Program, "{ fn u(a) = u }", "u"),
        (Program, "{ fn x(a) = x(a) }", "x"),
        (Program, "{ u; fn u(a) = a }", "u"),
        (Program, "{ call u(1); fn u(a) = a }", "u"),
        (
            Program,
            "{ for k in l do { fn u(a) = a }; u + 1; call u(1) }",
            "l u",
        ),
        (Function, "fn u(a) := { u; call u(1) }", ""),
        (Function, "fn x(a) = x(a) + x", "x"),
        // Neither branch of an `if` hides anything in the other.
        (
            Program,
            "{ if u then { let v = 1 } else { let u = 1; v } }",
            "u v",
        ),
        // The end of an inner scope does not end the outer one.
        (
            Program,
            "{ let u = 1; for k in l do { let u = 2; u }; u; call u(1) }",
            "l",
        ),
        (Program, "{ let u = 1; for u in l do { u }; u }", "l"),
        (Program, "{ let u = 1; fn h(u) = u; u }", ""),
        (Program, "{ let u = 1; let u = 2; u }", ""),
    ]);
}

// The names of a `substitute` hide symbols in its target alone, and the values
// are read together, outside it. No symbol of a polynomial is free, and none
// hides the same symbol outside the `root`. An operand may be read before or
// after another, so a scope stands on either side of what it must not reach.
#[test]
fn a_variable_hides_symbols_and_no_functions() {
    check(&[
        (Expression, "substitute(x(1) + x, x = 2)", "x"),
        (Expression, "root(x(1) - x, 0)", "x"),
        (Function, "fn g(u) = substitute(x(u) + x, x = 2)", "x"),
        (Expression, "croot(x(1) - x, 0)", "x"),
        (Expression, "substitute(f(a), f = 1)", "a f"),
        (Expression, "substitute(a + b, b = 1, a = 2)", ""),
        (Expression, "substitute(1, a = b, b = a)", "a b"),
        (Expression, "substitute(a, a = 1) + a", "a"),
        (Expression, "a + substitute(a, a = 1)", "a"),
        (
            Expression,
            "substitute(substitute(a, a = 1) + a, a = 2)",
            "",
        ),
        (
            Expression,
            "substitute(a + substitute(a, a = 1), a = 2)",
            "",
        ),
        (Expression, "substitute(substitute(b, a = a), a = 2)", "b"),
        (Expression, "root(a*b, 0)", ""),
        (Expression, "root(a^2, 0) + a", "a"),
        (Expression, "a + croot(a^2, 0)", "a"),
        (Expression, "root(root(a, b) + croot(a, c), d)", "d"),
        (
            Expression,
            "root(substitute(x(a), a = f(b) + c) + derivative(a, a, d), 0)",
            "f x",
        ),
        // Conditions and collections are parts of the polynomial like any other.
        (
            Expression,
            "root(piecewise(and(a < 1, not(defined(a))), -a, substitute(a, b = 1)), 0)",
            "",
        ),
        (Program, "{ root([a, {k: a}, {1: a}], 0) }", ""),
        (Expression, "derivative(f(a), f, 1)", "a f"),
        // A local name stays hidden after a variable of the same name.
        (Function, "fn h(a) = substitute(a, a = b) + a", "b"),
        (Function, "fn h(a) = a + substitute(a, a = b)", "b"),
        (Program, "{ let a = 1; root(a^2, 0) + a }", ""),
    ]);
}

// Neither an entry of the table nor a local name makes a built-in head a name.
// The symbol of the same spelling is one, unless the local name hides it.
#[test]
fn the_head_of_a_built_in_call_is_no_name() {
    let heads = [
        "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs", "list", "tuple",
    ];
    for head in heads {
        let mut calls = UserCallTable::new();
        calls.insert(head, 1);
        for (source, expected) in [
            (format!("{{ {head}(a) }}"), vec!["a"]),
            (format!("{{ {head}(a) + {head} }}"), vec!["a", head]),
            (
                format!("{{ let {head} = 1; {head}(a) + {head} }}"),
                vec!["a"],
            ),
        ] {
            let context = &mut under(Limits::new());
            let unit = parse_with(Program, &calls, &source, context).unwrap();
            let mut expected = expected;
            expected.sort_unstable();
            assert_eq!(free_names(&unit, context).unwrap(), expected, "{source}");
        }
    }
}

#[test]
fn names_are_distinct_and_in_the_order_of_their_bytes() {
    check(&[(
        Expression,
        "b + a*b + a1 + aa + a_ + A + _a + Z*b + a",
        "A Z _a a a1 a_ aa b",
    )]);
}

// ---------------------------------------------------------------------------
// The charges and the limits

/// Units with the nodes that the walk visits, a parameter among them and
/// neither a word nor a program, and with the count and the bytes of their
/// names.
const COSTS: [(Entry, &str, u64, u64, u64); 6] = [
    (Expression, "f(x) + sin(yy)", 5, 3, 4),
    (Function, "fn h(u, v) = u + w", 6, 1, 1),
    (
        Function,
        "fn h(u, v) := { let w = u + zeta; return w }",
        10,
        1,
        4,
    ),
    (
        Program,
        "program { for k in s do { fn h(u) = u + k }; call h(k) }",
        12,
        3,
        3,
    ),
    (Call, "call inc(xs, run col-field(r, name))", 4, 3, 6),
    (Program, "{ 1 }", 3, 0, 0),
];

/// The temporary that a request holds meanwhile.
const HELD: Storage = Storage::new(2, 16);

/// The free names of `unit` in `context`, with the temporary `HELD` reserved,
/// after the check that what the request retains is the same afterwards.
fn request(unit: &Unit, context: &mut Context) -> Result<Vec<String>> {
    let held = context.reserve(HELD).unwrap();
    let names = free_names(unit, context);
    assert_eq!(context.retained(), HELD);
    context.release(held);
    names
}

// Under one unit less than it needs, and when it is cancelled at any of its
// charges, the walk fails and returns no names.
#[test]
fn the_walk_charges_one_unit_for_every_node_that_it_visits() {
    for (entry, source, visited, _, _) in COSTS {
        let unit = unit(entry, source);
        assert_eq!(Rules::names(&unit).1.visited, visited, "{source}");
        let (mut c, polls) = cancelled_after(u64::MAX);
        request(&unit, &mut c).unwrap();
        assert_eq!(c.work_used(), visited, "{source}");
        assert_eq!(polls.load(Ordering::SeqCst), visited, "{source}");
        for allowed in 0..visited {
            let error = request(&unit, &mut cancelled_after(allowed).0).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "{source}: {allowed}");
        }
        let limits = |work| Limits::new().with_max_work(work);
        request(&unit, &mut under(limits(visited))).unwrap();
        for budget in 0..visited {
            let error = request(&unit, &mut under(limits(budget))).unwrap_err();
            let exceeded = error.exceeded().unwrap();
            let field = LimitId::Field(LimitField::Work);
            assert_eq!(exceeded.id(), &field, "{source}: {budget}");
        }
    }
}

// The names cost a node and their bytes each, beside what the request retains.
#[test]
fn the_names_are_checked_against_the_limits_of_a_value() {
    for (entry, source, _, count, bytes) in COSTS {
        let unit = unit(entry, source);
        let (nodes, bytes) = (HELD.nodes + count, HELD.bytes + bytes);
        let limits = |nodes, bytes| {
            let limits = Limits::new().with_max_nodes(nodes);
            under(limits.with_max_storage_bytes(bytes))
        };
        request(&unit, &mut limits(nodes, bytes)).unwrap();
        if count == 0 {
            continue;
        }
        for (mut c, field, amount) in [
            (limits(nodes - 1, bytes), LimitField::Nodes, nodes),
            (limits(nodes, bytes - 1), LimitField::StorageBytes, bytes),
        ] {
            let error = request(&unit, &mut c).unwrap_err();
            let exceeded = error.exceeded().unwrap();
            assert_eq!(exceeded.id(), &LimitId::Field(field), "{source}");
            let amount = LimitAmount::Required(amount);
            assert_eq!(exceeded.amount(), amount, "{source}");
            assert_eq!(exceeded.scope(), Some(LimitScope::Value), "{source}");
        }
    }
}

#[test]
fn a_unit_without_the_nodes_that_it_names_is_an_internal_fault() {
    let call = CompiledCall {
        name: String::from("f"),
        args: vec![0],
        nodes: Vec::new(),
    };
    for unit in [
        Unit::Expression(CompiledExpr { nodes: Vec::new() }),
        Unit::Program(CompiledProgram { nodes: Vec::new() }),
        Unit::Call(call),
    ] {
        let error = free_names(&unit, &mut under(Limits::new())).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    }
}

// ---------------------------------------------------------------------------
// Deep nesting

// A unit whose scopes are 20,000 deep is walked without recursion. In the loops
// each scope adds a name of its own, and copying the names of the scopes around
// at each of them would copy 200 million.
#[test]
fn deep_units_have_their_free_names_on_a_2_mib_stack() {
    const DEPTH: usize = 20_000;
    on_a_small_stack(|| {
        let loops: String = (0..DEPTH)
            .map(|level| format!("{{ for k{level} in s do "))
            .collect();
        let loops = format!("{loops}{{ k0 + k19999 + t }}{}", " }".repeat(DEPTH));
        let commands = nested("run iter-list(", DEPTH, "a", ")");
        for (entry, source, expected) in [
            (Program, loops, "s t"),
            (
                Program,
                nested("{ fn h(u) := ", DEPTH, "{ call h(u + t) }", " }"),
                "t",
            ),
            (
                Program,
                nested("{ if a then ", DEPTH, "{ b }", " else { c } }"),
                "a b c",
            ),
            (Program, format!("{{ {commands} }}"), "a"),
            (
                Expression,
                nested("substitute(", DEPTH, "a + b", " + c, a = a + 1)"),
                "a b c",
            ),
            (Expression, nested("root(", DEPTH, "a", " + b, b)"), "b"),
            (Function, format!("fn h(x) = {}a", "-".repeat(DEPTH)), "a"),
            (Call, nested("call h(", DEPTH, "a", ")"), "a h"),
        ] {
            let limits = Limits::new()
                .with_max_input_bytes(u64::MAX)
                .with_max_nodes(u64::MAX)
                .with_max_work(u64::MAX)
                .with_max_depth(u64::MAX);
            let start = &source[..source.len().min(40)];
            let unit = parse(entry, &source, &mut under(limits)).unwrap();
            let names = free_names(&unit, &mut under(limits)).unwrap();
            assert_eq!(names.join(" "), expected, "{start}");
        }
    });
}

// ---------------------------------------------------------------------------
// Random terms and programs

/// The symbols of a random term. Those after the first three are heads and
/// words of the grammar elsewhere.
const SYMBOLS: [&str; 9] = ["x", "y", "z", "sin", "list", "not", "true", "run", "let"];

/// The text of a random expression, whose operands stand in parentheses. It
/// may have no term, for example when it divides by zero.
fn random_expression(random: &mut Sequence, depth: usize) -> String {
    if depth == 0 || random.index(6) == 0 {
        let symbol = *random.pick(&SYMBOLS);
        return match random.index(12) {
            0 | 1 => random.pick(&["0", "1", "2", "3/2", "-1"]).to_string(),
            2 => random.pick(&["pi", "i"]).to_string(),
            3 => {
                let (head, polynomial, index) = *random.pick(&[
                    ("root", "s^3 - s - 1", 0),
                    ("root", "s^5 - 4*s + 1", 1),
                    ("croot", "s^3 - s - 1", 1),
                    ("croot", "s^4 + s + 1", 0),
                ]);
                format!("{head}({}, {index})", polynomial.replace('s', symbol))
            }
            _ => symbol.to_owned(),
        };
    }
    let kind = random.index(12);
    let mut operand = || random_expression(random, depth - 1);
    let (a, b) = (operand(), operand());
    let (first, second) = (*random.pick(&SYMBOLS[..5]), *random.pick(&SYMBOLS[5..]));
    match kind {
        0 | 1 => format!("({a}) + ({b})"),
        2 => format!("({a}) - ({b})"),
        3 | 4 => format!("({a})*({b})"),
        5 => format!("({a})/({b})"),
        6 => format!("({a})^{}", random.pick(&["2", "3", "(-1)"])),
        7 => format!(
            "{}({a})",
            random.pick(&["sin", "exp", "log", "abs", "sqrt"])
        ),
        8 => {
            let condition = random_condition(random, depth - 1);
            format!("piecewise({condition}, {a}, {b})")
        }
        9 => format!(
            "derivative({a}, {}, {})",
            random.pick(&[first, second]),
            random.index(3)
        ),
        10 => format!("substitute({a}, {first} = {b})"),
        _ => {
            let c = random_expression(random, depth - 1);
            format!("substitute({a}, {second} = {b}, {first} = {c})")
        }
    }
}

fn random_condition(random: &mut Sequence, depth: usize) -> String {
    let below = depth.saturating_sub(1);
    match random.index(if depth == 0 { 4 } else { 6 }) {
        0 => {
            let head = *random.pick(&["defined", "is_real", "is_positive"]);
            format!("{head}({})", random_expression(random, depth))
        }
        4 => format!("not({})", random_condition(random, below)),
        5 => {
            let head = *random.pick(&["and", "or"]);
            let (a, b) = (
                random_condition(random, below),
                random_condition(random, below),
            );
            format!("{head}({a}, {b})")
        }
        _ => {
            let relation = *random.pick(&["==", "!=", "<", ">="]);
            let (a, b) = (
                random_expression(random, depth),
                random_expression(random, depth),
            );
            format!("({a}) {relation} ({b})")
        }
    }
}

/// The unit of the expression `source`, read without user functions.
fn expression(source: &str) -> Unit {
    let limits = Limits::new().with_max_work(u64::MAX);
    parse_with(
        Expression,
        &UserCallTable::new(),
        source,
        &mut under(limits),
    )
    .unwrap()
}

/// The place of `node` among the constructs that the test below counts.
fn counted(node: &CompiledNode) -> Option<usize> {
    let CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(node))) = node else {
        return None;
    };
    match node {
        SyntaxExpr::RealRoot { .. } => Some(0),
        SyntaxExpr::ComplexRoot { .. } => Some(1),
        SyntaxExpr::Piecewise { .. } => Some(2),
        SyntaxExpr::Derivative { .. } => Some(3),
        SyntaxExpr::Substitute { .. } => Some(4),
        _ => None,
    }
}

// The display text of a term reads back as the term, so its free names are the
// free symbols of the term. The text that the term was read from can have more:
// building the term takes names out, as in `x - x`, and adds none.
#[test]
fn seeded_10000_random_terms_have_their_free_symbols_as_free_names() {
    let mut random = Sequence::new(0x5EED_0000_0306_0001);
    let limits = Limits::new().with_max_work(10_000_000);
    let (mut terms, mut rejected, mut reduced) = (0, 0, 0);
    // The displayed terms with a construct, and those with a symbol free.
    let mut constructs = [0_u32; 5];
    let mut free = [0_u32; SYMBOLS.len()];
    while terms < 10_000 {
        let depth = random.index(4);
        let source = random_expression(&mut random, depth);
        let c = &mut under(limits);
        let Ok(term) = crate::parse(&source, c) else {
            rejected += 1;
            continue;
        };
        terms += 1;
        let expected = term.free_symbols(c).unwrap();
        let text = term.display(c).unwrap();
        let displayed = expression(&text);
        let names = free_names(&displayed, c).unwrap();
        assert_eq!(names, expected, "{source}: {text}");
        let written = expression(&source);
        let names = free_names(&written, c).unwrap();
        assert_eq!(names, Rules::names(&written).0, "{source}");
        let kept = expected.iter().all(|name| names.contains(name));
        assert!(kept, "{source}: {names:?}, {text}: {expected:?}");
        reduced += u32::from(names != expected);
        let kinds: BTreeSet<usize> = nodes(&displayed).iter().filter_map(counted).collect();
        for kind in kinds {
            constructs[kind] += 1;
        }
        for (count, name) in free.iter_mut().zip(SYMBOLS) {
            *count += u32::from(expected.iter().any(|symbol| symbol == name));
        }
    }
    let counts = format!("{rejected} rejected, {reduced} reduced, {constructs:?}, {free:?}");
    assert!(rejected < terms && reduced >= 100, "{counts}");
    assert!(constructs.iter().all(|count| *count >= 100), "{counts}");
    assert!(free.iter().all(|count| *count >= 100), "{counts}");
}

#[test]
fn seeded_2000_written_programs_have_the_free_names_of_the_rules() {
    let mut writer = Writer::new(0x5EED_0000_0306_0004);
    // The units of each entry point with a free name, and with a hidden one.
    let mut outcomes = [[0_u32; 2]; 4];
    for round in 0..2_000 {
        let entry = ENTRIES[round % 4];
        let source = writer.write(entry, 1 + round / 4 % 3);
        let unit = parse(entry, &source, &mut under(Limits::new())).unwrap();
        let c = &mut under(Limits::new());
        let names = free_names(&unit, c).unwrap();
        let (expected, rules) = Rules::names(&unit);
        assert_eq!(names, expected, "{source:?}");
        assert_eq!(c.work_used(), rules.visited, "{source:?}");
        let [free, hidden] = &mut outcomes[round % 4];
        *free += u32::from(!names.is_empty());
        *hidden += u32::from(rules.hidden > 0);
    }
    let least = outcomes.iter().flatten().min();
    assert!(least >= Some(&20), "{outcomes:?}");
}
