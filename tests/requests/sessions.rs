//! Sessions whose last request reads what the lines before it have bound,
//! assumed or defined, each beside two requests that need no session: the last
//! one alone, which has another outcome there, and the same calculation
//! with everything written out, which has the outcome of the session. The tests
//! of the program `kalyx` and those of the crate `repl/` read the same table.

#![allow(
    dead_code,
    reason = "the tests of the program `kalyx` read no line of the session"
)]

use super::requests::Row;

/// A session and its two requests without one.
pub struct Pair {
    /// The lines of the session, each with the line of its outcome.
    pub session: &'static [(&'static str, &'static str)],
    /// The last request of the session where there is none.
    pub alone: Row,
    /// The same calculation as one request that holds all that it reads.
    pub same: Row,
    /// `same` as a line of the session.
    pub same_line: &'static str,
}

/// The sessions.
pub const PAIRS: [Pair; 24] = [
    // Names of the session in the input and in the operands by role.
    Pair {
        session: &[
            ("let a = 1/3", "committed\t0\t0\t0\t1\tterm\t1/3\t-\t-\n"),
            ("eval a + 1/6", "value\t0\t1\t0\t1/2\n"),
        ],
        alone: (
            &["eval", "a + 1/6"],
            "eval\t\ta + 1/6",
            1,
            "error\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-\teval requires a closed term, and the input holds a free symbol, which has no value\n",
        ),
        same: (
            &["program", "{ let a = 1/3; a + 1/6 }"],
            "program\t\t{ let a = 1/3; a + 1/6 }",
            0,
            "value\t0\t0\t0\t1/2\n",
        ),
        same_line: "program { let a = 1/3; a + 1/6 }",
    },
    Pair {
        session: &[
            (
                "let p = x + 1",
                "committed\t0\t0\t0\t1\tterm\t1 + x\t-\t-\n",
            ),
            ("--var x expand p^2", "value\t0\t1\t0\t1 + 2*x + x^2\n"),
        ],
        alone: (
            &["expand", "x", "p^2"],
            "expand\tx\tp^2",
            1,
            "error\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-\ta symbol other than the variable of the polynomial ring\n",
        ),
        same: (
            &["expand", "x", "(x + 1)^2"],
            "expand\tx\t(x + 1)^2",
            0,
            "value\t0\t0\t0\t1 + 2*x + x^2\n",
        ),
        same_line: "--var x expand (x + 1)^2",
    },
    Pair {
        session: &[
            (
                "let L = list(5, 7, \"a\")",
                "committed\t0\t0\t0\t1\tlist\tlist(5, 7, \"a\")\t-\t-\n",
            ),
            (
                "col-elem L; position=2",
                "answer\t0\t1\t0\ttext\t\"a\"\t-\t-\n",
            ),
        ],
        alone: (
            &["--operand", "position=2", "col-elem", "L"],
            "col-elem\t\tL\t\tposition=2",
            1,
            "error\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-\tthe symbol has no value: this entry runs a request without a session\n",
        ),
        same: (
            &["--operand", "position=2", "col-elem", "list(5, 7, \"a\")"],
            "col-elem\t\tlist(5, 7, \"a\")\t\tposition=2",
            0,
            "answer\t0\t0\t0\ttext\t\"a\"\t-\t-\n",
        ),
        same_line: "col-elem list(5, 7, \"a\"); position=2",
    },
    Pair {
        session: &[
            (
                "let L = list(1, 2)",
                "committed\t0\t0\t0\t1\tlist\tlist(1, 2)\t-\t-\n",
            ),
            (
                "program { let t = 0; for k in L do { let t = t + k }; t }",
                "value\t0\t1\t0\t3\n",
            ),
        ],
        alone: (
            &[
                "program",
                "{ let t = 0; for k in L do { let t = t + k }; t }",
            ],
            "program\t\t{ let t = 0; for k in L do { let t = t + k }; t }",
            1,
            "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\ta loop goes through an iterator, a list or a tuple\n",
        ),
        same: (
            &[
                "program",
                "{ let L = list(1, 2); let t = 0; for k in L do { let t = t + k }; t }",
            ],
            "program\t\t{ let L = list(1, 2); let t = 0; for k in L do { let t = t + k }; t }",
            0,
            "value\t0\t0\t0\t3\n",
        ),
        same_line: "program { let L = list(1, 2); let t = 0; for k in L do { let t = t + k }; t }",
    },
    Pair {
        session: &[
            (
                "let s = interval Icc(0, 2)",
                "committed\t0\t0\t0\t1\treal-set\tIcc(0, 2)\t-\t-\n",
            ),
            (
                "contains s; point=1",
                "answer\t0\t1\t0\tquery\ttrue; evidence: proved\t-\t-\n",
            ),
        ],
        alone: (
            &["--operand", "point=1", "contains", "s"],
            "contains\t\ts\t\tpoint=1",
            1,
            "error\t0\t0\t0\tSyntax\t0..1\t-\t-\t-\t-\tunknown set or interval constructor\n",
        ),
        same: (
            &["--operand", "point=1", "contains", "Icc(0, 2)"],
            "contains\t\tIcc(0, 2)\t\tpoint=1",
            0,
            "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\t-\n",
        ),
        same_line: "contains Icc(0, 2); point=1",
    },
    Pair {
        session: &[
            (
                "--var x let q = ineq 1/x > 0",
                "committed\t0\t0\t0\t1\trelation\tcompleteness=complete; solutions=Ioi(0); domain=union(Iio(0), Ioi(0))\t-\t-\n",
            ),
            (
                "--var x rel-and q; right=x <= 3",
                "answer\t0\t1\t0\trelation\tcompleteness=complete; solutions=Ioc(0, 3); domain=union(Iio(0), Ioi(0))\t-\t-\n",
            ),
        ],
        alone: (
            &["--operand", "right=x <= 3", "rel-and", "x", "q"],
            "rel-and\tx\tq\t\tright=x <= 3",
            1,
            "error-at\t0\t0\t0\tSyntax\t1..1\t-\t-\t-\t-\texpected a comparison operator\t0>ineq#0\n",
        ),
        same: (
            &["--operand", "right=x <= 3", "rel-and", "x", "1/x > 0"],
            "rel-and\tx\t1/x > 0\t\tright=x <= 3",
            0,
            "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioc(0, 3); domain=union(Iio(0), Ioi(0))\t-\t-\n",
        ),
        same_line: "--var x rel-and 1/x > 0; right=x <= 3",
    },
    Pair {
        session: &[
            (
                "--var x let K = number-field x^2+1; embedding=i",
                "committed\t0\t0\t0\t1\tnumber-field\tfield(1 + x^2, 1)\t-\t-\n",
            ),
            (
                "field-value a^-1; field=K",
                "answer\t0\t1\t0\tcomplex-algebraic\tcroot(1 + x^2, 0)\t-\t-\n",
            ),
        ],
        alone: (
            &["--operand", "field=K", "field-value", "a^-1"],
            "field-value\t\ta^-1\t\tfield=K",
            1,
            "error-at\t0\t0\t0\tSyntax\t0..1\t-\t-\t-\t-\texpected `field`\t1\n",
        ),
        same: (
            &[
                "--operand",
                "field=field(x^2 + 1, 1)",
                "field-value",
                "a^-1",
            ],
            "field-value\t\ta^-1\t\tfield=field(x^2 + 1, 1)",
            0,
            "answer\t0\t0\t0\tcomplex-algebraic\tcroot(1 + x^2, 0)\t-\t-\n",
        ),
        same_line: "field-value a^-1; field=field(x^2 + 1, 1)",
    },
    Pair {
        session: &[
            (
                "let P = precision 32; rounding=nearest; abs_tolerance=1/10000000; rel_tolerance=0; initial_guard_bits=16; max_guard_bits=16; max_iterations=64",
                "committed\t0\t0\t0\t1\tprecision\tbits: 32; rounding: nearest; abs: 1/10000000; rel: 0; guards: 16..16; iterations: 64\t-\t-\n",
            ),
            (
                "approx sqrt(2); precision=P; scope=-",
                "answer\t0\t1\t0\treal-ball\t[99516432383215/70368744177664, 199032864766431/140737488355328]; guarantee: certified; bits: 32; working_bits: 48; method: evaluation\t-\t-\t1.41421356 +/- 2.4e-9\n",
            ),
        ],
        alone: (
            &[
                "--operand",
                "precision=P",
                "--operand",
                "scope=-",
                "approx",
                "sqrt(2)",
            ],
            "approx\t\tsqrt(2)\t\tprecision=P;scope=-",
            1,
            "error-at\t0\t0\t0\tSyntax\t0..1\t-\t-\t-\t-\texpected a positive bit count or precision specification\t1\n",
        ),
        same: (
            &[
                "--operand",
                "precision=bits: 32; rounding: nearest; abs: 1/10000000; rel: 0; guards: 16..16; iterations: 64",
                "--operand",
                "scope=-",
                "approx",
                "sqrt(2)",
            ],
            "approx\t\tsqrt(2)\t\tprecision=bits: 32\\; rounding: nearest\\; abs: 1/10000000\\; rel: 0\\; guards: 16..16\\; iterations: 64;scope=-",
            0,
            "answer\t0\t0\t0\treal-ball\t[99516432383215/70368744177664, 199032864766431/140737488355328]; guarantee: certified; bits: 32; working_bits: 48; method: evaluation\t-\t-\t1.41421356 +/- 2.4e-9\n",
        ),
        same_line: "approx sqrt(2); precision=bits: 32\\; rounding: nearest\\; abs: 1/10000000\\; rel: 0\\; guards: 16..16\\; iterations: 64; scope=-",
    },
    Pair {
        session: &[
            ("let b = 2", "committed\t0\t0\t0\t1\tterm\t2\t-\t-\n"),
            (
                "approx sqrt(b); precision=40; scope=-",
                "answer\t0\t1\t0\treal-ball\t[12738103345051545/9007199254740992, 50952413380206181/36028797018963968]; guarantee: certified; bits: 40; working_bits: 56; method: evaluation\t-\t-\t1.41421356237 +/- 3.1e-12\n",
            ),
        ],
        alone: (
            &[
                "--operand",
                "precision=40",
                "--operand",
                "scope=-",
                "approx",
                "sqrt(b)",
            ],
            "approx\t\tsqrt(b)\t\tprecision=40;scope=-",
            1,
            "error\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-\tno numeric value for symbol\n",
        ),
        same: (
            &["program", "{ let b = 2; run approx(sqrt(b), 40) }"],
            "program\t\t{ let b = 2; run approx(sqrt(b), 40) }",
            0,
            "answer\t0\t0\t0\treal-ball\t[12738103345051545/9007199254740992, 50952413380206181/36028797018963968]; guarantee: certified; bits: 40; working_bits: 56; method: evaluation\t-\t-\t1.41421356237 +/- 3.1e-12\n",
        ),
        same_line: "program { let b = 2; run approx(sqrt(b), 40) }",
    },
    Pair {
        session: &[
            (
                "let r = iter-range 0; end=4",
                "committed\t0\t0\t0\t1\titerator\titerator(range, next=0, end=4, step=1)\t-\t-\n",
            ),
            (
                "iter-collect r",
                "answer\t0\t1\t0\tlist\tlist(0, 1, 2, 3)\t-\t-\n",
            ),
        ],
        alone: (
            &["iter-collect", "r"],
            "iter-collect\t\tr",
            1,
            "error\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-\tthe symbol has no value: this entry runs a request without a session\n",
        ),
        same: (
            &[
                "program",
                "{ let r = run iter-range(0, 4); run iter-collect(r) }",
            ],
            "program\t\t{ let r = run iter-range(0, 4); run iter-collect(r) }",
            0,
            "answer\t0\t0\t0\tlist\tlist(0, 1, 2, 3)\t-\t-\n",
        ),
        same_line: "program { let r = run iter-range(0, 4); run iter-collect(r) }",
    },
    Pair {
        session: &[
            (
                "let S = assumptions scope=x: real",
                "committed\t0\t0\t0\t1\tassumption-scope\tx: real\t-\t-\n",
            ),
            (
                "f-refine log(exp(x)); scope=S",
                "answer\t0\t1\t0\tfunction-value\tx\ttrue\tx: real\n",
            ),
        ],
        alone: (
            &["--operand", "scope=S", "f-refine", "log(exp(x))"],
            "f-refine\t\tlog(exp(x))\t\tscope=S",
            1,
            "error-at\t0\t0\t0\tSyntax\t1..1\t-\t-\t-\t-\texpected `:`\t1\n",
        ),
        same: (
            &["--operand", "scope=x: real", "f-refine", "log(exp(x))"],
            "f-refine\t\tlog(exp(x))\t\tscope=x: real",
            0,
            "answer\t0\t0\t0\tfunction-value\tx\ttrue\tx: real\n",
        ),
        same_line: "f-refine log(exp(x)); scope=x: real",
    },
    Pair {
        session: &[
            (
                "let L = list(1, 2)",
                "committed\t0\t0\t0\t1\tlist\tlist(1, 2)\t-\t-\n",
            ),
            (
                "col-elem L; position=5",
                "error\t0\t1\t0\tUnsupported\t-\t-\t-\t-\t-\tthe position is out of range\n",
            ),
        ],
        alone: (
            &["--operand", "position=5", "col-elem", "L"],
            "col-elem\t\tL\t\tposition=5",
            1,
            "error\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-\tthe symbol has no value: this entry runs a request without a session\n",
        ),
        same: (
            &["--operand", "position=5", "col-elem", "list(1, 2)"],
            "col-elem\t\tlist(1, 2)\t\tposition=5",
            1,
            "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe position is out of range\n",
        ),
        same_line: "col-elem list(1, 2); position=5",
    },
    Pair {
        session: &[
            (
                "let L = precision 32; rounding=nearest; abs_tolerance=1/10000000; rel_tolerance=0; initial_guard_bits=16; max_guard_bits=16; max_iterations=1",
                "committed\t0\t0\t0\t1\tprecision\tbits: 32; rounding: nearest; abs: 1/10000000; rel: 0; guards: 16..16; iterations: 1\t-\t-\n",
            ),
            (
                "approx exp(1); precision=L; scope=-",
                "state\t0\t1\t0\tIterationLimit\n",
            ),
        ],
        alone: (
            &[
                "--operand",
                "precision=L",
                "--operand",
                "scope=-",
                "approx",
                "exp(1)",
            ],
            "approx\t\texp(1)\t\tprecision=L;scope=-",
            1,
            "error-at\t0\t0\t0\tSyntax\t0..1\t-\t-\t-\t-\texpected a positive bit count or precision specification\t1\n",
        ),
        same: (
            &[
                "--operand",
                "precision=bits: 32; rounding: nearest; abs: 1/10000000; rel: 0; guards: 16..16; iterations: 1",
                "--operand",
                "scope=-",
                "approx",
                "exp(1)",
            ],
            "approx\t\texp(1)\t\tprecision=bits: 32\\; rounding: nearest\\; abs: 1/10000000\\; rel: 0\\; guards: 16..16\\; iterations: 1;scope=-",
            0,
            "state\t0\t0\t0\tIterationLimit\n",
        ),
        same_line: "approx exp(1); precision=bits: 32\\; rounding: nearest\\; abs: 1/10000000\\; rel: 0\\; guards: 16..16\\; iterations: 1; scope=-",
    },
    // Assumptions of the session, and the same facts as the operand `scope`.
    Pair {
        session: &[
            (
                "assume x: nonnegative",
                "committed\t0\t0\t0\t1\tassumption-scope\tx: nonnegative\t-\t-\n",
            ),
            (
                "f-refine abs(x)",
                "answer\t0\t1\t0\tfunction-value\tx\ttrue\tx: nonnegative\n",
            ),
        ],
        alone: (
            &["f-refine", "abs(x)"],
            "f-refine\t\tabs(x)",
            0,
            "answer\t0\t0\t0\tfunction-value\tabs(x)\ttrue\t-\n",
        ),
        same: (
            &["--operand", "scope=x: nonnegative", "f-refine", "abs(x)"],
            "f-refine\t\tabs(x)\t\tscope=x: nonnegative",
            0,
            "answer\t0\t0\t0\tfunction-value\tx\ttrue\tx: nonnegative\n",
        ),
        same_line: "f-refine abs(x); scope=x: nonnegative",
    },
    Pair {
        session: &[
            (
                "assume x: real",
                "committed\t0\t0\t0\t1\tassumption-scope\tx: real\t-\t-\n",
            ),
            (
                "--var x f-diff sin(x^2)",
                "answer\t0\t1\t0\tfunction-value\t2*x*cos(x^2)\ttrue\tx: real\n",
            ),
        ],
        alone: (
            &["f-diff", "x", "sin(x^2)"],
            "f-diff\tx\tsin(x^2)",
            0,
            "answer\t0\t0\t0\tfunction-value\t2*x*cos(x^2)\ttrue\t-\n",
        ),
        same: (
            &["--operand", "scope=x: real", "f-diff", "x", "sin(x^2)"],
            "f-diff\tx\tsin(x^2)\t\tscope=x: real",
            0,
            "answer\t0\t0\t0\tfunction-value\t2*x*cos(x^2)\ttrue\tx: real\n",
        ),
        same_line: "--var x f-diff sin(x^2); scope=x: real",
    },
    Pair {
        session: &[
            (
                "assume x: nonzero",
                "committed\t0\t0\t0\t1\tassumption-scope\tx: nonzero\t-\t-\n",
            ),
            (
                "ask x; property=nonzero",
                "answer\t0\t1\t0\tquery\ttrue; evidence: proved\t-\tx: nonzero\n",
            ),
        ],
        alone: (
            &["--operand", "property=nonzero", "ask", "x"],
            "ask\t\tx\t\tproperty=nonzero",
            0,
            "answer\t0\t0\t0\tquery\tunknown; evidence: unknown\t-\t-\n",
        ),
        same: (
            &[
                "--operand",
                "property=nonzero",
                "--operand",
                "scope=x: nonzero",
                "ask",
                "x",
            ],
            "ask\t\tx\t\tproperty=nonzero;scope=x: nonzero",
            0,
            "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\tx: nonzero\n",
        ),
        same_line: "ask x; property=nonzero; scope=x: nonzero",
    },
    Pair {
        session: &[
            (
                "assume x: positive",
                "committed\t0\t0\t0\t1\tassumption-scope\tx: positive\t-\t-\n",
            ),
            (
                "f-subs sqrt(x^2); binding=x=-1",
                "error\t0\t1\t0\tOutsideDomain\t-\t-\t-\t-\t-\tthe domain condition of a function value is false\n",
            ),
        ],
        alone: (
            &["--operand", "binding=x=-1", "f-subs", "sqrt(x^2)"],
            "f-subs\t\tsqrt(x^2)\t\tbinding=x=-1",
            0,
            "answer\t0\t0\t0\tfunction-value\t1\ttrue\t-\n",
        ),
        same: (
            &[
                "--operand",
                "binding=x=-1",
                "--operand",
                "scope=x: positive",
                "f-subs",
                "sqrt(x^2)",
            ],
            "f-subs\t\tsqrt(x^2)\t\tbinding=x=-1;scope=x: positive",
            1,
            "error\t0\t0\t0\tOutsideDomain\t-\t-\t-\t-\t-\tthe domain condition of a function value is false\n",
        ),
        same_line: "f-subs sqrt(x^2); binding=x=-1; scope=x: positive",
    },
    // Functions of the session, and the same functions in a program.
    Pair {
        session: &[
            (
                "fn f(x) = x^2 + 1",
                "committed\t0\t0\t0\t1\tuser-function\tfn f(x) = x^2 + 1; captures: []\t-\t-\n",
            ),
            ("call f(3)", "value\t0\t1\t0\t10\n"),
        ],
        alone: (
            &["call", "call f(3)"],
            "call\t\tcall f(3)",
            1,
            "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
        ),
        same: (
            &["program", "{ fn f(x) = x^2 + 1; call f(3) }"],
            "program\t\t{ fn f(x) = x^2 + 1; call f(3) }",
            0,
            "value\t0\t0\t0\t10\n",
        ),
        same_line: "program { fn f(x) = x^2 + 1; call f(3) }",
    },
    Pair {
        session: &[
            (
                "fn f(x) = x^2 + 1",
                "committed\t0\t0\t0\t1\tuser-function\tfn f(x) = x^2 + 1; captures: []\t-\t-\n",
            ),
            ("eval f(3) + 1", "value\t0\t1\t0\t11\n"),
        ],
        alone: (
            &["eval", "f(3) + 1"],
            "eval\t\tf(3) + 1",
            1,
            "error\t0\t0\t0\tSyntax\t0..1\t-\t-\t-\t-\tunknown function\n",
        ),
        same: (
            &["program", "{ fn f(x) = x^2 + 1; let r = call f(3); r + 1 }"],
            "program\t\t{ fn f(x) = x^2 + 1; let r = call f(3); r + 1 }",
            0,
            "value\t0\t0\t0\t11\n",
        ),
        same_line: "program { fn f(x) = x^2 + 1; let r = call f(3); r + 1 }",
    },
    Pair {
        session: &[
            (
                "fn fac(n) := { if n == 0 then { 1 } else { let r = call fac(n-1); n*r } }",
                "committed\t0\t0\t0\t1\tuser-function\tfn fac(n) := { if n == 0 then { 1 } else { let r = call fac(n - 1); n*r } }; captures: []\t-\t-\n",
            ),
            ("call fac(5)", "value\t0\t1\t0\t120\n"),
        ],
        alone: (
            &["call", "call fac(5)"],
            "call\t\tcall fac(5)",
            1,
            "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
        ),
        same: (
            &[
                "program",
                "{ fn fac(n) := { if n == 0 then { 1 } else { let r = call fac(n-1); n*r } }; call fac(5) }",
            ],
            "program\t\t{ fn fac(n) := { if n == 0 then { 1 } else { let r = call fac(n-1); n*r } }; call fac(5) }",
            0,
            "value\t0\t0\t0\t120\n",
        ),
        same_line: "program { fn fac(n) := { if n == 0 then { 1 } else { let r = call fac(n-1); n*r } }; call fac(5) }",
    },
    Pair {
        session: &[
            ("let a = 3", "committed\t0\t0\t0\t1\tterm\t3\t-\t-\n"),
            (
                "fn f(x) = a*x",
                "committed\t0\t1\t0\t2\tuser-function\tfn f(x) = a*x; captures: [a]\t-\t-\n",
            ),
            ("let a = 9", "committed\t0\t2\t0\t3\tterm\t9\t-\t-\n"),
            ("call f(2)", "value\t0\t3\t0\t6\n"),
        ],
        alone: (
            &["call", "call f(2)"],
            "call\t\tcall f(2)",
            1,
            "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
        ),
        same: (
            &[
                "program",
                "{ let a = 3; fn f(x) = a*x; let a = 9; call f(2) }",
            ],
            "program\t\t{ let a = 3; fn f(x) = a*x; let a = 9; call f(2) }",
            0,
            "value\t0\t0\t0\t6\n",
        ),
        same_line: "program { let a = 3; fn f(x) = a*x; let a = 9; call f(2) }",
    },
    Pair {
        session: &[
            (
                "fn g(x) = 1/x",
                "committed\t0\t0\t0\t1\tuser-function\tfn g(x) = 1/x; captures: []\t-\t-\n",
            ),
            (
                "call g(0)",
                "error\t0\t1\t0\tDivisionByZero\t-\t-\t-\t-\t-\tdivision by zero\n",
            ),
        ],
        alone: (
            &["call", "call g(0)"],
            "call\t\tcall g(0)",
            1,
            "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
        ),
        same: (
            &["program", "{ fn g(x) = 1/x; call g(0) }"],
            "program\t\t{ fn g(x) = 1/x; call g(0) }",
            1,
            "error\t0\t0\t0\tDivisionByZero\t-\t-\t-\t-\t-\tdivision by zero\n",
        ),
        same_line: "program { fn g(x) = 1/x; call g(0) }",
    },
    Pair {
        session: &[
            (
                "fn pair(x) := { let L = list(5); let M = run col-concat(L, list(7)); M }",
                "committed\t0\t0\t0\t1\tuser-function\tfn pair(x) := { let L = list(5); let M = run col-concat(L, list(7)); M }; captures: []\t-\t-\n",
            ),
            ("call pair(3)", "answer\t0\t1\t0\tlist\tlist(5, 7)\t-\t-\n"),
        ],
        alone: (
            &["call", "call pair(3)"],
            "call\t\tcall pair(3)",
            1,
            "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
        ),
        same: (
            &[
                "program",
                "{ fn pair(x) := { let L = list(5); let M = run col-concat(L, list(7)); M }; call pair(3) }",
            ],
            "program\t\t{ fn pair(x) := { let L = list(5); let M = run col-concat(L, list(7)); M }; call pair(3) }",
            0,
            "answer\t0\t0\t0\tlist\tlist(5, 7)\t-\t-\n",
        ),
        same_line: "program { fn pair(x) := { let L = list(5); let M = run col-concat(L, list(7)); M }; call pair(3) }",
    },
    Pair {
        session: &[
            (
                "fn inc(x) = x + 1",
                "committed\t0\t0\t0\t1\tuser-function\tfn inc(x) = x + 1; captures: []\t-\t-\n",
            ),
            (
                "let r = iter-list list(1, 2, 3)",
                "committed\t0\t1\t0\t2\titerator\titerator(list, position=0, length=3)\t-\t-\n",
            ),
            (
                "let m = iter-map r; function=inc",
                "committed\t0\t2\t0\t3\titerator\titerator(map, function=inc)\t-\t-\n",
            ),
            (
                "iter-collect m",
                "answer\t0\t3\t0\tlist\tlist(2, 3, 4)\t-\t-\n",
            ),
        ],
        alone: (
            &["iter-collect", "m"],
            "iter-collect\t\tm",
            1,
            "error\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-\tthe symbol has no value: this entry runs a request without a session\n",
        ),
        same: (
            &[
                "program",
                "{ fn inc(x) = x + 1; let m = run iter-map(run iter-list(list(1, 2, 3)), inc); run iter-collect(m) }",
            ],
            "program\t\t{ fn inc(x) = x + 1; let m = run iter-map(run iter-list(list(1, 2, 3)), inc); run iter-collect(m) }",
            0,
            "answer\t0\t0\t0\tlist\tlist(2, 3, 4)\t-\t-\n",
        ),
        same_line: "program { fn inc(x) = x + 1; let m = run iter-map(run iter-list(list(1, 2, 3)), inc); run iter-collect(m) }",
    },
];
