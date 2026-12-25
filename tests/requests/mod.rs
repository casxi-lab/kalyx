//! Representative requests of the command entry, each written for argument
//! mode, as its arguments, and for line mode, as its line, with the exit
//! status and the line of its outcome. The first [`OPERATIONS_WITH_A_ROW`]
//! rows hold one request for each operation of the dispatch table but
//! `session-vars`, in the order of the table; the rest add every role of
//! `precision`, repeated roles, texts that a line escapes, states, errors in
//! every operand and requests at their limits. The tests of the program and
//! those of the command entry use the same table, so an operation without a row
//! fails both.

use kalyx::{Limits, Request};

/// The arguments, the line of line mode, the exit status and the line of the
/// outcome, empty when a value has no line.
pub type Row = (&'static [&'static str], &'static str, i32, &'static str);

/// The rows at the start of [`REQUESTS`] that hold one operation each.
const OPERATIONS_WITH_A_ROW: usize = 75;

/// The request of `session-vars`, which reads nothing.
const SESSION_VARS: Row = (
    &["session-vars"],
    "session-vars",
    1,
    "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
);

/// One row for each operation of the dispatch table.
pub fn forms() -> Vec<Row> {
    let mut forms = REQUESTS[..OPERATIONS_WITH_A_ROW].to_vec();
    forms.push(SESSION_VARS);
    forms
}

/// The request that the library runs for `row`, with its limits, read from its
/// arguments without the program.
pub fn request(row: &Row) -> (Request, Limits) {
    let mut rest = row.0;
    let mut limits = Limits::new();
    let mut operands = Vec::new();
    while let [option, value, after @ ..] = rest
        && option.starts_with('-')
    {
        let (name, text) = value.split_once('=').unwrap();
        limits = match (*option, name) {
            ("--operand", _) => {
                operands.push((name, text));
                limits
            }
            ("--limits", "max_work") => limits.with_max_work(text.parse().unwrap()),
            ("--limits", "max_output_bytes") => limits.with_max_output_bytes(text.parse().unwrap()),
            _ => panic!("no such option in the table: {option} {value}"),
        };
        rest = after;
    }
    let request = match rest {
        [operation] => Request::new(operation, "", ""),
        [operation, input] => Request::new(operation, "", input),
        [operation, variable, input] => Request::new(operation, variable, input),
        _ => panic!("no request: {row:?}"),
    };
    let request = operands.into_iter().fold(request, |request, (role, text)| {
        request.with_operand(role, text)
    });
    (request, limits)
}

/// The requests.
pub const REQUESTS: [Row; 101] = [
    (
        &["eval", "1 + 2"],
        "eval\t\t1 + 2",
        0,
        "value\t0\t0\t0\t3\n",
    ),
    (
        &["expand", "x", "(x + 1)^3"],
        "expand\tx\t(x + 1)^3",
        0,
        "value\t0\t0\t0\t1 + 3*x + 3*x^2 + x^3\n",
    ),
    (
        &["diff", "t", "t^3 - 2*t"],
        "diff\tt\tt^3 - 2*t",
        0,
        "value\t0\t0\t0\t-2 + 3*t^2\n",
    ),
    (
        &["--operand", "divisor=t + 1", "divrem", "t", "t^2"],
        "divrem\tt\tt^2\t\tdivisor=t + 1",
        0,
        "answer\t0\t0\t0\tdivrem\tquotient: -1 + t; remainder: 1\t-\t-\n",
    ),
    (
        &["--operand", "right=x^2 - 2*x + 1", "gcd", "x", "x^2 - 1"],
        "gcd\tx\tx^2 - 1\t\tright=x^2 - 2*x + 1",
        0,
        "value\t0\t0\t0\t-1 + x\n",
    ),
    (
        &["--operand", "right=x - 1", "gcdex", "x", "x^2 - 1"],
        "gcdex\tx\tx^2 - 1\t\tright=x - 1",
        0,
        "answer\t0\t0\t0\tgcdex\tleft: 0; right: 1; gcd: -1 + x\t-\t-\n",
    ),
    (
        &["--operand", "right=x - 1", "resultant", "x", "x^2 - 2"],
        "resultant\tx\tx^2 - 2\t\tright=x - 1",
        0,
        "value\t0\t0\t0\t-1\n",
    ),
    (
        &["discriminant", "t", "3*t^2 + t + 1"],
        "discriminant\tt\t3*t^2 + t + 1",
        0,
        "value\t0\t0\t0\t-11\n",
    ),
    (
        &["--operand", "inner=x + 1", "compose", "x", "x^2"],
        "compose\tx\tx^2\t\tinner=x + 1",
        0,
        "value\t0\t0\t0\t1 + 2*x + x^2\n",
    ),
    (
        &["squarefree", "x", "(x + 1)^2"],
        "squarefree\tx\t(x + 1)^2",
        0,
        "answer\t0\t0\t0\tsquarefree\t(1 + x)^2\t-\t-\n",
    ),
    (
        &["roots", "x", "x^2 + 1"],
        "roots\tx\tx^2 + 1",
        0,
        "answer\t0\t0\t0\troots\t[]\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "lower=0",
            "--operand",
            "upper=2",
            "count-roots",
            "x",
            "x^2 - 2",
        ],
        "count-roots\tx\tx^2 - 2\t\tlower=0;upper=2",
        0,
        "answer\t0\t0\t0\troot-count\tdistinct: 1; with multiplicity: 1\t-\t-\n",
    ),
    (
        &["--operand", "width=1/100", "refine", "x", "x^2 - 2"],
        "refine\tx\tx^2 - 2\t\twidth=1/100",
        0,
        "answer\t0\t0\t0\troots\troot(-2 + x^2, (-91/64, -181/128)); multiplicity: 1; root(-2 + x^2, (181/128, 91/64)); multiplicity: 1\t-\t-\n",
    ),
    (
        &["--operand", "scope=x: real", "fexpr", "sin(x)"],
        "fexpr\t\tsin(x)\t\tscope=x: real",
        0,
        "answer\t0\t0\t0\tfunction-value\tsin(x)\ttrue\tx: real\n",
    ),
    (
        &["simplify", "root(x^3 - 3*x + 1, 1)"],
        "simplify\t\troot(x^3 - 3*x + 1, 1)",
        0,
        "value\t0\t0\t0\troot(1 - 3*x + x^3, 1)\n",
    ),
    (
        &["factor", "x", "x^4 - 1"],
        "factor\tx\tx^4 - 1",
        0,
        "answer\t0\t0\t0\tfactorization\t(-1 + x)*(1 + x)*(1 + x^2)\t-\t-\n",
    ),
    (
        &["apart", "x", "1/(x^2 - 1)"],
        "apart\tx\t1/(x^2 - 1)",
        0,
        "answer\t0\t0\t0\tpartial-fractions\tpolynomial: 0; terms: (1/2)/(-1 + x)^1, (-1/2)/(1 + x)^1\t-1 + x^2 != 0\t-\n",
    ),
    (
        &["--operand", "scope=x: positive", "f-refine", "sqrt(x^2)"],
        "f-refine\t\tsqrt(x^2)\t\tscope=x: positive",
        0,
        "answer\t0\t0\t0\tfunction-value\tx\ttrue\tx: positive\n",
    ),
    (
        &[
            "--operand",
            "property=positive",
            "--operand",
            "scope=x: positive",
            "ask",
            "x",
        ],
        "ask\t\tx\t\tproperty=positive;scope=x: positive",
        0,
        "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\tx: positive\n",
    ),
    (
        &[
            "--operand",
            "property=positive",
            "--operand",
            "scope=x: negative",
            "f-ask",
            "x",
        ],
        "f-ask\t\tx\t\tproperty=positive;scope=x: negative",
        0,
        "answer\t0\t0\t0\tquery\tfalse; evidence: refuted\ttrue\tx: negative\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "poly-ring",
        ],
        "poly-ring\t\t\t\tvariables=x, y;monomial_order=lex",
        0,
        "answer\t0\t0\t0\tmultivariate-ring\tQ[x,y]; order: lex\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "mpoly",
            "(x + y)^3",
        ],
        "mpoly\t\t(x + y)^3\t\tvariables=x, y;monomial_order=lex",
        0,
        "answer\t0\t0\t0\tmultivariate-polynomial\tx^3 + 3*x^2*y + 3*x*y^2 + y^3\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "--operand",
            "divisor=x + y",
            "mdiv",
            "x^2 - y^2",
        ],
        "mdiv\t\tx^2 - y^2\t\tvariables=x, y;monomial_order=lex;divisor=x + y",
        0,
        "answer\t0\t0\t0\tmultivariate-division\tquotients: [x - y]; remainder: 0\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "--operand",
            "right=x + y",
            "mgcd",
            "x^2 - y^2",
        ],
        "mgcd\t\tx^2 - y^2\t\tvariables=x, y;monomial_order=lex;right=x + y",
        0,
        "answer\t0\t0\t0\tmultivariate-polynomial\tx + y\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "mfactor",
            "x^2 - y^2",
        ],
        "mfactor\t\tx^2 - y^2\t\tvariables=x, y;monomial_order=lex",
        0,
        "answer\t0\t0\t0\tmultivariate-factorization\tring: Q[x,y]; order: lex; coefficient: 1; factors: (x - y)^1, (x + y)^1\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "--operand",
            "value=1/2",
            "--operand",
            "value=-2/3",
            "mp-at",
            "(x + y)^3",
        ],
        "mp-at\t\t(x + y)^3\t\tvariables=x, y;monomial_order=lex;value=1/2;value=-2/3",
        0,
        "value\t0\t0\t0\t-1/216\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "--operand",
            "binding=x = y",
            "--operand",
            "binding=y = x^2",
            "msubs",
            "x + y",
        ],
        "msubs\t\tx + y\t\tvariables=x, y;monomial_order=lex;binding=x = y;binding=y = x^2",
        0,
        "answer\t0\t0\t0\tmultivariate-polynomial\tx^2 + y\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "mdiff",
            "x",
            "x^2*y + 3*y^3",
        ],
        "mdiff\tx\tx^2*y + 3*y^3\t\tvariables=x, y;monomial_order=lex",
        0,
        "answer\t0\t0\t0\tmultivariate-polynomial\t2*x*y\t-\t-\n",
    ),
    (
        &["--operand", "order=1", "f-diff", "x", "x^2"],
        "f-diff\tx\tx^2\t\torder=1",
        0,
        "answer\t0\t0\t0\tfunction-value\t2*x\ttrue\t-\n",
    ),
    (
        &["rat-diff", "t", "t^2"],
        "rat-diff\tt\tt^2",
        0,
        "answer\t0\t0\t0\trational-function\t2*t\ttrue\t-\n",
    ),
    (
        &[
            "--operand",
            "center=1",
            "--operand",
            "order=3",
            "f-series",
            "x",
            "log(x)",
        ],
        "f-series\tx\tlog(x)\t\tcenter=1;order=3",
        0,
        "answer\t0\t0\t0\tseries\tseries(x, center: 1, order: 3; coefficients: [1: 1, 2: -1/2]; O((x-(1))^3))\tx != 0\t-\n",
    ),
    (
        &["alg", "3/7"],
        "alg\t\t3/7",
        0,
        "answer\t0\t0\t0\treal-algebraic\t3/7\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "index=1",
            "alg-root",
            "x",
            "(x - 1)^3 * (x + 2)",
        ],
        "alg-root\tx\t(x - 1)^3 * (x + 2)\t\tindex=1",
        0,
        "answer\t0\t0\t0\treal-algebraic\t1\t-\t-\n",
    ),
    (
        &["--operand", "degree=3", "radical", "-8"],
        "radical\t\t-8\t\tdegree=3",
        0,
        "answer\t0\t0\t0\treal-algebraic\t-2\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "right=root(x^2 - 3, 1)",
            "alg-compare",
            "root(x^2 - 2, 1)",
        ],
        "alg-compare\t\troot(x^2 - 2, 1)\t\tright=root(x^2 - 3, 1)",
        0,
        "value\t0\t0\t0\t-1\n",
    ),
    (
        &["minpoly", "t", "root(x^2 - 2, 1)"],
        "minpoly\tt\troot(x^2 - 2, 1)",
        0,
        "value\t0\t0\t0\t-2 + t^2\n",
    ),
    (
        &[
            "--operand",
            "point=root(t^2 - 2, 1)",
            "alg-at",
            "t",
            "t^2 + 1",
        ],
        "alg-at\tt\tt^2 + 1\t\tpoint=root(t^2 - 2, 1)",
        0,
        "answer\t0\t0\t0\treal-algebraic\t3\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "scope=x: real, y: positive",
            "--operand",
            "binding=x = z",
            "f-subs",
            "sin(x) + log(y)",
        ],
        "f-subs\t\tsin(x) + log(y)\t\tscope=x: real, y: positive;binding=x = z",
        0,
        "answer\t0\t0\t0\tfunction-value\tlog(y) + sin(z)\tis_real(z)\ty: positive\n",
    ),
    (
        &[
            "--operand",
            "binding=x = y",
            "--operand",
            "binding=y = x",
            "subs",
            "x - y",
        ],
        "subs\t\tx - y\t\tbinding=x = y;binding=y = x",
        0,
        "value\t0\t0\t0\t-x + y\n",
    ),
    (
        &["--operand", "point=2", "at", "x", "(x^2 - 1)/(x - 1)"],
        "at\tx\t(x^2 - 1)/(x - 1)\t\tpoint=2",
        0,
        "value\t0\t0\t0\t3\n",
    ),
    (
        &["complex", "1 + 2*i"],
        "complex\t\t1 + 2*i",
        0,
        "answer\t0\t0\t0\tcomplex-algebraic\tcroot(5 - 2*x + x^2, 1)\t-\t-\n",
    ),
    (
        &["complex-roots", "x", "x^2 + 1"],
        "complex-roots\tx\tx^2 + 1",
        0,
        "answer\t0\t0\t0\tcomplex-roots\tcroot(1 + x^2, 0); multiplicity: 1; croot(1 + x^2, 1); multiplicity: 1\t-\t-\n",
    ),
    (
        &["--operand", "index=1", "complex-root", "x", "x^2 + 1"],
        "complex-root\tx\tx^2 + 1\t\tindex=1",
        0,
        "answer\t0\t0\t0\tcomplex-algebraic\tcroot(1 + x^2, 1)\t-\t-\n",
    ),
    (
        &["conjugate", "croot(-2 + x^3, 1)"],
        "conjugate\t\tcroot(-2 + x^3, 1)",
        0,
        "answer\t0\t0\t0\tcomplex-algebraic\tcroot(-2 + x^3, 0)\t-\t-\n",
    ),
    (
        &["norm2", "3 + 4*i"],
        "norm2\t\t3 + 4*i",
        0,
        "answer\t0\t0\t0\treal-algebraic\t25\t-\t-\n",
    ),
    (
        &["--operand", "degree=3", "principal-root", "-8"],
        "principal-root\t\t-8\t\tdegree=3",
        0,
        "answer\t0\t0\t0\tcomplex-algebraic\tcroot(4 - 2*x + x^2, 1)\t-\t-\n",
    ),
    (
        &["complex-minpoly", "t", "1 + i"],
        "complex-minpoly\tt\t1 + i",
        0,
        "value\t0\t0\t0\t2 - 2*t + t^2\n",
    ),
    (
        &["--operand", "point=i", "complex-at", "t", "t^2 + 1"],
        "complex-at\tt\tt^2 + 1\t\tpoint=i",
        0,
        "answer\t0\t0\t0\tcomplex-algebraic\t0\t-\t-\n",
    ),
    (
        &["--operand", "right=-i", "complex-equal", "i"],
        "complex-equal\t\ti\t\tright=-i",
        0,
        "answer\t0\t0\t0\tquery\tfalse; evidence: refuted\t-\t-\n",
    ),
    (
        &["complex-real", "3 + 4*i"],
        "complex-real\t\t3 + 4*i",
        0,
        "answer\t0\t0\t0\treal-algebraic\t3\t-\t-\n",
    ),
    (
        &["complex-imag", "3 + 4*i"],
        "complex-imag\t\t3 + 4*i",
        0,
        "answer\t0\t0\t0\treal-algebraic\t4\t-\t-\n",
    ),
    (
        &["ineq", "x", "1/x > 0"],
        "ineq\tx\t1/x > 0",
        0,
        "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioi(0); domain=union(Iio(0), Ioi(0))\t-\t-\n",
    ),
    (
        &["interval", "reals()"],
        "interval\t\treals()",
        0,
        "answer\t0\t0\t0\treal-set\treals()\t-\t-\n",
    ),
    (
        &["set", "union(Icc(-1, 1), Ioo(1, 2))"],
        "set\t\tunion(Icc(-1, 1), Ioo(1, 2))",
        0,
        "answer\t0\t0\t0\treal-set\tIco(-1, 2)\t-\t-\n",
    ),
    (
        &["--operand", "right=Ioo(1, 2)", "set-union", "Icc(-1, 1)"],
        "set-union\t\tIcc(-1, 1)\t\tright=Ioo(1, 2)",
        0,
        "answer\t0\t0\t0\treal-set\tIco(-1, 2)\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "right=Ico(1, 2)",
            "set-intersect",
            "Icc(-1, 1)",
        ],
        "set-intersect\t\tIcc(-1, 1)\t\tright=Ico(1, 2)",
        0,
        "answer\t0\t0\t0\treal-set\tIcc(1, 1)\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "right=Icc(0, 0)",
            "set-difference",
            "Icc(-1, 1)",
        ],
        "set-difference\t\tIcc(-1, 1)\t\tright=Icc(0, 0)",
        0,
        "answer\t0\t0\t0\treal-set\tunion(Ico(-1, 0), Ioc(0, 1))\t-\t-\n",
    ),
    (
        &["set-complement", "Icc(0, 0)"],
        "set-complement\t\tIcc(0, 0)",
        0,
        "answer\t0\t0\t0\treal-set\tunion(Iio(0), Ioi(0))\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "point=rootn(2, 2)",
            "contains",
            "Icc(0, root(x^2 - 2, 1))",
        ],
        "contains\t\tIcc(0, root(x^2 - 2, 1))\t\tpoint=rootn(2, 2)",
        0,
        "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\t-\n",
    ),
    (
        &["--operand", "right=x <= 2", "rel-and", "x", "1/x > 0"],
        "rel-and\tx\t1/x > 0\t\tright=x <= 2",
        0,
        "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioc(0, 2); domain=union(Iio(0), Ioi(0))\t-\t-\n",
    ),
    (
        &["--operand", "right=t >= 1", "rel-or", "t", "t^2 < 1"],
        "rel-or\tt\tt^2 < 1\t\tright=t >= 1",
        0,
        "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioi(-1); domain=reals()\t-\t-\n",
    ),
    (
        &["rel-not", "x", "1/x > 0"],
        "rel-not\tx\t1/x > 0",
        0,
        "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Iio(0); domain=union(Iio(0), Ioi(0))\t-\t-\n",
    ),
    (
        &["--operand", "embedding=i", "number-field", "x", "x^2 + 1"],
        "number-field\tx\tx^2 + 1\t\tembedding=i",
        0,
        "answer\t0\t0\t0\tnumber-field\tfield(1 + x^2, 1)\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "field=field(t^2 + 1, 1)",
            "field-element",
            "a^3",
        ],
        "field-element\t\ta^3\t\tfield=field(t^2 + 1, 1)",
        0,
        "answer\t0\t0\t0\tfield-element\tfield_element(field(1 + x^2, 1), -a)\t-\t-\n",
    ),
    (
        &["--operand", "field=field(t^2 + 1, 1)", "field-value", "a^2"],
        "field-value\t\ta^2\t\tfield=field(t^2 + 1, 1)",
        0,
        "answer\t0\t0\t0\tcomplex-algebraic\t-1\t-\t-\n",
    ),
    (
        &["--operand", "rounding=nearest", "precision", "53"],
        "precision\t\t53\t\trounding=nearest",
        0,
        "answer\t0\t0\t0\tprecision\tbits: 53; rounding: nearest; abs: 1/4503599627370496; rel: 1/4503599627370496; guards: 16..256; iterations: 4096\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "real_lower=1/2",
            "--operand",
            "real_upper=3/2",
            "ball",
            "16",
        ],
        "ball\t\t16\t\treal_lower=1/2;real_upper=3/2",
        0,
        "answer\t0\t0\t0\treal-ball\t[1/2, 3/2]; guarantee: certified; bits: 16; working_bits: 16; method: ball\t-\t-\t1 +/- 0.5\n",
    ),
    (
        &[
            "--operand",
            "bits=2",
            "--operand",
            "rounding=nearest",
            "round",
            "7/4",
        ],
        "round\t\t7/4\t\tbits=2;rounding=nearest",
        0,
        "answer\t0\t0\t0\trounded-real\t2; bits: 2; rounding: nearest; relation: Greater\t-\t-\n",
    ),
    (
        &[
            "--limits",
            "max_work=50000000",
            "--operand",
            "precision=32",
            "--operand",
            "scope=x: positive",
            "--operand",
            "binding=x=1/2",
            "approx",
            "sin(x)",
        ],
        "approx\t\tsin(x)\tmax_work=50000000\tprecision=32;scope=x: positive;binding=x=1/2",
        0,
        "answer\t0\t0\t0\treal-ball\t[67473146156555/140737488355328, 67473146156557/140737488355328]; guarantee: certified; bits: 32; working_bits: 48; method: evaluation\t-\t-\t0.479425539 +/- 4e-10\n",
    ),
    (
        &[
            "--operand",
            "name=a",
            "--operand",
            "operation=eval",
            "session-set",
            "x",
            "1/3",
        ],
        "session-set\tx\t1/3\t\tname=a;operation=eval",
        1,
        "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
    ),
    (
        &["--operand", "name=a", "session-get"],
        "session-get\t\t\t\tname=a",
        1,
        "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
    ),
    (
        &["--operand", "name=a", "session-clear"],
        "session-clear\t\t\t\tname=a",
        1,
        "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
    ),
    (
        &["--operand", "mode=merge", "assume", "x: positive"],
        "assume\t\tx: positive\t\tmode=merge",
        1,
        "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
    ),
    (
        &["--operand", "scope=x: real", "assumptions"],
        "assumptions\t\t\t\tscope=x: real",
        1,
        "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
    ),
    (
        &["--operand", "power=3", "series-coeff", "T"],
        "series-coeff\t\tT\t\tpower=3",
        1,
        "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n",
    ),
    (
        &[
            "--operand",
            "rounding=zero",
            "--operand",
            "abs_tolerance=1/1000",
            "--operand",
            "rel_tolerance=1/1000",
            "--operand",
            "initial_guard_bits=8",
            "--operand",
            "max_guard_bits=64",
            "--operand",
            "max_iterations=5000",
            "precision",
            "40",
        ],
        "precision\t\t40\t\trounding=zero;abs_tolerance=1/1000;rel_tolerance=1/1000;initial_guard_bits=8;max_guard_bits=64;max_iterations=5000",
        0,
        "answer\t0\t0\t0\tprecision\tbits: 40; rounding: zero; abs: 1/1000; rel: 1/1000; guards: 8..64; iterations: 5000\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "rounding=nearest",
            "--operand",
            "bits=2",
            "round",
            "7/4",
        ],
        "round\t\t7/4\t\trounding=nearest;bits=2",
        0,
        "answer\t0\t0\t0\trounded-real\t2; bits: 2; rounding: nearest; relation: Greater\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "real_lower=3/2",
            "--operand",
            "real_upper=3/2",
            "--operand",
            "imag_lower=0",
            "--operand",
            "imag_upper=0",
            "ball",
            "16",
        ],
        "ball\t\t16\t\treal_lower=3/2;real_upper=3/2;imag_lower=0;imag_upper=0",
        0,
        "answer\t0\t0\t0\tcomplex-ball\t([3/2, 3/2], [0, 0]); guarantee: certified; bits: 16; working_bits: 16; method: ball\t-\t-\t(1.5 +/- 0, 0 +/- 0)\n",
    ),
    (
        &[
            "--limits",
            "max_work=50000000",
            "--operand",
            "precision=bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..16; iterations: 100",
            "--operand",
            "scope=-",
            "--operand",
            "binding=x=[1, 2]",
            "approx",
            "x",
        ],
        "approx\t\tx\tmax_work=50000000\tprecision=bits: 30\\; rounding: nearest\\; abs: 1/1000000\\; rel: 1/1000000\\; guards: 0..16\\; iterations: 100;scope=-;binding=x=[1, 2]",
        0,
        "state\t0\t0\t0\tNotConverged\n",
    ),
    (
        &[
            "--limits",
            "max_work=50000000",
            "--operand",
            "precision=bits: 40; rounding: nearest; abs: 1/1000000000000; rel: 0; guards: 16..16; iterations: 1",
            "--operand",
            "scope=-",
            "approx",
            "exp(1)",
        ],
        "approx\t\texp(1)\tmax_work=50000000\tprecision=bits: 40\\; rounding: nearest\\; abs: 1/1000000000000\\; rel: 0\\; guards: 16..16\\; iterations: 1;scope=-",
        0,
        "state\t0\t0\t0\tIterationLimit\n",
    ),
    (
        &[
            "--limits",
            "max_work=50000000",
            "--operand",
            "precision=32",
            "--operand",
            "scope=a: real, b: positive",
            "--operand",
            "binding=a=0",
            "--operand",
            "binding=b=8",
            "approx",
            "exp(a) + rootn(b, 3)",
        ],
        "approx\t\texp(a) + rootn(b, 3)\tmax_work=50000000\tprecision=32;scope=a: real, b: positive;binding=a=0;binding=b=8",
        0,
        "answer\t0\t0\t0\treal-ball\t[3, 3]; guarantee: certified; bits: 32; working_bits: 48; method: evaluation\t-\t-\t3 +/- 0\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "--operand",
            "divisor=x + y",
            "--operand",
            "divisor=y",
            "mdiv",
            "x^2 - y^2",
        ],
        "mdiv\t\tx^2 - y^2\t\tvariables=x, y;monomial_order=lex;divisor=x + y;divisor=y",
        0,
        "answer\t0\t0\t0\tmultivariate-division\tquotients: [x - y; 0]; remainder: 0\t-\t-\n",
    ),
    (
        &[
            "--operand",
            "variables=x, y",
            "--operand",
            "monomial_order=lex",
            "mdiv",
            "x^2 + 1",
        ],
        "mdiv\t\tx^2 + 1\t\tvariables=x, y;monomial_order=lex",
        0,
        "answer\t0\t0\t0\tmultivariate-division\tquotients: []; remainder: x^2 + 1\t-\t-\n",
    ),
    (
        &["--operand", "property=  nonzero\t", "ask", "exp(i)"],
        "ask\t\texp(i)\t\tproperty=  nonzero\\t",
        0,
        "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\t-\n",
    ),
    (
        &["--operand", "right=x\n- 1", "gcd", "x", "x^2 - 1"],
        "gcd\tx\tx^2 - 1\t\tright=x\\n- 1",
        0,
        "value\t0\t0\t0\t-1 + x\n",
    ),
    (
        &["--operand", "right=x\r- 1", "gcd", "x", "x^2 - 1"],
        "gcd\tx\tx^2 - 1\t\tright=x\\r- 1",
        0,
        "value\t0\t0\t0\t-1 + x\n",
    ),
    (
        &["--operand", "right=x \\ 2", "gcd", "x", "x^2 - 1"],
        "gcd\tx\tx^2 - 1\t\tright=x \\\\ 2",
        1,
        "error-at\t0\t0\t0\tSyntax\t2..3\t-\t-\t-\t-\ta character that is not part of the input syntax\t1\n",
    ),
    (
        &["--operand", "right=x + é", "gcd", "x", "x^2 - 1"],
        "gcd\tx\tx^2 - 1\t\tright=x + é",
        1,
        "error-at\t0\t0\t0\tSyntax\t4..6\t-\t-\t-\t-\ta character that is not part of the input syntax\t1\n",
    ),
    (
        &["--operand", "right=", "gcd", "x", "x^2 - 1"],
        "gcd\tx\tx^2 - 1\t\tright=",
        1,
        "error-at\t0\t0\t0\tSyntax\t0..0\t-\t-\t-\t-\texpected a number, an identifier, `-` or `(`\t1\n",
    ),
    (
        &["--operand", "right=x", "gcd", "x", "x + 1/0"],
        "gcd\tx\tx + 1/0\t\tright=x",
        1,
        "error\t0\t0\t0\tDivisionByZero\t4..7\t-\t-\t-\t-\tdivision by zero\n",
    ),
    (
        &["--operand", "right=x + (1", "gcd", "x", "x^2 - 1"],
        "gcd\tx\tx^2 - 1\t\tright=x + (1",
        1,
        "error-at\t0\t0\t0\tSyntax\t6..6\t-\t-\t-\t-\texpected `)`\t1\n",
    ),
    (
        &["--operand", "scope=x:\tfoo", "fexpr", "sin(x)"],
        "fexpr\t\tsin(x)\t\tscope=x:\\tfoo",
        1,
        "error-at\t0\t0\t0\tSyntax\t3..6\t-\t-\t-\t-\tunknown assumption property\t1\n",
    ),
    (
        &[
            "--operand",
            "binding=x = 1",
            "--operand",
            "binding=y = 1/0",
            "subs",
            "x + y",
        ],
        "subs\t\tx + y\t\tbinding=x = 1;binding=y = 1/0",
        1,
        "error-at\t0\t0\t0\tDivisionByZero\t4..7\t-\t-\t-\t-\tdivision by zero\t2\n",
    ),
    (
        &["--operand", "right=x > 0", "rel-and", "x", "x <= 1/0"],
        "rel-and\tx\tx <= 1/0\t\tright=x > 0",
        1,
        "error-at\t0\t0\t0\tDivisionByZero\t5..8\t-\t-\t-\t-\tdivision by zero\t0>ineq#0\n",
    ),
    (
        &["--operand", "right=x > 1/0", "rel-and", "x", "x <= 1"],
        "rel-and\tx\tx <= 1\t\tright=x > 1/0",
        1,
        "error-at\t0\t0\t0\tDivisionByZero\t4..7\t-\t-\t-\t-\tdivision by zero\t1>ineq#0\n",
    ),
    (
        &[
            "--operand",
            "right=x",
            "--operand",
            "bogus=1",
            "gcd",
            "x",
            "x",
        ],
        "gcd\tx\tx\t\tright=x;bogus=1",
        1,
        "error-at\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tunknown role: the operation reads no operand of this role\t2\n",
    ),
    (
        &[
            "--operand",
            "right=x",
            "--operand",
            "right=1",
            "gcd",
            "x",
            "x",
        ],
        "gcd\tx\tx\t\tright=x;right=1",
        1,
        "error-at\t0\t0\t0\tSyntax\t-\t-\t-\t-\t-\ta second operand of a role that the operation reads at most once\t2\n",
    ),
    (
        &["--operand", "scope=x: real", "eval", "1"],
        "eval\t\t1\t\tscope=x: real",
        1,
        "error-at\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tunknown role: the operation reads no operand of this role\t1\n",
    ),
    (
        &[
            "--limits",
            "max_work=20",
            "--operand",
            "right=x - 1",
            "gcd",
            "x",
            "x^2 - 1",
        ],
        "gcd\tx\tx^2 - 1\tmax_work=20\tright=x - 1",
        1,
        "error\t0\t0\t0\tResourceLimit\t0..1\tField(max_work)\t-\t20\tRequired(22)\tresource limit exceeded: max_work\n",
    ),
    (
        &[
            "--limits",
            "max_output_bytes=8",
            "--operand",
            "right=x + (1",
            "gcd",
            "x",
            "x^2 - 1",
        ],
        "gcd\tx\tx^2 - 1\tmax_output_bytes=8\tright=x + (1",
        1,
        "error-at\t0\t0\t0\tSyntax\t6..6\t-\t-\t-\t-\texpected `)`\t1\n",
    ),
    (
        &[
            "--limits",
            "max_output_bytes=8",
            "--operand",
            "right=x - 1",
            "gcd",
            "x",
            "x^2 - 1",
        ],
        "gcd\tx\tx^2 - 1\tmax_output_bytes=8\tright=x - 1",
        1,
        "",
    ),
];
