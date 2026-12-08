//! Integration and property tests for ordered multivariate polynomial division,
//! multimodular multivariate GCD, and complete multivariate factorization over
//! $\mathbb{Q}[x_1, \dots, x_n]$.
//!
//! These tests exercise `kalyx::algebra::{multivariate_divide,
//! MultivariateDivision, multivariate_gcd, factor_multivariate,
//! MultivariateFactor, MultivariateFactorization}` strictly through public
//! interfaces, compare `multivariate_gcd` against an independent recursive
//! primitive polynomial remainder sequence (PRS) reference implementation over
//! $\mathbb{Z}[x_1, \dots, x_n]$, and verify `factor_multivariate` against
//! `tests/fixtures/multivariate_factors.tsv` and algebraic invariants.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration and property tests panic with diagnostic context on failed invariants"
)]

use std::cmp::Ordering;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
use std::time::Instant;

use kalyx::algebra::{
    MultivariateDivision, MultivariateFactorization, factor_multivariate, multivariate_divide,
    multivariate_gcd,
};
use kalyx::coefficient::{CoefficientField, CoefficientRing, Rationals};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use kalyx::number::{Integer, Rational};
use kalyx::{Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, parse};

/// Deterministic SplitMix64 generator.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn between_i64(&mut self, low: i64, high: i64) -> i64 {
        let span = u64::try_from(high - low + 1).unwrap();
        low + i64::try_from(self.below(span)).unwrap()
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        let idx = usize::try_from(self.below(items.len() as u64)).unwrap();
        items[idx]
    }
}

/// Constant clock for deterministic cancellation polling without timeouts.
#[derive(Clone, Default)]
struct FixedClock;

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(Self)
    }
}

/// Probe that counts charge polls and triggers cancellation after `cancel_after`
/// polls.
#[derive(Clone)]
struct CountingProbe {
    polls: Arc<AtomicU64>,
    cancel_after: u64,
}

impl CountingProbe {
    fn after(cancel_after: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            cancel_after,
        }
    }

    fn never() -> Self {
        Self::after(u64::MAX)
    }

    fn polls(&self) -> u64 {
        self.polls.load(AtomicOrdering::SeqCst)
    }
}

impl CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        let poll = self.polls.fetch_add(1, AtomicOrdering::SeqCst) + 1;
        poll > self.cancel_after
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

fn default_context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

fn roomy_context() -> Context {
    Context::new(
        Limits::new()
            .with_max_work(u64::MAX)
            .with_max_output_bytes(u64::MAX)
            .with_max_nodes(1 << 26)
            .with_max_storage_bytes(1 << 34)
            .with_max_integer_bits(1 << 16)
            .with_max_exponent(1 << 16),
        CancelFlag::new(),
    )
}

fn parse_mpoly(
    ring: &MultivariateRing<Rationals>,
    source: &str,
    ctx: &mut Context,
) -> MultivariatePolynomial<Rationals> {
    let term = parse(source, ctx).expect("parse multivariate term");
    ring.expand(&term, ctx)
        .expect("expand multivariate polynomial")
}

fn assert_mpoly_eq(
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    label: &str,
) {
    assert_eq!(left.monomials(), right.monomials(), "{label}: monomials");
    assert_eq!(
        left.coefficients(),
        right.coefficients(),
        "{label}: coefficients"
    );
}

fn monomial_divides(divisor: &[u32], target: &[u32]) -> bool {
    divisor.len() == target.len() && divisor.iter().zip(target.iter()).all(|(&d, &t)| d <= t)
}

/// Checks `f = sum_i q_i * d_i + r` and verifies no term of `r` is divisible
/// by `lt(d_i)` for any `i`.
fn assert_division_invariants(
    ring: &MultivariateRing<Rationals>,
    dividend: &MultivariatePolynomial<Rationals>,
    divisors: &[MultivariatePolynomial<Rationals>],
    division: &MultivariateDivision,
    ctx: &mut Context,
    label: &str,
) {
    assert_eq!(
        division.quotients().len(),
        divisors.len(),
        "{label}: quotient count"
    );

    let mut recomposed = division.remainder().clone();
    for (q, d) in division.quotients().iter().zip(divisors.iter()) {
        let prod = ring.multiply(q, d, ctx).unwrap();
        recomposed = ring.add(&recomposed, &prod, ctx).unwrap();
    }
    assert_mpoly_eq(&recomposed, dividend, &format!("{label}: recomposition"));

    for (r_exp, _) in division.remainder().terms() {
        for (idx, d) in divisors.iter().enumerate() {
            let (d_lt, _) = d.leading_term().expect("nonzero divisor has leading term");
            assert!(
                !monomial_divides(d_lt, r_exp),
                "{label}: remainder term {r_exp:?} is divisible by lt(divisor[{idx}]) = {d_lt:?}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Independent reference multivariate GCD over Z[x_0, ..., x_{n-1}] via
// recursive primitive polynomial remainder sequences (zero shared GCD code)

#[derive(Clone, Debug, PartialEq, Eq)]
enum RefPoly {
    Int(Integer),
    Poly(Vec<RefPoly>),
}

impl RefPoly {
    fn zero(level: usize) -> Self {
        if level == 0 {
            Self::Int(Integer::from(0_i64))
        } else {
            Self::Poly(Vec::new())
        }
    }

    fn one(level: usize) -> Self {
        if level == 0 {
            Self::Int(Integer::from(1_i64))
        } else {
            Self::Poly(vec![Self::one(level - 1)])
        }
    }

    fn is_zero(&self) -> bool {
        match self {
            Self::Int(n) => n.is_zero(),
            Self::Poly(v) => v.is_empty(),
        }
    }

    fn degree(&self) -> usize {
        match self {
            Self::Int(_) => 0,
            Self::Poly(v) => v.len().saturating_sub(1),
        }
    }

    fn leading_int_is_negative(&self) -> bool {
        match self {
            Self::Int(n) => n.is_negative(),
            Self::Poly(v) => v.last().is_some_and(Self::leading_int_is_negative),
        }
    }
}

fn ref_trim(mut coeffs: Vec<RefPoly>) -> RefPoly {
    while coeffs.last().is_some_and(RefPoly::is_zero) {
        coeffs.pop();
    }
    RefPoly::Poly(coeffs)
}

fn ref_neg(a: &RefPoly, ctx: &mut Context) -> RefPoly {
    match a {
        RefPoly::Int(n) => RefPoly::Int(n.negate(ctx).unwrap()),
        RefPoly::Poly(v) => RefPoly::Poly(v.iter().map(|c| ref_neg(c, ctx)).collect()),
    }
}

fn ref_canonical_sign(a: &RefPoly, ctx: &mut Context) -> RefPoly {
    if a.leading_int_is_negative() {
        ref_neg(a, ctx)
    } else {
        a.clone()
    }
}

fn ref_add(a: &RefPoly, b: &RefPoly, level: usize, ctx: &mut Context) -> RefPoly {
    match (a, b) {
        (RefPoly::Int(x), RefPoly::Int(y)) => RefPoly::Int(x.add(y, ctx).unwrap()),
        (RefPoly::Poly(va), RefPoly::Poly(vb)) => {
            let len = va.len().max(vb.len());
            let mut out = Vec::with_capacity(len);
            let zero_sub = RefPoly::zero(level - 1);
            for i in 0..len {
                let ca = va.get(i).unwrap_or(&zero_sub);
                let cb = vb.get(i).unwrap_or(&zero_sub);
                out.push(ref_add(ca, cb, level - 1, ctx));
            }
            ref_trim(out)
        }
        _ => panic!("mismatched RefPoly levels in ref_add"),
    }
}

fn ref_sub(a: &RefPoly, b: &RefPoly, level: usize, ctx: &mut Context) -> RefPoly {
    match (a, b) {
        (RefPoly::Int(x), RefPoly::Int(y)) => RefPoly::Int(x.subtract(y, ctx).unwrap()),
        (RefPoly::Poly(va), RefPoly::Poly(vb)) => {
            let len = va.len().max(vb.len());
            let mut out = Vec::with_capacity(len);
            let zero_sub = RefPoly::zero(level - 1);
            for i in 0..len {
                let ca = va.get(i).unwrap_or(&zero_sub);
                let cb = vb.get(i).unwrap_or(&zero_sub);
                out.push(ref_sub(ca, cb, level - 1, ctx));
            }
            ref_trim(out)
        }
        _ => panic!("mismatched RefPoly levels in ref_sub"),
    }
}

fn ref_mul(a: &RefPoly, b: &RefPoly, level: usize, ctx: &mut Context) -> RefPoly {
    if a.is_zero() || b.is_zero() {
        return RefPoly::zero(level);
    }
    match (a, b) {
        (RefPoly::Int(x), RefPoly::Int(y)) => RefPoly::Int(x.multiply(y, ctx).unwrap()),
        (RefPoly::Poly(va), RefPoly::Poly(vb)) => {
            let mut out = vec![RefPoly::zero(level - 1); va.len() + vb.len() - 1];
            for (i, ca) in va.iter().enumerate() {
                if ca.is_zero() {
                    continue;
                }
                for (j, cb) in vb.iter().enumerate() {
                    if cb.is_zero() {
                        continue;
                    }
                    let prod = ref_mul(ca, cb, level - 1, ctx);
                    out[i + j] = ref_add(&out[i + j], &prod, level - 1, ctx);
                }
            }
            ref_trim(out)
        }
        _ => panic!("mismatched RefPoly levels in ref_mul"),
    }
}

fn ref_scale(p: &RefPoly, scalar: &RefPoly, level: usize, ctx: &mut Context) -> RefPoly {
    if p.is_zero() || scalar.is_zero() {
        return RefPoly::zero(level);
    }
    let RefPoly::Poly(v) = p else {
        panic!("ref_scale requires level >= 1");
    };
    let scaled = v
        .iter()
        .map(|c| ref_mul(c, scalar, level - 1, ctx))
        .collect();
    ref_trim(scaled)
}

fn ref_exact_div(a: &RefPoly, b: &RefPoly, level: usize, ctx: &mut Context) -> Option<RefPoly> {
    assert!(!b.is_zero(), "reference exact division by zero");
    if a.is_zero() {
        return Some(RefPoly::zero(level));
    }
    match (a, b) {
        (RefPoly::Int(x), RefPoly::Int(y)) => {
            let qr = x.divide_with_remainder(y, ctx).unwrap();
            if qr.remainder().is_zero() {
                Some(RefPoly::Int(qr.quotient().clone()))
            } else {
                None
            }
        }
        (RefPoly::Poly(va), RefPoly::Poly(vb)) => {
            if va.len() < vb.len() {
                return None;
            }
            let db = vb.len() - 1;
            let lb = &vb[db];
            let mut rem = va.clone();
            let mut quot = vec![RefPoly::zero(level - 1); va.len() - db];

            while rem.len() >= vb.len() {
                let shift = rem.len() - vb.len();
                let lr = rem.last().unwrap().clone();
                let qc = ref_exact_div(&lr, lb, level - 1, ctx)?;
                quot[shift] = qc.clone();
                for (i, cb) in vb.iter().enumerate() {
                    if cb.is_zero() {
                        continue;
                    }
                    let prod = ref_mul(&qc, cb, level - 1, ctx);
                    rem[shift + i] = ref_sub(&rem[shift + i], &prod, level - 1, ctx);
                }
                while rem.last().is_some_and(RefPoly::is_zero) {
                    rem.pop();
                }
            }

            if rem.is_empty() {
                Some(ref_trim(quot))
            } else {
                None
            }
        }
        _ => panic!("mismatched RefPoly levels in ref_exact_div"),
    }
}

fn ref_div_scalar(p: &RefPoly, scalar: &RefPoly, level: usize, ctx: &mut Context) -> RefPoly {
    let RefPoly::Poly(v) = p else {
        panic!("ref_div_scalar requires level >= 1");
    };
    let out = v
        .iter()
        .map(|c| {
            ref_exact_div(c, scalar, level - 1, ctx)
                .expect("content must divide every coefficient exactly")
        })
        .collect();
    ref_trim(out)
}

fn ref_int_gcd(a: &Integer, b: &Integer, ctx: &mut Context) -> Integer {
    let mut u = a.absolute(ctx).unwrap();
    let mut v = b.absolute(ctx).unwrap();
    while !v.is_zero() {
        let r = u
            .divide_with_remainder(&v, ctx)
            .unwrap()
            .remainder()
            .clone();
        u = v;
        v = r;
    }
    u
}

fn ref_content(p: &RefPoly, level: usize, ctx: &mut Context) -> RefPoly {
    let RefPoly::Poly(v) = p else {
        panic!("ref_content requires level >= 1");
    };
    let mut acc = RefPoly::zero(level - 1);
    for c in v {
        if c.is_zero() {
            continue;
        }
        acc = if acc.is_zero() {
            ref_canonical_sign(c, ctx)
        } else {
            ref_gcd(&acc, c, level - 1, ctx)
        };
    }
    acc
}

fn ref_pseudo_rem(u: &RefPoly, v: &RefPoly, level: usize, ctx: &mut Context) -> RefPoly {
    let (RefPoly::Poly(vu), RefPoly::Poly(vv)) = (u, v) else {
        panic!("ref_pseudo_rem requires level >= 1");
    };
    assert!(!vv.is_empty());
    let lv = vv.last().unwrap();
    let mut rem = vu.clone();
    while rem.len() >= vv.len() {
        let shift = rem.len() - vv.len();
        let lr = rem.last().unwrap().clone();
        for c in &mut rem {
            if !c.is_zero() {
                *c = ref_mul(c, lv, level - 1, ctx);
            }
        }
        for (i, cv) in vv.iter().enumerate() {
            if cv.is_zero() {
                continue;
            }
            let prod = ref_mul(&lr, cv, level - 1, ctx);
            rem[shift + i] = ref_sub(&rem[shift + i], &prod, level - 1, ctx);
        }
        while rem.last().is_some_and(RefPoly::is_zero) {
            rem.pop();
        }
    }
    ref_trim(rem)
}

fn ref_gcd(a: &RefPoly, b: &RefPoly, level: usize, ctx: &mut Context) -> RefPoly {
    if a.is_zero() {
        return ref_canonical_sign(b, ctx);
    }
    if b.is_zero() {
        return ref_canonical_sign(a, ctx);
    }
    if level == 0 {
        let (RefPoly::Int(x), RefPoly::Int(y)) = (a, b) else {
            panic!("level 0 expects Int");
        };
        return RefPoly::Int(ref_int_gcd(x, y, ctx));
    }

    let ca = ref_content(a, level, ctx);
    let pa = ref_div_scalar(a, &ca, level, ctx);
    let cb = ref_content(b, level, ctx);
    let pb = ref_div_scalar(b, &cb, level, ctx);
    let cg = ref_gcd(&ca, &cb, level - 1, ctx);

    if pa.degree() == 0 || pb.degree() == 0 {
        return ref_canonical_sign(&ref_trim(vec![cg]), ctx);
    }

    let (mut u, mut v) = if pa.degree() >= pb.degree() {
        (pa, pb)
    } else {
        (pb, pa)
    };
    let g_prim = loop {
        let r = ref_pseudo_rem(&u, &v, level, ctx);
        if r.is_zero() {
            break v;
        }
        if r.degree() == 0 {
            break RefPoly::one(level);
        }
        let cr = ref_content(&r, level, ctx);
        let pr = ref_div_scalar(&r, &cr, level, ctx);
        u = v;
        v = ref_canonical_sign(&pr, ctx);
    };
    ref_canonical_sign(&ref_scale(&g_prim, &cg, level, ctx), ctx)
}

fn ref_insert_term(
    target: &mut RefPoly,
    exp: &[u32],
    coeff: &Integer,
    level: usize,
    ctx: &mut Context,
) {
    if level == 0 {
        let RefPoly::Int(existing) = target else {
            panic!("level 0 expects Int");
        };
        *existing = existing.add(coeff, ctx).unwrap();
        return;
    }
    let deg = usize::try_from(exp[level - 1]).unwrap();
    let RefPoly::Poly(vec) = target else {
        panic!("level >= 1 expects Poly");
    };
    if vec.len() <= deg {
        vec.resize_with(deg + 1, || RefPoly::zero(level - 1));
    }
    ref_insert_term(&mut vec[deg], exp, coeff, level - 1, ctx);
}

fn mpoly_to_ref(
    poly: &MultivariatePolynomial<Rationals>,
    n_vars: usize,
    ctx: &mut Context,
) -> RefPoly {
    if poly.is_zero() {
        return RefPoly::zero(n_vars);
    }
    // Clear denominators independently using ref_int_gcd.
    let mut lcm_den = Integer::from(1_i64);
    for c in poly.coefficients() {
        let d = c.denominator();
        let g = ref_int_gcd(&lcm_den, d, ctx);
        let q = lcm_den
            .divide_with_remainder(&g, ctx)
            .unwrap()
            .quotient()
            .clone();
        lcm_den = q.multiply(d, ctx).unwrap();
    }

    let mut out = RefPoly::zero(n_vars);
    for (exp, c) in poly.terms() {
        let scale = lcm_den
            .divide_with_remainder(c.denominator(), ctx)
            .unwrap()
            .quotient()
            .clone();
        let int_coeff = c.numerator().multiply(&scale, ctx).unwrap();
        if !int_coeff.is_zero() {
            ref_insert_term(&mut out, exp, &int_coeff, n_vars, ctx);
        }
    }
    out
}

fn ref_collect_terms(
    poly: &RefPoly,
    level: usize,
    exp_buf: &mut [u32],
    out: &mut Vec<(Vec<u32>, Rational)>,
    ctx: &mut Context,
) {
    match poly {
        RefPoly::Int(n) => {
            if !n.is_zero() {
                let r = Rational::new(n.clone(), Integer::from(1_i64), ctx).unwrap();
                out.push((exp_buf.to_vec(), r));
            }
        }
        RefPoly::Poly(v) => {
            for (deg, sub) in v.iter().enumerate() {
                if sub.is_zero() {
                    continue;
                }
                exp_buf[level - 1] = u32::try_from(deg).unwrap();
                ref_collect_terms(sub, level - 1, exp_buf, out, ctx);
            }
            exp_buf[level - 1] = 0;
        }
    }
}

fn ref_to_monic_mpoly(
    ring: &MultivariateRing<Rationals>,
    poly: &RefPoly,
    ctx: &mut Context,
) -> MultivariatePolynomial<Rationals> {
    if poly.is_zero() {
        return ring.zero(ctx).unwrap();
    }
    let n_vars = ring.variables().len();
    let mut exp_buf = vec![0_u32; n_vars];
    let mut terms = Vec::new();
    ref_collect_terms(poly, n_vars, &mut exp_buf, &mut terms, ctx);
    let term_refs: Vec<(&[u32], Rational)> = terms
        .iter()
        .map(|(e, r)| (e.as_slice(), r.clone()))
        .collect();
    let raw = ring.from_terms(&term_refs, ctx).unwrap();
    let (_, lc) = raw.leading_term().expect("nonzero reference GCD");
    let inv_lc = Rationals.inverse(lc, ctx).unwrap();
    let scaled_terms: Vec<(&[u32], Rational)> = raw
        .terms()
        .map(|(e, c)| (e, Rationals.multiply(c, &inv_lc, ctx).unwrap()))
        .collect();
    ring.from_terms(&scaled_terms, ctx).unwrap()
}

fn reference_multivariate_gcd(
    ring: &MultivariateRing<Rationals>,
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    ctx: &mut Context,
) -> MultivariatePolynomial<Rationals> {
    let n_vars = ring.variables().len();
    let ref_l = mpoly_to_ref(left, n_vars, ctx);
    let ref_r = mpoly_to_ref(right, n_vars, ctx);
    let ref_g = ref_gcd(&ref_l, &ref_r, n_vars, ctx);
    ref_to_monic_mpoly(ring, &ref_g, ctx)
}

// ---------------------------------------------------------------------------
// Seeded multivariate polynomial generators

fn random_rational(
    rng: &mut SplitMix64,
    max_num: i64,
    allow_frac: bool,
    ctx: &mut Context,
) -> Rational {
    let mut num = 0_i64;
    while num == 0 {
        num = rng.between_i64(-max_num, max_num);
    }
    let den = if allow_frac {
        rng.pick(&[1_i64, 1, 1, 2, 3, 5])
    } else {
        1
    };
    Rational::new(Integer::from(num), Integer::from(den), ctx).unwrap()
}

fn random_mpoly(
    ring: &MultivariateRing<Rationals>,
    rng: &mut SplitMix64,
    max_terms: usize,
    max_deg_per_var: u32,
    max_num: i64,
    allow_frac: bool,
    ctx: &mut Context,
) -> MultivariatePolynomial<Rationals> {
    let n_vars = ring.variables().len();
    let n_terms = 1 + usize::try_from(rng.below(max_terms as u64)).unwrap();
    let mut owned_exps = Vec::with_capacity(n_terms);
    let mut coeffs = Vec::with_capacity(n_terms);
    for _ in 0..n_terms {
        let mut exp = Vec::with_capacity(n_vars);
        for _ in 0..n_vars {
            exp.push(u32::try_from(rng.below(u64::from(max_deg_per_var) + 1)).unwrap());
        }
        owned_exps.push(exp);
        coeffs.push(random_rational(rng, max_num, allow_frac, ctx));
    }
    let refs: Vec<(&[u32], Rational)> = owned_exps
        .iter()
        .zip(coeffs)
        .map(|(e, c)| (e.as_slice(), c))
        .collect();
    ring.from_terms(&refs, ctx).unwrap()
}

fn random_monomial(
    ring: &MultivariateRing<Rationals>,
    rng: &mut SplitMix64,
    max_exp: u32,
    ctx: &mut Context,
) -> MultivariatePolynomial<Rationals> {
    let n_vars = ring.variables().len();
    let mut exp = Vec::with_capacity(n_vars);
    for _ in 0..n_vars {
        exp.push(u32::try_from(rng.below(u64::from(max_exp) + 1)).unwrap());
    }
    ring.from_terms(&[(exp.as_slice(), Rational::from(1_i64))], ctx)
        .unwrap()
}

/// Builds a linear-factor product pair `(a_k, b_k, g_k)` in `Q[x, y]` for even
/// `k` (`m = k / 2`).
fn build_linear_product_pair(
    ring: &MultivariateRing<Rationals>,
    k: u32,
    ctx: &mut Context,
) -> (
    MultivariatePolynomial<Rationals>,
    MultivariatePolynomial<Rationals>,
    MultivariatePolynomial<Rationals>,
) {
    let m = k / 2;
    let mut g = ring.one(ctx).unwrap();
    let mut cof_a = ring.one(ctx).unwrap();
    let mut cof_b = ring.one(ctx).unwrap();

    for j in 1..=m {
        let g_factor = ring
            .from_terms(
                &[
                    (&[1_u32, 0][..], Rational::from(1_i64)),
                    (&[0_u32, 1][..], Rational::from(i64::from(2 * j - 1))),
                    (&[0_u32, 0][..], Rational::from(1_i64)),
                ],
                ctx,
            )
            .unwrap();
        g = ring.multiply(&g, &g_factor, ctx).unwrap();

        let a_factor = ring
            .from_terms(
                &[
                    (&[1_u32, 0][..], Rational::from(1_i64)),
                    (&[0_u32, 1][..], Rational::from(i64::from(2 * j))),
                    (&[0_u32, 0][..], Rational::from(3_i64)),
                ],
                ctx,
            )
            .unwrap();
        cof_a = ring.multiply(&cof_a, &a_factor, ctx).unwrap();

        let b_factor = ring
            .from_terms(
                &[
                    (&[1_u32, 0][..], Rational::from(1_i64)),
                    (&[0_u32, 1][..], Rational::from(i64::from(2 * j))),
                    (&[0_u32, 0][..], Rational::from(5_i64)),
                ],
                ctx,
            )
            .unwrap();
        cof_b = ring.multiply(&cof_b, &b_factor, ctx).unwrap();
    }

    let a = ring.multiply(&g, &cof_a, ctx).unwrap();
    let b = ring.multiply(&g, &cof_b, ctx).unwrap();
    (a, b, g)
}

// ---------------------------------------------------------------------------
// Test 1: Ordered multivariate division invariants, divisor order, and display

#[test]
fn multivariate_divide_recompose_and_remainder_invariants() {
    let mut ctx = roomy_context();

    // 1. 0-variable ring Q[] across valid orders
    for order in [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
        MonomialOrder::block(0),
    ] {
        let ring0 = MultivariateRing::new(Rationals, &[], order, &mut ctx).unwrap();
        let c5 = ring0.constant(&Rational::from(5_i64), &mut ctx).unwrap();
        let c2 = ring0.constant(&Rational::from(2_i64), &mut ctx).unwrap();
        let z0 = ring0.zero(&mut ctx).unwrap();

        let d1 = multivariate_divide(&ring0, &c5, std::slice::from_ref(&c2), &mut ctx).unwrap();
        assert_division_invariants(
            &ring0,
            &c5,
            std::slice::from_ref(&c2),
            &d1,
            &mut ctx,
            &format!("Q[] {order} 5/2"),
        );
        assert!(d1.remainder().is_zero());

        let d2 = multivariate_divide(&ring0, &z0, std::slice::from_ref(&c2), &mut ctx).unwrap();
        assert_division_invariants(
            &ring0,
            &z0,
            std::slice::from_ref(&c2),
            &d2,
            &mut ctx,
            &format!("Q[] {order} 0/2"),
        );
        assert!(d2.quotients()[0].is_zero());
        assert!(d2.remainder().is_zero());
    }

    // 2. 1, 2, and 3 variables across lex, grlex, grevlex, and block(1)
    let orders = [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
        MonomialOrder::block(1),
    ];

    for order in orders {
        // 1 variable
        let ring1 = MultivariateRing::new(Rationals, &["x"], order, &mut ctx).unwrap();
        let f1 = parse_mpoly(&ring1, "3/2*x^4 - 5*x^3 + 7/3*x^2 - x + 4", &mut ctx);
        let divs1 = vec![
            parse_mpoly(&ring1, "2*x^2 - 1", &mut ctx),
            parse_mpoly(&ring1, "x + 3", &mut ctx),
        ];
        let res1 = multivariate_divide(&ring1, &f1, &divs1, &mut ctx).unwrap();
        assert_division_invariants(
            &ring1,
            &f1,
            &divs1,
            &res1,
            &mut ctx,
            &format!("Q[x] {order}"),
        );

        // 2 variables
        let ring2 = MultivariateRing::new(Rationals, &["x", "y"], order, &mut ctx).unwrap();
        let f2 = parse_mpoly(&ring2, "x^2*y + x*y^2 + y^2 - 1/2*x + 3", &mut ctx);
        let divs2 = vec![
            parse_mpoly(&ring2, "x*y - 1", &mut ctx),
            parse_mpoly(&ring2, "y^2 - 1", &mut ctx),
        ];
        let res2 = multivariate_divide(&ring2, &f2, &divs2, &mut ctx).unwrap();
        assert_division_invariants(
            &ring2,
            &f2,
            &divs2,
            &res2,
            &mut ctx,
            &format!("Q[x,y] {order}"),
        );

        // 3 variables
        let ring3 = MultivariateRing::new(Rationals, &["x", "y", "z"], order, &mut ctx).unwrap();
        let f3 = parse_mpoly(
            &ring3,
            "x^2*y*z + x*y^2 + y*z^2 + z^3 - 3/2*x*z + 5",
            &mut ctx,
        );
        let divs3 = vec![
            parse_mpoly(&ring3, "x*y - z", &mut ctx),
            parse_mpoly(&ring3, "y*z - 1", &mut ctx),
            parse_mpoly(&ring3, "z^2 + x", &mut ctx),
        ];
        let res3 = multivariate_divide(&ring3, &f3, &divs3, &mut ctx).unwrap();
        assert_division_invariants(
            &ring3,
            &f3,
            &divs3,
            &res3,
            &mut ctx,
            &format!("Q[x,y,z] {order}"),
        );
    }

    // 3. Seeded stress cases across orders and dimensions
    let mut rng = SplitMix64(0xD1F1_510A_0000_0001);
    for case_idx in 0..40_u64 {
        let order = orders[usize::try_from(case_idx % 4).unwrap()];
        let vars: &[&str] = if case_idx % 2 == 0 {
            &["x", "y"]
        } else {
            &["x", "y", "z"]
        };
        let ring = MultivariateRing::new(Rationals, vars, order, &mut ctx).unwrap();
        let dividend = random_mpoly(&ring, &mut rng, 5, 3, 5, true, &mut ctx);
        let mut divisors = Vec::new();
        for _ in 0..2 {
            let mut d = ring.zero(&mut ctx).unwrap();
            while d.is_zero() {
                d = random_mpoly(&ring, &mut rng, 3, 2, 4, true, &mut ctx);
            }
            divisors.push(d);
        }
        let div = multivariate_divide(&ring, &dividend, &divisors, &mut ctx).unwrap();
        assert_division_invariants(
            &ring,
            &dividend,
            &divisors,
            &div,
            &mut ctx,
            &format!("seeded-div-{case_idx}"),
        );
    }

    // 4. Explicit divisor-order dependence under lex in Q[x, y]
    let ring_lex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();
    let xy2 = parse_mpoly(&ring_lex, "x*y^2", &mut ctx);
    let d_xy = parse_mpoly(&ring_lex, "x*y - 1", &mut ctx);
    let d_y2 = parse_mpoly(&ring_lex, "y^2 - 1", &mut ctx);
    let poly_x = parse_mpoly(&ring_lex, "x", &mut ctx);
    let poly_y = parse_mpoly(&ring_lex, "y", &mut ctx);
    let poly_zero = ring_lex.zero(&mut ctx).unwrap();

    let order_a =
        multivariate_divide(&ring_lex, &xy2, &[d_xy.clone(), d_y2.clone()], &mut ctx).unwrap();
    assert_division_invariants(
        &ring_lex,
        &xy2,
        &[d_xy.clone(), d_y2.clone()],
        &order_a,
        &mut ctx,
        "divisor-order [x*y-1, y^2-1]",
    );
    assert_mpoly_eq(&order_a.quotients()[0], &poly_y, "order_a q0");
    assert_mpoly_eq(&order_a.quotients()[1], &poly_zero, "order_a q1");
    assert_mpoly_eq(order_a.remainder(), &poly_y, "order_a remainder");
    assert_eq!(
        order_a.format_display(&mut ctx).unwrap(),
        "quotients: [y; 0]; remainder: y"
    );

    let order_b =
        multivariate_divide(&ring_lex, &xy2, &[d_y2.clone(), d_xy.clone()], &mut ctx).unwrap();
    assert_division_invariants(
        &ring_lex,
        &xy2,
        &[d_y2.clone(), d_xy.clone()],
        &order_b,
        &mut ctx,
        "divisor-order [y^2-1, x*y-1]",
    );
    assert_mpoly_eq(&order_b.quotients()[0], &poly_x, "order_b q0");
    assert_mpoly_eq(&order_b.quotients()[1], &poly_zero, "order_b q1");
    assert_mpoly_eq(order_b.remainder(), &poly_x, "order_b remainder");
    assert_eq!(
        order_b.format_display(&mut ctx).unwrap(),
        "quotients: [x; 0]; remainder: x"
    );

    // 5. Empty divisor slice
    let f_empty = parse_mpoly(&ring_lex, "x^2 + 2*x*y + y^2", &mut ctx);
    let div_empty = multivariate_divide(&ring_lex, &f_empty, &[], &mut ctx).unwrap();
    assert!(div_empty.quotients().is_empty());
    assert_mpoly_eq(div_empty.remainder(), &f_empty, "0-divisor remainder");
    assert_eq!(
        div_empty.format_display(&mut ctx).unwrap(),
        "quotients: []; remainder: x^2 + 2*x*y + y^2"
    );

    // 6. Zero divisor in any position -> FaultKind::DivisionByZero
    for bad_divisors in [
        vec![poly_zero.clone()],
        vec![poly_x.clone(), poly_zero.clone()],
        vec![poly_zero.clone(), poly_x.clone()],
    ] {
        let err = multivariate_divide(&ring_lex, &xy2, &bad_divisors, &mut ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
        assert_eq!(err.message(), "zero multivariate divisor");
    }

    // 7. Wrong exponent-vector dimension -> FaultKind::OutsideDomain
    let ring1 = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut ctx).unwrap();
    let poly1 = parse_mpoly(&ring1, "x + 1", &mut ctx);
    let err_dividend =
        multivariate_divide(&ring_lex, &poly1, std::slice::from_ref(&d_xy), &mut ctx).unwrap_err();
    assert_eq!(
        err_dividend.kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    let err_divisor =
        multivariate_divide(&ring_lex, &xy2, &[d_xy.clone(), poly1], &mut ctx).unwrap_err();
    assert_eq!(
        err_divisor.kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    // 8. MultivariateDivision::format_display determinism and exact max_output_bytes
    let f_disp = parse_mpoly(&ring_lex, "x^2*y + x*y^2 + y^2", &mut ctx);
    let div_disp = multivariate_divide(&ring_lex, &f_disp, &[d_xy, d_y2], &mut ctx).unwrap();

    let mut ctx_run1 = default_context();
    let text1 = div_disp.format_display(&mut ctx_run1).unwrap();
    let exact_bytes = u64::try_from(text1.len()).unwrap();
    assert_eq!(text1, "quotients: [x + y; 1]; remainder: x + y + 1");
    assert_eq!(ctx_run1.output_used(), exact_bytes);
    assert!(text1.bytes().all(|b| (0x20..=0x7E).contains(&b)));

    let mut ctx_run2 = default_context();
    let text2 = div_disp.format_display(&mut ctx_run2).unwrap();
    assert_eq!(text1, text2);
    assert_eq!(ctx_run2.output_used(), exact_bytes);

    let mut ctx_exact = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes),
        CancelFlag::new(),
    );
    let exact_text = div_disp.format_display(&mut ctx_exact).unwrap();
    assert_eq!(exact_text, text1);
    assert_eq!(ctx_exact.output_used(), exact_bytes);
    assert_eq!(ctx_exact.retained(), Storage::ZERO);

    let mut ctx_short = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes - 1),
        CancelFlag::new(),
    );
    let baseline = ctx_short.retained();
    let lim_err = div_disp.format_display(&mut ctx_short).unwrap_err();
    assert_eq!(lim_err.kind(), ErrorKind::ResourceLimit);
    let exceeded = lim_err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::OutputBytes));
    assert_eq!(exceeded.allowed(), exact_bytes - 1);
    assert!(ctx_short.output_used() < exact_bytes);
    assert_eq!(ctx_short.retained(), baseline);
}

// ---------------------------------------------------------------------------
// Test 2: 1,000 fixed-seed multivariate GCD cases vs independent PRS reference

fn verify_gcd_pair(
    ring: &MultivariateRing<Rationals>,
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    label: &str,
    ctx: &mut Context,
    cases_checked: &mut usize,
) {
    let got = multivariate_gcd(ring, left, right, ctx).unwrap();

    if left.is_zero() && right.is_zero() {
        assert!(got.is_zero(), "{label}: gcd(0, 0) must be 0");
    } else {
        assert!(
            ring.is_monic(&got, ctx).unwrap(),
            "{label}: gcd must be monic under ring order"
        );
        let div_l = multivariate_divide(ring, left, std::slice::from_ref(&got), ctx).unwrap();
        assert!(
            div_l.remainder().is_zero(),
            "{label}: gcd must divide left input"
        );
        let div_r = multivariate_divide(ring, right, std::slice::from_ref(&got), ctx).unwrap();
        assert!(
            div_r.remainder().is_zero(),
            "{label}: gcd must divide right input"
        );
    }

    let expected = reference_multivariate_gcd(ring, left, right, ctx);
    assert_mpoly_eq(&got, &expected, label);
    *cases_checked += 1;
}

#[test]
fn multivariate_gcd_divides_both_inputs_and_matches_reference_on_1000_seeded_cases() {
    let mut ctx = roomy_context();
    let start = Instant::now();

    let orders = [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
    ];
    let rings_1: Vec<_> = orders
        .iter()
        .map(|&ord| MultivariateRing::new(Rationals, &["x"], ord, &mut ctx).unwrap())
        .collect();
    let rings_2: Vec<_> = orders
        .iter()
        .map(|&ord| MultivariateRing::new(Rationals, &["x", "y"], ord, &mut ctx).unwrap())
        .collect();
    let rings_3: Vec<_> = orders
        .iter()
        .map(|&ord| MultivariateRing::new(Rationals, &["x", "y", "z"], ord, &mut ctx).unwrap())
        .collect();

    let mut cases_checked: usize = 0;

    // Part A: Explicit boundary, multi-prime, content, passive-var, and unlucky cases
    for (ord_idx, ring) in rings_1.iter().enumerate() {
        let z = ring.zero(&mut ctx).unwrap();
        let f = parse_mpoly(ring, "-3/2*x^2 + 5*x - 1/3", &mut ctx);
        let c = parse_mpoly(ring, "-7/5", &mut ctx);
        verify_gcd_pair(
            ring,
            &z,
            &z,
            &format!("curated-1v-{ord_idx}-0-0"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &f,
            &z,
            &format!("curated-1v-{ord_idx}-f-0"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &z,
            &f,
            &format!("curated-1v-{ord_idx}-0-f"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &c,
            &f,
            &format!("curated-1v-{ord_idx}-c-f"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &f,
            &c,
            &format!("curated-1v-{ord_idx}-f-c"),
            &mut ctx,
            &mut cases_checked,
        );
    }

    for (ord_idx, ring) in rings_2.iter().enumerate() {
        let z = ring.zero(&mut ctx).unwrap();
        let f = parse_mpoly(ring, "-2/3*x^2*y + 5/4*x*y^2 - 7*y + 1", &mut ctx);
        let c = parse_mpoly(ring, "11/3", &mut ctx);
        verify_gcd_pair(
            ring,
            &z,
            &z,
            &format!("curated-2v-{ord_idx}-0-0"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &f,
            &z,
            &format!("curated-2v-{ord_idx}-f-0"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &z,
            &f,
            &format!("curated-2v-{ord_idx}-0-f"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &c,
            &f,
            &format!("curated-2v-{ord_idx}-c-f"),
            &mut ctx,
            &mut cases_checked,
        );

        // Non-main-variable content (y + 3) and (2*y^2 - 5)
        let a_cont = parse_mpoly(ring, "(y + 3)*(x^2 + y + 1)", &mut ctx);
        let b_cont = parse_mpoly(ring, "(y + 3)*(2*x - y + 4)", &mut ctx);
        verify_gcd_pair(
            ring,
            &a_cont,
            &b_cont,
            &format!("curated-2v-{ord_idx}-y-content"),
            &mut ctx,
            &mut cases_checked,
        );

        // Monomial + polynomial factor
        let a_mono = parse_mpoly(ring, "x^2*y^3*(x - 2*y + 1)*(x + y)", &mut ctx);
        let b_mono = parse_mpoly(ring, "x^3*y^2*(x - 2*y + 1)*(2*x - 3)", &mut ctx);
        verify_gcd_pair(
            ring,
            &a_mono,
            &b_mono,
            &format!("curated-2v-{ord_idx}-monomial"),
            &mut ctx,
            &mut cases_checked,
        );

        // Multi-prime large-integer coefficient pair (forcing CRT across multiple primes)
        let big_int = Integer::from(1_099_511_627_791_i64); // > 2^40
        let big_g = ring
            .from_terms(
                &[
                    (&[1_u32, 0][..], Rational::from(1_i64)),
                    (
                        &[0_u32, 1][..],
                        Rational::new(big_int.clone(), Integer::from(1_i64), &mut ctx).unwrap(),
                    ),
                    (&[0_u32, 0][..], Rational::from(-17_i64)),
                ],
                &mut ctx,
            )
            .unwrap();
        let big_a = ring
            .multiply(
                &big_g,
                &parse_mpoly(ring, "3*x + y + 2", &mut ctx),
                &mut ctx,
            )
            .unwrap();
        let big_b = ring
            .multiply(
                &big_g,
                &parse_mpoly(ring, "5*x - 2*y + 7", &mut ctx),
                &mut ctx,
            )
            .unwrap();
        verify_gcd_pair(
            ring,
            &big_a,
            &big_b,
            &format!("curated-2v-{ord_idx}-multiprime"),
            &mut ctx,
            &mut cases_checked,
        );

        // Unlucky primes (p = 2, 3, 5, 7) and unlucky evaluation points (y = 0, 1)
        let unlucky_p_a = parse_mpoly(ring, "(x + y + 1)*(x + 2*y + 1)", &mut ctx);
        let unlucky_p_b = parse_mpoly(
            ring,
            "(x + y + 1)*((x + 2*y + 1) + 210*(x - y + 2))",
            &mut ctx,
        );
        verify_gcd_pair(
            ring,
            &unlucky_p_a,
            &unlucky_p_b,
            &format!("curated-2v-{ord_idx}-unlucky-prime"),
            &mut ctx,
            &mut cases_checked,
        );
        let unlucky_e_a = parse_mpoly(ring, "(x + y + 1)*(x + y + 2)", &mut ctx);
        let unlucky_e_b = parse_mpoly(
            ring,
            "(x + y + 1)*((x + y + 2) + y*(y - 1)*(x + 5))",
            &mut ctx,
        );
        verify_gcd_pair(
            ring,
            &unlucky_e_a,
            &unlucky_e_b,
            &format!("curated-2v-{ord_idx}-unlucky-eval"),
            &mut ctx,
            &mut cases_checked,
        );
    }

    for (ord_idx, ring) in rings_3.iter().enumerate() {
        let z = ring.zero(&mut ctx).unwrap();
        let f = parse_mpoly(ring, "1/2*x*y*z - 3/4*y^2 + z", &mut ctx);
        verify_gcd_pair(
            ring,
            &z,
            &z,
            &format!("curated-3v-{ord_idx}-0-0"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &f,
            &z,
            &format!("curated-3v-{ord_idx}-f-0"),
            &mut ctx,
            &mut cases_checked,
        );
        verify_gcd_pair(
            ring,
            &z,
            &f,
            &format!("curated-3v-{ord_idx}-0-f"),
            &mut ctx,
            &mut cases_checked,
        );

        // Non-main-variable content (y^2 + z)
        let a_3c = parse_mpoly(ring, "(y^2 + z)*(x + y - z)", &mut ctx);
        let b_3c = parse_mpoly(ring, "(y^2 + z)*(2*x - y + 3*z)", &mut ctx);
        verify_gcd_pair(
            ring,
            &a_3c,
            &b_3c,
            &format!("curated-3v-{ord_idx}-yz-content"),
            &mut ctx,
            &mut cases_checked,
        );

        // Passive variable: z appears only in left, y appears in both
        let a_pass = parse_mpoly(ring, "(x + y)*(x*z + y - 1)", &mut ctx);
        let b_pass = parse_mpoly(ring, "(x + y)*(2*x - 3*y + 5)", &mut ctx);
        verify_gcd_pair(
            ring,
            &a_pass,
            &b_pass,
            &format!("curated-3v-{ord_idx}-passive-var"),
            &mut ctx,
            &mut cases_checked,
        );
    }

    // Part B: Fixed-seed randomized cases bringing the total to exactly 1,000
    const TOTAL_CASES: usize = 1_000;
    assert!(cases_checked < TOTAL_CASES);
    let mut rng = SplitMix64(0x4D56_4743_445F_1000);

    while cases_checked < TOTAL_CASES {
        let idx = cases_checked;
        let ord_idx = usize::try_from(rng.below(3)).unwrap();
        let var_bucket = rng.below(20);
        let (ring, n_vars) = if var_bucket < 4 {
            (&rings_1[ord_idx], 1_usize)
        } else if var_bucket < 15 {
            (&rings_2[ord_idx], 2_usize)
        } else {
            (&rings_3[ord_idx], 3_usize)
        };

        let kind = rng.below(10);
        let (left, right) = match kind {
            // Coprime or near-coprime pair (no forced common factor)
            0..=1 => {
                let (max_t, max_d) = if n_vars == 3 { (3, 1) } else { (4, 2) };
                let a = random_mpoly(ring, &mut rng, max_t, max_d, 6, true, &mut ctx);
                let b = random_mpoly(ring, &mut rng, max_t, max_d, 6, true, &mut ctx);
                (a, b)
            }
            // Monomial factor * common * cofactors
            2 => {
                let mono = random_monomial(ring, &mut rng, 2, &mut ctx);
                let (max_t, max_d) = if n_vars == 3 { (2, 1) } else { (3, 1) };
                let common = random_mpoly(ring, &mut rng, max_t, max_d, 5, true, &mut ctx);
                let base = ring.multiply(&mono, &common, &mut ctx).unwrap();
                let ca = random_mpoly(ring, &mut rng, max_t, max_d, 5, true, &mut ctx);
                let cb = random_mpoly(ring, &mut rng, max_t, max_d, 5, true, &mut ctx);
                (
                    ring.multiply(&base, &ca, &mut ctx).unwrap(),
                    ring.multiply(&base, &cb, &mut ctx).unwrap(),
                )
            }
            // Non-main-variable content (for n_vars >= 2)
            3 if n_vars >= 2 => {
                let c0 = rng.between_i64(-5, 5);
                let c1 = if rng.below(2) == 0 { 1_i64 } else { -2_i64 };
                let content = if n_vars == 2 {
                    ring.from_terms(
                        &[
                            (&[0_u32, 1][..], Rational::from(c1)),
                            (
                                &[0_u32, 0][..],
                                Rational::from(if c0 == 0 { 1 } else { c0 }),
                            ),
                        ],
                        &mut ctx,
                    )
                    .unwrap()
                } else {
                    ring.from_terms(
                        &[
                            (&[0_u32, 1, 0][..], Rational::from(c1)),
                            (&[0_u32, 0, 1][..], Rational::from(1_i64)),
                            (
                                &[0_u32, 0, 0][..],
                                Rational::from(if c0 == 0 { 1 } else { c0 }),
                            ),
                        ],
                        &mut ctx,
                    )
                    .unwrap()
                };
                let common = random_mpoly(ring, &mut rng, 2, 1, 4, false, &mut ctx);
                let base = ring.multiply(&content, &common, &mut ctx).unwrap();
                let ca = random_mpoly(ring, &mut rng, 2, 1, 4, true, &mut ctx);
                let cb = random_mpoly(ring, &mut rng, 2, 1, 4, true, &mut ctx);
                (
                    ring.multiply(&base, &ca, &mut ctx).unwrap(),
                    ring.multiply(&base, &cb, &mut ctx).unwrap(),
                )
            }
            // Multi-prime large-integer coefficients
            4 => {
                let big = i64::try_from(100_000_000_u64 + rng.below(9_000_000_000)).unwrap();
                let sign = if rng.below(2) == 0 { 1_i64 } else { -1_i64 };
                let big_rat = Rational::from(sign * big);
                let mut e_var = vec![0_u32; n_vars];
                e_var[0] = 1;
                let mut e_const = vec![0_u32; n_vars];
                if n_vars >= 2 {
                    e_const[1] = 1;
                }
                let common = ring
                    .from_terms(
                        &[
                            (e_var.as_slice(), Rational::from(1_i64)),
                            (e_const.as_slice(), big_rat),
                            (vec![0_u32; n_vars].as_slice(), Rational::from(3_i64)),
                        ],
                        &mut ctx,
                    )
                    .unwrap();
                let ca = random_mpoly(ring, &mut rng, 2, 1, 4, false, &mut ctx);
                let cb = random_mpoly(ring, &mut rng, 2, 1, 4, false, &mut ctx);
                (
                    ring.multiply(&common, &ca, &mut ctx).unwrap(),
                    ring.multiply(&common, &cb, &mut ctx).unwrap(),
                )
            }
            // Unlucky prime / unlucky evaluation point perturbation
            5 if n_vars == 2 => {
                let common = random_mpoly(ring, &mut rng, 3, 1, 4, false, &mut ctx);
                let ca = random_mpoly(ring, &mut rng, 3, 1, 4, false, &mut ctx);
                let perturb = if rng.below(2) == 0 {
                    // Divisible by 30 = 2*3*5
                    let delta = random_mpoly(ring, &mut rng, 2, 1, 3, false, &mut ctx);
                    let scale = ring.constant(&Rational::from(30_i64), &mut ctx).unwrap();
                    ring.multiply(&scale, &delta, &mut ctx).unwrap()
                } else {
                    // Vanishes at y = 0 and y = 1
                    let y_mask = parse_mpoly(ring, "y*(y - 1)", &mut ctx);
                    let delta = random_mpoly(ring, &mut rng, 2, 1, 3, false, &mut ctx);
                    ring.multiply(&y_mask, &delta, &mut ctx).unwrap()
                };
                let cb = ring.add(&ca, &perturb, &mut ctx).unwrap();
                (
                    ring.multiply(&common, &ca, &mut ctx).unwrap(),
                    ring.multiply(&common, &cb, &mut ctx).unwrap(),
                )
            }
            // General nontrivial common factor with rational coefficients
            _ => {
                let (max_t, max_d) = if n_vars == 3 {
                    (2, 1)
                } else if n_vars == 2 {
                    (3, 2)
                } else {
                    (4, 3)
                };
                let common = random_mpoly(ring, &mut rng, max_t, max_d, 6, true, &mut ctx);
                let ca = random_mpoly(ring, &mut rng, max_t, 1, 6, true, &mut ctx);
                let cb = random_mpoly(ring, &mut rng, max_t, 1, 6, true, &mut ctx);
                (
                    ring.multiply(&common, &ca, &mut ctx).unwrap(),
                    ring.multiply(&common, &cb, &mut ctx).unwrap(),
                )
            }
        };

        verify_gcd_pair(
            ring,
            &left,
            &right,
            &format!("seeded-{idx}-n{n_vars}-ord{ord_idx}-k{kind}"),
            &mut ctx,
            &mut cases_checked,
        );
    }

    assert_eq!(cases_checked, TOTAL_CASES);
    println!(
        "seeded-multivariate-gcd\tcases={cases_checked}\telapsed_ms={}",
        start.elapsed().as_millis()
    );
}

// ---------------------------------------------------------------------------
// Test 3: Linear-factor product GCD benchmarks for k = 4, 8, 12 + baseline case

#[test]
fn linear_product_gcd_matches_expected_g_k_for_k_4_8_12() {
    let mut build_ctx = roomy_context();
    let ring =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut build_ctx).unwrap();

    for k in [4_u32, 8, 12] {
        let (a_k, b_k, g_k) = build_linear_product_pair(&ring, k, &mut build_ctx);

        let mut run_ctx = Context::new(Limits::new().with_max_work(50_000_000), CancelFlag::new());
        let start = Instant::now();
        let got = multivariate_gcd(&ring, &a_k, &b_k, &mut run_ctx).unwrap();
        let elapsed_ms = start.elapsed().as_millis();
        let work_used = run_ctx.work_used();
        assert_eq!(run_ctx.retained(), Storage::ZERO);
        assert_eq!(run_ctx.open_frames(), 0);

        assert_mpoly_eq(&got, &g_k, &format!("linear product gcd k={k}"));

        let div_a =
            multivariate_divide(&ring, &a_k, std::slice::from_ref(&got), &mut build_ctx).unwrap();
        assert!(div_a.remainder().is_zero(), "g_{k} must divide A_{k}");
        let div_b =
            multivariate_divide(&ring, &b_k, std::slice::from_ref(&got), &mut build_ctx).unwrap();
        assert!(div_b.remainder().is_zero(), "g_{k} must divide B_{k}");

        let within_default = work_used <= Limits::new().get(LimitField::Work);
        println!(
            "linear-product-gcd\tk={k}\twork={work_used}\twithin_default_limits={within_default}\telapsed_ms={elapsed_ms}"
        );
    }

    // Verify baseline GCD case multivariate_gcd(x^2 - y^2, x + y) == x + y succeeds well
    // within default Limits::new().
    let mut def_ctx = default_context();
    let def_ring =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut def_ctx).unwrap();
    let left = parse_mpoly(&def_ring, "x^2 - y^2", &mut def_ctx);
    let right = parse_mpoly(&def_ring, "x + y", &mut def_ctx);
    let work_before = def_ctx.work_used();
    let got_base = multivariate_gcd(&def_ring, &left, &right, &mut def_ctx).unwrap();
    let base_work = def_ctx.work_used() - work_before;
    assert_mpoly_eq(
        &got_base,
        &right,
        "baseline multivariate_gcd(x^2 - y^2, x + y)",
    );
    assert!(
        base_work < Limits::new().get(LimitField::Work) / 100,
        "baseline multivariate_gcd work {base_work} should stay well within default work limit"
    );
}

// ---------------------------------------------------------------------------
// Test 4: Exact limits, cancellation at every charge point, rollback, 2 MiB stack

#[test]
fn multivariate_division_and_gcd_respect_exact_limits_cancellation_rollback_and_stack() {
    let mut setup_ctx = roomy_context();
    let ring =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut setup_ctx).unwrap();

    // --- Part A: multivariate_divide exact work limit & cancellation rollback ---
    let dividend = parse_mpoly(&ring, "x^2*y + x*y^2 + y^2", &mut setup_ctx);
    let d1 = parse_mpoly(&ring, "x*y - 1", &mut setup_ctx);
    let d2 = parse_mpoly(&ring, "y^2 - 1", &mut setup_ctx);
    let divisors = vec![d1, d2];
    let dividend_snap = (
        dividend.monomials().to_vec(),
        dividend.coefficients().to_vec(),
    );
    let divisors_snap: Vec<_> = divisors
        .iter()
        .map(|d| (d.monomials().to_vec(), d.coefficients().to_vec()))
        .collect();

    let div_probe = CountingProbe::never();
    let mut div_measure_ctx = Context::with_observers(
        Limits::new(),
        Box::new(FixedClock),
        Box::new(div_probe.clone()),
    );
    let div_baseline =
        multivariate_divide(&ring, &dividend, &divisors, &mut div_measure_ctx).unwrap();
    let div_exact_work = div_measure_ctx.work_used();
    let div_charge_points = div_probe.polls();
    assert!(div_exact_work > 1 && div_charge_points > 0);
    assert_eq!(div_measure_ctx.retained(), Storage::ZERO);
    assert_eq!(div_measure_ctx.open_frames(), 0);

    // Exact work passes
    let mut div_exact_ctx = Context::new(
        Limits::new().with_max_work(div_exact_work),
        CancelFlag::new(),
    );
    let div_exact = multivariate_divide(&ring, &dividend, &divisors, &mut div_exact_ctx).unwrap();
    assert_eq!(div_exact_ctx.work_used(), div_exact_work);
    assert_eq!(div_exact_ctx.retained(), Storage::ZERO);
    assert_mpoly_eq(
        div_exact.remainder(),
        div_baseline.remainder(),
        "div exact rem",
    );

    // Exact work - 1 fails with ResourceLimit(Work) and preserves retained storage + inputs
    let mut div_short_ctx = Context::new(
        Limits::new().with_max_work(div_exact_work - 1),
        CancelFlag::new(),
    );
    let pre_res = div_short_ctx.reserve(Storage::new(3, 48)).unwrap();
    let expected_retained = div_short_ctx.retained();
    let div_lim_err =
        multivariate_divide(&ring, &dividend, &divisors, &mut div_short_ctx).unwrap_err();
    assert_eq!(div_lim_err.kind(), ErrorKind::ResourceLimit);
    let div_exc = div_lim_err.exceeded().unwrap();
    assert_eq!(div_exc.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(div_exc.allowed(), div_exact_work - 1);
    assert_eq!(div_short_ctx.retained(), expected_retained);
    assert_eq!(div_short_ctx.open_frames(), 0);
    div_short_ctx.release(pre_res);
    assert_eq!(div_short_ctx.retained(), Storage::ZERO);
    assert_eq!(dividend.monomials(), dividend_snap.0.as_slice());
    assert_eq!(dividend.coefficients(), dividend_snap.1.as_slice());
    for (d, (ms, cs)) in divisors.iter().zip(&divisors_snap) {
        assert_eq!(d.monomials(), ms.as_slice());
        assert_eq!(d.coefficients(), cs.as_slice());
    }

    // Cancellation via CancelFlag
    let cancel_flag = CancelFlag::new();
    cancel_flag.cancel();
    let mut div_flag_ctx = Context::new(Limits::new(), cancel_flag);
    let pre_flag_res = div_flag_ctx.reserve(Storage::new(2, 32)).unwrap();
    let flag_ret = div_flag_ctx.retained();
    let flag_err = multivariate_divide(&ring, &dividend, &divisors, &mut div_flag_ctx).unwrap_err();
    assert_eq!(flag_err.kind(), ErrorKind::Cancelled);
    assert_eq!(div_flag_ctx.retained(), flag_ret);
    div_flag_ctx.release(pre_flag_res);

    // Cancellation at every charge point 1..=div_charge_points
    for k in 1..=div_charge_points {
        let probe = CountingProbe::after(k - 1);
        let mut c_ctx =
            Context::with_observers(Limits::new(), Box::new(FixedClock), Box::new(probe.clone()));
        let hold = c_ctx.reserve(Storage::new(1, 16)).unwrap();
        let ret = c_ctx.retained();
        let err = multivariate_divide(&ring, &dividend, &divisors, &mut c_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled, "div cancel k={k}");
        assert_eq!(probe.polls(), k, "div cancel k={k}");
        assert_eq!(c_ctx.retained(), ret, "div cancel retained k={k}");
        assert_eq!(c_ctx.open_frames(), 0, "div cancel frames k={k}");
        c_ctx.release(hold);
    }

    // --- Part B: multivariate_gcd exact work limit & cancellation rollback ---
    let left_g = parse_mpoly(&ring, "(x + 2*y - 1)*(x - y + 3)", &mut setup_ctx);
    let right_g = parse_mpoly(&ring, "(x + 2*y - 1)*(2*x + y - 5)", &mut setup_ctx);
    let left_snap = (left_g.monomials().to_vec(), left_g.coefficients().to_vec());
    let right_snap = (
        right_g.monomials().to_vec(),
        right_g.coefficients().to_vec(),
    );

    let gcd_probe = CountingProbe::never();
    let mut gcd_measure_ctx = Context::with_observers(
        Limits::new(),
        Box::new(FixedClock),
        Box::new(gcd_probe.clone()),
    );
    let gcd_baseline = multivariate_gcd(&ring, &left_g, &right_g, &mut gcd_measure_ctx).unwrap();
    let gcd_exact_work = gcd_measure_ctx.work_used();
    let gcd_charge_points = gcd_probe.polls();
    assert!(gcd_exact_work > 1 && gcd_charge_points > 0);
    assert_eq!(gcd_measure_ctx.retained(), Storage::ZERO);
    assert_eq!(gcd_measure_ctx.open_frames(), 0);

    // Exact work passes
    let mut gcd_exact_ctx = Context::new(
        Limits::new().with_max_work(gcd_exact_work),
        CancelFlag::new(),
    );
    let gcd_exact = multivariate_gcd(&ring, &left_g, &right_g, &mut gcd_exact_ctx).unwrap();
    assert_eq!(gcd_exact_ctx.work_used(), gcd_exact_work);
    assert_eq!(gcd_exact_ctx.retained(), Storage::ZERO);
    assert_eq!(gcd_exact_ctx.open_frames(), 0);
    assert_mpoly_eq(&gcd_exact, &gcd_baseline, "gcd exact work");

    // Exact work - 1 fails with ResourceLimit(Work) and preserves retained storage + inputs
    let mut gcd_short_ctx = Context::new(
        Limits::new().with_max_work(gcd_exact_work - 1),
        CancelFlag::new(),
    );
    let pre_gcd_res = gcd_short_ctx.reserve(Storage::new(5, 64)).unwrap();
    let gcd_ret = gcd_short_ctx.retained();
    let gcd_lim_err = multivariate_gcd(&ring, &left_g, &right_g, &mut gcd_short_ctx).unwrap_err();
    assert_eq!(gcd_lim_err.kind(), ErrorKind::ResourceLimit);
    let gcd_exc = gcd_lim_err.exceeded().unwrap();
    assert_eq!(gcd_exc.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(gcd_exc.allowed(), gcd_exact_work - 1);
    assert_eq!(gcd_short_ctx.retained(), gcd_ret);
    assert_eq!(gcd_short_ctx.open_frames(), 0);
    gcd_short_ctx.release(pre_gcd_res);
    assert_eq!(gcd_short_ctx.retained(), Storage::ZERO);
    assert_eq!(left_g.monomials(), left_snap.0.as_slice());
    assert_eq!(left_g.coefficients(), left_snap.1.as_slice());
    assert_eq!(right_g.monomials(), right_snap.0.as_slice());
    assert_eq!(right_g.coefficients(), right_snap.1.as_slice());

    // Cancellation via CancelFlag
    let gcd_flag = CancelFlag::new();
    gcd_flag.cancel();
    let mut gcd_flag_ctx = Context::new(Limits::new(), gcd_flag);
    let pre_flag = gcd_flag_ctx.reserve(Storage::new(2, 32)).unwrap();
    let flag_ret = gcd_flag_ctx.retained();
    let gcd_flag_err = multivariate_gcd(&ring, &left_g, &right_g, &mut gcd_flag_ctx).unwrap_err();
    assert_eq!(gcd_flag_err.kind(), ErrorKind::Cancelled);
    assert_eq!(gcd_flag_ctx.retained(), flag_ret);
    assert_eq!(gcd_flag_ctx.open_frames(), 0);
    gcd_flag_ctx.release(pre_flag);

    // Cancellation at every charge point 1..=gcd_charge_points
    for k in 1..=gcd_charge_points {
        let probe = CountingProbe::after(k - 1);
        let mut c_ctx =
            Context::with_observers(Limits::new(), Box::new(FixedClock), Box::new(probe.clone()));
        let hold = c_ctx.reserve(Storage::new(1, 16)).unwrap();
        let ret = c_ctx.retained();
        let err = multivariate_gcd(&ring, &left_g, &right_g, &mut c_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled, "gcd cancel k={k}");
        assert_eq!(probe.polls(), k, "gcd cancel k={k}");
        assert_eq!(c_ctx.retained(), ret, "gcd cancel retained k={k}");
        assert_eq!(c_ctx.open_frames(), 0, "gcd cancel frames k={k}");
        c_ctx.release(hold);
    }

    // Verify inputs untouched after full cancellation sweep
    assert_eq!(left_g.monomials(), left_snap.0.as_slice());
    assert_eq!(left_g.coefficients(), left_snap.1.as_slice());
    assert_eq!(right_g.monomials(), right_snap.0.as_slice());
    assert_eq!(right_g.coefficients(), right_snap.1.as_slice());

    // --- Part C: 5-variable GCD and ordered division on a 2 MiB thread stack ---
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut ctx = roomy_context();
            for order in [MonomialOrder::Lex, MonomialOrder::GradedReverseLex] {
                let ring5 =
                    MultivariateRing::new(Rationals, &["x", "y", "z", "u", "v"], order, &mut ctx)
                        .unwrap();
                let g = parse_mpoly(&ring5, "x + 2*y - z + u + 3*v + 1", &mut ctx);
                let cof_a = parse_mpoly(&ring5, "x - y + 2*z - u + v - 1", &mut ctx);
                let cof_b = parse_mpoly(&ring5, "2*x + y - z + 3*u - v + 2", &mut ctx);
                let a = ring5.multiply(&g, &cof_a, &mut ctx).unwrap();
                let b = ring5.multiply(&g, &cof_b, &mut ctx).unwrap();

                let got = multivariate_gcd(&ring5, &a, &b, &mut ctx).unwrap();
                assert!(ring5.is_monic(&got, &mut ctx).unwrap());
                assert_mpoly_eq(&got, &g, &format!("5-var gcd {order}"));

                let extra_div = parse_mpoly(&ring5, "y*z - u*v + 1", &mut ctx);
                let div =
                    multivariate_divide(&ring5, &a, &[g.clone(), extra_div.clone()], &mut ctx)
                        .unwrap();
                assert_division_invariants(
                    &ring5,
                    &a,
                    &[g, extra_div],
                    &div,
                    &mut ctx,
                    &format!("5-var div {order}"),
                );
                assert!(div.remainder().is_zero());
            }
        })
        .expect("spawn 2 MiB stack thread");
    handle.join().expect("2 MiB stack thread panicked");

    println!(
        "resource-boundary\tdiv_work={div_exact_work}\tdiv_points={div_charge_points}\tgcd_work={gcd_exact_work}\tgcd_points={gcd_charge_points}"
    );
}

// ---------------------------------------------------------------------------
// Multivariate factorization helpers

const MULTIVARIATE_FACTORS_HEADER: &str = "polynomial\tcoefficient\tfactors";
const MULTIVARIATE_FACTORS_EXPECTED_ROWS: usize = 24;

#[derive(Debug)]
struct MultivariateFactorFixtureRow {
    polynomial: String,
    coefficient: String,
    factors: Vec<(String, u64)>,
}

fn parse_multivariate_factors_fixture(
    text: &str,
) -> Result<Vec<MultivariateFactorFixtureRow>, String> {
    let mut lines = text.lines();
    let header = lines
        .next()
        .ok_or_else(|| "missing TSV header row".to_string())?;
    if header != MULTIVARIATE_FACTORS_HEADER {
        return Err(format!("unexpected header row: {header:?}"));
    }

    let mut rows = Vec::new();
    for (idx, line) in lines.enumerate() {
        let line_no = idx + 2;
        if line.is_empty() {
            return Err(format!("line {line_no}: unexpected empty line"));
        }
        if line.starts_with('#') {
            return Err(format!("line {line_no}: unexpected comment line"));
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 3 {
            return Err(format!(
                "line {line_no}: expected 3 columns, found {}",
                cols.len()
            ));
        }
        if cols[0].is_empty() || cols[1].is_empty() || cols[2].is_empty() {
            return Err(format!("line {line_no}: empty field"));
        }
        let mut factors = Vec::new();
        for piece in cols[2].split(';') {
            let parts: Vec<&str> = piece.split('|').collect();
            if parts.len() != 2 || parts[0].is_empty() || parts[1].is_empty() {
                return Err(format!("line {line_no}: malformed factor entry {piece:?}"));
            }
            let mult = parts[1]
                .parse::<u64>()
                .map_err(|err| format!("line {line_no}: bad multiplicity {:?}: {err}", parts[1]))?;
            if mult == 0 {
                return Err(format!("line {line_no}: multiplicity must be positive"));
            }
            factors.push((parts[0].to_string(), mult));
        }
        rows.push(MultivariateFactorFixtureRow {
            polynomial: cols[0].to_string(),
            coefficient: cols[1].to_string(),
            factors,
        });
    }

    if rows.len() != MULTIVARIATE_FACTORS_EXPECTED_ROWS {
        return Err(format!(
            "expected {MULTIVARIATE_FACTORS_EXPECTED_ROWS} rows, found {}",
            rows.len()
        ));
    }
    Ok(rows)
}

fn parse_rational_str(text: &str, ctx: &mut Context) -> Rational {
    let trimmed = text.trim();
    if let Some((num_s, den_s)) = trimmed.split_once('/') {
        let num = num_s.parse::<i64>().expect("parse rational numerator");
        let den = den_s.parse::<i64>().expect("parse rational denominator");
        Rational::new(Integer::from(num), Integer::from(den), ctx).unwrap()
    } else {
        let num = trimmed.parse::<i64>().expect("parse integer rational");
        Rational::from(num)
    }
}

/// Independent canonical order comparator for multivariate factors:
/// ascending total degree, then lexicographic comparison of terms in strictly
/// descending `ring.order()` (monomial then rational coefficient; shorter term
/// list precedes longer).
fn compare_canonical_factor(
    ring: &MultivariateRing<Rationals>,
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    ctx: &mut Context,
) -> Ordering {
    let deg_ord = left.total_degree().cmp(&right.total_degree());
    if deg_ord != Ordering::Equal {
        return deg_ord;
    }

    let order = ring.order();
    let mut left_iter = left.terms().rev();
    let mut right_iter = right.terms().rev();
    loop {
        match (left_iter.next(), right_iter.next()) {
            (Some((l_exp, l_coeff)), Some((r_exp, r_coeff))) => {
                let exp_ord = order.compare_exponents(l_exp, r_exp);
                if exp_ord != Ordering::Equal {
                    return exp_ord;
                }
                let coeff_ord = l_coeff.compare(r_coeff, ctx).unwrap();
                if coeff_ord != Ordering::Equal {
                    return coeff_ord;
                }
            }
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (None, None) => return Ordering::Equal,
        }
    }
}

fn assert_factorization_invariants(
    ring: &MultivariateRing<Rationals>,
    input: &MultivariatePolynomial<Rationals>,
    fac: &MultivariateFactorization,
    ctx: &mut Context,
    label: &str,
) {
    let recomposed = fac
        .recompose(ctx)
        .expect("recompose multivariate factorization");
    assert_mpoly_eq(&recomposed, input, &format!("{label}: recomposition"));

    if input.is_zero() {
        assert!(
            fac.leading().is_zero(),
            "{label}: zero input leading must be 0"
        );
        assert!(
            fac.factors().is_empty(),
            "{label}: zero input has no factors"
        );
        return;
    }

    let (_, input_lc) = input
        .leading_term()
        .expect("nonzero input must have a leading term");
    assert_eq!(fac.leading(), input_lc, "{label}: leading coefficient");

    if input.total_degree() == Some(0) {
        assert!(
            fac.factors().is_empty(),
            "{label}: nonzero constant has no factors"
        );
        return;
    }

    assert!(
        !fac.factors().is_empty(),
        "{label}: non-constant polynomial must have at least one factor"
    );
    for (idx, entry) in fac.factors().iter().enumerate() {
        assert!(
            entry.multiplicity() >= 1,
            "{label}: factor[{idx}] multiplicity must be positive"
        );
        assert!(
            entry.factor().total_degree().is_some_and(|deg| deg >= 1),
            "{label}: factor[{idx}] must be non-constant"
        );
        assert!(
            ring.is_monic(entry.factor(), ctx).unwrap(),
            "{label}: factor[{idx}] must be monic under ring order"
        );
    }

    for pair in fac.factors().windows(2) {
        let ord = compare_canonical_factor(ring, pair[0].factor(), pair[1].factor(), ctx);
        assert_eq!(
            ord,
            Ordering::Less,
            "{label}: factors must be strictly increasing in canonical order"
        );
    }
}

fn assert_factorization_display_invariants(fac: &MultivariateFactorization, label: &str) -> String {
    let mut ctx1 = default_context();
    let text1 = fac.format_display(&mut ctx1).unwrap();
    let exact_bytes = u64::try_from(text1.len()).unwrap();
    assert_eq!(
        ctx1.output_used(),
        exact_bytes,
        "{label}: output_used must equal formatted byte length"
    );
    assert_eq!(ctx1.retained(), Storage::ZERO, "{label}: display retained");
    assert!(
        text1.bytes().all(|b| (0x20..=0x7E).contains(&b)),
        "{label}: display must be printable ASCII"
    );

    let mut ctx2 = default_context();
    let text2 = fac.format_display(&mut ctx2).unwrap();
    assert_eq!(text1, text2, "{label}: deterministic display");
    assert_eq!(ctx2.output_used(), exact_bytes, "{label}: run2 output_used");

    let mut ctx_exact = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes),
        CancelFlag::new(),
    );
    let exact_text = fac.format_display(&mut ctx_exact).unwrap();
    assert_eq!(exact_text, text1, "{label}: exact output budget text");
    assert_eq!(ctx_exact.output_used(), exact_bytes);
    assert_eq!(ctx_exact.retained(), Storage::ZERO);

    let mut ctx_short = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes - 1),
        CancelFlag::new(),
    );
    let pre_res = ctx_short.reserve(Storage::new(2, 32)).unwrap();
    let expected_ret = ctx_short.retained();
    let err = fac.format_display(&mut ctx_short).unwrap_err();
    assert_eq!(
        err.kind(),
        ErrorKind::ResourceLimit,
        "{label}: short output err"
    );
    let exceeded = err.exceeded().unwrap();
    assert_eq!(
        exceeded.id(),
        &LimitId::Field(LimitField::OutputBytes),
        "{label}: short output field"
    );
    assert_eq!(exceeded.allowed(), exact_bytes - 1);
    assert!(ctx_short.output_used() < exact_bytes);
    assert_eq!(ctx_short.retained(), expected_ret);
    ctx_short.release(pre_res);
    assert_eq!(ctx_short.retained(), Storage::ZERO);

    text1
}

/// Binary searches the smallest limit value in `[1, upper]` for which
/// `factor_multivariate` succeeds, then asserts that `min - 1` fails with
/// `ErrorKind::ResourceLimit` naming `field` and leaves retained storage clean.
fn assert_exact_factor_limit_boundary(
    ring: &MultivariateRing<Rationals>,
    poly: &MultivariatePolynomial<Rationals>,
    field: LimitField,
    upper: u64,
    set_limit: impl Fn(Limits, u64) -> Limits,
    label: &str,
) -> u64 {
    let mut lo = 1_u64;
    let mut hi = upper;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let mut ctx = Context::new(set_limit(Limits::new(), mid), CancelFlag::new());
        if factor_multivariate(ring, poly, &mut ctx).is_ok() {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let min_val = lo;
    assert!(
        min_val > 1,
        "{label}: minimum limit {min_val} should exceed 1"
    );

    // Passing at exact minimum
    let mut pass_ctx = Context::new(set_limit(Limits::new(), min_val), CancelFlag::new());
    let fac = factor_multivariate(ring, poly, &mut pass_ctx)
        .unwrap_or_else(|e| panic!("{label}: expected pass at {min_val}, got {e:?}"));
    assert_eq!(pass_ctx.retained(), Storage::ZERO, "{label}: pass retained");
    assert_eq!(pass_ctx.open_frames(), 0, "{label}: pass frames");
    let mut check_ctx = roomy_context();
    assert_factorization_invariants(ring, poly, &fac, &mut check_ctx, label);

    // Strict failure at min_val - 1 with zero pre-held reservation
    let mut strict_fail_ctx =
        Context::new(set_limit(Limits::new(), min_val - 1), CancelFlag::new());
    let strict_err = factor_multivariate(ring, poly, &mut strict_fail_ctx).expect_err(&format!(
        "{label}: expected strict failure at {}",
        min_val - 1
    ));
    assert_eq!(
        strict_err.kind(),
        ErrorKind::ResourceLimit,
        "{label}: strict error kind"
    );
    let strict_exceeded = strict_err.exceeded().unwrap();
    assert_eq!(
        strict_exceeded.id(),
        &LimitId::Field(field),
        "{label}: strict limit field"
    );
    assert_eq!(
        strict_exceeded.allowed(),
        min_val - 1,
        "{label}: strict allowed value"
    );
    assert_eq!(
        strict_fail_ctx.retained(),
        Storage::ZERO,
        "{label}: strict fail retained"
    );
    assert_eq!(
        strict_fail_ctx.open_frames(),
        0,
        "{label}: strict fail frames"
    );

    // Failing at min_val - 1 with a pre-held reservation verifies rollback leaves retained intact
    let mut fail_ctx = Context::new(set_limit(Limits::new(), min_val - 1), CancelFlag::new());
    let hold = fail_ctx.reserve(Storage::new(1, 16)).unwrap();
    let expected_ret = fail_ctx.retained();
    let err = factor_multivariate(ring, poly, &mut fail_ctx)
        .expect_err(&format!("{label}: expected failure at {}", min_val - 1));
    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}: error kind");
    let exceeded = err.exceeded().unwrap();
    assert_eq!(
        exceeded.id(),
        &LimitId::Field(field),
        "{label}: limit field"
    );
    assert_eq!(exceeded.allowed(), min_val - 1, "{label}: allowed value");
    assert_eq!(fail_ctx.retained(), expected_ret, "{label}: fail retained");
    assert_eq!(fail_ctx.open_frames(), 0, "{label}: fail frames");
    fail_ctx.release(hold);
    assert_eq!(
        fail_ctx.retained(),
        Storage::ZERO,
        "{label}: post-release retained"
    );

    min_val
}

// ---------------------------------------------------------------------------
// Test 5: GCD succeeds within budget where full factorization hits work limit

#[test]
fn multivariate_gcd_succeeds_within_budget_where_full_factorization_hits_work_limit() {
    let mut build_ctx = roomy_context();
    let ring =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut build_ctx).unwrap();
    let (a_8, b_8, g_8) = build_linear_product_pair(&ring, 8, &mut build_ctx);

    // 1. Default Limits::new(): multivariate_gcd succeeds while factor_multivariate hits max_work.
    let mut ctx_gcd_def = default_context();
    let got_def = multivariate_gcd(&ring, &a_8, &b_8, &mut ctx_gcd_def).unwrap();
    let mgcd_work = ctx_gcd_def.work_used();
    assert_mpoly_eq(&got_def, &g_8, "default limits gcd(A_8, B_8)");
    assert_eq!(ctx_gcd_def.retained(), Storage::ZERO);
    assert_eq!(ctx_gcd_def.open_frames(), 0);
    assert!(
        mgcd_work < Limits::new().get(LimitField::Work),
        "multivariate_gcd(A_8, B_8) work {mgcd_work} must fit within default work limit"
    );

    let mut ctx_fac_def = default_context();
    let fac_def_err = factor_multivariate(&ring, &a_8, &mut ctx_fac_def).unwrap_err();
    assert_eq!(fac_def_err.kind(), ErrorKind::ResourceLimit);
    let fac_def_exc = fac_def_err.exceeded().unwrap();
    assert_eq!(fac_def_exc.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(fac_def_exc.allowed(), Limits::new().get(LimitField::Work));
    assert_eq!(ctx_fac_def.retained(), Storage::ZERO);
    assert_eq!(ctx_fac_def.open_frames(), 0);

    // 2. Exact mgcd_work limit: multivariate_gcd still succeeds; factor_multivariate fails cleanly.
    let exact_limits = Limits::new().with_max_work(mgcd_work);
    let mut ctx_gcd_exact = Context::new(exact_limits, CancelFlag::new());
    let got_exact = multivariate_gcd(&ring, &a_8, &b_8, &mut ctx_gcd_exact).unwrap();
    assert_mpoly_eq(&got_exact, &g_8, "exact mgcd_work gcd(A_8, B_8)");
    assert_eq!(ctx_gcd_exact.work_used(), mgcd_work);
    assert_eq!(ctx_gcd_exact.retained(), Storage::ZERO);
    assert_eq!(ctx_gcd_exact.open_frames(), 0);

    let mut ctx_fac_exact = Context::new(exact_limits, CancelFlag::new());
    let hold = ctx_fac_exact.reserve(Storage::new(2, 32)).unwrap();
    let expected_ret = ctx_fac_exact.retained();
    let fac_exact_err = factor_multivariate(&ring, &a_8, &mut ctx_fac_exact).unwrap_err();
    assert_eq!(fac_exact_err.kind(), ErrorKind::ResourceLimit);
    let fac_exact_exc = fac_exact_err.exceeded().unwrap();
    assert_eq!(fac_exact_exc.id(), &LimitId::Field(LimitField::Work));
    assert_eq!(fac_exact_exc.allowed(), mgcd_work);
    assert_eq!(ctx_fac_exact.retained(), expected_ret);
    assert_eq!(ctx_fac_exact.open_frames(), 0);
    ctx_fac_exact.release(hold);
    assert_eq!(ctx_fac_exact.retained(), Storage::ZERO);
}

// ---------------------------------------------------------------------------
// Test 6: Multivariate factorization invariants, canonical order, limits, cancel, stack

#[test]
fn multivariate_factorization_recompose_and_canonical_ordering() {
    let mut ctx = roomy_context();
    let orders = [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
    ];

    // 1. 0-variable ring Q[] across all three orders: zero and rational constants
    for order in orders {
        let ring0 = MultivariateRing::new(Rationals, &[], order, &mut ctx).unwrap();
        let zero = ring0.zero(&mut ctx).unwrap();
        let fac_z = factor_multivariate(&ring0, &zero, &mut ctx).unwrap();
        assert_factorization_invariants(&ring0, &zero, &fac_z, &mut ctx, &format!("Q[] {order} 0"));
        let disp_z = assert_factorization_display_invariants(&fac_z, &format!("Q[] {order} 0"));
        assert!(disp_z.ends_with("coefficient: 0; factors: none"));

        for (num, den) in [(5_i64, 1_i64), (-7, 1), (3, 4), (-11, 6)] {
            let val = Rational::new(Integer::from(num), Integer::from(den), &mut ctx).unwrap();
            let c = ring0.constant(&val, &mut ctx).unwrap();
            let fac_c = factor_multivariate(&ring0, &c, &mut ctx).unwrap();
            assert_factorization_invariants(
                &ring0,
                &c,
                &fac_c,
                &mut ctx,
                &format!("Q[] {order} {num}/{den}"),
            );
            let disp_c = assert_factorization_display_invariants(
                &fac_c,
                &format!("Q[] {order} {num}/{den}"),
            );
            assert!(disp_c.ends_with("; factors: none"));
        }
    }

    // 2. 2-variable cases across all three orders
    let cases_2v: &[(&str, usize, &str)] = &[
        ("0", 0, "zero-2v"),
        ("7", 0, "const-pos-2v"),
        ("-5/3", 0, "const-neg-frac-2v"),
        ("x^3*y^2", 2, "pure-monomial"),
        ("6*x^2*y^3*(x + y)", 3, "monomial-content"),
        ("-6*x^2 + 24*y^2", 2, "non-monic-diff-squares"),
        ("3/2*x^2 - 6*y^2", 2, "fractional-diff-squares"),
        ("-4*(x + y)^3*(x - 2*y)^2", 2, "repeated-linear"),
        ("(x^2 - 1)*(y^2 + 1)", 3, "univariate-factors-in-2v"),
        ("x^3 - 1", 2, "pure-x-in-2v"),
        ("y^2 - 4", 2, "pure-y-in-2v"),
        ("x^2 - 4*y^2", 2, "x2-4y2"),
        ("(x + y)*(1 + y - x^2)", 2, "mixed-deg-1"),
        ("(y - x^2)*(x + y + 1)", 2, "mixed-deg-2"),
    ];

    for order in orders {
        let ring2 = MultivariateRing::new(Rationals, &["x", "y"], order, &mut ctx).unwrap();
        for &(expr, expected_distinct, tag) in cases_2v {
            let poly = parse_mpoly(&ring2, expr, &mut ctx);
            let fac = factor_multivariate(&ring2, &poly, &mut ctx).unwrap();
            let label = format!("2v-{order}-{tag}");
            assert_eq!(
                fac.factors().len(),
                expected_distinct,
                "{label}: distinct irreducible factor count"
            );
            assert_factorization_invariants(&ring2, &poly, &fac, &mut ctx, &label);
            assert_factorization_display_invariants(&fac, &label);
        }
    }

    // 3. 3-variable products of known irreducibles across all three orders
    let cases_3v: &[(&str, usize, &str)] = &[
        ("0", 0, "zero-3v"),
        ("-9/4", 0, "const-3v"),
        ("x^2 + y^2 + z^2", 1, "irreducible-sum-squares-3v"),
        ("(x + y + z)*(x*y + z)", 2, "linear-times-bilinear-3v"),
        ("(x^2 + y)*(y^2 + z)", 2, "coupled-quadratics-3v"),
        ("2*x*y*z*(x + y + z)^2", 4, "monomial-content-3v"),
    ];

    for order in orders {
        let ring3 = MultivariateRing::new(Rationals, &["x", "y", "z"], order, &mut ctx).unwrap();
        for &(expr, expected_distinct, tag) in cases_3v {
            let poly = parse_mpoly(&ring3, expr, &mut ctx);
            let fac = factor_multivariate(&ring3, &poly, &mut ctx).unwrap();
            let label = format!("3v-{order}-{tag}");
            assert_eq!(
                fac.factors().len(),
                expected_distinct,
                "{label}: distinct irreducible factor count"
            );
            assert_factorization_invariants(&ring3, &poly, &fac, &mut ctx, &label);
            assert_factorization_display_invariants(&fac, &label);
        }
    }

    // 3b. Block elimination order and direct 1-variable ring Q[x]
    let ring_block = MultivariateRing::new(
        Rationals,
        &["x", "y", "z"],
        MonomialOrder::block(1),
        &mut ctx,
    )
    .unwrap();
    let block_poly = parse_mpoly(&ring_block, "(3*x + 2*y^2 + 5*z^3)*(x + y + 1)", &mut ctx);
    let fac_block = factor_multivariate(&ring_block, &block_poly, &mut ctx).unwrap();
    assert_eq!(fac_block.leading(), &Rational::from(3_i64));
    assert_eq!(fac_block.factors().len(), 2);
    assert_factorization_invariants(
        &ring_block,
        &block_poly,
        &fac_block,
        &mut ctx,
        "3v-block(1)",
    );
    let block_disp = assert_factorization_display_invariants(&fac_block, "3v-block(1)");
    assert!(
        block_disp.starts_with("ring: Q[x,y,z]; order: block(1); coefficient: 3; factors: "),
        "unexpected block(1) display: {block_disp}"
    );

    let ring1 = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut ctx).unwrap();
    let uni_poly = parse_mpoly(&ring1, "2*x^3 - 2*x", &mut ctx);
    let fac_uni = factor_multivariate(&ring1, &uni_poly, &mut ctx).unwrap();
    assert_eq!(fac_uni.leading(), &Rational::from(2_i64));
    assert_eq!(fac_uni.factors().len(), 3);
    assert_factorization_invariants(&ring1, &uni_poly, &fac_uni, &mut ctx, "1v-Q[x]");
    assert_eq!(
        assert_factorization_display_invariants(&fac_uni, "1v-Q[x]"),
        "ring: Q[x]; order: lex; coefficient: 2; factors: (x)^1, (x - 1)^1, (x + 1)^1"
    );

    // 4. Dimension mismatch -> FaultKind::OutsideDomain
    let ring2 =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut ctx).unwrap();
    let poly1 = parse_mpoly(&ring1, "x^2 - 1", &mut ctx);
    let dim_err = factor_multivariate(&ring2, &poly1, &mut ctx).unwrap_err();
    assert_eq!(dim_err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));

    // 4b. Direct MultivariateFactorization::recompose rollback under tight receiving limits
    let recompose_poly = parse_mpoly(&ring2, "(257*x + y)*(x - 101*y)", &mut ctx);
    let recompose_fac = factor_multivariate(&ring2, &recompose_poly, &mut ctx).unwrap();
    let mut tight_work_ctx = Context::new(Limits::new().with_max_work(1), CancelFlag::new());
    let hold_rw = tight_work_ctx.reserve(Storage::new(1, 16)).unwrap();
    let expected_rw = tight_work_ctx.retained();
    let err_rw = recompose_fac.recompose(&mut tight_work_ctx).unwrap_err();
    assert_eq!(err_rw.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_rw.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert_eq!(tight_work_ctx.retained(), expected_rw);
    assert_eq!(tight_work_ctx.open_frames(), 0);
    tight_work_ctx.release(hold_rw);
    assert_eq!(tight_work_ctx.retained(), Storage::ZERO);

    let mut tight_bits_ctx =
        Context::new(Limits::new().with_max_integer_bits(4), CancelFlag::new());
    let hold_rb = tight_bits_ctx.reserve(Storage::new(1, 16)).unwrap();
    let expected_rb = tight_bits_ctx.retained();
    let err_rb = recompose_fac.recompose(&mut tight_bits_ctx).unwrap_err();
    assert_eq!(err_rb.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_rb.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );
    assert_eq!(tight_bits_ctx.retained(), expected_rb);
    assert_eq!(tight_bits_ctx.open_frames(), 0);
    tight_bits_ctx.release(hold_rb);
    assert_eq!(tight_bits_ctx.retained(), Storage::ZERO);

    // 5. Exact resource-limit boundaries (Work, Nodes, StorageBytes, IntegerBits)
    let rep_poly = parse_mpoly(&ring2, "(2*x^2 - 8*y^2)*(x + y + 1)", &mut ctx);
    let rep_snap = (
        rep_poly.monomials().to_vec(),
        rep_poly.coefficients().to_vec(),
    );

    let probe = CountingProbe::never();
    let mut measure_ctx =
        Context::with_observers(Limits::new(), Box::new(FixedClock), Box::new(probe.clone()));
    let rep_baseline = factor_multivariate(&ring2, &rep_poly, &mut measure_ctx).unwrap();
    let exact_work = measure_ctx.work_used();
    let charge_points = probe.polls();
    assert!(exact_work > 1 && charge_points > 0);
    assert_eq!(measure_ctx.retained(), Storage::ZERO);
    assert_eq!(measure_ctx.open_frames(), 0);
    assert_eq!(rep_baseline.factors().len(), 3);

    // Work boundary (exact and exact - 1)
    let mut work_pass_ctx =
        Context::new(Limits::new().with_max_work(exact_work), CancelFlag::new());
    let work_pass = factor_multivariate(&ring2, &rep_poly, &mut work_pass_ctx).unwrap();
    assert_eq!(work_pass_ctx.work_used(), exact_work);
    assert_eq!(work_pass_ctx.retained(), Storage::ZERO);
    assert_eq!(work_pass_ctx.open_frames(), 0);
    assert_eq!(work_pass.factors().len(), rep_baseline.factors().len());

    let mut work_fail_ctx = Context::new(
        Limits::new().with_max_work(exact_work - 1),
        CancelFlag::new(),
    );
    let hold_w = work_fail_ctx.reserve(Storage::new(2, 32)).unwrap();
    let ret_w = work_fail_ctx.retained();
    let err_w = factor_multivariate(&ring2, &rep_poly, &mut work_fail_ctx).unwrap_err();
    assert_eq!(err_w.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_w.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert_eq!(err_w.exceeded().unwrap().allowed(), exact_work - 1);
    assert_eq!(work_fail_ctx.retained(), ret_w);
    assert_eq!(work_fail_ctx.open_frames(), 0);
    work_fail_ctx.release(hold_w);
    assert_eq!(work_fail_ctx.retained(), Storage::ZERO);

    // Nodes, StorageBytes, IntegerBits exact one-below boundaries
    let min_nodes = assert_exact_factor_limit_boundary(
        &ring2,
        &rep_poly,
        LimitField::Nodes,
        Limits::new().get(LimitField::Nodes),
        Limits::with_max_nodes,
        "factor-limit-nodes",
    );
    let min_storage_bytes = assert_exact_factor_limit_boundary(
        &ring2,
        &rep_poly,
        LimitField::StorageBytes,
        Limits::new().get(LimitField::StorageBytes),
        Limits::with_max_storage_bytes,
        "factor-limit-storage-bytes",
    );
    let big_bits_poly = parse_mpoly(&ring2, "(1000003*x^2 - 4000012*y^2)*(x + y + 1)", &mut ctx);
    let min_integer_bits = assert_exact_factor_limit_boundary(
        &ring2,
        &big_bits_poly,
        LimitField::IntegerBits,
        Limits::new().get(LimitField::IntegerBits),
        Limits::with_max_integer_bits,
        "factor-limit-integer-bits",
    );

    // 6. Cancellation via CancelFlag and at every charge point 1..=charge_points
    let flag = CancelFlag::new();
    flag.cancel();
    let mut flag_ctx = Context::new(Limits::new(), flag);
    let hold_f = flag_ctx.reserve(Storage::new(1, 16)).unwrap();
    let ret_f = flag_ctx.retained();
    let flag_err = factor_multivariate(&ring2, &rep_poly, &mut flag_ctx).unwrap_err();
    assert_eq!(flag_err.kind(), ErrorKind::Cancelled);
    assert_eq!(flag_ctx.retained(), ret_f);
    assert_eq!(flag_ctx.open_frames(), 0);
    flag_ctx.release(hold_f);
    assert_eq!(flag_ctx.retained(), Storage::ZERO);

    for k in 1..=charge_points {
        let c_probe = CountingProbe::after(k - 1);
        let mut c_ctx = Context::with_observers(
            Limits::new(),
            Box::new(FixedClock),
            Box::new(c_probe.clone()),
        );
        let hold = c_ctx.reserve(Storage::new(1, 16)).unwrap();
        let ret = c_ctx.retained();
        let err = factor_multivariate(&ring2, &rep_poly, &mut c_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled, "factor cancel k={k}");
        assert_eq!(c_probe.polls(), k, "factor cancel polls k={k}");
        assert_eq!(c_ctx.retained(), ret, "factor cancel retained k={k}");
        assert_eq!(c_ctx.open_frames(), 0, "factor cancel frames k={k}");
        c_ctx.release(hold);
        assert_eq!(c_ctx.retained(), Storage::ZERO);
    }

    assert_eq!(rep_poly.monomials(), rep_snap.0.as_slice());
    assert_eq!(rep_poly.coefficients(), rep_snap.1.as_slice());

    // 7. 4-variable product on a 2 MiB thread stack
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut t_ctx = roomy_context();
            for order in [MonomialOrder::Lex, MonomialOrder::GradedReverseLex] {
                let ring4 =
                    MultivariateRing::new(Rationals, &["x", "y", "z", "w"], order, &mut t_ctx)
                        .unwrap();
                let prod = parse_mpoly(&ring4, "(x + y)*(z - w + 1)*(x + z + 2)", &mut t_ctx);
                let fac = factor_multivariate(&ring4, &prod, &mut t_ctx).unwrap();
                assert_eq!(fac.factors().len(), 3, "4-var factor count {order}");
                assert_factorization_invariants(
                    &ring4,
                    &prod,
                    &fac,
                    &mut t_ctx,
                    &format!("4-var-stack-{order}"),
                );
                assert_eq!(t_ctx.retained(), Storage::ZERO);
                assert_eq!(t_ctx.open_frames(), 0);
            }
        })
        .expect("spawn 2 MiB stack thread for 4-variable factorization");
    handle.join().expect("2 MiB stack thread panicked");

    eprintln!(
        "factor-limits\twork={exact_work}\tpoints={charge_points}\tnodes={min_nodes}\tstorage_bytes={min_storage_bytes}\tinteger_bits={min_integer_bits}"
    );
}

// ---------------------------------------------------------------------------
// Test 7: All 24 rows of tests/fixtures/multivariate_factors.tsv under default limits

#[test]
fn multivariate_factors_fixture_matches_all_24_cases() {
    // Verify strict TSV reader rejections
    assert!(parse_multivariate_factors_fixture("").is_err());
    assert!(parse_multivariate_factors_fixture("wrong\theader\tline\n").is_err());
    assert!(
        parse_multivariate_factors_fixture(
            "polynomial\tcoefficient\tfactors\n# comment\nx\t1\tx|1\n"
        )
        .is_err()
    );
    assert!(
        parse_multivariate_factors_fixture("polynomial\tcoefficient\tfactors\n\nx\t1\tx|1\n")
            .is_err()
    );
    assert!(
        parse_multivariate_factors_fixture("polynomial\tcoefficient\tfactors\nx\t1\n").is_err()
    );
    assert!(
        parse_multivariate_factors_fixture("polynomial\tcoefficient\tfactors\nx\t1\tx|1\textra\n")
            .is_err()
    );
    assert!(
        parse_multivariate_factors_fixture("polynomial\tcoefficient\tfactors\nx\t1\tx|1\n")
            .is_err()
    );

    let raw = include_str!("fixtures/multivariate_factors.tsv");
    let rows = parse_multivariate_factors_fixture(raw).expect("parse multivariate_factors.tsv");
    assert_eq!(rows.len(), MULTIVARIATE_FACTORS_EXPECTED_ROWS);

    let orders = [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
    ];

    for order in orders {
        let mut setup_ctx = roomy_context();
        let ring = MultivariateRing::new(Rationals, &["x", "y"], order, &mut setup_ctx).unwrap();

        let mut max_work = 0_u64;
        let mut max_row = 0_usize;

        for (idx, row) in rows.iter().enumerate() {
            let poly = parse_mpoly(&ring, &row.polynomial, &mut setup_ctx);
            let expected_coeff = parse_rational_str(&row.coefficient, &mut setup_ctx);
            let expected_factors: Vec<(MultivariatePolynomial<Rationals>, u64)> = row
                .factors
                .iter()
                .map(|(f_src, mult)| (parse_mpoly(&ring, f_src, &mut setup_ctx), *mult))
                .collect();

            // Must succeed under default Limits::new()!
            let mut def_ctx = default_context();
            let fac = factor_multivariate(&ring, &poly, &mut def_ctx).unwrap_or_else(|err| {
                panic!(
                    "row {idx} ({order}) failed under default limits (work_used={}): {err:?}",
                    def_ctx.work_used()
                )
            });
            let row_work = def_ctx.work_used();
            assert_eq!(
                def_ctx.retained(),
                Storage::ZERO,
                "row {idx} ({order}) retained"
            );
            assert_eq!(def_ctx.open_frames(), 0, "row {idx} ({order}) open_frames");
            if row_work > max_work {
                max_work = row_work;
                max_row = idx;
            }

            let label = format!("fixture-row-{idx}-{order}");
            assert_eq!(
                fac.leading(),
                &expected_coeff,
                "{label}: leading coefficient"
            );
            assert_eq!(
                fac.factors().len(),
                expected_factors.len(),
                "{label}: factor count"
            );

            for (exp_poly, exp_mult) in &expected_factors {
                let matched = fac.factors().iter().any(|got| {
                    got.multiplicity() == *exp_mult
                        && got.factor().monomials() == exp_poly.monomials()
                        && got.factor().coefficients() == exp_poly.coefficients()
                });
                assert!(
                    matched,
                    "{label}: missing expected factor (mult={exp_mult}, monomials={:?})",
                    exp_poly.monomials()
                );
            }

            assert_factorization_invariants(&ring, &poly, &fac, &mut setup_ctx, &label);
        }

        eprintln!(
            "multivariate-factors-fixture\torder={order}\trows={}\tmax_work={max_work}\tmax_row={max_row}",
            rows.len()
        );
    }
}

// ---------------------------------------------------------------------------
// Test 8: Frozen multivariate factorization baseline under default limits

#[test]
fn frozen_mfactor_cli_cases_succeed_under_default_limits() {
    let mut def_ctx = default_context();
    let ring =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut def_ctx).unwrap();
    let poly = parse_mpoly(&ring, "(x + y)^2 * (x - y)", &mut def_ctx);

    let work_before = def_ctx.work_used();
    let fac = factor_multivariate(&ring, &poly, &mut def_ctx).unwrap();
    let factor_work = def_ctx.work_used() - work_before;
    assert_eq!(def_ctx.retained(), Storage::ZERO);
    assert_eq!(def_ctx.open_frames(), 0);

    assert_eq!(fac.leading(), &Rational::from(1_i64));
    assert_eq!(fac.factors().len(), 2);

    let expected_f0 = parse_mpoly(&ring, "x - y", &mut def_ctx);
    let expected_f1 = parse_mpoly(&ring, "x + y", &mut def_ctx);
    assert_mpoly_eq(fac.factors()[0].factor(), &expected_f0, "mfactor f0");
    assert_eq!(fac.factors()[0].multiplicity(), 1);
    assert_mpoly_eq(fac.factors()[1].factor(), &expected_f1, "mfactor f1");
    assert_eq!(fac.factors()[1].multiplicity(), 2);

    let recomposed = fac.recompose(&mut def_ctx).unwrap();
    assert_mpoly_eq(&recomposed, &poly, "mfactor recomposition");

    let displayed = fac.format_display(&mut def_ctx).unwrap();
    assert_eq!(
        displayed,
        "ring: Q[x,y]; order: lex; coefficient: 1; factors: (x - y)^1, (x + y)^2"
    );
    assert_eq!(def_ctx.retained(), Storage::ZERO);
    assert_eq!(def_ctx.open_frames(), 0);

    eprintln!(
        "frozen-mfactor-baseline\tfactor_work={factor_work}\ttotal_work={}",
        def_ctx.work_used()
    );
}

// ---------------------------------------------------------------------------
// Test 9: Linear-product GCD vs factor-and-trial-divide reference at k = 4, 8, 12

#[test]
fn linear_product_gcd_beats_factor_and_trial_divide_reference_at_k12() {
    let mut build_ctx = roomy_context();
    let ring =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut build_ctx).unwrap();

    let raised_limits = Limits::new()
        .with_max_work(u64::MAX)
        .with_max_output_bytes(u64::MAX)
        .with_max_nodes(1 << 26)
        .with_max_storage_bytes(1 << 34)
        .with_max_integer_bits(1 << 16)
        .with_max_exponent(1 << 16);

    for k in [4_u32, 8, 12] {
        let (a_k, b_k, g_k) = build_linear_product_pair(&ring, k, &mut build_ctx);

        // Path 1: direct multimodular multivariate GCD
        let mut ctx_gcd = Context::new(raised_limits, CancelFlag::new());
        let start_gcd = Instant::now();
        let g_gcd = multivariate_gcd(&ring, &a_k, &b_k, &mut ctx_gcd).unwrap();
        let gcd_ms = start_gcd.elapsed().as_millis();
        let mgcd_work = ctx_gcd.work_used();
        assert_mpoly_eq(&g_gcd, &g_k, &format!("mgcd k={k}"));
        assert_eq!(ctx_gcd.retained(), Storage::ZERO);
        assert_eq!(ctx_gcd.open_frames(), 0);

        // Path 2: full factorization of A_k followed by trial division into B_k
        let mut ctx_ref = Context::new(raised_limits, CancelFlag::new());
        let start_ref = Instant::now();
        let fac = factor_multivariate(&ring, &a_k, &mut ctx_ref).unwrap();
        let mut g_ref = ring.one(&mut ctx_ref).unwrap();
        let mut b_rem = b_k.clone();
        for entry in fac.factors() {
            for _ in 0..entry.multiplicity() {
                let div = multivariate_divide(
                    &ring,
                    &b_rem,
                    std::slice::from_ref(entry.factor()),
                    &mut ctx_ref,
                )
                .unwrap();
                if div.remainder().is_zero() {
                    b_rem = div.quotients()[0].clone();
                    g_ref = ring.multiply(&g_ref, entry.factor(), &mut ctx_ref).unwrap();
                } else {
                    break;
                }
            }
        }
        let ref_ms = start_ref.elapsed().as_millis();
        let ref_work = ctx_ref.work_used();
        assert_mpoly_eq(&g_ref, &g_k, &format!("factor+trial-div reference k={k}"));
        assert_eq!(ctx_ref.retained(), Storage::ZERO);
        assert_eq!(ctx_ref.open_frames(), 0);

        eprintln!(
            "linear-product-comparison\tk={k}\tmgcd_work={mgcd_work}\tref_work={ref_work}\tgcd_ms={gcd_ms}\tref_ms={ref_ms}"
        );

        if k == 12 {
            assert!(
                mgcd_work < ref_work,
                "at k=12, multivariate_gcd work ({mgcd_work}) must be strictly less than factor+trial-divide reference work ({ref_work})"
            );
        }
    }
}
