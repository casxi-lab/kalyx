//! The rings that are not fields under the property checks: the integers
//! $\mathbb{Z}$, the parent `Integers`, and the residue rings
//! $\mathbb{Z}/n$, the parent `ResidueRing`, each with its adapter, its
//! independent model and the inputs of the checks.
//!
//! The operations of the checks are those of the parents through
//! [`Library`], on the ring layer only. The elements of both parents are
//! `Integer`s, which the adapters build from the decimal literals of their
//! values with [`integer_of`], not through the layers under test, and read
//! back from their display text. The model of $\mathbb{Z}$ is the integers
//! as `i128` of the tool, and the model of $\mathbb{Z}/n$ is the least
//! nonnegative residues as `u128`, with sums and products reduced by `%`,
//! which shares no step with the residue functions of the library.
//!
//! The zero ring $\mathbb{Z}/1$, in which $0 = 1$, is not checked here: the
//! ring axioms of the tool require $0 \ne 1$. The characteristic of
//! $\mathbb{Z}/n$ is $n$, which the check of a positive characteristic takes
//! as it takes the prime $p$; the Frobenius check is not run, since it holds
//! only for a prime.

use kalyx::coefficient::{Integers as IntegerRing, ResidueRing};
use kalyx::number::{Integer, Rational};

use super::{Inspect, Integers, Library, Model, Modelled, integer_of, ok, roomy};
use crate::support::Sequence;

/// The moduli of the residue rings of the checks: 2, the composite moduli
/// 6, 9 and 12, $2^{16}$, and the composite $2^{32} + 1 = 641 \cdot 6700417$,
/// whose residues need 33 bits.
pub const MODULI: [u64; 6] = [2, 6, 9, 12, 65_536, 4_294_967_297];

/// The `i128` of a small `Integer`, read from its display text.
fn small(a: &Integer) -> i128 {
    a.to_string().parse().unwrap()
}

/// A value below `bound`, which must be positive.
fn draw(random: &mut Sequence, bound: u64) -> u64 {
    u64::try_from(random.next_in(0, i64::try_from(bound - 1).unwrap())).unwrap()
}

// ---------------------------------------------------------------------------
// The integers

/// The adapter of the integers, with the `i128` model of the tool.
pub struct IntegerAdapter {
    ring: Library<IntegerRing>,
    model: Integers,
}

impl IntegerAdapter {
    pub const fn new() -> Self {
        Self {
            ring: Library(IntegerRing),
            model: Integers,
        }
    }
}

impl Inspect for IntegerAdapter {
    type Ring = Library<IntegerRing>;

    fn ring(&self) -> &Library<IntegerRing> {
        &self.ring
    }

    fn label(&self) -> String {
        "Z".into()
    }

    fn characteristic(&self) -> u64 {
        0
    }

    fn representation(&self, a: &Integer) -> String {
        a.to_string()
    }

    /// Every integer is its own canonical form.
    fn canonical(&self, _a: &Integer) -> bool {
        true
    }

    fn stored_zero(&self, a: &Integer) -> bool {
        a.is_zero()
    }
}

impl Modelled for IntegerAdapter {
    type Model = Integers;

    fn model(&self) -> &Integers {
        &self.model
    }

    fn value(&self, a: &Integer) -> i128 {
        small(a)
    }

    fn element(&self, value: &i128) -> Integer {
        integer_of(*value)
    }

    fn agrees(&self, a: &Integer, value: &i128) -> bool {
        a.to_string() == value.to_string()
    }

    fn text(&self, a: &Integer) -> String {
        a.to_string()
    }

    /// Zero, one, minus one, an integer below 17 in absolute value, or one
    /// below $2^{40}$, so that the products of three stay in `i128`.
    fn sample(&self, random: &mut Sequence) -> i128 {
        match random.index(8) {
            0 => 0,
            1 => 1,
            2 => -1,
            3 => i128::from(random.next_in(-16, 16)),
            _ => i128::from(random.next_in(-(1 << 40), 1 << 40)),
        }
    }

    /// An integer of about 300 bits, of either sign, checked by identities
    /// alone.
    fn large(&self, random: &mut Sequence) -> Integer {
        let digits: String = (0..90)
            .map(|place| {
                let digit = random.next_in(i64::from(place == 0), 9);
                char::from_digit(u32::try_from(digit).unwrap(), 10).unwrap()
            })
            .collect();
        let context = &mut roomy();
        let magnitude = ok("a literal", Rational::parse_decimal(&digits, context));
        let value = if random.index(2) == 0 {
            magnitude
        } else {
            ok("a negation", magnitude.negate(context))
        };
        value.numerator().clone()
    }
}

// ---------------------------------------------------------------------------
// The residue rings

/// The adapter of a residue ring, with its model.
pub struct ResidueAdapter {
    ring: Library<ResidueRing>,
    model: Residues,
}

impl ResidueAdapter {
    /// The adapter of $\mathbb{Z}/n$, whose ring is built by
    /// `ResidueRing::new`.
    pub fn new(n: u64) -> Self {
        let ring = ok("Z/n", ResidueRing::new(&Integer::from(n), &mut roomy()));
        assert_eq!(ring.modulus(), &Integer::from(n), "the modulus of Z/{n}");
        Self {
            ring: Library(ring),
            model: Residues { n: u128::from(n) },
        }
    }

    /// The modulus $n$.
    pub fn modulus(&self) -> u64 {
        u64::try_from(self.model.n).unwrap()
    }
}

/// The residues modulo $n$ in the model.
pub struct Residues {
    n: u128,
}

impl Model for Residues {
    type Value = u128;

    fn label(&self) -> String {
        format!("u128 residues modulo {}", self.n)
    }

    fn zero(&self) -> u128 {
        0
    }

    fn one(&self) -> u128 {
        1 % self.n
    }

    fn integer(&self, n: i128) -> u128 {
        u128::try_from(n.rem_euclid(i128::try_from(self.n).unwrap())).unwrap()
    }

    fn add(&self, a: &u128, b: &u128) -> u128 {
        (a + b) % self.n
    }

    fn subtract(&self, a: &u128, b: &u128) -> u128 {
        (a + self.n - b) % self.n
    }

    fn multiply(&self, a: &u128, b: &u128) -> u128 {
        a * b % self.n
    }

    fn negate(&self, a: &u128) -> u128 {
        (self.n - a) % self.n
    }
}

impl Inspect for ResidueAdapter {
    type Ring = Library<ResidueRing>;

    fn ring(&self) -> &Library<ResidueRing> {
        &self.ring
    }

    fn label(&self) -> String {
        format!("Z/{}", self.modulus())
    }

    fn characteristic(&self) -> u64 {
        self.modulus()
    }

    fn representation(&self, a: &Integer) -> String {
        a.to_string()
    }

    fn canonical(&self, a: &Integer) -> bool {
        !a.is_negative() && *a < Integer::from(self.modulus())
    }

    fn stored_zero(&self, a: &Integer) -> bool {
        a.is_zero()
    }
}

impl Modelled for ResidueAdapter {
    type Model = Residues;

    fn model(&self) -> &Residues {
        &self.model
    }

    fn value(&self, a: &Integer) -> u128 {
        u128::try_from(small(a)).unwrap()
    }

    fn element(&self, value: &u128) -> Integer {
        Integer::from(u64::try_from(*value).unwrap())
    }

    fn agrees(&self, a: &Integer, value: &u128) -> bool {
        a.to_string() == value.to_string()
    }

    fn text(&self, a: &Integer) -> String {
        a.to_string()
    }

    /// Zero, one, $n - 1$, a residue below 17 or any residue.
    fn sample(&self, random: &mut Sequence) -> u128 {
        let n = self.modulus();
        u128::from(match random.index(8) {
            0 => 0,
            1 => 1 % n,
            2 => n - 1,
            3 => draw(random, n.min(17)),
            _ => draw(random, n),
        })
    }

    /// A residue in $[n - 50, n)$, or any residue for $n \le 50$, the
    /// residues whose sums and products are largest before their reduction.
    fn large(&self, random: &mut Sequence) -> Integer {
        let n = self.modulus();
        let low = n.saturating_sub(50);
        Integer::from(low + draw(random, n - low))
    }
}

/// The residue rings of [`MODULI`].
pub fn residue_rings() -> Vec<ResidueAdapter> {
    MODULI.iter().map(|&n| ResidueAdapter::new(n)).collect()
}

/// The element pairs of the accounting checks of $\mathbb{Z}/n$: $(3, n - 2)$,
/// $(n - 1, n - 1)$, $(5, 0)$, $(1, 2)$ and $(n - 2, 3)$, each integer
/// reduced modulo $n$.
pub fn residue_accounting_elements(adapter: &ResidueAdapter) -> Vec<(Integer, Integer)> {
    let n = i128::from(adapter.modulus());
    let element = |m: i128| adapter.element(&adapter.model().integer(m));
    [(3, n - 2), (n - 1, n - 1), (5, 0), (1, 2), (n - 2, 3)]
        .iter()
        .map(|&(a, b)| (element(a), element(b)))
        .collect()
}

/// The element pairs of the accounting checks of $\mathbb{Z}$: small and
/// large operands of both signs and zero.
pub fn integer_accounting_elements() -> Vec<(Integer, Integer)> {
    let big = || integer_of(i128::from(u64::MAX) * 3 + 1);
    vec![
        (Integer::from(3_i64), Integer::from(-5_i64)),
        (big(), Integer::from(7_i64)),
        (Integer::from(0_i64), big()),
        (Integer::from(-1_i64), Integer::from(0_i64)),
    ]
}
