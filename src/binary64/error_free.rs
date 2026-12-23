//! The error-free transformations of the binary64 path: TwoSum and TwoProduct.
//!
//! Each takes two data and returns a pair, the rounding to nearest of the exact
//! sum or product and the error of that rounding, computed by calls of the
//! primitive module in the order of the binary64 contract
//! (`docs/components/binary64/contract.md`). They are total, take their
//! operands by value, and take no request context; NaN and the infinities
//! propagate as data.

use super::{Binary64, negate, primitive};

/// TwoSum: the rounding to nearest `s` of `a + b` and its error `e`, by six
/// roundings to nearest in this order:
///
/// ```text
/// s = RN(a + b),   b' = RN(s - a),   a' = RN(s - b'),
/// e = RN(RN(a - a') + RN(b - b')).
/// ```
///
/// The variant that forms a' from s - b first is not used. When `s` and `e`
/// are finite, s + e = a + b exactly, and when a + b is representable, `e` is
/// +0, also for two zeros. When the sum overflows or an operand is not
/// finite, `e` is NaN. Next to the overflow threshold `e` can be NaN for a
/// finite `s` too, when s - a overflows: a = -3 * 2^970 and the largest finite
/// value b give s = b - 2^971 and s - a = b + 2^970, which rounds to +inf.
pub fn two_sum(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    let sum = primitive::add(a, b);
    let b_virtual = primitive::sub(sum, a);
    let a_virtual = primitive::sub(sum, b_virtual);
    let error = primitive::add(primitive::sub(a_virtual, a), primitive::sub(b, b_virtual));
    (sum, error)
}

/// TwoProduct: the rounding to nearest `s` of `a * b` and its error
/// `e = fma(a, b, -s)`, the rounding to nearest of a * b - s with one
/// rounding.
///
/// When `s` and `e` are finite and |a * b| >= 2^-969, s + e = a * b exactly,
/// and when a * b is representable, `e` is a zero. Below 2^-969 the error
/// a * b - s may not be representable: `e` is then its rounding to nearest,
/// with its sign, and may be a zero. When `s` is not finite, `e` is NaN,
/// except that a product of finite operands that overflows gives the infinity
/// of the opposite sign.
pub fn two_product(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    let product = primitive::mul(a, b);
    (product, primitive::add(primitive::fma(a, b, Binary64 { bits: 0 }), negate(product)))
}
