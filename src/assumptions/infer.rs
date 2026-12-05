//! Inference of six-class possibility masks for registered function calls,
//! powers, products, and sums.
//!
//! Every registered function call dispatches exclusively through the
//! `inference` slot of its record in `crate::registry`.

use crate::registry::{self, FunctionId, FunctionInference};

/// All six disjoint witness classes of $\mathbb{C}$:
/// `zero` (1), `pos_int` (2), `neg_int` (4), `pos_nonint_real` (8),
/// `neg_nonint_real` (16), and `nonreal_complex` (32).
pub(crate) const ALL_CLASSES: u8 = 63;

const REAL_CLASSES: u8 = 31;
const INTEGER_CLASSES: u8 = 7;
const POSITIVE_CLASSES: u8 = 10;
const NEGATIVE_CLASSES: u8 = 20;
const NONNEGATIVE_CLASSES: u8 = 11;
const NONPOSITIVE_CLASSES: u8 = 21;
const ZERO_CLASS: u8 = 1;
const NONZERO_CLASSES: u8 = 62;
const NONREAL_COMPLEX_CLASS: u8 = 32;

/// Infers the six-class possibility mask of a call to the registered function
/// `id` from the possibility mask `arg_mask` of its first operand and, for
/// roots, an optional literal integer degree.
///
/// Reads `registry::items(id).inference` directly without consulting any
/// separate function table.
pub(crate) fn infer_call(id: FunctionId, arg_mask: u8, literal_degree: Option<i64>) -> u8 {
    infer_slot(registry::items(id).inference, arg_mask, literal_degree)
}

/// Infers the six-class possibility mask from a registry `FunctionInference`
/// slot value.
pub(crate) const fn infer_slot(
    inference: FunctionInference,
    arg_mask: u8,
    literal_degree: Option<i64>,
) -> u8 {
    match inference {
        FunctionInference::Empty => ALL_CLASSES,
        FunctionInference::RealValued => REAL_CLASSES,
        FunctionInference::RealOnReals => {
            if arg_mask & !REAL_CLASSES == 0 {
                REAL_CLASSES
            } else {
                ALL_CLASSES
            }
        }
        FunctionInference::Modulus => {
            if arg_mask == ZERO_CLASS {
                ZERO_CLASS
            } else if arg_mask & ZERO_CLASS == 0 {
                POSITIVE_CLASSES
            } else {
                NONNEGATIVE_CLASSES
            }
        }
        FunctionInference::Exponential => {
            if arg_mask & !REAL_CLASSES == 0 {
                POSITIVE_CLASSES
            } else {
                NONZERO_CLASSES
            }
        }
        FunctionInference::Logarithm => {
            if arg_mask & !POSITIVE_CLASSES == 0 {
                REAL_CLASSES
            } else {
                ALL_CLASSES
            }
        }
        FunctionInference::Root => match literal_degree {
            Some(1) => arg_mask,
            Some(_) => {
                if arg_mask & !NEGATIVE_CLASSES == 0 {
                    NONREAL_COMPLEX_CLASS
                } else if arg_mask & !POSITIVE_CLASSES == 0 {
                    POSITIVE_CLASSES
                } else if arg_mask & !NONNEGATIVE_CLASSES == 0 {
                    NONNEGATIVE_CLASSES
                } else if arg_mask & ZERO_CLASS == 0 {
                    NONZERO_CLASSES
                } else {
                    ALL_CLASSES
                }
            }
            None => {
                if arg_mask & !NEGATIVE_CLASSES == 0 {
                    // Symbolic degree may be 1, where rootn(u, 1) = u is negative real.
                    NONZERO_CLASSES
                } else if arg_mask & !POSITIVE_CLASSES == 0 {
                    POSITIVE_CLASSES
                } else if arg_mask & !NONNEGATIVE_CLASSES == 0 {
                    NONNEGATIVE_CLASSES
                } else if arg_mask & ZERO_CLASS == 0 {
                    NONZERO_CLASSES
                } else {
                    ALL_CLASSES
                }
            }
        },
    }
}

/// Infers the six-class possibility mask of `base^exponent` for an integer
/// `exponent`.
pub(crate) const fn power_mask(base_mask: u8, exponent: i64) -> u8 {
    if exponent == 0 {
        // When defined (including `(b^-1)^0` witnesses), the value is 1.
        return 2;
    }
    if base_mask == ZERO_CLASS {
        return if exponent > 0 {
            ZERO_CLASS
        } else {
            // Negative power of 0 is undefined; stay conservative (`ALL_CLASSES`).
            ALL_CLASSES
        };
    }
    if base_mask == 0 {
        return ALL_CLASSES;
    }
    let even = exponent % 2 == 0;
    let mut mask = if base_mask & !REAL_CLASSES == 0 {
        if even {
            NONNEGATIVE_CLASSES
        } else {
            REAL_CLASSES
        }
    } else {
        ALL_CLASSES
    };
    if base_mask & ZERO_CLASS == 0 || exponent < 0 {
        mask &= NONZERO_CLASSES;
    }
    if base_mask & !INTEGER_CLASSES == 0 && exponent > 0 {
        mask &= INTEGER_CLASSES;
    }
    if !even && base_mask & !REAL_CLASSES == 0 {
        let signs = (base_mask & ZERO_CLASS)
            | if base_mask & POSITIVE_CLASSES != 0 {
                POSITIVE_CLASSES
            } else {
                0
            }
            | if base_mask & NEGATIVE_CLASSES != 0 {
                NEGATIVE_CLASSES
            } else {
                0
            };
        mask &= signs;
    }
    mask
}

/// Combines the six-class possibility masks of operands of a product
/// (`is_product == true`) or a sum (`is_product == false`).
pub(crate) fn group_masks(masks: &[u8], is_product: bool) -> u8 {
    let all_real = masks.iter().all(|m| m & !REAL_CLASSES == 0);
    let all_integer = masks.iter().all(|m| m & !INTEGER_CLASSES == 0);
    if masks
        .iter()
        .filter(|&&m| m == NONREAL_COMPLEX_CLASS)
        .count()
        == 1
        && masks
            .iter()
            .all(|&m| m == NONREAL_COMPLEX_CLASS || m & !REAL_CLASSES == 0)
        && (!is_product || masks.iter().all(|m| m & ZERO_CLASS == 0))
    {
        return NONREAL_COMPLEX_CLASS;
    }
    let mut mask = if all_integer {
        INTEGER_CLASSES
    } else if all_real {
        REAL_CLASSES
    } else {
        ALL_CLASSES
    };
    if is_product {
        if masks.contains(&ZERO_CLASS) {
            return ZERO_CLASS;
        }
        if masks.iter().all(|m| m & ZERO_CLASS == 0) {
            mask &= NONZERO_CLASSES;
        }
        if all_real {
            mask &= product_real_sign_mask(masks);
        }
    } else if all_real {
        if masks.iter().all(|m| m & !NONNEGATIVE_CLASSES == 0) {
            mask &= if masks.iter().any(|m| m & ZERO_CLASS == 0) {
                POSITIVE_CLASSES
            } else {
                NONNEGATIVE_CLASSES
            };
        }
        if masks.iter().all(|m| m & !NONPOSITIVE_CLASSES == 0) {
            mask &= if masks.iter().any(|m| m & ZERO_CLASS == 0) {
                NEGATIVE_CLASSES
            } else {
                NONPOSITIVE_CLASSES
            };
        }
    }
    mask
}

/// Computes the sign mask over real classes for a product of real operands.
fn product_real_sign_mask(masks: &[u8]) -> u8 {
    // Bit 1 = positive, bit 2 = negative, bit 4 = zero.
    let mut signs = 1_u8;
    for &item in masks {
        let mut next = 0_u8;
        for a in [1_u8, 2, 4] {
            if signs & a == 0 {
                continue;
            }
            for b in [1_u8, 2, 4] {
                let included = match b {
                    1 => item & POSITIVE_CLASSES != 0,
                    2 => item & NEGATIVE_CLASSES != 0,
                    _ => item & ZERO_CLASS != 0,
                };
                if !included {
                    continue;
                }
                next |= if a == 4 || b == 4 {
                    4
                } else if a == b {
                    1
                } else {
                    2
                };
            }
        }
        signs = next;
    }
    let mut sign_mask = 0_u8;
    if signs & 1 != 0 {
        sign_mask |= POSITIVE_CLASSES;
    }
    if signs & 2 != 0 {
        sign_mask |= NEGATIVE_CLASSES;
    }
    if signs & 4 != 0 {
        sign_mask |= ZERO_CLASS;
    }
    sign_mask
}
