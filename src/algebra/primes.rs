//! Deterministic ascending prime sequence for multimodular algorithms.

/// An ascending deterministic generator of prime numbers starting at `2`.
///
/// Uses trial division in `u64` arithmetic so there is no overflow even near
/// `u32::MAX`.
pub(crate) struct AscendingPrimes {
    next: u32,
}

impl AscendingPrimes {
    /// Starts the prime sequence at `2`.
    pub(crate) const fn new() -> Self {
        Self { next: 2 }
    }

    /// Returns the next prime in ascending order, or `None` past `u32::MAX`.
    pub(crate) fn next_prime(&mut self) -> Option<u32> {
        if self.next < 2 {
            return None;
        }
        if self.next == 2 {
            self.next = 3;
            return Some(2);
        }
        let mut candidate = u64::from(self.next);
        let limit = u64::from(u32::MAX);
        while candidate <= limit {
            if is_odd_prime(candidate) {
                let prime = candidate as u32;
                self.next = prime.checked_add(2).unwrap_or(0);
                return Some(prime);
            }
            candidate += 2;
        }
        self.next = 0;
        None
    }
}

/// Whether an odd integer `n >= 3` is prime, by trial division.
fn is_odd_prime(n: u64) -> bool {
    let mut divisor = 3_u64;
    while divisor * divisor <= n {
        if n.is_multiple_of(divisor) {
            return false;
        }
        divisor += 2;
    }
    true
}
