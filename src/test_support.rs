//! Generated inputs and exact oracles for crate-internal unit tests.
//!
//! All items in this module are gated with `#[cfg(test)]`; non-test builds
//! compile an empty private module with zero code generation.

/// A fixed linear congruential sequence for reproducible generated inputs.
///
/// When a test panics while a sequence is alive, the sequence reports its seed
/// and how many values it produced, which identify the generated case that
/// failed.
#[cfg(test)]
pub(crate) struct Sequence {
    seed: u64,
    state: u64,
    drawn: u64,
}

#[cfg(test)]
impl Sequence {
    pub(crate) fn new(seed: u64) -> Self {
        Self {
            seed,
            state: seed,
            drawn: 0,
        }
    }

    /// The next value, uniformly in `low..=high` up to the generator's bias.
    pub(crate) fn next_in(&mut self, low: i64, high: i64) -> i64 {
        self.state = self
            .state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.drawn += 1;
        let span = (high - low + 1) as u64;
        low + ((self.state >> 33) % span) as i64
    }

    /// An index below `len`, which must be positive.
    pub(crate) fn index(&mut self, len: usize) -> usize {
        self.next_in(0, len as i64 - 1) as usize
    }

    /// One of `items`, which must not be empty.
    pub(crate) fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.index(items.len())]
    }
}

#[cfg(test)]
impl Drop for Sequence {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!(
                "generated inputs: seed {:#x}, failure after {} values were drawn",
                self.seed, self.drawn
            );
        }
    }
}

/// Runs one generated case; if it panics, reports `label` (the seed, index or
/// input that reproduces the case) before the panic continues.
#[cfg(test)]
pub(crate) fn case(label: impl std::fmt::Display, check: impl FnOnce()) {
    struct Report<L: std::fmt::Display>(L);
    impl<L: std::fmt::Display> Drop for Report<L> {
        fn drop(&mut self) {
            if std::thread::panicking() {
                eprintln!("generated case failed: {}", self.0);
            }
        }
    }
    let _report = Report(label);
    check();
}

#[cfg(test)]
pub(crate) mod binary64;
