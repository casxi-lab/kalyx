//! The default implementations of the clock and of the cancellation probe.
//!
//! The atomic flag of [`CancelFlag`] is the only shared state of the context.
//! It has a file of its own with the default clock, since a file in the
//! module list of the provable subset may hold no atomic type.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use super::observer::{CancelProbe, Clock};

/// The default clock: [`std::time::Instant`], measured from the creation of
/// the clock.
#[derive(Clone, Copy, Debug)]
pub struct MonotonicClock {
    origin: Instant,
}

impl MonotonicClock {
    /// A clock whose origin is now.
    #[must_use]
    pub fn new() -> Self {
        Self {
            origin: Instant::now(),
        }
    }
}

impl Default for MonotonicClock {
    /// A clock whose origin is now, the same as [`MonotonicClock::new`].
    fn default() -> Self {
        Self::new()
    }
}

impl Clock for MonotonicClock {
    /// The nanoseconds since the origin, or `u64::MAX` after about 584 years.
    fn now(&mut self) -> u64 {
        u64::try_from(self.origin.elapsed().as_nanos()).unwrap_or(u64::MAX)
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(*self)
    }
}

/// The default cancellation probe: a one-way flag that its clones share.
///
/// Cancelling any clone cancels them all, from any thread. A flag set by
/// another thread becomes visible eventually, and the context observes it at
/// the next charge point after that.
///
/// ```
/// use kalyx::context::CancelFlag;
///
/// let flag = CancelFlag::new();
/// let shared = flag.clone();
/// shared.cancel();
/// assert!(flag.is_cancelled());
/// assert!(!CancelFlag::new().is_cancelled());
/// ```
#[derive(Clone, Debug, Default)]
pub struct CancelFlag(Arc<AtomicBool>);

impl CancelFlag {
    /// A new flag, not cancelled and shared with no other flag.
    #[must_use]
    pub fn new() -> Self {
        Self(Arc::new(AtomicBool::new(false)))
    }

    /// Cancels the flag and all its clones.
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Relaxed);
    }

    /// Whether the flag has been cancelled.
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

impl CancelProbe for CancelFlag {
    fn is_cancelled(&mut self) -> bool {
        self.0.load(Ordering::Relaxed)
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}
