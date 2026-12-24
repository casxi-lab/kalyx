//! The handles of the injected clock and of the injected cancellation probe.
//!
//! Each wraps one boxed trait object and forwards one call. The proof target
//! planned for the accounting core is to cut this module, so that no trait
//! object is in the translated code; its theorems are to assume only that each
//! reading returns. Nothing else belongs here, since it would be cut as well.

use super::observer::{CancelProbe, Clock};

/// The clock of a context.
pub(super) struct ClockHandle(Box<dyn Clock>);

impl ClockHandle {
    pub(super) fn new(clock: Box<dyn Clock>) -> Self {
        Self(clock)
    }

    /// One reading of the clock.
    pub(super) fn now(&mut self) -> u64 {
        self.0.now()
    }
}

/// The cancellation probe of a context.
pub(super) struct ProbeHandle(Box<dyn CancelProbe>);

impl ProbeHandle {
    pub(super) fn new(probe: Box<dyn CancelProbe>) -> Self {
        Self(probe)
    }

    /// One reading of the probe.
    pub(super) fn cancelled(&mut self) -> bool {
        self.0.is_cancelled()
    }
}
