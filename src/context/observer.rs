//! The readings of the world outside a computation: the injected clock and
//! the injected cancellation probe.
//!
//! This module is the adapter of the context. The charging core reads the
//! clock and the probe only through the crate-internal `Observer`, which holds
//! each of them behind its handle.

use super::handle::{ClockHandle, ProbeHandle};

/// A monotonic clock, read by the context at fixed charge points.
///
/// [`now`](Clock::now) returns nanoseconds from an origin of the clock's own
/// choosing; readings never decrease. Tests inject a fake clock; the default
/// is [`MonotonicClock`](super::MonotonicClock).
pub trait Clock: Send {
    /// The current reading, in nanoseconds.
    fn now(&mut self) -> u64;

    /// A clock with the same origin. The context of this release does not
    /// call it; it is kept so that sub-budgets of a later release need no
    /// change of the trait.
    fn fork(&self) -> Box<dyn Clock>;
}

/// A cancellation probe, polled by the context first at every charge.
///
/// Once it answers `true` it keeps answering `true`. Tests inject a fake
/// probe; the default is [`CancelFlag`](super::CancelFlag).
pub trait CancelProbe: Send {
    /// Whether the request has been cancelled.
    fn is_cancelled(&mut self) -> bool;

    /// A probe that observes the same signal. The context of this release
    /// does not call it; it is kept for the same reason as [`Clock::fork`].
    fn fork(&self) -> Box<dyn CancelProbe>;
}

/// The clock and the probe of a context, each behind its handle. Every
/// reading takes `&mut self` and makes one reading per call.
pub(crate) struct Observer {
    clock: ClockHandle,
    probe: ProbeHandle,
}

impl Observer {
    pub(crate) fn new(clock: Box<dyn Clock>, probe: Box<dyn CancelProbe>) -> Self {
        Self {
            clock: ClockHandle::new(clock),
            probe: ProbeHandle::new(probe),
        }
    }

    /// Whether the probe reports cancellation.
    pub(crate) fn cancelled(&mut self) -> bool {
        self.probe.cancelled()
    }

    /// Whether the clock has reached `deadline`.
    pub(crate) fn reached(&mut self, deadline: u64) -> bool {
        self.clock.now() >= deadline
    }

    /// One reading of the clock.
    pub(crate) fn now(&mut self) -> u64 {
        self.clock.now()
    }
}
