//! Ctrl-C: the flag that the signal sets, and the probe through which a
//! request reads it.

use std::io;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use kalyx::context::CancelProbe;
use signal_hook::consts::SIGINT;

/// The flag that Ctrl-C sets. The clones of a flag are one flag.
///
/// Only [`take`](Interrupt::take) clears it, which the session calls between
/// two requests alone, so a request that has seen the flag set sees it set
/// until its end, as [`CancelProbe`] asks.
#[derive(Clone, Debug, Default)]
pub struct Interrupt {
    flag: Arc<AtomicBool>,
}

impl Interrupt {
    /// A flag that no signal sets.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// A flag that every `SIGINT` sets from now on. The signal then no longer
    /// ends the process.
    ///
    /// # Errors
    ///
    /// The error of the operating system when it does not take the handler.
    pub fn registered() -> io::Result<Self> {
        let interrupt = Self::new();
        signal_hook::flag::register(SIGINT, Arc::clone(&interrupt.flag))?;
        Ok(interrupt)
    }

    /// Sets the flag, as the signal does.
    pub fn set(&self) {
        self.flag.store(true, Ordering::SeqCst);
    }

    /// Clears the flag; whether it was set.
    pub fn take(&self) -> bool {
        self.flag.swap(false, Ordering::SeqCst)
    }

    /// The probe of a request, which reads this flag.
    #[must_use]
    pub fn probe(&self) -> SignalCancelProbe {
        SignalCancelProbe {
            flag: Arc::clone(&self.flag),
        }
    }
}

/// The cancellation probe of a request: it answers whether Ctrl-C has set the
/// flag of its [`Interrupt`].
#[derive(Clone, Debug)]
pub struct SignalCancelProbe {
    flag: Arc<AtomicBool>,
}

impl CancelProbe for SignalCancelProbe {
    fn is_cancelled(&mut self) -> bool {
        self.flag.load(Ordering::SeqCst)
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}
