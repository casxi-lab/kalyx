//! The exact limits of a charged function and its cancellation at every charge
//! point.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::{Context, Error, ErrorKind, LimitField, LimitId, Limits};

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn wide() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_output_bytes(u64::MAX)
        .with_max_input_bytes(1 << 40)
}

fn assert_limit(found: &Error, field: LimitField) {
    assert_eq!(found.kind(), ErrorKind::ResourceLimit, "{found:?}");
    assert_eq!(found.exceeded().unwrap().id(), &LimitId::Field(field));
}

/// A clock that never moves.
#[derive(Clone)]
struct Still;

impl Clock for Still {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// Cancels after a number of polls, which it counts.
#[derive(Clone)]
pub struct Probe {
    polls: Arc<AtomicU64>,
    last: u64,
}

impl Probe {
    pub fn after(last: u64) -> Self {
        let polls = Arc::new(AtomicU64::new(0));
        Self { polls, last }
    }
}

impl CancelProbe for Probe {
    fn is_cancelled(&mut self) -> bool {
        self.polls.fetch_add(1, Ordering::SeqCst) >= self.last
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// A limit, and how to set it.
type Setter = (LimitField, fn(Limits, u64) -> Limits);

/// Checks that `run` passes with exactly the work and the storage that it
/// needs and fails with one less, that it ends at every one of its polls when
/// it is cancelled there, and that no run leaves anything reserved.
pub fn assert_boundaries(mut run: impl FnMut(&mut Context) -> kalyx::Result<()>) {
    let mut with = |limits: Limits| {
        let mut c = context(limits);
        let result = run(&mut c);
        assert_eq!(c.retained(), Storage::ZERO);
        result.map(|()| c.work_used())
    };
    let work = with(wide()).unwrap();
    assert!(with(wide().with_max_work(work)).is_ok());
    let short = with(wide().with_max_work(work - 1)).unwrap_err();
    assert_limit(&short, LimitField::Work);
    let fields: [Setter; 2] = [
        (LimitField::Nodes, Limits::with_max_nodes),
        (LimitField::StorageBytes, Limits::with_max_storage_bytes),
    ];
    for (field, set) in fields {
        let (mut low, mut high) = (0, 1_u64 << 20);
        assert!(with(set(wide(), high)).is_ok(), "{field:?}");
        while low + 1 < high {
            let middle = low + (high - low) / 2;
            if with(set(wide(), middle)).is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        assert_limit(&with(set(wide(), low)).unwrap_err(), field);
    }

    let mut until = |last: u64| {
        let probe = Probe::after(last);
        let mut c = Context::with_observers(wide(), Box::new(Still), Box::new(probe.clone()));
        let result = run(&mut c);
        assert_eq!(c.retained(), Storage::ZERO);
        (result, probe.polls.load(Ordering::SeqCst))
    };
    let (result, polls) = until(u64::MAX);
    assert!(result.is_ok() && polls > 0);
    for last in 0..polls {
        let error = until(last).0.unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "{last} of {polls}");
    }
    assert!(until(polls).0.is_ok());

    let mut late = context(wide()).with_deadline(0);
    let error = run(&mut late).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
}
