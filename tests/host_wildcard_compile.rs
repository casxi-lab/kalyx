//! Compile-compatibility test for host callers that match only `Ok(_)`,
//! `Err(e)`, and `e.kind()` with a wildcard arm (never naming individual
//! `FaultKind` variants, `Answer`, or `Term`).

use kalyx::context::CancelFlag;
use kalyx::{Context, ErrorKind, Limits, Outcome, Request, execute};

#[derive(Debug, PartialEq, Eq)]
enum HostTerminal {
    Completed,
    Cancelled,
    ResourceExhausted,
    Failed,
}

fn classify_outcome(outcome: &Outcome) -> HostTerminal {
    match outcome.result() {
        Ok(_) => HostTerminal::Completed,
        Err(e) => match e.kind() {
            ErrorKind::Cancelled => HostTerminal::Cancelled,
            ErrorKind::DeadlineExceeded => HostTerminal::ResourceExhausted,
            _ => HostTerminal::Failed,
        },
    }
}

#[test]
fn host_wildcard_match_compiles_unchanged() {
    let mut ctx = Context::new(Limits::new(), CancelFlag::new());
    let ok = execute(&Request::new("eval", "x", "1 + 2"), &mut ctx);
    assert_eq!(classify_outcome(&ok), HostTerminal::Completed);

    let fault = execute(&Request::new("eval", "x", "1/0"), &mut ctx);
    assert_eq!(classify_outcome(&fault), HostTerminal::Failed);

    let flag = CancelFlag::new();
    flag.cancel();
    let mut cancelled_ctx = Context::new(Limits::new(), flag);
    let cancelled = execute(&Request::new("eval", "x", "1 + 2"), &mut cancelled_ctx);
    assert_eq!(classify_outcome(&cancelled), HostTerminal::Cancelled);

    let mut expired_ctx = Context::new(Limits::new(), CancelFlag::new()).with_timeout(0);
    let expired = execute(&Request::new("eval", "x", "1 + 2"), &mut expired_ctx);
    assert_eq!(classify_outcome(&expired), HostTerminal::ResourceExhausted);
}
