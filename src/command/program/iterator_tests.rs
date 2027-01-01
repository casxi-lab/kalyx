//! Unit tests of the iterators in programs: `iter-map` and `iter-filter`, the loops
//! and the commands that go through them, the states and the errors of their
//! functions, the frames, the limits and long chains.

use crate::context::Storage;
use crate::{FaultKind, LimitField, Limits, MathState, Settled};

use super::tests::{Outer, exceeded, fresh, under, wide};

/// The square of a number.
const SQUARE: &str = "fn square(x) := { x*x }";
/// Whether a number is more than 1.
const BIG: &str = "fn big(x) := { if x > 1 then { true } else { false } }";
/// A truth value for 0 and 1, a number for 2, an open truth value for 3 and a fault for
/// any other number.
const MIXED: &str = "fn mixed(x) := { if x == 0 then { true } else { if x == 1 then { false } \
     else { if x == 2 then { 7 } else { if x == 3 then { run col-equal(w, 1) } \
     else { 1/0 } } } } }";

fn functions() -> Outer {
    Outer::with(&[], &[SQUARE, BIG, MIXED])
}

// ---------------------------------------------------------------------------
// Results

#[test]
fn a_program_goes_through_a_map_and_a_filter() {
    let outer = functions();
    outer.check(&[
        (
            "{ fn inc(x) = x + 1; run iter-collect(run iter-map(run iter-range(0, 3), inc)) }",
            "list(1, 2, 3)",
        ),
        (
            "{ run iter-collect(run iter-filter(run iter-range(0, 4), big)) }",
            "list(2, 3)",
        ),
        (
            "{ let t = 0; for k in run iter-map(run iter-range(0, 4), square) do \
             { let t = t + k }; t }",
            "14",
        ),
        // A loop passes over what a filter leaves out.
        (
            "{ let t = []; for k in run iter-filter(run iter-range(0, 4), big) do \
             { let t = run col-concat(t, [k]) }; t }",
            "list(2, 3)",
        ),
        (
            "{ run iter-map(run iter-counter(0), square) }",
            "iterator(map, function=square)",
        ),
        (
            "{ run iter-filter(run iter-counter(0), big) }",
            "iterator(filter, function=big)",
        ),
        (
            "{ run iter-step(run iter-map(run iter-list([5]), square)) }",
            "record(next: iterator(map, function=square), status: \"yield\", value: 25)",
        ),
        (
            "{ run iter-step(run iter-filter(run iter-list([1]), big)) }",
            "record(next: iterator(filter, function=big), status: \"skip\")",
        ),
        (
            "{ run iter-step(run iter-map(run iter-list([]), square)) }",
            "record(next: iterator(map, function=square), status: \"done\")",
        ),
        // The words of the commands are names like any other.
        (
            "{ fn difference(iter, step) := { iter - step }; let filter = 7; \
             let range = 2; call difference(filter, range) }",
            "5",
        ),
        // The function is a value, whatever its name is where it is used.
        (
            "{ let f = square; fn square(x) := { 0 }; \
             run iter-collect(run iter-map(run iter-list([3]), f)) }",
            "list(9)",
        ),
    ]);
}

// The function of a step goes through an iterator of its own.
#[test]
fn a_function_of_a_step_goes_through_another_iterator() {
    let inner = "fn inner(x) := { run iter-collect(run iter-map(run iter-range(0, x), square)) }";
    let total = "fn total(x) := { let t = 0; for k in run iter-map(run iter-range(0, x), square) \
         do { let t = t + k }; t }";
    let outer = Outer::with(&[], &[SQUARE, inner, total]);
    let lists = "{ run iter-collect(run iter-map(run iter-range(0, 4), inner)) }";
    let sums = "{ run iter-collect(run iter-map(run iter-range(0, 5), total)) }";
    outer.check(&[
        (lists, "list(list(), list(0), list(0, 1), list(0, 1, 4))"),
        (sums, "list(0, 0, 1, 5, 14)"),
    ]);
    // The program, the function of the step and that of the inner step.
    for source in [lists, sums] {
        let c = &mut under(wide().with_max_frames(3));
        assert!(matches!(outer.run(source, c), Ok(Settled::Value(_))));
        let c = &mut under(wide().with_max_frames(2));
        let error = outer.run(source, c).unwrap_err();
        assert_eq!(exceeded(&error), Some(LimitField::Frames));
        assert_eq!((c.open_frames(), c.retained()), (0, Storage::ZERO));
    }
}

// ---------------------------------------------------------------------------
// States and errors

#[test]
fn a_state_of_a_function_or_a_filter_ends_the_program() {
    let outer = functions();
    let undecided = format!("{:?}", MathState::Undecided);
    for through in [
        "run iter-collect(F)",
        "run iter-step(F)",
        "for k in F do { 1/0 }",
        "run iter-collect(run iter-zip(F, run iter-counter(0)))",
    ] {
        let filter = "run iter-filter(run iter-list([3, 4]), mixed)";
        let source = format!("{{ {}; 1/0 }}", through.replace('F', filter));
        assert_eq!(outer.text(&source), undecided, "{source}");
    }
    // The state of a command in the function.
    let about = "fn about(x) := { run approx(exp(x), run precision(40, nearest, \
         1/1000000000000, 0, 16, 16, 1)) }";
    let outer = Outer::with(&[], &[about]);
    let limit = format!("{:?}", MathState::IterationLimit);
    for command in ["iter-map", "iter-filter"] {
        let source = format!("{{ run iter-collect(run {command}(run iter-list([1]), about)) }}");
        assert_eq!(outer.text(&source), limit, "{source}");
    }
}

#[test]
fn an_error_of_a_function_comes_when_its_element_does() {
    let outer = functions();
    let filtered = |list: &str, through: &str| {
        let filter = format!("run iter-filter(run iter-list({list}), mixed)");
        format!("{{ {} }}", through.replace('F', &filter))
    };
    for (source, kind) in [
        // Neither truth value, and a fault of the function.
        (
            filtered("[0, 1, 2]", "run iter-collect(F)"),
            FaultKind::Unsupported,
        ),
        (
            filtered("[0, 1, 4, 3]", "run iter-collect(F)"),
            FaultKind::DivisionByZero,
        ),
        // The state of an element before it would end the program.
        (
            filtered("[4, 3]", "for k in F do { k }"),
            FaultKind::DivisionByZero,
        ),
        // The operands are checked when the iterator is made, in their order.
        (
            "{ run iter-map(1/0, [1]) }".to_owned(),
            FaultKind::DivisionByZero,
        ),
        (
            "{ run iter-map([1], 2) }".to_owned(),
            FaultKind::Unsupported,
        ),
        (
            "{ run iter-map(run iter-list([1]), 2) }".to_owned(),
            FaultKind::Unsupported,
        ),
        (
            "{ run iter-filter(run iter-list([1]), true) }".to_owned(),
            FaultKind::Unsupported,
        ),
    ] {
        assert_eq!(outer.fault(&source), kind, "{source}");
    }
    // Only the limits end an endless iterator.
    let endless = "{ run iter-collect(run iter-map(run iter-counter(0), square)) }";
    assert!(exceeded(&outer.error(endless)).is_some());
    // Before that element every one is there.
    outer.check(&[
        (&filtered("[0, 1, 0]", "run iter-collect(F)"), "list(0, 0)"),
        (
            &filtered("[1, 4]", "run col-field(run iter-step(F), status)"),
            "\"skip\"",
        ),
    ]);
}

// The number of the parameters is that of a call, and is looked at there.
#[test]
fn a_function_of_two_parameters_fails_at_the_first_element() {
    let outer = Outer::with(&[], &["fn two(x, y) = x + y", "fn none() := { 1 }"]);
    for name in ["two", "none"] {
        for command in ["iter-map", "iter-filter"] {
            let made = |list: &str| format!("run {command}(run iter-list({list}), {name})");
            let source = format!("{{ run iter-collect({}) }}", made("[]"));
            assert_eq!(outer.text(&source), "list()");
            let source = format!("{{ run iter-collect({}) }}", made("[1]"));
            assert_eq!(outer.fault(&source), FaultKind::InvalidBinding, "{source}");
        }
    }
}

// ---------------------------------------------------------------------------
// Frames and limits

// A call of a step opens one frame, which is closed before the next step.
#[test]
fn an_iteration_gives_everything_back() {
    let outer = functions();
    let list = "run iter-collect(run iter-map(run iter-range(0, 200), square))";
    let source = format!("{{ run col-len({list}) }}");
    let roomy = Limits::new().with_max_work(1_000_000).with_max_frames(2);
    let c = &mut under(roomy);
    let Settled::Value(value) = outer.run(&source, c).unwrap() else {
        panic!("a state");
    };
    assert_eq!(value.display(c).unwrap(), "200");
    assert_eq!((c.open_frames(), c.retained()), (0, Storage::ZERO));
    for (limits, field) in [
        (roomy.with_max_frames(1), LimitField::Frames),
        (roomy.with_max_work(3_000), LimitField::Work),
        (roomy.with_max_nodes(200), LimitField::Nodes),
    ] {
        let c = &mut under(limits);
        let found = outer.run(&source, c);
        let found = found.map_err(|error| exceeded(&error));
        assert_eq!(found.err(), Some(Some(field)), "{field:?}");
        assert_eq!((c.open_frames(), c.retained()), (0, Storage::ZERO));
    }
}

// What stops at a call is counted while the function runs: the iterator, the element
// that a filter keeps and the list so far.
#[test]
fn what_waits_for_a_function_is_counted() {
    let long = "a".repeat(5_000);
    let outer = Outer::with(&[("s", &format!("\"{long}\""))], &["fn yes(x) := { true }"]);
    let peak = |command: &str, count: usize| {
        let list = vec!["s"; count].join(", ");
        let source = format!("{{ run iter-collect(run {command}(run iter-list([{list}]), yes)) }}");
        let fits = |bytes: u64| {
            let c = &mut under(wide().with_max_storage_bytes(bytes));
            outer.run(&source, c).is_ok()
        };
        let (mut low, mut high) = (0, 1_000_000);
        while high - low > 1 {
            let middle = u64::midpoint(low, high);
            if fits(middle) {
                high = middle
            } else {
                low = middle
            }
        }
        high
    };
    // The list of the program, the iterator of the operand and the one that waits hold
    // each element, and the argument of the last call and, for a filter, what it keeps
    // and the list so far hold more.
    let (one, two) = (peak("iter-filter", 1), peak("iter-filter", 2));
    assert!(two - one >= 3 * 5_000, "{one} {two}");
    assert!(peak("iter-map", 2) < two, "{two}");
}

// Neither the iterator nor its steps, its copies or its release recurse.
#[test]
fn a_chain_of_100000_maps_from_a_loop_runs_on_a_2_mib_stack() {
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    let run = || {
        let outer = Outer::with(&[], &["fn inc(x) := { x + 1 }"]);
        let source = "{ let it = run iter-range(0, 2); for k in run iter-range(0, 100000) do \
             { let it = run iter-map(it, inc) }; run iter-collect(it) }";
        let limits = wide().with_max_depth(200_000);
        let Settled::Value(value) = outer.run(source, &mut under(limits)).unwrap() else {
            panic!("a state");
        };
        assert_eq!(value.display(&mut fresh()).unwrap(), "list(100000, 100001)");
    };
    thread.spawn(run).unwrap().join().unwrap();
}
