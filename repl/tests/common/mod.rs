//! What the tests of the session share: a run of the session in the process of
//! the test, an input that does something between two reads, a probe that
//! does something at a charge, a run of the program, and the lines that the
//! library gives for the same requests.

#![allow(dead_code, reason = "each test program uses a part of these helpers")]

use std::collections::VecDeque;
use std::io::{self, BufRead, BufReader, ErrorKind, Read, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::{JoinHandle, sleep, spawn};
use std::time::{Duration, Instant};

use kalyx::command::serialize;
use kalyx::context::{CancelFlag, CancelProbe, MonotonicClock};
use kalyx::session::Session;
use kalyx::{Context, Limits, Request};
use kalyx_repl::Program;
use kalyx_repl::options::Startup;
use kalyx_repl::signal::{Interrupt, SignalCancelProbe};

/// How a session went: its status and the lines of its two outputs.
#[derive(Debug, PartialEq, Eq)]
pub struct Ran {
    pub status: i32,
    pub out: Vec<String>,
    pub err: Vec<String>,
}

impl Ran {
    pub fn new(status: i32, out: &[u8], err: &[u8]) -> Self {
        let lines = |bytes: &[u8]| {
            let text = std::str::from_utf8(bytes).unwrap();
            text.lines().map(str::to_string).collect()
        };
        Self {
            status,
            out: lines(out),
            err: lines(err),
        }
    }

    /// The kind of each result line, with the kind of an error after it.
    pub fn kinds(&self) -> Vec<String> {
        self.out.iter().map(|line| kind(line)).collect()
    }
}

/// The kind of a result line, such as `value`, or `error Syntax`.
pub fn kind(line: &str) -> String {
    let fields: Vec<&str> = line.split('\t').collect();
    match fields[0] {
        "error" | "error-at" => format!("{} {}", fields[0], fields[4]),
        other => other.to_string(),
    }
}

/// Runs a session in this process on `input`.
pub fn converse<R: BufRead>(startup: Startup, interrupt: &Interrupt, mut input: R) -> Ran {
    let program = Program {
        startup,
        interrupt: interrupt.clone(),
        clock: || Box::new(MonotonicClock::new()),
        probe: |probe| Box::new(probe),
        prompt: false,
    };
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = program.converse(&mut input, &mut out, &mut err);
    Ran::new(status.into(), &out, &err)
}

/// Runs a session in this process on `input` with the default options.
pub fn session(input: impl AsRef<[u8]>) -> Ran {
    converse(Startup::default(), &Interrupt::new(), input.as_ref())
}

/// What an input does at a read.
pub enum Step {
    /// It gives these bytes.
    Bytes(Vec<u8>),
    /// It does this and goes on to the next step.
    Do(Box<dyn FnOnce()>),
    /// It fails.
    Error(ErrorKind),
}

/// An input that gives each of its steps in turn, then ends.
pub struct Script {
    steps: VecDeque<Step>,
    chunk: Vec<u8>,
    at: usize,
}

impl Script {
    pub fn new(steps: impl IntoIterator<Item = Step>) -> Self {
        Self {
            steps: steps.into_iter().collect(),
            chunk: Vec::new(),
            at: 0,
        }
    }

    /// `bytes` in chunks of `size` bytes.
    pub fn chunks(bytes: &[u8], size: usize) -> Self {
        Self::new(bytes.chunks(size).map(|chunk| Step::Bytes(chunk.to_vec())))
    }
}

impl Read for Script {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        panic!("the session reads with fill_buf and consume")
    }
}

impl BufRead for Script {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        while self.at == self.chunk.len() {
            match self.steps.pop_front() {
                Some(Step::Bytes(bytes)) => (self.chunk, self.at) = (bytes, 0),
                Some(Step::Do(action)) => action(),
                Some(Step::Error(kind)) => return Err(kind.into()),
                None => break,
            }
        }
        Ok(&self.chunk[self.at..])
    }

    fn consume(&mut self, amount: usize) {
        self.at += amount;
        assert!(self.at <= self.chunk.len());
    }
}

/// A probe that counts how often it is asked and never cancels.
#[derive(Clone)]
pub struct Counting(pub Arc<AtomicU64>);

impl CancelProbe for Counting {
    fn is_cancelled(&mut self) -> bool {
        self.0.fetch_add(1, Ordering::SeqCst);
        false
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// A probe that calls `at` with the number of each poll, from 1 on, before it
/// asks the probe of the session.
pub struct Watched<F> {
    probe: SignalCancelProbe,
    polls: u64,
    at: F,
}

impl<F> Watched<F> {
    pub fn new(probe: SignalCancelProbe, at: F) -> Self {
        Self {
            probe,
            polls: 0,
            at,
        }
    }
}

impl<F: FnMut(u64) + Clone + Send + 'static> CancelProbe for Watched<F> {
    fn is_cancelled(&mut self) -> bool {
        self.polls += 1;
        (self.at)(self.polls);
        self.probe.is_cancelled()
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(Self {
            probe: self.probe.clone(),
            polls: self.polls,
            at: self.at.clone(),
        })
    }
}

/// How often the library asks the probe of a request on a new session: while
/// the request runs, and while its line is written. `name` binds its value.
pub fn polls(name: Option<&str>, request: &Request) -> (u64, u64) {
    let count = Arc::new(AtomicU64::new(0));
    let probe = Box::new(Counting(Arc::clone(&count)));
    let clock = Box::new(MonotonicClock::new());
    let mut context = Context::with_observers(Limits::new(), clock, probe);
    let mut session = Session::new();
    let outcome = match name {
        Some(name) => session.define(name, request, &mut context),
        None => session.execute(request, &mut context),
    };
    let ran = count.load(Ordering::SeqCst);
    serialize(&outcome, &mut context).unwrap();
    (ran, count.load(Ordering::SeqCst) - ran)
}

/// The request that binds `name` to the value of `request`.
pub fn set(name: &str, request: Request) -> Request {
    let mut set = Request::new("session-set", &request.variable, &request.input)
        .with_operand("name", name)
        .with_operand("operation", &request.operation);
    set.operands.extend(request.operands);
    set
}

/// The lines that the library gives for `requests` on one session.
pub fn library(requests: &[Request]) -> Vec<String> {
    let mut session = Session::new();
    let lines = requests.iter().map(|request| {
        let mut context = Context::new(Limits::new(), CancelFlag::new());
        let request = request.clone().with_context_version(session.version());
        let outcome = session.execute(&request, &mut context);
        let line = serialize(&outcome, &mut context).unwrap();
        String::from_utf8(line).unwrap().trim_end().to_string()
    });
    lines.collect()
}

/// The longest that a test waits for a program, far more than it needs.
pub const PATIENCE: Duration = Duration::from_secs(60);

/// Held while a child starts, and by a test that closes the reading end of a
/// pipe, from before the pipe is created until that end is closed: a child that
/// starts in between would hold a copy of it for a moment.
static STARTING: Mutex<()> = Mutex::new(());

/// Takes [`STARTING`] until the guard is dropped.
pub fn starting() -> MutexGuard<'static, ()> {
    STARTING.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A program that a test has started. Dropping it ends the program, so that no
/// test leaves it behind, not even one that fails.
pub struct Running {
    child: Child,
    stdin: Option<ChildStdin>,
    lines: Receiver<String>,
    err: Option<JoinHandle<Vec<u8>>>,
}

impl Running {
    pub fn start(command: &mut Command) -> Self {
        let starting = starting();
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        drop(starting);
        let out = BufReader::new(child.stdout.take().unwrap());
        let (sender, lines) = channel();
        spawn(move || {
            for line in out.lines() {
                if sender.send(line.unwrap()).is_err() {
                    return;
                }
            }
        });
        let mut from = child.stderr.take().unwrap();
        let err = spawn(move || {
            let mut bytes = Vec::new();
            from.read_to_end(&mut bytes).unwrap();
            bytes
        });
        Self {
            stdin: child.stdin.take(),
            child,
            lines,
            err: Some(err),
        }
    }

    /// Writes `text` to standard input, which a program that has ended no
    /// longer takes.
    pub fn write(&mut self, text: &str) {
        let stdin = self.stdin.as_mut().unwrap();
        let _ = stdin
            .write_all(text.as_bytes())
            .and_then(|()| stdin.flush());
    }

    /// The next line of standard output.
    pub fn line(&self) -> String {
        self.line_within(PATIENCE).unwrap()
    }

    /// The next line of standard output, if it comes within `time`.
    pub fn line_within(&self, time: Duration) -> Option<String> {
        self.lines.recv_timeout(time).ok()
    }

    /// Sends the program the signal of Ctrl-C. This process has not waited for
    /// it, so its number still belongs to it and to no other process.
    pub fn interrupt(&mut self) {
        assert_eq!(self.child.try_wait().unwrap(), None, "the program runs");
        let sent = Command::new("/bin/kill")
            .args(["-INT", &self.child.id().to_string()])
            .status()
            .unwrap();
        assert!(sent.success());
    }

    /// Ends the input and waits for the program: its status, the lines that no
    /// test has read yet, and standard error.
    pub fn end(mut self) -> Ran {
        drop(self.stdin.take());
        let started = Instant::now();
        let status = loop {
            if let Some(status) = self.child.try_wait().unwrap() {
                break status;
            }
            assert!(started.elapsed() < PATIENCE, "the program ends in time");
            sleep(Duration::from_millis(5));
        };
        let err = self.err.take().unwrap().join().unwrap();
        let out: String = self.lines.iter().map(|line| line + "\n").collect();
        Ran::new(status.code().unwrap(), out.as_bytes(), &err)
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        // Neither does anything to a child that `end` has waited for.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
