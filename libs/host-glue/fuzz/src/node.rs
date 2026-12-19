mod addon;
mod data;
mod host;
mod model;

use core::ffi::{c_int, c_void};

use addon::End;
use data::{Data, Settled};
use host::{Fault, Js};
use model::Expect;

use crate::alloc;
use crate::counts::Counts;
use crate::input::Input;

const MAX_STEPS: usize = 24;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Value(Data),
    Threw(Data),
    Nothing,
}

#[derive(Clone, Debug)]
struct Call {
    method: usize,
    outcome: Outcome,
    expect: Expect,
}

#[derive(Clone, Debug)]
struct Pledge {
    settled: Vec<Settled>,
    expect: Vec<Settled>,
}

#[derive(Clone, Debug)]
struct Trace {
    calls: Vec<Call>,
    pledges: Vec<Pledge>,
    finalized: Vec<u32>,
    held: u32,
    drops: u32,
    hooks: usize,
    functions: usize,
    violations: Vec<String>,
    leaked: i64,
}

#[derive(Default)]
struct Run {
    calls: Vec<Call>,
    waiting: Vec<usize>,
    queued: Vec<(usize, End)>,
    expected: Vec<Vec<Settled>>,
    held: Vec<(usize, u32)>,
    made: u32,
    torn_down: bool,
}

pub fn check(input: &mut Input<'_>, counts: &mut Counts) {
    let _ = std::panic::catch_unwind(addon::panics);
    let before = alloc::live();
    let mut trace = run(input, counts);
    trace.leaked = alloc::live() - before - allocations(&trace);
    if let Err(departure) = judge(&trace) {
        panic!("{departure}: {trace:#?}");
    }
    counts.absorb(&format!("{trace:?}"));
    plant(&trace, counts);
}

fn allocations(trace: &Trace) -> i64 {
    let before = alloc::live();
    let copy = std::hint::black_box(trace.clone());
    let held = alloc::live() - before;
    drop(copy);
    held
}

fn run(input: &mut Input<'_>, counts: &mut Counts) -> Trace {
    addon::drops();
    let mut run = Run::default();
    let exports = register(input, counts);
    for _ in 0..MAX_STEPS {
        if input.is_empty() {
            break;
        }
        match input.below(8) {
            0..=3 if exports.len() == addon::METHODS.len() => {
                call(&mut run, &exports, input, counts);
            }
            4 => end_worker(&mut run, input, counts),
            5 => turn(&mut run, input, counts),
            6 => collect(&mut run, input),
            7 if input.below(4) == 0 => tear_down(&mut run, input, counts),
            _ => {}
        }
        if run.torn_down && run.waiting.is_empty() {
            break;
        }
    }
    if !run.torn_down {
        tear_down(&mut run, input, counts);
    }
    while !run.waiting.is_empty() {
        end_worker(&mut run, input, counts);
    }
    addon::close();
    finish(run)
}

fn finish(run: Run) -> Trace {
    let host = host::with(core::mem::take);
    let finalized = host.values.iter().filter_map(|value| match value {
        Js::External { finalized, .. } => Some(*finalized),
        _ => None,
    });
    let pledges = run.expected.into_iter().enumerate().map(|(at, expect)| {
        let settled = host.promises.get(at).cloned().unwrap_or_default();
        Pledge { settled, expect }
    });
    let trace = Trace {
        calls: run.calls,
        pledges: pledges.collect(),
        finalized: finalized.collect(),
        held: run.made,
        drops: addon::drops(),
        hooks: host.hooks.len(),
        functions: host::functions_left(&host),
        violations: host.violations.clone(),
        leaked: 0,
    };
    trace.clone()
}

type Function = (
    unsafe extern "C" fn(*mut c_void, *mut c_void) -> *mut c_void,
    *mut c_void,
);

fn register(input: &mut Input<'_>, counts: &mut Counts) -> Vec<Function> {
    let at = input.byte();
    let fault = (at >= 224).then(|| Fault::Fail(at % 24, status(input)));
    let exports = host::with(|host| {
        host.fault = fault;
        host.add(Js::Plain(Data::Object(Vec::new())))
    });
    let answer = addon::load(host::ENV, host::raw(exports));
    let functions = host::with(|host| {
        let Data::Object(properties) = host.read(host::raw(exports)) else {
            panic!("the exports are an object");
        };
        let found = properties.iter().filter_map(|(_, value)| {
            let Data::Number(at) = value else { return None };
            match host.values.get(usize::try_from(*at).ok()?) {
                Some(Js::Function(callback, data)) => Some((*callback, *data)),
                _ => None,
            }
        });
        found.collect::<Vec<_>>()
    });
    let thrown = host::with(|host| {
        host.calls = 0;
        (host.fault.take(), host.hit.take(), host.pending.take())
    });
    match thrown {
        (Some(_), Some(_), pending) => {
            assert!(!answer && pending.is_some(), "a failed load throws");
            counts.reach("exception");
            Vec::new()
        }
        (_, _, pending) => {
            assert!(answer && pending.is_none(), "the addon loads");
            functions
        }
    }
}

fn status(input: &mut Input<'_>) -> c_int {
    [1, 9, host::PENDING_EXCEPTION, 22, 22, 99, -1][input.below(7)]
}

fn fault(input: &mut Input<'_>) -> Option<Fault> {
    match input.below(16) {
        0..=3 => {
            let nth = u8::try_from(input.below(6)).unwrap_or(0);
            Some(Fault::Fail(nth, status(input)))
        }
        4 => Some(match input.below(10) {
            0 => Fault::LongLength,
            1 => Fault::HugeLength(node_api::MAX_STRING_BYTES + 1),
            2 => Fault::HugeLength(usize::MAX),
            3 => Fault::LongWritten,
            4 => Fault::BadText,
            5 => Fault::NoData,
            6 => Fault::HugeArray,
            7 => Fault::NullExternal,
            8 => Fault::UnknownType,
            _ => Fault::ManyArguments,
        }),
        13 => Some(Fault::FailThrown(u8::try_from(input.below(6)).unwrap_or(0))),
        14 => Some(Fault::FailNothingPending(
            u8::try_from(input.below(6)).unwrap_or(0),
        )),
        _ => None,
    }
}

fn call(run: &mut Run, exports: &[Function], input: &mut Input<'_>, counts: &mut Counts) {
    if run.torn_down {
        return;
    }
    let method = input.below(addon::METHODS.len());
    let arguments = model::arguments(method, &run.held, input);
    let fault = fault(input);
    let (callback, data) = exports[method];
    let promises = host::with(|host| {
        host.calls = 0;
        host.hit = None;
        host.fault = fault;
        host.data = Some(data);
        host.arguments = model::place(host, &arguments);
        host.promises.len()
    });
    let answer = host::call(callback);
    let (outcome, hit) = host::with(|host| {
        host.fault = None;
        let pending = host.pending.take();
        let outcome = match (answer, pending) {
            (Some(value), None) => Outcome::Value(host.read(host::raw(value))),
            (None, Some(error)) => Outcome::Threw(error),
            (None, None) => Outcome::Nothing,
            (Some(_), Some(error)) => {
                let violation = format!("answered with {error:?} pending");
                host.violations.push(violation);
                Outcome::Nothing
            }
        };
        (outcome, host.hit.take())
    });
    let ideal = model::ideal(method, &arguments, &run.held, promises);
    let expect = model::faulted(method, &arguments, &ideal, fault, hit);
    model::classify(method, &outcome, fault, hit, counts);
    track(run, method, &outcome, answer, promises);
    if method == model::HOLD && matches!(outcome, Outcome::Value(_)) {
        let value = model::number_at(&arguments, 0);
        run.held.push((answer.unwrap_or_default(), value));
    }
    if method == model::HOLD && model::made(fault, hit) && arguments.first().is_some_and(is_number)
    {
        run.made += 1;
    }
    run.calls.push(Call {
        method,
        outcome,
        expect,
    });
}

fn is_number(argument: &model::Argument) -> bool {
    matches!(argument, model::Argument::Plain(Data::Number(_)))
}

fn track(run: &mut Run, method: usize, outcome: &Outcome, answer: Option<usize>, promises: usize) {
    let made = host::with(|host| host.promises.len());
    if method != model::LATER || made == promises {
        return;
    }
    if answer.is_some() && matches!(outcome, Outcome::Value(_)) {
        run.waiting.push(promises);
        run.expected.push(Vec::new());
    } else {
        run.expected.push(vec![Settled {
            resolved: false,
            value: Data::Undefined,
        }]);
    }
}

fn end_worker(run: &mut Run, input: &mut Input<'_>, counts: &mut Counts) {
    if run.waiting.is_empty() {
        return;
    }
    let at = input.below(run.waiting.len());
    let end = [End::Text, End::Throws, End::Panics, End::Drops][input.below(4)];
    let refusal = [host::CLOSING, 9][input.below(2)];
    let refused = input.below(8) == 7 && !run.torn_down;
    host::with(|host| {
        host.calls = 0;
        host.fault = refused.then_some(Fault::Fail(0, refusal));
    });
    addon::end(at, end);
    host::with(|host| host.fault = None);
    let promise = run.waiting.remove(at);
    if run.torn_down {
        counts.reach("settled-late");
    } else if !refused {
        run.queued.push((promise, end));
    }
}

fn turn(run: &mut Run, input: &mut Input<'_>, counts: &mut Counts) {
    if run.torn_down {
        return;
    }
    host::turn(input.below(2) == 0);
    for (promise, end) in run.queued.drain(..) {
        let settled = model::settled(end);
        counts.reach(match (settled.resolved, end) {
            (true, _) => "resolved",
            (false, End::Drops) => "dropped-rejected",
            (false, _) => "rejected",
        });
        run.expected[promise].push(settled);
    }
}

fn collect(run: &mut Run, input: &mut Input<'_>) {
    if run.torn_down || run.held.is_empty() {
        return;
    }
    let (at, _) = run.held.remove(input.below(run.held.len()));
    host::collect(at);
}

fn tear_down(run: &mut Run, input: &mut Input<'_>, counts: &mut Counts) {
    if run.torn_down {
        return;
    }
    if !run.waiting.is_empty() {
        counts.reach("torn-down-pending");
    }
    if !run.queued.is_empty() {
        counts.reach("torn-down-queued");
    }
    let holders = run.waiting.len() + run.queued.len();
    host::with(|host| {
        let open = host::functions_open(host);
        if open != holders {
            let violation = format!("{open} threadsafe functions are open for {holders} promises");
            host.violations.push(violation);
        }
    });
    host::tear_down(input.below(2) == 0, input.below(2) == 0);
    run.queued.clear();
    run.torn_down = true;
}

fn judge(trace: &Trace) -> Result<(), String> {
    for call in &trace.calls {
        if !call.expect.admits(&call.outcome) {
            let name = call.method;
            return Err(format!("method {name} departs from the model: {call:?}"));
        }
    }
    for pledge in &trace.pledges {
        if pledge.settled != pledge.expect {
            return Err(format!("a promise departs from the model: {pledge:?}"));
        }
    }
    if trace.finalized.iter().any(|&ran| ran != 1) || trace.held != trace.drops {
        return Err("a finalizer didn't run once".to_owned());
    }
    if trace.hooks + trace.functions + trace.violations.len() > 0 {
        return Err("the environment is left with something registered".to_owned());
    }
    if trace.leaked != 0 {
        return Err(format!("{} allocations are left", trace.leaked));
    }
    Ok(())
}

fn plant(trace: &Trace, counts: &mut Counts) {
    let mut canary = |name, armed: bool, bug: &dyn Fn(&mut Trace)| {
        let verdict = armed.then(|| {
            let mut planted = trace.clone();
            bug(&mut planted);
            judge(&planted)
        });
        counts.canary(name, verdict);
    };
    let value = trace.calls.iter().position(|call| call.expect.is_value());
    canary("value-changed", value.is_some(), &|planted| {
        let call = value.map(|at| &mut planted.calls[at]);
        if let Some(Call {
            outcome: Outcome::Value(value),
            ..
        }) = call
        {
            *value = value.changed();
        }
    });
    let threw = trace.calls.iter().position(|call| call.expect.is_thrown());
    canary("exception-swallowed", threw.is_some(), &|planted| {
        if let Some(at) = threw {
            planted.calls[at].outcome = Outcome::Nothing;
        }
    });
    let once = trace
        .pledges
        .iter()
        .position(|pledge| pledge.settled.len() == 1);
    canary("settled-twice", once.is_some(), &|planted| {
        if let Some(at) = once {
            let again = planted.pledges[at].settled[0].clone();
            planted.pledges[at].settled.push(again);
        }
    });
    canary("never-settled", once.is_some(), &|planted| {
        if let Some(at) = once {
            planted.pledges[at].settled.clear();
        }
    });
    let external = !trace.finalized.is_empty();
    canary("finalized-twice", external, &|planted| {
        planted.finalized[0] += 1;
    });
    canary("never-finalized", external, &|planted| {
        planted.finalized[0] = 0;
    });
    let pledged = !trace.pledges.is_empty();
    canary("hook-left", pledged, &|planted| planted.hooks += 1);
    canary("allocation-leaked", true, &|planted| planted.leaked += 1);
}
