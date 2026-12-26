mod glue;

use std::collections::BTreeMap;

use wasm_abi::{
    Handles, HostBytes, IntoResult, MAX_OUTSTANDING, RandomError, STATUS_OK, STATUS_THROWN, Thrown,
    fill_random, finish, take_bytes, take_string, wasm_abi_alloc, wasm_abi_free,
    wasm_abi_result_len, wasm_abi_result_ptr, wasm_abi_result_release,
};

use crate::alloc;
use crate::counts::Counts;
use crate::input::Input;

const MAX_STEPS: usize = 48;
const MAX_LENGTH: usize = 24;

#[derive(Clone, Debug)]
struct Step {
    kind: Kind,
    saw: Seen,
    expect: Seen,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Alloc,
    Take,
    Finish,
    Handle,
    Host,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Seen {
    Done,
    Refused,
    Number(u32),
    Bytes(Vec<u8>),
    Wiped(Vec<u8>, Option<bool>),
}

#[derive(Default)]
struct Run {
    steps: Vec<Step>,
    buffers: Vec<(usize, Vec<u8>)>,
    taken: Vec<(usize, usize)>,
    result: Vec<u8>,
    handles: BTreeMap<u32, u32>,
    removed: Vec<u32>,
}

impl Run {
    fn step(&mut self, kind: Kind, saw: Seen, expect: Seen) {
        self.steps.push(Step { kind, saw, expect });
    }
}

pub fn check(input: &mut Input<'_>, counts: &mut Counts) {
    wasm_abi_free(wasm_abi_alloc(1).addr(), 1);
    let before = alloc::live();
    let steps = run(input, counts);
    let held = {
        let before = alloc::live();
        let copy = std::hint::black_box(steps.clone());
        let held = alloc::live() - before;
        drop(copy);
        held
    };
    let leaked = alloc::live() - before - held;
    if let Err(departure) = judge(&steps, leaked) {
        panic!("{departure}: {steps:#?}");
    }
    counts.absorb(&format!("{steps:?}"));
    plant(&steps, counts);
}

fn run(input: &mut Input<'_>, counts: &mut Counts) -> Vec<Step> {
    let mut run = Run::default();
    let handles = Handles::new("value");
    for _ in 0..MAX_STEPS {
        if input.is_empty() {
            break;
        }
        match input.below(8) {
            0 | 1 => allocate(&mut run, input),
            2 => take(&mut run, input, counts),
            3 => end(&mut run, input),
            4 | 5 => handle(&mut run, &handles, input, counts),
            6 => host_array(&mut run, input, counts),
            _ => entropy(&mut run, input, counts),
        }
    }
    for (at, bytes) in core::mem::take(&mut run.buffers) {
        free(&mut run, at, &bytes);
    }
    wasm_abi_result_release();
    glue::close();
    run.steps.clone()
}

#[expect(unsafe_code, reason = "the harness writes as the glue does")]
fn write(at: *mut u8, bytes: &[u8]) {
    // SAFETY: the module gave `bytes.len()` writable bytes at `at`.
    unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), at, bytes.len()) };
}

#[expect(unsafe_code, reason = "the harness reads as the glue does")]
fn result() -> Vec<u8> {
    let bytes = core::ptr::slice_from_raw_parts(wasm_abi_result_ptr(), wasm_abi_result_len());
    // SAFETY: the pointer and length are this thread's result, which nothing changes meanwhile.
    unsafe { &*bytes }.to_vec()
}

fn some_bytes(input: &mut Input<'_>) -> Vec<u8> {
    let length = input.below(MAX_LENGTH);
    (0..length).map(|_| input.byte()).collect()
}

fn allocate(run: &mut Run, input: &mut Input<'_>) {
    if input.below(16) == 0 {
        let huge = wasm_abi_alloc(usize::MAX - input.below(8));
        run.step(Kind::Alloc, address(huge), Seen::Refused);
        let room = MAX_OUTSTANDING - run.buffers.len();
        let many: Vec<_> = (0..room).map(|_| wasm_abi_alloc(1).addr()).collect();
        assert!(many.iter().all(|&at| at != 0));
        run.step(Kind::Alloc, address(wasm_abi_alloc(1)), Seen::Refused);
        for at in many {
            free(run, at, &[0]);
        }
        return;
    }
    if run.buffers.len() == MAX_OUTSTANDING {
        return;
    }
    let bytes = some_bytes(input);
    let at = wasm_abi_alloc(bytes.len());
    run.step(Kind::Alloc, address(at), Seen::Done);
    write(at, &bytes);
    run.buffers.push((at.addr(), bytes));
}

fn address(at: *mut u8) -> Seen {
    if at.is_null() {
        Seen::Refused
    } else {
        Seen::Done
    }
}

fn free(run: &mut Run, at: usize, bytes: &[u8]) {
    let wiped = alloc::wiped_by(at, bytes.len(), || wasm_abi_free(at, bytes.len()));
    let expect = (!bytes.is_empty()).then_some(true);
    let wiped = Seen::Wiped(Vec::new(), wiped);
    run.step(Kind::Alloc, wiped, Seen::Wiped(Vec::new(), expect));
}

fn take(run: &mut Run, input: &mut Input<'_>, counts: &mut Counts) {
    let stale = input.below(4) == 0 && !run.taken.is_empty();
    let (at, length) = if stale {
        let (at, length) = run.taken[input.below(run.taken.len())];
        let again = length > 0 && run.buffers.iter().any(|(known, _)| *known == at);
        (at + usize::from(again), length)
    } else if run.buffers.is_empty() {
        (input.below(99), input.below(99))
    } else {
        let (at, bytes) = &run.buffers[input.below(run.buffers.len())];
        let wrong = usize::from(input.below(8) == 0);
        (*at, bytes.len() + wrong)
    };
    let found = run
        .buffers
        .iter()
        .position(|(known, bytes)| (*known, bytes.len()) == (at, length));
    let held = found.map(|found| run.buffers.remove(found).1);
    if held.is_some() {
        run.taken.push((at, length));
    }
    counts.reach(if held.is_some() {
        "wasm-taken"
    } else {
        "wasm-refused"
    });
    if input.below(2) == 0 {
        let saw = take_bytes(at, length).map_or(Seen::Refused, Seen::Bytes);
        run.step(Kind::Take, saw, held.map_or(Seen::Refused, Seen::Bytes));
        return;
    }
    let text = held.map(String::from_utf8);
    let refused = matches!(text, Some(Err(_)));
    let expect = match text {
        Some(Ok(text)) => Seen::Bytes(text.into_bytes()),
        Some(Err(_)) => Seen::Wiped(Vec::new(), Some(true)),
        None => Seen::Refused,
    };
    let mut taken = None;
    let wiped = alloc::wiped_by(at, length, || taken = take_string(at, length).ok());
    let saw = match taken {
        Some(text) => Seen::Bytes(text.into_bytes()),
        None if refused => Seen::Wiped(Vec::new(), wiped),
        None => Seen::Refused,
    };
    run.step(Kind::Take, saw, expect);
}

fn end(run: &mut Run, input: &mut Input<'_>) {
    let (at, length) = (wasm_abi_result_ptr().addr(), wasm_abi_result_len());
    assert_eq!(length, run.result.len());
    let wipes = (length > 0).then_some(true);
    if input.below(3) == 0 {
        let zeroed = alloc::wiped_by(at, length, || wasm_abi_result_release());
        run.result.clear();
        let saw = Seen::Wiped(result(), zeroed);
        run.step(Kind::Finish, saw, Seen::Wiped(Vec::new(), wipes));
        return;
    }
    let bytes = some_bytes(input);
    let throws = input.below(3) == 0;
    let mut status = 0;
    let zeroed = alloc::wiped_by(at, length, || {
        status = finish(|| {
            if throws {
                let message: String = bytes.iter().copied().map(char::from).collect();
                return Err(Thrown::new("a\0b", message));
            }
            Ok(bytes.clone())
        });
    });
    let expect = if throws {
        let message: String = bytes.iter().copied().map(char::from).collect();
        [b"a\0", message.as_bytes()].concat()
    } else {
        bytes
    };
    assert_eq!(status, if throws { STATUS_THROWN } else { STATUS_OK });
    run.result.clone_from(&expect);
    let saw = Seen::Wiped(result(), zeroed);
    run.step(Kind::Finish, saw, Seen::Wiped(expect, wipes));
}

fn handle(run: &mut Run, table: &Handles<u32>, input: &mut Input<'_>, counts: &mut Counts) {
    let live: Vec<u32> = run.handles.keys().copied().collect();
    if live.is_empty() || input.below(3) == 0 {
        let value = input.word();
        let handle = table.insert(value).expect("the table has room");
        let fresh = handle != 0 && run.handles.insert(handle, value).is_none();
        assert!(fresh, "a handle in use was given again");
        run.removed.retain(|&removed| removed != handle);
        return;
    }
    let handle = match input.below(4) {
        0 if !run.removed.is_empty() => run.removed[input.below(run.removed.len())],
        1 => input.word(),
        _ => live[input.below(live.len())],
    };
    let expect = run.handles.get(&handle).copied();
    if expect.is_none() {
        counts.reach("wasm-stale-handle");
    }
    let saw = if input.below(2) == 0 {
        run.handles.remove(&handle);
        run.removed.extend(expect.map(|_| handle));
        table.remove(handle)
    } else {
        table.with(handle, |value| Ok(*value)).ok()
    };
    let seen = |value: Option<u32>| value.map_or(Seen::Refused, Seen::Number);
    run.step(Kind::Handle, seen(saw), seen(expect));
}

fn host_array(run: &mut Run, input: &mut Input<'_>, counts: &mut Counts) {
    let content = some_bytes(input);
    let refuses = input.below(8) == 0;
    glue::refuse(refuses);
    let length = u32::try_from(content.len()).expect("a short array");
    let made = HostBytes::new(length);
    glue::refuse(false);
    let Ok(array) = made else {
        counts.reach("wasm-host-refused");
        run.step(
            Kind::Host,
            Seen::Refused,
            if refuses { Seen::Refused } else { Seen::Done },
        );
        return;
    };
    assert!(!refuses, "a refused array was made");
    let named = array.clone().into_result();
    assert_eq!(
        named,
        glue::newest().to_le_bytes(),
        "the answer names the array"
    );
    assert_eq!((array.len(), array.is_empty()), (length, length == 0));
    assert!(array.write(0, &content), "the whole array is a window");
    let (offset, size) = (input.below(MAX_LENGTH + 4), input.below(MAX_LENGTH + 4));
    let start = u32::try_from(offset).expect("a short offset");
    let window = content.get(offset..offset + size);
    let mut out = vec![0xa5; size];
    let saw = if array.read(start, &mut out) {
        Seen::Bytes(out)
    } else {
        Seen::Refused
    };
    let expect = window.map_or(Seen::Refused, |window| Seen::Bytes(window.to_vec()));
    run.step(Kind::Host, saw, expect);
    let past = array.write(start, &vec![1; size]);
    assert_eq!(past, window.is_some(), "a write past the end is refused");
}

fn entropy(run: &mut Run, input: &mut Input<'_>, counts: &mut Counts) {
    let status = input.below(4);
    let mut bytes = vec![0; input.below(MAX_LENGTH)];
    glue::entropy(u32::try_from(status).expect("a status"));
    let filled = fill_random(&mut bytes);
    let saw = match filled {
        Ok(()) => Seen::Bytes(bytes.clone()),
        Err(RandomError::Unsupported) => Seen::Number(1),
        Err(RandomError::Failed) => Seen::Number(2),
    };
    let expect = match status {
        0 => Seen::Bytes(glue::stream(bytes.len())),
        1 => Seen::Number(1),
        _ => Seen::Number(2),
    };
    if status != 0 {
        counts.reach("wasm-host-refused");
    }
    run.step(Kind::Host, saw, expect);
}

fn judge(steps: &[Step], leaked: i64) -> Result<(), String> {
    if let Some(step) = steps.iter().find(|step| step.saw != step.expect) {
        return Err(format!("a step departs from the model: {step:?}"));
    }
    if leaked != 0 {
        return Err(format!("{leaked} allocations are left"));
    }
    Ok(())
}

fn plant(steps: &[Step], counts: &mut Counts) {
    let mut canary = |name, kind: Kind, arms: fn(&Seen) -> bool, saw: Seen| {
        let at = steps
            .iter()
            .position(|step| step.kind == kind && arms(&step.expect));
        let verdict = at.map(|at| {
            let mut planted = steps.to_vec();
            planted[at].saw = saw;
            judge(&planted, 0)
        });
        counts.canary(name, verdict);
    };
    let refused: fn(&Seen) -> bool = |seen| *seen == Seen::Refused;
    let nothing = || Seen::Bytes(Vec::new());
    canary("wasm-taken-twice", Kind::Take, refused, nothing());
    canary(
        "wasm-stale-handle-found",
        Kind::Handle,
        refused,
        Seen::Number(0),
    );
    canary("wasm-window-ignored", Kind::Host, refused, nothing());
    canary(
        "wasm-unwiped",
        Kind::Finish,
        |seen| matches!(seen, Seen::Wiped(_, Some(true))),
        Seen::Wiped(Vec::new(), Some(false)),
    );
}
