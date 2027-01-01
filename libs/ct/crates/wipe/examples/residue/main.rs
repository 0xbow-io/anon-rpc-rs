#![expect(
    clippy::disallowed_types,
    reason = "the allocator, a static, counts the copies it reads in an atomic, and reads the \
              pieces to look for from atomics"
)]

use core::hint::black_box;
use core::ops::Deref;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::alloc::{GlobalAlloc, Layout, System};
use std::process::ExitCode;

use ct_wipe::{Plain, Secret, Wipe};

mod aead;
mod blake;
mod keccak;
mod owners;
mod sha2;

const SECRET: u64 = 0x4f68_2d7b_5a31_3943;
const OTHER_SECRET: u64 = 0x2a5e_6b71_3d48_5f26;
const SECRET_OCTETS: usize = size_of::<u64>();
const STACK_WORDS: usize = 2048;
const BUFFER_OCTETS: usize = 256;
const CALLEE_FRAME_OCTETS: usize = 256;

static FREED: AtomicUsize = AtomicUsize::new(0);

const MAX_PIECES: usize = 512;
static PIECES: [AtomicU64; MAX_PIECES] = [const { AtomicU64::new(0) }; MAX_PIECES];
static PIECE_COUNT: AtomicUsize = AtomicUsize::new(0);
static OFFSETS: AtomicUsize = AtomicUsize::new(1);

fn look_for(pieces: &[u64], any_offset: bool) {
    assert!(pieces.len() <= MAX_PIECES, "at most {MAX_PIECES} pieces");
    for (slot, &piece) in PIECES.iter().zip(pieces) {
        slot.store(piece, Ordering::Relaxed);
    }
    PIECE_COUNT.store(pieces.len(), Ordering::Relaxed);
    OFFSETS.store(
        if any_offset { SECRET_OCTETS } else { 1 },
        Ordering::Relaxed,
    );
}

fn is_piece(word: u64) -> bool {
    let mut found = false;
    for piece in PIECES.iter().take(PIECE_COUNT.load(Ordering::Relaxed)) {
        found |= piece.load(Ordering::Relaxed) == word;
    }
    found
}

const _: () = assert!(cfg!(target_endian = "little"));

fn pieces_at(first: u64, second: u64) -> usize {
    let mut found = usize::from(is_piece(first));
    let mut offset = 1;
    // Bound: the 7 offsets after the first.
    while offset < OFFSETS.load(Ordering::Relaxed) {
        found += usize::from(is_piece(
            (first >> (8 * offset)) | (second << (64 - 8 * offset)),
        ));
        offset += 1;
    }
    found
}

struct Reading;

#[global_allocator]
static ALLOCATOR: Reading = Reading;

#[expect(unsafe_code, reason = "a global allocator that reads what it frees")]
// SAFETY: every method passes its arguments to the system allocator, whose contract is the same.
unsafe impl GlobalAlloc for Reading {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller keeps `alloc`'s contract.
        black_box(unsafe { System.alloc_zeroed(layout) })
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let mut copies = 0;
        let mut at = 0;
        let step = SECRET_OCTETS / OFFSETS.load(Ordering::Relaxed);
        // Bound: `at` counts up to the block's size, a word or an octet at a time.
        while at + SECRET_OCTETS <= layout.size() {
            // SAFETY: `at + 8` octets lie inside the block, which `alloc` zeroed, so every octet
            // is initialized. The read takes any alignment.
            let word = unsafe { block.add(at).cast::<[u8; SECRET_OCTETS]>().read_volatile() };
            copies += usize::from(is_piece(u64::from_ne_bytes(word)));
            at += step;
        }
        FREED.fetch_add(copies, Ordering::Relaxed);
        // SAFETY: the caller keeps `dealloc`'s contract.
        unsafe { System.dealloc(block, layout) }
    }
}

#[inline(never)]
fn zero_stack() {
    let mut area = [0u64; STACK_WORDS];
    for word in &mut area {
        #[expect(unsafe_code, reason = "a store the compiler keeps")]
        // SAFETY: `word` is an exclusive reference to an initialized value.
        unsafe {
            core::ptr::write_volatile(word, 0);
        }
    }
    black_box(&area);
}

fn read_stack() -> usize {
    copy_stack();
    let mut copies = 0;
    let mut previous = 0;
    for word in &STACK {
        let word = word.load(Ordering::Relaxed);
        copies += pieces_at(previous, word);
        previous = word;
    }
    copies + pieces_at(previous, 0)
}

static STACK: [AtomicU64; STACK_WORDS] = [const { AtomicU64::new(0) }; STACK_WORDS];

#[inline(never)]
fn copy_stack() {
    let area = [const { core::mem::MaybeUninit::<u64>::uninit() }; STACK_WORDS];
    for (word, copy) in black_box(&area).iter().zip(&STACK) {
        #[expect(unsafe_code, reason = "reading what an earlier frame left")]
        // SAFETY: the pointer is valid for a read. Rust gives the word no value, so this is
        // outside its contract. A volatile load still reads the memory in every build the checks
        // run, which the cases that clear nothing show.
        let word = unsafe { core::ptr::read_volatile(word.as_ptr()) };
        copy.store(word, Ordering::Relaxed);
    }
}

trait Clear {
    const NAME: &str;
    type Words: Deref<Target = [u64; 4]> + From<[u64; 4]>;
    type Octets: Deref<Target = Vec<u8>> + From<Vec<u8>>;
    fn array<T: Plain, const N: usize>(items: &mut [T; N]);
    fn vector(octets: &mut Vec<u8>);
    fn bulk(octets: &mut Vec<u8>);
    fn string(text: &mut String);
    fn frames();
}

struct Wiped;

impl Clear for Wiped {
    const NAME: &str = "wiped";
    type Words = Secret<[u64; 4]>;
    type Octets = Secret<Vec<u8>>;
    fn array<T: Plain, const N: usize>(items: &mut [T; N]) {
        items.wipe();
    }
    fn vector(octets: &mut Vec<u8>) {
        octets.wipe();
    }
    fn bulk(octets: &mut Vec<u8>) {
        ct_wipe::wipe_vec(octets);
    }
    fn string(text: &mut String) {
        text.wipe();
    }
    fn frames() {
        ct_wipe::wipe_stack::<CALLEE_FRAME_OCTETS>();
    }
}

struct Filled;

struct FillOnDrop<T: AsMut<[U]>, U: Plain>(T, core::marker::PhantomData<U>);

impl<T: AsMut<[U]>, U: Plain> Drop for FillOnDrop<T, U> {
    fn drop(&mut self) {
        self.0.as_mut().fill(U::default());
    }
}

impl<T: AsMut<[U]>, U: Plain> From<T> for FillOnDrop<T, U> {
    fn from(value: T) -> Self {
        Self(value, core::marker::PhantomData)
    }
}

impl<T: AsMut<[U]>, U: Plain> Deref for FillOnDrop<T, U> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl Clear for Filled {
    const NAME: &str = "filled";
    type Words = FillOnDrop<[u64; 4], u64>;
    type Octets = FillOnDrop<Vec<u8>, u8>;
    fn array<T: Plain, const N: usize>(items: &mut [T; N]) {
        items.fill(T::default());
    }
    fn vector(octets: &mut Vec<u8>) {
        octets.fill(0);
    }
    fn bulk(octets: &mut Vec<u8>) {
        octets.fill(0);
    }
    fn string(text: &mut String) {
        let mut octets = core::mem::take(text).into_bytes();
        octets.fill(0);
    }
    #[inline(never)]
    fn frames() {
        let mut frames = [0u8; CALLEE_FRAME_OCTETS];
        frames.fill(0);
    }
}

struct Kept;

struct Owner<T>(T);

impl<T> From<T> for Owner<T> {
    fn from(value: T) -> Self {
        Self(value)
    }
}

impl<T> Deref for Owner<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl Clear for Kept {
    const NAME: &str = "kept";
    type Words = Owner<[u64; 4]>;
    type Octets = Owner<Vec<u8>>;
    fn array<T: Plain, const N: usize>(_: &mut [T; N]) {}
    fn vector(_: &mut Vec<u8>) {}
    fn bulk(_: &mut Vec<u8>) {}
    fn string(_: &mut String) {}
    fn frames() {}
}

fn mix(words: &[u64]) -> u64 {
    black_box(words)
        .iter()
        .fold(0, |sum, &word| sum.rotate_left(7) ^ word.wrapping_mul(3))
}

fn mix_octets(octets: &[u8]) -> u64 {
    black_box(octets)
        .iter()
        .fold(0, |sum, &octet| sum.rotate_left(5) ^ u64::from(octet))
}

#[inline(never)]
fn long_array<C: Clear>(key: &[u64; 8]) -> u64 {
    let mut state = *key;
    let sum = mix(&state);
    C::array(&mut state);
    sum
}

#[inline(never)]
fn short_array<C: Clear>(key: &[u64; 8]) -> u64 {
    let mut state = [key[0], key[1], key[2], key[3]];
    let sum = mix(&state);
    C::array(&mut state);
    sum
}

#[inline(never)]
fn octet_array<C: Clear>(key: &[u64; 8]) -> u64 {
    let mut octets = [0u8; 72];
    for (chunk, word) in octets
        .as_chunks_mut::<SECRET_OCTETS>()
        .0
        .iter_mut()
        .zip(key)
    {
        *chunk = word.to_ne_bytes();
    }
    let sum = mix_octets(&octets);
    C::array(&mut octets);
    sum
}

#[inline(never)]
fn owned_array<C: Clear>(key: &[u64; 8]) -> u64 {
    let owner = C::Words::from([key[0], key[1], key[2], key[3]]);
    mix(&*owner)
}

#[expect(clippy::disallowed_methods, reason = "at most twice `BUFFER_OCTETS`")]
fn octets(key: &[u64; 8], capacity: usize) -> Vec<u8> {
    let mut octets = Vec::with_capacity(capacity);
    let key = black_box(key);
    while octets.len() < BUFFER_OCTETS {
        octets.extend_from_slice(&key[0].to_ne_bytes());
    }
    octets
}

#[inline(never)]
fn vector<C: Clear>(key: &[u64; 8]) -> u64 {
    let mut buffer = octets(key, BUFFER_OCTETS);
    let sum = mix_octets(&buffer);
    C::vector(&mut buffer);
    sum
}

#[inline(never)]
fn spare_capacity<C: Clear>(key: &[u64; 8]) -> u64 {
    let mut buffer = octets(key, 2 * BUFFER_OCTETS);
    let sum = mix_octets(&buffer);
    buffer.truncate(1);
    C::vector(&mut buffer);
    sum
}

#[inline(never)]
fn bulk_spare_capacity<C: Clear>(key: &[u64; 8]) -> u64 {
    let mut buffer = octets(key, 2 * BUFFER_OCTETS);
    let sum = mix_octets(&buffer);
    buffer.truncate(1);
    C::bulk(&mut buffer);
    sum
}

#[inline(never)]
fn string<C: Clear>(key: &[u64; 8]) -> u64 {
    let mut text = String::from_utf8(octets(key, BUFFER_OCTETS)).expect("the secret is ASCII");
    let sum = mix_octets(text.as_bytes());
    C::string(&mut text);
    sum
}

#[inline(never)]
fn owned_vector<C: Clear>(key: &[u64; 8]) -> u64 {
    let owner = C::Octets::from(octets(key, BUFFER_OCTETS));
    mix_octets(&owner)
}

static RUNS: [[AtomicU64; STACK_WORDS]; 3] =
    [const { [const { AtomicU64::new(0) }; STACK_WORDS] }; 3];
const NOISY_WORDS: usize = 8;

#[inline(never)]
fn run_on(case: fn(&[u64; 8]) -> u64, word: u64, run: &[AtomicU64; STACK_WORDS]) {
    let key = black_box([word; 8]);
    zero_stack();
    black_box(case(&key));
    copy_stack();
    for (to, from) in run.iter().zip(&STACK) {
        to.store(from.load(Ordering::Relaxed), Ordering::Relaxed);
    }
}

fn differing(case: fn(&[u64; 8]) -> u64) -> Option<usize> {
    let [first, again, other] = &RUNS;
    run_on(case, OTHER_SECRET, other);
    run_on(case, SECRET, first);
    run_on(case, SECRET, again);
    run_on(case, OTHER_SECRET, other);
    let words = first
        .iter()
        .zip(again)
        .zip(other)
        .map(|((first, again), other)| {
            let first = first.load(Ordering::Relaxed);
            (
                first != again.load(Ordering::Relaxed),
                first ^ other.load(Ordering::Relaxed),
            )
        });
    let noisy = words.clone().filter(|&(noisy, _)| noisy).count();
    if noisy > NOISY_WORDS {
        return None;
    }
    let changed = |changed: u64| {
        changed
            .to_ne_bytes()
            .iter()
            .filter(|&&octet| octet != 0)
            .count()
    };
    Some(
        words
            .filter(|&(noisy, _)| !noisy)
            .map(|(_, differs)| changed(differs))
            .sum(),
    )
}

#[inline(never)]
fn callee(key: &[u64; 8]) -> u64 {
    let state = *key;
    mix(&state)
}

#[inline(never)]
fn callee_frame<C: Clear>(key: &[u64; 8]) -> u64 {
    let sum = callee(key);
    C::frames();
    sum
}

fn residue(case: fn(&[u64; 8]) -> u64) -> usize {
    let (stack, freed) = residue_by_place(case);
    stack + freed
}

fn residue_by_place(case: fn(&[u64; 8]) -> u64) -> (usize, usize) {
    let key = black_box([SECRET; 8]);
    FREED.store(0, Ordering::Relaxed);
    zero_stack();
    let sum = case(&key);
    let copies = read_stack();
    black_box(sum);
    (copies, FREED.load(Ordering::Relaxed))
}

type Case = (&'static str, [fn(&[u64; 8]) -> u64; 3]);

macro_rules! cases {
    ($($case:ident),* $(,)?) => {
        [$((stringify!($case), [$case::<Wiped>, $case::<Filled>, $case::<Kept>])),*]
    };
}

const CASES: [Case; 10] = cases![
    long_array,
    short_array,
    octet_array,
    owned_array,
    vector,
    spare_capacity,
    bulk_spare_capacity,
    string,
    owned_vector,
    callee_frame,
];

#[derive(Clone, Copy)]
struct Library {
    name: &'static str,
    place: Place,
    pieces: fn() -> Vec<u64>,
    wiped: fn(&[u64; 8]) -> u64,
    kept: Option<fn(&[u64; 8]) -> u64>,
    unreached: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    Heap,
    Stack,
    Frames,
}

fn pieces_of(secret: &[u8]) -> impl Iterator<Item = u64> + '_ {
    secret
        .as_chunks::<SECRET_OCTETS>()
        .0
        .iter()
        .map(|piece| u64::from_ne_bytes(*piece))
        .filter(|&piece| piece != 0)
}

fn key_octets<const N: usize>(key: &[u64; 8]) -> [u8; N] {
    let mut octets = [0; N];
    for (chunk, word) in octets
        .as_chunks_mut::<SECRET_OCTETS>()
        .0
        .iter_mut()
        .zip(key)
    {
        *chunk = word.to_ne_bytes();
    }
    octets
}

#[inline(never)]
fn put_key(key: &[u64; 8], octets: &mut [u8]) {
    for (chunk, word) in octets
        .as_chunks_mut::<SECRET_OCTETS>()
        .0
        .iter_mut()
        .zip(key)
    {
        *chunk = word.to_ne_bytes();
    }
}

fn libraries() -> usize {
    println!("copies of a library's secret state left: wiped, kept");
    let mut failures = 0;
    for library in aead::LIBRARIES
        .into_iter()
        .chain(sha2::LIBRARIES)
        .chain(keccak::LIBRARIES)
        .chain(blake::LIBRARIES)
        .chain(owners::LIBRARIES.iter().copied())
    {
        let pieces = (library.pieces)();
        let unreached = if library.place == Place::Frames {
            library.unreached
        } else {
            library.unreached * pieces.len()
        };
        look_for(&pieces, true);
        let read = |case| {
            let (stack, freed) = match library.place {
                Place::Frames => return differing(case),
                Place::Heap => (0, residue_by_place(case).1),
                Place::Stack => residue_by_place(case),
            };
            Some(stack + freed)
        };
        let wiped = read(library.wiped);
        let kept = library.kept.map(read);
        let verdict = match (wiped, kept) {
            (None, _) | (_, Some(None)) => {
                "FAIL: two runs on the same secret left different stacks"
            }
            (Some(wiped), _) if wiped > unreached => "FAIL: the library's wipes left its state",
            (_, Some(Some(0))) => "FAIL: the case that keeps the state left none",
            _ => "ok",
        };
        failures += usize::from(verdict != "ok");
        let count = |read: Option<usize>| read.map_or_else(|| "-".to_owned(), |n| n.to_string());
        let kept = kept.map_or_else(|| "-".to_owned(), count);
        let wiped = if unreached == 0 {
            count(wiped)
        } else {
            format!("{} of {unreached} allowed", count(wiped))
        };
        println!("{}: {wiped}, {kept}: {verdict}", library.name);
    }
    failures
}

fn main() -> ExitCode {
    look_for(&[SECRET], false);
    println!(
        "copies of the secret left: {}, {}, {}",
        Wiped::NAME,
        Filled::NAME,
        Kept::NAME
    );
    let mut failures = 0;
    let mut deleted = 0;
    for (name, variants) in CASES {
        let [wiped, filled, kept] = variants.map(residue);
        let verdict = if wiped != 0 {
            "FAIL: the wipe left the secret"
        } else if kept == 0 {
            "FAIL: the case that clears nothing left none"
        } else {
            "ok"
        };
        failures += usize::from(verdict != "ok");
        deleted += usize::from(filled != 0);
        println!("{name}: {wiped}, {filled}, {kept}: {verdict}");
    }
    println!("the optimizer deleted the plain fill of {deleted} cases");
    failures += libraries();
    if failures != 0 || deleted == 0 {
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
