use core::hint::black_box;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::alloc::{GlobalAlloc, Layout, System};
use std::process::ExitCode;

use ecc_bn254::curve::Xyzz;
use ecc_bn254::msm::reduce::{self, BucketSlots, BucketTable, EMPTY, Lanes};
use ecc_bn254::{Fq, Limbs};

const WORD_OCTETS: usize = size_of::<u64>();
const BUCKETS: usize = 64;

static MARK: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static FREED: AtomicUsize = AtomicUsize::new(0);

struct Reading;

#[global_allocator]
static ALLOCATOR: Reading = Reading;

#[expect(unsafe_code, reason = "a global allocator that reads what it frees")]
// SAFETY: every method passes its arguments to the system allocator, whose contract is the same.
unsafe impl GlobalAlloc for Reading {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller keeps `alloc`'s contract.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let mark = MARK.each_ref().map(|word| word.load(Ordering::Relaxed));
        let mut found = 0;
        let mut at = 0;
        // Bound: `at` counts up to the block's size, a word at a time.
        while at + WORD_OCTETS <= layout.size() {
            // SAFETY: `at + 8` octets lie inside the block, which `alloc` zeroed, so every octet
            // is initialized. The read takes any alignment.
            let word = unsafe { block.add(at).cast::<[u8; WORD_OCTETS]>().read_volatile() };
            let word = u64::from_ne_bytes(word);
            found += usize::from(word != 0 && mark.contains(&word));
            at += WORD_OCTETS;
        }
        FREED.fetch_add(found, Ordering::Relaxed);
        // SAFETY: the caller keeps `dealloc`'s contract.
        unsafe { System.dealloc(block, layout) }
    }
}

struct Table {
    slots: Vec<(u8, Fq, Fq)>,
    sides: Vec<(u32, Xyzz<Fq>)>,
}

impl BucketSlots<Fq> for Table {
    fn slot(&self, index: usize) -> Option<(u8, Fq, Fq)> {
        self.slots.get(index).copied()
    }
}

impl BucketTable<Fq> for Table {
    fn set_slot(&mut self, index: usize, state: u8, x: Fq, y: Fq) -> bool {
        self.slots
            .get_mut(index)
            .map(|slot| *slot = (state, x, y))
            .is_some()
    }

    fn side_sum(&self, index: usize) -> Xyzz<Fq> {
        self.sides
            .iter()
            .find(|(bucket, _)| *bucket as usize == index)
            .map_or(Xyzz::IDENTITY, |(_, sum)| *sum)
    }

    fn side_sum_count(&self) -> usize {
        self.sides.len()
    }

    fn side_sum_at(&self, index: usize) -> Option<(u32, Xyzz<Fq>)> {
        self.sides.get(index).copied()
    }

    fn clear_side_sums(&mut self) {
        self.sides.clear();
    }
}

fn element(limbs: Limbs) -> Fq {
    Fq::from_integer(&limbs).expect("below q")
}

fn freed_during(case: impl FnOnce()) -> usize {
    FREED.store(0, Ordering::Relaxed);
    case();
    FREED.load(Ordering::Relaxed)
}

fn main() -> ExitCode {
    let zz = element([
        0x4f68_2d7b_5a31_3943,
        0x1d2c_3b4a_5968_7786,
        0x0123_4567_89ab_cdef,
        0x0fed_cba9_8765_4321,
    ]);
    let bytes = zz.to_montgomery_bytes();
    for (word, octets) in MARK.iter().zip(bytes.as_chunks::<WORD_OCTETS>().0) {
        word.store(u64::from_le_bytes(*octets), Ordering::Relaxed);
    }
    let sum = Xyzz {
        x: Fq::ONE,
        y: element([2, 0, 0, 0]),
        zz,
        zzz: zz.mul(&element([3, 0, 0, 0])),
    };
    let bucket = 17;
    let control = freed_during(|| {
        let folds: Vec<(u32, Xyzz<Fq>)> = vec![(bucket, sum)];
        drop(black_box(folds));
    });
    let mut table = Table {
        slots: vec![(EMPTY, Fq::ZERO, Fq::ZERO); BUCKETS],
        sides: vec![(bucket, sum)],
    };
    let wiped = freed_during(|| {
        let mut lanes = Lanes::<Fq>::default();
        reduce::fold_side_sums(&mut table, &mut lanes, BUCKETS).expect("the fold runs");
        drop(black_box(lanes));
    });
    println!("unwiped folds: {control} words of the side sum; dropped Lanes: {wiped}");
    assert!(
        control > 0,
        "the reads find the side sum in folds freed without a wipe"
    );
    assert_eq!(
        wiped, 0,
        "dropping Lanes leaves no word of a folded side sum"
    );
    drop(table);
    ExitCode::SUCCESS
}
