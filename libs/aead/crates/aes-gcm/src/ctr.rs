use ct_wipe::Wipe;

#[cfg(any(
    feature = "kat",
    not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        target_feature = "aes"
    ))
))]
use crate::aes::bitsliced::{self, Slices};
use crate::aes::{self, Block};

pub const AES128_ROUND_KEYS: usize = 11;
pub const AES256_ROUND_KEYS: usize = 15;
const BLOCK_BYTES: usize = 16;
#[cfg(any(
    target_arch = "x86_64",
    feature = "kat",
    not(all(target_arch = "aarch64", target_feature = "aes"))
))]
const BATCH_BYTES: usize = 4 * BLOCK_BYTES;
#[cfg(target_arch = "aarch64")]
const LOW_WORD_BLOCKS: u128 = 1 << 32;

const _: () = assert!(AES128_ROUND_KEYS < AES256_ROUND_KEYS);
const _: () = assert!(AES256_ROUND_KEYS == aes::MAX_ROUND_KEYS);

pub type Aes128Ctr = Ctr<AES128_ROUND_KEYS>;
pub type Aes256Ctr = Ctr<AES256_ROUND_KEYS>;

pub struct Ctr<const ROUND_KEYS: usize> {
    engine: Engine<ROUND_KEYS>,
    counter: u128,
}

#[cfg_attr(
    all(
        target_arch = "x86_64",
        any(feature = "kat", not(target_feature = "aes"))
    ),
    expect(
        clippy::large_enum_variant,
        reason = "a box needs `alloc`, which counter mode doesn't"
    )
)]
enum Engine<const ROUND_KEYS: usize> {
    #[cfg(target_arch = "aarch64")]
    Armv8 {
        keys: [Block; aes::MAX_ROUND_KEYS],
        used: u8,
    },
    #[cfg(target_arch = "x86_64")]
    AesNi {
        keys: [Block; aes::MAX_ROUND_KEYS],
        batch: Batch,
    },
    #[cfg(any(
        feature = "kat",
        not(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            target_feature = "aes"
        ))
    ))]
    Portable {
        sliced: [Slices; ROUND_KEYS],
        batch: Batch,
    },
}

impl Ctr<AES128_ROUND_KEYS> {
    pub fn new(key: &[u8; 16], iv: &[u8; 16]) -> Self {
        Self::keyed(Engine::detect(key), iv)
    }
}

impl Ctr<AES256_ROUND_KEYS> {
    pub fn new(key: &[u8; 32], iv: &[u8; 16]) -> Self {
        Self::keyed(Engine::detect(key), iv)
    }
}

impl<const ROUND_KEYS: usize> Ctr<ROUND_KEYS> {
    fn keyed(engine: Engine<ROUND_KEYS>, iv: &[u8; 16]) -> Self {
        const {
            assert!(ROUND_KEYS == AES128_ROUND_KEYS || ROUND_KEYS == AES256_ROUND_KEYS);
        }
        Self {
            engine,
            counter: u128::from_be_bytes(*iv),
        }
    }

    #[cfg(feature = "kat")]
    #[doc(hidden)]
    pub fn portable(key: &[u8], iv: &[u8; 16]) -> Self {
        Self::keyed(Engine::portable(key), iv)
    }

    pub fn accelerated(&self) -> bool {
        match self.engine {
            #[cfg(target_arch = "aarch64")]
            Engine::Armv8 { .. } => true,
            #[cfg(target_arch = "x86_64")]
            Engine::AesNi { .. } => true,
            #[cfg(any(
                feature = "kat",
                not(all(
                    any(target_arch = "aarch64", target_arch = "x86_64"),
                    target_feature = "aes"
                ))
            ))]
            Engine::Portable { .. } => false,
        }
    }

    pub fn apply(&mut self, data: &mut [u8]) {
        match &mut self.engine {
            #[cfg(target_arch = "aarch64")]
            Engine::Armv8 { keys, used } => {
                apply_armv8(keys, ROUND_KEYS - 1, used, &mut self.counter, data);
            }
            #[cfg(target_arch = "x86_64")]
            Engine::AesNi { keys, batch } => batch.apply(&mut self.counter, data, |blocks| {
                aes::x86::encrypt4(keys, ROUND_KEYS - 1, blocks);
            }),
            #[cfg(any(
                feature = "kat",
                not(all(
                    any(target_arch = "aarch64", target_arch = "x86_64"),
                    target_feature = "aes"
                ))
            ))]
            Engine::Portable { sliced, batch } => {
                batch.apply(&mut self.counter, data, |blocks| {
                    encrypt_sliced(sliced, blocks);
                });
            }
        }
    }
}

impl<const ROUND_KEYS: usize> Engine<ROUND_KEYS> {
    fn key_len_is_valid(key: &[u8]) -> bool {
        (ROUND_KEYS == AES128_ROUND_KEYS && key.len() == 16)
            || (ROUND_KEYS == AES256_ROUND_KEYS && key.len() == 32)
    }

    #[cfg(all(target_arch = "aarch64", target_feature = "aes", not(feature = "kat")))]
    fn detect(key: &[u8]) -> Self {
        Self::armv8(key)
    }

    #[cfg(all(target_arch = "x86_64", target_feature = "aes", not(feature = "kat")))]
    fn detect(key: &[u8]) -> Self {
        Self::aes_ni(key)
    }

    #[cfg(any(
        feature = "kat",
        not(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            target_feature = "aes"
        ))
    ))]
    fn detect(key: &[u8]) -> Self {
        match aes::Backend::detect() {
            #[cfg(target_arch = "aarch64")]
            aes::Backend::Armv8 => Self::armv8(key),
            #[cfg(target_arch = "x86_64")]
            aes::Backend::AesNi => Self::aes_ni(key),
            aes::Backend::Portable => Self::portable(key),
        }
    }

    #[cfg(target_arch = "aarch64")]
    fn armv8(key: &[u8]) -> Self {
        assert!(Self::key_len_is_valid(key));
        Self::Armv8 {
            keys: aes::armv8::expand(key),
            used: 0,
        }
    }

    #[cfg(target_arch = "x86_64")]
    fn aes_ni(key: &[u8]) -> Self {
        assert!(Self::key_len_is_valid(key));
        let mut words = aes::key_expansion(key);
        let keys = aes::round_keys(&words);
        words.wipe();
        Self::AesNi {
            keys,
            batch: Batch::empty(),
        }
    }

    #[cfg(any(
        feature = "kat",
        not(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            target_feature = "aes"
        ))
    ))]
    fn portable(key: &[u8]) -> Self {
        assert!(Self::key_len_is_valid(key));
        let mut all = aes::sliced_schedule(key, ROUND_KEYS - 1);
        let mut sliced = [[0u64; 8]; ROUND_KEYS];
        for (slot, key) in sliced.iter_mut().zip(&all) {
            *slot = *key;
        }
        all.wipe();
        Self::Portable {
            sliced,
            batch: Batch::empty(),
        }
    }
}

#[cfg(target_arch = "aarch64")]
fn apply_armv8(
    keys: &[Block; aes::MAX_ROUND_KEYS],
    rounds: usize,
    used: &mut u8,
    counter: &mut u128,
    data: &mut [u8],
) {
    let pending = usize::from(*used);
    assert!(pending < BLOCK_BYTES);
    let start = *counter;
    let head_len = if pending == 0 {
        0
    } else {
        (BLOCK_BYTES - pending).min(data.len())
    };
    let (head, rest) = data.split_at_mut(head_len);
    let rest_len = rest.len();
    let mut head_pad = None;
    let mut rest = rest;
    // Bound: each turn consumes the blocks up to the next wrap of the counter's low 32 bits,
    // at least one block, and a slice holds fewer than 2^60 blocks.
    while !rest.is_empty() {
        let low = *counter % LOW_WORD_BLOCKS;
        let blocks = rest.len().div_ceil(BLOCK_BYTES) as u128;
        let run = blocks.min(LOW_WORD_BLOCKS - low);
        let run_len = usize::try_from(run)
            .unwrap_or(usize::MAX)
            .saturating_mul(BLOCK_BYTES);
        let (now, later) = rest.split_at_mut(run_len.min(rest.len()));
        let j0 = (*counter - low) | (low.wrapping_sub(1) % LOW_WORD_BLOCKS);
        let mut pad = aes::armv8::gctr(keys, rounds, &j0.to_be_bytes(), now);
        if *counter == start && low != 0 {
            head_pad = Some(pad);
        }
        pad.wipe();
        *counter = counter.wrapping_add(run);
        rest = later;
    }
    if !head.is_empty() {
        let mut pad = head_pad.unwrap_or_else(|| {
            aes::armv8::gctr(keys, rounds, &start.wrapping_sub(1).to_be_bytes(), &mut [])
        });
        xor(head, pad.get(pending..).unwrap_or_default());
        pad.wipe();
    }
    head_pad.wipe();
    let next = if rest_len == 0 {
        (pending + head_len) % BLOCK_BYTES
    } else {
        rest_len % BLOCK_BYTES
    };
    let next = u8::try_from(next);
    assert!(next.is_ok());
    *used = next.unwrap_or_default();
}

#[cfg(any(
    target_arch = "x86_64",
    feature = "kat",
    not(all(target_arch = "aarch64", target_feature = "aes"))
))]
struct Batch {
    keystream: [u8; BATCH_BYTES],
    used: u8,
}

#[cfg(any(
    target_arch = "x86_64",
    feature = "kat",
    not(all(target_arch = "aarch64", target_feature = "aes"))
))]
impl Batch {
    const SPENT: u8 = 64;

    fn empty() -> Self {
        Self {
            keystream: [0; BATCH_BYTES],
            used: Self::SPENT,
        }
    }

    fn apply(&mut self, counter: &mut u128, data: &mut [u8], encrypt4: impl Fn(&mut [Block; 4])) {
        let data = self.xor_cached(data);
        let whole_len = data.len() - data.len() % BATCH_BYTES;
        let (whole, tail) = data.split_at_mut(whole_len);
        for chunk in whole.as_chunks_mut::<BATCH_BYTES>().0 {
            let mut blocks = next_blocks(counter);
            encrypt4(&mut blocks);
            xor(chunk, blocks.as_flattened());
            blocks.wipe();
        }
        if !tail.is_empty() {
            let mut blocks = next_blocks(counter);
            encrypt4(&mut blocks);
            self.keystream.copy_from_slice(blocks.as_flattened());
            blocks.wipe();
            self.used = 0;
            let rest = self.xor_cached(tail);
            assert_eq!(rest.len(), 0);
        }
    }

    fn xor_cached<'a>(&mut self, data: &'a mut [u8]) -> &'a mut [u8] {
        assert!(self.used <= Self::SPENT);
        let cached = self
            .keystream
            .get(usize::from(self.used)..)
            .unwrap_or_default();
        let take = cached.len().min(data.len());
        let (head, rest) = data.split_at_mut(take);
        xor(head, cached);
        let used = u8::try_from(take);
        assert!(used.is_ok());
        self.used += used.unwrap_or_default();
        rest
    }
}

#[cfg(any(
    target_arch = "x86_64",
    feature = "kat",
    not(all(target_arch = "aarch64", target_feature = "aes"))
))]
const _: () = assert!(BATCH_BYTES == 64);

#[cfg(any(
    target_arch = "x86_64",
    feature = "kat",
    not(all(target_arch = "aarch64", target_feature = "aes"))
))]
fn next_blocks(counter: &mut u128) -> [Block; 4] {
    let mut blocks: [Block; 4] = [[0; 16]; 4];
    for block in &mut blocks {
        *block = counter.to_be_bytes();
        *counter = counter.wrapping_add(1);
    }
    blocks
}

#[cfg(any(
    feature = "kat",
    not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        target_feature = "aes"
    ))
))]
fn encrypt_sliced<const ROUND_KEYS: usize>(sliced: &[Slices; ROUND_KEYS], blocks: &mut [Block; 4]) {
    let mut keys = sliced.iter();
    let mut q = bitsliced::pack(blocks);
    if let Some(key) = keys.next() {
        bitsliced::add_round_key(&mut q, key);
    }
    let last = keys.next_back();
    for key in keys {
        bitsliced::sub_bytes(&mut q);
        bitsliced::shift_rows(&mut q);
        bitsliced::mix_columns(&mut q);
        bitsliced::add_round_key(&mut q, key);
    }
    bitsliced::sub_bytes(&mut q);
    bitsliced::shift_rows(&mut q);
    if let Some(key) = last {
        bitsliced::add_round_key(&mut q, key);
    }
    let mut out = bitsliced::unpack(&q);
    *blocks = out;
    out.wipe();
    q.wipe();
}

fn xor(data: &mut [u8], keystream: &[u8]) {
    assert!(data.len() <= keystream.len());
    for (byte, key) in data.iter_mut().zip(keystream) {
        *byte ^= key;
    }
}

impl<const ROUND_KEYS: usize> Drop for Ctr<ROUND_KEYS> {
    fn drop(&mut self) {
        match &mut self.engine {
            #[cfg(target_arch = "aarch64")]
            Engine::Armv8 { keys, .. } => keys.wipe(),
            #[cfg(target_arch = "x86_64")]
            Engine::AesNi { keys, batch } => {
                keys.wipe();
                batch.keystream.wipe();
            }
            #[cfg(any(
                feature = "kat",
                not(all(
                    any(target_arch = "aarch64", target_arch = "x86_64"),
                    target_feature = "aes"
                ))
            ))]
            Engine::Portable { sliced, batch } => {
                sliced.wipe();
                batch.keystream.wipe();
            }
        }
        self.counter = 0;
    }
}
