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
        pad: Block,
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

    pub fn restart(&mut self, iv: &[u8; 16]) {
        self.counter = u128::from_be_bytes(*iv);
        match &mut self.engine {
            #[cfg(target_arch = "aarch64")]
            Engine::Armv8 { pad, used, .. } => {
                pad.wipe();
                *used = 0;
            }
            #[cfg(target_arch = "x86_64")]
            Engine::AesNi { batch, .. } => batch.spend(),
            #[cfg(any(
                feature = "kat",
                not(all(
                    any(target_arch = "aarch64", target_arch = "x86_64"),
                    target_feature = "aes"
                ))
            ))]
            Engine::Portable { batch, .. } => batch.spend(),
        }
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
            Engine::Armv8 { keys, pad, used } => {
                apply_armv8(keys, ROUND_KEYS - 1, pad, used, &mut self.counter, data);
            }
            #[cfg(target_arch = "x86_64")]
            Engine::AesNi { keys, batch } => {
                batch.apply(&mut self.counter, data, &AesNi::<ROUND_KEYS>(keys));
            }
            #[cfg(any(
                feature = "kat",
                not(all(
                    any(target_arch = "aarch64", target_arch = "x86_64"),
                    target_feature = "aes"
                ))
            ))]
            Engine::Portable { sliced, batch } => batch.apply(&mut self.counter, data, &*sliced),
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
            pad: [0; BLOCK_BYTES],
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
    #[expect(
        clippy::indexing_slicing,
        reason = "the loop checks its index against both lengths"
    )]
    fn portable(key: &[u8]) -> Self {
        assert!(Self::key_len_is_valid(key));
        let mut all = aes::sliced_schedule(key, ROUND_KEYS - 1);
        let mut sliced = [[0u64; 8]; ROUND_KEYS];
        let mut i = 0;
        // Bound: `ROUND_KEYS` round keys.
        while i < ROUND_KEYS && i < all.len() {
            sliced[i] = all[i];
            i += 1;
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
    pad: &mut Block,
    used: &mut u8,
    counter: &mut u128,
    data: &mut [u8],
) {
    let rest = xor_buffered(pad, used, data);
    if rest.len() == BLOCK_BYTES {
        armv8_one(keys, rounds, *counter, rest);
        *counter = counter.wrapping_add(1);
        return;
    }
    if rest.len() <= FOUR_BYTES && rest.len().is_multiple_of(BLOCK_BYTES) && !rest.is_empty() {
        let blocks = (rest.len() / BLOCK_BYTES) as u128;
        if *counter % LOW_WORD_BLOCKS + blocks <= LOW_WORD_BLOCKS {
            aes::armv8::ctr_xor(keys, rounds, &counter.to_be_bytes(), rest);
            *counter = counter.wrapping_add(blocks);
            return;
        }
    }
    let blocks = rest.len().div_ceil(BLOCK_BYTES) as u128;
    if rest.len() > BLOCK_BYTES && *counter % LOW_WORD_BLOCKS + blocks <= LOW_WORD_BLOCKS {
        let mut next = aes::armv8::ctr_run(keys, rounds, &counter.to_be_bytes(), rest);
        let tail_len = rest.len() % BLOCK_BYTES;
        if tail_len != 0 {
            *pad = next;
            let left = u8::try_from(tail_len);
            assert!(left.is_ok());
            *used = left.unwrap_or_default();
        }
        next.wipe();
        *counter = counter.wrapping_add(blocks);
        return;
    }
    let short = rest.len() > BLOCK_BYTES && rest.len() < FOUR_BYTES;
    if short && !rest.len().is_multiple_of(BLOCK_BYTES) {
        armv8_four(keys, rounds, pad, used, counter, rest);
        return;
    }
    let tail_len = rest.len() % BLOCK_BYTES;
    let (whole, tail) = rest.split_at_mut(rest.len() - tail_len);
    armv8_whole(keys, rounds, counter, whole);
    if !tail.is_empty() {
        armv8_tail(keys, rounds, pad, used, counter, tail);
    }
}

#[cfg(target_arch = "aarch64")]
fn xor_buffered<'a>(pad: &Block, used: &mut u8, data: &'a mut [u8]) -> &'a mut [u8] {
    let pending = usize::from(*used);
    assert!(pending < BLOCK_BYTES);
    if pending == 0 {
        return data;
    }
    let head_len = (BLOCK_BYTES - pending).min(data.len());
    let (head, rest) = data.split_at_mut(head_len);
    xor(head, pad.get(pending..).unwrap_or_default());
    let next = u8::try_from((pending + head_len) % BLOCK_BYTES);
    assert!(next.is_ok());
    *used = next.unwrap_or_default();
    assert!(*used == 0 || rest.is_empty());
    rest
}

#[cfg(target_arch = "aarch64")]
fn armv8_one(keys: &[Block; aes::MAX_ROUND_KEYS], rounds: usize, counter: u128, block: &mut [u8]) {
    assert_eq!(block.len(), BLOCK_BYTES);
    let mut pad = aes::armv8::encrypt_one(keys, rounds, &counter.to_be_bytes());
    xor(block, &pad);
    pad.wipe();
}

#[cfg(target_arch = "aarch64")]
fn armv8_whole(
    keys: &[Block; aes::MAX_ROUND_KEYS],
    rounds: usize,
    counter: &mut u128,
    whole: &mut [u8],
) {
    assert!(whole.len().is_multiple_of(BLOCK_BYTES));
    let mut whole = whole;
    // Bound: each turn consumes the blocks up to the next wrap of the counter's low 32 bits,
    // at least one block, and a slice holds fewer than 2^60 blocks.
    while !whole.is_empty() {
        let low = *counter % LOW_WORD_BLOCKS;
        let blocks = (whole.len() / BLOCK_BYTES) as u128;
        let run = blocks.min(LOW_WORD_BLOCKS - low);
        let run_len = usize::try_from(run)
            .unwrap_or(usize::MAX)
            .saturating_mul(BLOCK_BYTES);
        let (now, later) = whole.split_at_mut(run_len.min(whole.len()));
        if now.len() > 2 * FOUR_BYTES {
            let (first, others) = now.split_at_mut(BLOCK_BYTES);
            let mut pad = aes::armv8::gctr(keys, rounds, &counter.to_be_bytes(), others);
            xor(first, &pad);
            pad.wipe();
        } else if now.len() == BLOCK_BYTES {
            armv8_one(keys, rounds, *counter, now);
        } else if now.len() <= FOUR_BYTES {
            aes::armv8::ctr_xor(keys, rounds, &counter.to_be_bytes(), now);
        } else {
            let (four, others) = now.split_at_mut(FOUR_BYTES);
            aes::armv8::ctr_xor(keys, rounds, &counter.to_be_bytes(), four);
            let next = counter.wrapping_add(4);
            if others.len() == BLOCK_BYTES {
                armv8_one(keys, rounds, next, others);
            } else {
                aes::armv8::ctr_xor(keys, rounds, &next.to_be_bytes(), others);
            }
        }
        *counter = counter.wrapping_add(run);
        whole = later;
    }
}

#[cfg(target_arch = "aarch64")]
const FOUR_BYTES: usize = 4 * BLOCK_BYTES;

#[cfg(target_arch = "aarch64")]
fn armv8_four(
    keys: &[Block; aes::MAX_ROUND_KEYS],
    rounds: usize,
    pad: &mut Block,
    used: &mut u8,
    counter: &mut u128,
    rest: &mut [u8],
) {
    assert_eq!(*used, 0);
    assert_ne!(rest.len(), 0);
    assert!(rest.len() <= FOUR_BYTES);
    let start = *counter;
    let mut blocks: [Block; 4] =
        core::array::from_fn(|i| start.wrapping_add(i as u128).to_be_bytes());
    aes::armv8::encrypt4(keys, rounds, &mut blocks);
    xor(rest, blocks.as_flattened());
    let taken = rest.len().div_ceil(BLOCK_BYTES);
    let tail_len = rest.len() % BLOCK_BYTES;
    if tail_len != 0 {
        if let Some(last) = blocks.get(taken - 1) {
            *pad = *last;
        }
        let next = u8::try_from(tail_len);
        assert!(next.is_ok());
        *used = next.unwrap_or_default();
    }
    blocks.wipe();
    *counter = counter.wrapping_add(taken as u128);
}

#[cfg(target_arch = "aarch64")]
fn armv8_tail(
    keys: &[Block; aes::MAX_ROUND_KEYS],
    rounds: usize,
    pad: &mut Block,
    used: &mut u8,
    counter: &mut u128,
    tail: &mut [u8],
) {
    assert_eq!(*used, 0);
    assert_ne!(tail.len(), 0);
    assert!(tail.len() < BLOCK_BYTES);
    let mut next = aes::armv8::encrypt_one(keys, rounds, &counter.to_be_bytes());
    *pad = next;
    next.wipe();
    xor(tail, pad);
    *counter = counter.wrapping_add(1);
    let left = u8::try_from(tail.len());
    assert!(left.is_ok());
    *used = left.unwrap_or_default();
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

    fn spend(&mut self) {
        self.keystream.wipe();
        self.used = Self::SPENT;
    }

    fn apply(&mut self, counter: &mut u128, data: &mut [u8], cipher: &impl Encrypt4) {
        let data = self.xor_cached(data);
        let whole_len = data.len() - data.len() % BATCH_BYTES;
        let (whole, tail) = data.split_at_mut(whole_len);
        for chunk in whole.as_chunks_mut::<BATCH_BYTES>().0 {
            let mut blocks = next_blocks(counter);
            cipher.encrypt4(&mut blocks);
            xor(chunk, blocks.as_flattened());
            blocks.wipe();
        }
        if !tail.is_empty() {
            let mut blocks = next_blocks(counter);
            cipher.encrypt4(&mut blocks);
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
trait Encrypt4 {
    fn encrypt4(&self, blocks: &mut [Block; 4]);
}

#[cfg(target_arch = "x86_64")]
struct AesNi<'a, const ROUND_KEYS: usize>(&'a [Block; aes::MAX_ROUND_KEYS]);

#[cfg(target_arch = "x86_64")]
impl<const ROUND_KEYS: usize> Encrypt4 for AesNi<'_, ROUND_KEYS> {
    fn encrypt4(&self, blocks: &mut [Block; 4]) {
        aes::x86::encrypt4(self.0, ROUND_KEYS - 1, blocks);
    }
}

#[cfg(any(
    feature = "kat",
    not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        target_feature = "aes"
    ))
))]
impl<const ROUND_KEYS: usize> Encrypt4 for [Slices; ROUND_KEYS] {
    fn encrypt4(&self, blocks: &mut [Block; 4]) {
        encrypt_sliced(self, blocks);
    }
}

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
    let (words, rest) = data.as_chunks_mut::<8>();
    xor_words(words, keystream.as_chunks::<8>().0);
    xor_octets(rest, keystream.get(8 * words.len()..).unwrap_or_default());
}

#[expect(
    clippy::indexing_slicing,
    reason = "the loop checks its index against both lengths"
)]
fn xor_words(words: &mut [[u8; 8]], keys: &[[u8; 8]]) {
    let mut i = 0;
    // Bound: one word per turn, at most `words.len()` turns.
    while i < words.len() && i < keys.len() {
        words[i] = (u64::from_ne_bytes(words[i]) ^ u64::from_ne_bytes(keys[i])).to_ne_bytes();
        i += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "the loop checks its index against both lengths"
)]
fn xor_octets(octets: &mut [u8], keys: &[u8]) {
    let mut i = 0;
    // Bound: one octet per turn, at most `octets.len()` turns.
    while i < octets.len() && i < keys.len() {
        octets[i] ^= keys[i];
        i += 1;
    }
}

impl<const ROUND_KEYS: usize> Drop for Ctr<ROUND_KEYS> {
    fn drop(&mut self) {
        match &mut self.engine {
            #[cfg(target_arch = "aarch64")]
            Engine::Armv8 { keys, pad, .. } => {
                keys.wipe();
                pad.wipe();
            }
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
