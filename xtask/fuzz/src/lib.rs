#[path = "../../src/rust/mod.rs"]
#[expect(
    dead_code,
    unused_imports,
    reason = "the oracle reads the parse, not every helper xtask's checks use"
)]
pub(crate) mod rust;
#[path = "../../src/audit/semver.rs"]
#[expect(
    dead_code,
    reason = "the oracle compares parsing, display and order only"
)]
pub(crate) mod semver_reader;
#[path = "../../src/toml.rs"]
#[expect(dead_code, reason = "the oracle compares values only")]
pub(crate) mod toml_reader;

mod ours;
mod rust_cmp;
mod semver_cmp;
mod theirs;
mod toml_cmp;

pub use rust_cmp::{Outcome, compare as compare_rust, mutate as mutate_rust};
pub use semver_cmp::check as check_semver;
pub use toml_cmp::{Verdict, compare as compare_toml};

pub struct Rng(pub u64);

impl Rng {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next_u64() % u64::try_from(n.max(1)).unwrap_or(1)).unwrap_or(0)
    }
}
