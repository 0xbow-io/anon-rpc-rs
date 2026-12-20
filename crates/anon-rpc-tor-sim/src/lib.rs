#[cfg(feature = "arti")]
pub mod arti;
pub mod client;
pub mod compress;
pub mod dirauth;
pub mod identity;
pub mod keys;
#[cfg(feature = "arti-bench")]
pub mod levers;
pub mod onion;
pub mod relay;
pub mod relay_crypt;
pub mod server;
pub mod tls;
pub mod verdict;
pub mod world;

pub trait Draw {
    fn draw(&mut self, bound: u64) -> u64;
}

impl Draw for anon_rpc_tor::rng::Drbg {
    fn draw(&mut self, bound: u64) -> u64 {
        self.below(bound)
            .expect("a seeded plan draws in under RETRIES_MAX tries")
    }
}
