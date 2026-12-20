use tls_client_floor::{EntropyFn, Floor};

pub type Provider = Floor<EntropyFn>;

#[cfg(target_arch = "wasm32")]
fn host_fill(out: &mut [u8]) -> bool {
    wasm_abi::fill_random(out).is_ok()
}

#[cfg(target_arch = "wasm32")]
pub static HOST: Provider = Floor::new(host_fill as EntropyFn);

#[cfg(feature = "sim")]
pub const SIM_FILL_BYTE: u8 = 0x42;

#[cfg(feature = "sim")]
fn sim_fill(out: &mut [u8]) -> bool {
    out.fill(SIM_FILL_BYTE);
    true
}

#[cfg(feature = "sim")]
pub static SIM: Provider = Floor::new(sim_fill as EntropyFn);
