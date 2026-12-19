use super::{ScryptBlock, ScryptCost, ScryptError, ro_mix};

fn any_mix(input: &[ScryptBlock], output: &mut [ScryptBlock]) {
    let half = output.len() / 2;
    assert!(
        half >= 1 && input.len() == 2 * half && output.len() == 2 * half,
        "a lane is 2r blocks"
    );
    let mut i = 0;
    // Bound: the lane's 2r blocks.
    while i < output.len() {
        output[i] = kani::any();
        i += 1;
    }
}

fn any_mix_masked(input: &[ScryptBlock], mask: &[ScryptBlock], output: &mut [ScryptBlock]) {
    assert!(mask.len() == input.len(), "a lane is 2r blocks");
    any_mix(input, output);
}

const R_MAX: usize = 2;
const LOG_N_MAX: u32 = 3;

#[kani::proof]
fn scrypt_scratch_blocks_for_every_cost() {
    let cost = ScryptCost {
        log_n: kani::any(),
        r: kani::any(),
        p: kani::any(),
    };
    match cost.scratch_blocks() {
        Ok(blocks) => {
            assert!(cost.log_n >= 1 && cost.r >= 1 && cost.p >= 1);
            let rows = (1_usize << cost.log_n) + 1 + cost.p;
            assert_eq!(blocks, rows * 2 * cost.r);
            assert!(blocks.checked_mul(64).is_some());
            assert!(cost.p * 2 * cost.r * 64 <= u32::MAX as usize * 32);
        }
        Err(error) => assert_eq!(error, ScryptError::Cost),
    }
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(super::block_mix, any_mix)]
#[kani::stub(super::block_mix_masked, any_mix_masked)]
fn scrypt_ro_mix_in_bounds() {
    let r: usize = kani::any_where(|r| (1..=R_MAX).contains(r));
    let log_n: u32 = kani::any_where(|n| (1..=LOG_N_MAX).contains(n));
    let rounds = 1_usize << log_n;
    let width = 2 * r;
    let mut lane: [ScryptBlock; 2 * R_MAX] = kani::any();
    let mut table = [ScryptBlock::default(); (1 << LOG_N_MAX) * 2 * R_MAX];
    let mut next = [ScryptBlock::default(); 2 * R_MAX];
    ro_mix(
        &mut lane[..width],
        &mut table[..rounds * width],
        &mut next[..width],
        rounds,
    );
}
