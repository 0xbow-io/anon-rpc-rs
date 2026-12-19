use std::fmt::Write as _;

use xwing_mlkem::x25519::{BASE_POINT, x25519, x25519_base, x25519_batch};

fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn bytes(state: &mut u64) -> [u8; 32] {
    let mut out = [0; 32];
    for chunk in out.as_chunks_mut::<8>().0 {
        *chunk = splitmix(state).to_le_bytes();
    }
    out
}

fn hex(bytes: &[u8; 32]) -> String {
    ct_hex::encode(bytes, ct_hex::Case::Lower)
}

fn edge_points() -> Vec<[u8; 32]> {
    let mut p = [0xff; 32];
    p[0] = 0xed;
    p[31] = 0x7f;
    let mut p_plus_1 = p;
    p_plus_1[0] = 0xee;
    let mut one = [0; 32];
    one[0] = 1;
    let mut nine_high = [0; 32];
    nine_high[0] = 9;
    nine_high[31] = 0x80;
    vec![[0; 32], one, p, p_plus_1, [0xff; 32], nine_high]
}

fn main() {
    let count: usize = std::env::args()
        .nth(1)
        .map_or(Ok(2000), |s| s.parse())
        .expect("COUNT must be a number");
    let mut state = 0x6e6f_626c_6525_5519;
    let mut points: Vec<[u8; 32]> = edge_points();
    while points.len() < count {
        points.push(bytes(&mut state));
    }
    let mut out = String::new();
    for group in points.chunks(37) {
        let scalar = bytes(&mut state);
        let mut batch = vec![[0; 32]; group.len()];
        x25519_batch(&scalar, group, &mut batch).expect("lengths match");
        for (u, b) in group.iter().zip(&batch) {
            let single = x25519(&scalar, u);
            let _ = writeln!(
                out,
                "{} {} {} {}",
                hex(&scalar),
                hex(u),
                hex(&single),
                hex(b)
            );
        }
        let _ = writeln!(
            out,
            "{} {} {} {}",
            hex(&scalar),
            hex(&BASE_POINT),
            hex(&x25519_base(&scalar)),
            hex(&x25519(&scalar, &BASE_POINT))
        );
    }
    print!("{out}");
}
