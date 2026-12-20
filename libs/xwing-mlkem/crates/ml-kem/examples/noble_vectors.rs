use ml_kem::mlkem768 as mlkem;

struct SplitMix(u64);

impl SplitMix {
    fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        for chunk in out.chunks_mut(8) {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            let v = (z ^ (z >> 31)).to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
        out
    }
}

fn hex(bytes: &[u8]) -> String {
    ct_hex::encode(bytes, ct_hex::Case::Lower)
}

fn main() {
    let cases: usize = std::env::args()
        .nth(1)
        .and_then(|a| a.parse().ok())
        .unwrap_or(100);
    let mut rng = SplitMix(0x006e_6f62_6c65);
    for _ in 0..cases {
        let seed: [u8; 64] = rng.array();
        let dk = mlkem::DecapsulationKey::from_seed(&seed);
        let m: [u8; 32] = rng.array();
        let (ct, ss) = dk.encapsulation_key().encapsulate_derand(&m);
        let [pos, bit] = rng.array::<2>();
        let mut mlkem_flipped = ct;
        mlkem_flipped[usize::from(pos) * 4] ^= 1 << (bit % 8);
        let mlkem_rejected = dk.decapsulate(&mlkem_flipped);

        let fields = [
            ("seed", hex(&seed)),
            ("ek", hex(dk.encapsulation_key().as_bytes())),
            ("dk", hex(&dk.to_bytes())),
            ("m", hex(&m)),
            ("ct", hex(&ct)),
            ("ss", hex(ss.as_bytes())),
            ("bad_ct", hex(&mlkem_flipped)),
            ("bad_ss", hex(mlkem_rejected.as_bytes())),
        ];
        let body: Vec<String> = fields
            .iter()
            .map(|(k, v)| format!("\"{k}\":\"{v}\""))
            .collect();
        println!("{{{}}}", body.join(","));
    }
}
