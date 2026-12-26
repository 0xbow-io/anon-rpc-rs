#[cfg_attr(
    not(any(
        all(target_arch = "aarch64", target_feature = "neon"),
        all(target_arch = "wasm32", target_feature = "simd128"),
        target_arch = "x86_64"
    )),
    expect(unused_macros, reason = "only the vector backends expand it")
)]
macro_rules! keccak_theta_rho_pi {
    ($s:ident) => {{
        let c0 = xor5!($s[0], $s[5], $s[10], $s[15], $s[20]);
        let c1 = xor5!($s[1], $s[6], $s[11], $s[16], $s[21]);
        let c2 = xor5!($s[2], $s[7], $s[12], $s[17], $s[22]);
        let c3 = xor5!($s[3], $s[8], $s[13], $s[18], $s[23]);
        let c4 = xor5!($s[4], $s[9], $s[14], $s[19], $s[24]);
        let d = [
            rax!(c4, c1),
            rax!(c0, c2),
            rax!(c1, c3),
            rax!(c2, c4),
            rax!(c3, c0),
        ];
        [
            xor_rol!($s[0], d[0], 0),
            xor_rol!($s[6], d[1], 44),
            xor_rol!($s[12], d[2], 43),
            xor_rol!($s[18], d[3], 21),
            xor_rol!($s[24], d[4], 14),
            xor_rol!($s[3], d[3], 28),
            xor_rol!($s[9], d[4], 20),
            xor_rol!($s[10], d[0], 3),
            xor_rol!($s[16], d[1], 45),
            xor_rol!($s[22], d[2], 61),
            xor_rol!($s[1], d[1], 1),
            xor_rol!($s[7], d[2], 6),
            xor_rol!($s[13], d[3], 25),
            xor_rol!($s[19], d[4], 8),
            xor_rol!($s[20], d[0], 18),
            xor_rol!($s[4], d[4], 27),
            xor_rol!($s[5], d[0], 36),
            xor_rol!($s[11], d[1], 10),
            xor_rol!($s[17], d[2], 15),
            xor_rol!($s[23], d[3], 56),
            xor_rol!($s[2], d[2], 62),
            xor_rol!($s[8], d[3], 55),
            xor_rol!($s[14], d[4], 39),
            xor_rol!($s[15], d[0], 41),
            xor_rol!($s[21], d[1], 2),
        ]
    }};
}

#[cfg_attr(
    not(any(
        all(target_arch = "aarch64", target_feature = "neon"),
        all(target_arch = "wasm32", target_feature = "simd128"),
        target_arch = "x86_64"
    )),
    expect(unused_macros, reason = "only the vector backends expand it")
)]
macro_rules! keccak_chi_iota {
    ($s:ident, $b:ident, $rc:expr) => {{
        let mut row = 0;
        // Bound: the five rows of the state.
        while row < 25 {
            $s[row] = chi!($b[row], $b[row + 1], $b[row + 2]);
            $s[row + 1] = chi!($b[row + 1], $b[row + 2], $b[row + 3]);
            $s[row + 2] = chi!($b[row + 2], $b[row + 3], $b[row + 4]);
            $s[row + 3] = chi!($b[row + 3], $b[row + 4], $b[row]);
            $s[row + 4] = chi!($b[row + 4], $b[row], $b[row + 1]);
            row += 5;
        }
        $s[0] = xor_rc!($s[0], $rc);
    }};
}

macro_rules! keccak_round_lanes_0_to_3 {
    ($s:ident, $rc:expr) => {{
        let c0 = xor5!($s[0], $s[5], $s[10], $s[15], $s[20]);
        let c1 = xor5!($s[1], $s[6], $s[11], $s[16], $s[21]);
        let c2 = xor5!($s[2], $s[7], $s[12], $s[17], $s[22]);
        let c3 = xor5!($s[3], $s[8], $s[13], $s[18], $s[23]);
        let c4 = xor5!($s[4], $s[9], $s[14], $s[19], $s[24]);
        let b0 = xor_rol!($s[0], rax!(c4, c1), 0);
        let b1 = xor_rol!($s[6], rax!(c0, c2), 44);
        let b2 = xor_rol!($s[12], rax!(c1, c3), 43);
        let b3 = xor_rol!($s[18], rax!(c2, c4), 21);
        let b4 = xor_rol!($s[24], rax!(c3, c0), 14);
        $s[0] = xor_rc!(chi!(b0, b1, b2), $rc);
        $s[1] = chi!(b1, b2, b3);
        $s[2] = chi!(b2, b3, b4);
        $s[3] = chi!(b3, b4, b0);
    }};
}
