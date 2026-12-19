use crate::arith::{MONT, mont_mul};
use crate::params::{N, Q};

const ZETA: i64 = 1753;

const LAYERS: usize = 8;

const fn bitrev8(k: usize) -> usize {
    let mut r = 0;
    let mut b = 0;
    // Bound: `b` rises by one to LAYERS.
    while b < LAYERS {
        r |= ((k >> b) & 1) << (LAYERS - 1 - b);
        b += 1;
    }
    r
}

pub(crate) const ZETAS: [i32; N] = [
    0, 25_847, -2_608_894, -518_909, 237_124, -777_960, -876_248, 466_468, 1_826_347, 2_353_451,
    -359_251, -2_091_905, 3_119_733, -2_884_855, 3_111_497, 2_680_103, 2_725_464, 1_024_112,
    -1_079_900, 3_585_928, -549_488, -1_119_584, 2_619_752, -2_108_549, -2_118_186, -3_859_737,
    -1_399_561, -3_277_672, 1_757_237, -19_422, 4_010_497, 280_005, 2_706_023, 95_776, 3_077_325,
    3_530_437, -1_661_693, -3_592_148, -2_537_516, 3_915_439, -3_861_115, -3_043_716, 3_574_422,
    -2_867_647, 3_539_968, -300_467, 2_348_700, -539_299, -1_699_267, -1_643_818, 3_505_694,
    -3_821_735, 3_507_263, -2_140_649, -1_600_420, 3_699_596, 811_944, 531_354, 954_230, 3_881_043,
    3_900_724, -2_556_880, 2_071_892, -2_797_779, -3_930_395, -1_528_703, -3_677_745, -3_041_255,
    -1_452_451, 3_475_950, 2_176_455, -1_585_221, -1_257_611, 1_939_314, -4_083_598, -1_000_202,
    -3_190_144, -3_157_330, -3_632_928, 126_922, 3_412_210, -983_419, 2_147_896, 2_715_295,
    -2_967_645, -3_693_493, -411_027, -2_477_047, -671_102, -1_228_525, -22_981, -1_308_169,
    -381_987, 1_349_076, 1_852_771, -1_430_430, -3_343_383, 264_944, 508_951, 3_097_992, 44_288,
    -1_100_098, 904_516, 3_958_618, -3_724_342, -8578, 1_653_064, -3_249_728, 2_389_356, -210_977,
    759_969, -1_316_856, 189_548, -3_553_272, 3_159_746, -1_851_402, -2_409_325, -177_440,
    1_315_589, 1_341_330, 1_285_669, -1_584_928, -812_732, -1_439_742, -3_019_102, -3_881_060,
    -3_628_969, 3_839_961, 2_091_667, 3_407_706, 2_316_500, 3_817_976, -3_342_478, 2_244_091,
    -2_446_433, -3_562_462, 266_997, 2_434_439, -1_235_728, 3_513_181, -3_520_352, -3_759_364,
    -1_197_226, -3_193_378, 900_702, 1_859_098, 909_542, 819_034, 495_491, -1_613_174, -43_260,
    -522_500, -655_327, -3_122_442, 2_031_748, 3_207_046, -3_556_995, -525_098, -768_622,
    -3_595_838, 342_297, 286_988, -2_437_823, 4_108_315, 3_437_287, -3_342_277, 1_735_879, 203_044,
    2_842_341, 2_691_481, -2_590_150, 1_265_009, 4_055_324, 1_247_620, 2_486_353, 1_595_974,
    -3_767_016, 1_250_494, 2_635_921, -3_548_272, -2_994_039, 1_869_119, 1_903_435, -1_050_970,
    -1_333_058, 1_237_275, -3_318_210, -1_430_225, -451_100, 1_312_455, 3_306_115, -1_962_642,
    -1_279_661, 1_917_081, -2_546_312, -1_374_803, 1_500_165, 777_191, 2_235_880, 3_406_031,
    -542_412, -2_831_860, -1_671_176, -1_846_953, -2_584_293, -3_724_270, 594_136, -3_776_993,
    -2_013_608, 2_432_395, 2_454_455, -164_721, 1_957_272, 3_369_112, 185_531, -1_207_385,
    -3_183_426, 162_844, 1_616_392, 3_014_001, 810_149, 1_652_634, -3_694_233, -1_799_107,
    -3_038_916, 3_523_897, 3_866_901, 269_760, 2_213_111, -975_884, 1_717_735, 472_078, -426_683,
    1_723_600, -1_803_090, 1_910_376, -1_667_432, -1_104_333, -260_646, -3_833_893, -2_939_036,
    -2_235_985, -420_899, -2_286_327, 183_443, -976_891, 1_612_842, -3_545_687, -554_416,
    3_919_660, -48_306, -1_362_209, 3_937_738, 1_400_424, -846_154, 1_976_782,
];

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn zetas_from_zeta() -> [i32; N] {
    let q = Q as i64;
    let mut table = [0i32; N];
    let mut k = 1;
    // Bound: k counts up to N.
    while k < N {
        let exponent = bitrev8(k);
        let mut power: i64 = 1;
        let mut i = 0;
        // Bound: i counts up to BitRev8(k), below N.
        while i < exponent {
            power = power * ZETA % q;
            i += 1;
        }
        power = power * MONT as i64 % q;
        if power > q / 2 {
            power -= q;
        }
        #[expect(clippy::cast_possible_truncation, reason = "power lies in (-q/2, q/2]")]
        {
            table[k] = power as i32;
        }
        k += 1;
    }
    table
}

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const _: () = {
    let computed = zetas_from_zeta();
    let mut k = 0;
    // Bound: k counts up to N.
    while k < N {
        assert!(computed[k] == ZETAS[k]);
        k += 1;
    }
};

const INVERSE_SCALE: i32 = 41_978;

const _: () = {
    let q = Q as i64;
    assert!(256 * INVERSE_SCALE as i64 % q == MONT as i64 * MONT as i64 % q);
};

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `ntt_spec` proves every index in range"
)]
pub(crate) fn ntt(a: &mut [i32; N]) {
    let mut k = 0;
    let mut len = N / 2;
    let mut layer = 0;
    // Bound: `layer` rises by one to LAYERS.
    while layer < LAYERS {
        let mut start = 0;
        // Bound: `start` rises by `2 · len`, at least 2, to N.
        while start < N {
            k += 1;
            let zeta = ZETAS[k];
            let mut j = start;
            // Bound: `j` rises by one to `start + len`.
            while j < start + len {
                let t = mont_mul(zeta, a[j + len]);
                a[j + len] = a[j] - t;
                a[j] += t;
                j += 1;
            }
            start += 2 * len;
        }
        len /= 2;
        layer += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `invntt_tomont_spec` proves every index in range"
)]
pub(crate) fn invntt_tomont(a: &mut [i32; N]) {
    let mut k = N;
    let mut len = 1;
    let mut layer = 0;
    // Bound: `layer` rises by one to LAYERS.
    while layer < LAYERS {
        let mut start = 0;
        // Bound: `start` rises by `2 · len`, at least 2, to N.
        while start < N {
            k -= 1;
            let zeta = -ZETAS[k];
            let mut j = start;
            // Bound: `j` rises by one to `start + len`.
            while j < start + len {
                let t = a[j];
                a[j] = t + a[j + len];
                a[j + len] = mont_mul(zeta, t - a[j + len]);
                j += 1;
            }
            start += 2 * len;
        }
        len *= 2;
        layer += 1;
    }
    let mut j = 0;
    // Bound: `j` rises by one to N.
    while j < N {
        a[j] = mont_mul(INVERSE_SCALE, a[j]);
        j += 1;
    }
}

const _: () = assert!(256 * (Q as i64) < (1_i64 << 31));

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `pointwise_acc_spec` proves every index in range"
)]
pub(crate) fn pointwise_acc(acc: &mut [i32; N], a: &[i32; N], b: &[i32; N]) {
    let mut i = 0;
    // Bound: `i` rises by one to N.
    while i < N {
        acc[i] += mont_mul(a[i], b[i]);
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `pointwise_sub_spec` proves every index in range"
)]
pub(crate) fn pointwise_sub(acc: &mut [i32; N], a: &[i32; N], b: &[i32; N]) {
    let mut i = 0;
    // Bound: `i` rises by one to N.
    while i < N {
        acc[i] -= mont_mul(a[i], b[i]);
        i += 1;
    }
}
