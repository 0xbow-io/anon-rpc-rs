use ecc_field::pow_vartime;

use crate::integer::{MAX_LIMBS, MAX_MODULUS_OCTETS, i2osp, os2ip};
use crate::public_key::PublicKey;

const BUCKET_LIMBS: usize = 8;
const BUCKETS: usize = MAX_LIMBS / BUCKET_LIMBS;
const _: () = assert!(BUCKETS * BUCKET_LIMBS == MAX_LIMBS && BUCKETS == 16);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OutOfRange;

pub(crate) fn rsavp1(key: &PublicKey<'_>, s: &[u8], m: &mut [u8]) -> Result<(), OutOfRange> {
    let k = key.modulus_len();
    assert!(s.len() == k && m.len() == k, "s and m are k octets");
    assert!(
        k <= MAX_MODULUS_OCTETS,
        "the caller refused a longer modulus"
    );
    let bucket = key.modulus_bits().div_ceil(64 * BUCKET_LIMBS);
    assert!(
        bucket != 0 && bucket <= BUCKETS,
        "a key's modulus has 3 to 8192 bits"
    );
    match bucket {
        1 => rsavp1_limbs::<8, 16>(key, s, m),
        2 => rsavp1_limbs::<16, 32>(key, s, m),
        3 | 4 => rsavp1_limbs::<32, 64>(key, s, m),
        5 | 6 => rsavp1_limbs::<48, 96>(key, s, m),
        7 | 8 => rsavp1_limbs::<64, 128>(key, s, m),
        9..=12 => rsavp1_limbs::<96, 192>(key, s, m),
        _ => rsavp1_limbs::<128, 256>(key, s, m),
    }
}

#[inline(never)]
fn rsavp1_limbs<const N: usize, const W: usize>(
    key: &PublicKey<'_>,
    s: &[u8],
    m: &mut [u8],
) -> Result<(), OutOfRange> {
    let n = os2ip::<N>(key.modulus());
    let e = os2ip::<N>(key.exponent());
    let representative = os2ip::<N>(s);
    let Some(power) = pow_vartime::<N, W>(&n, &representative, &e) else {
        return Err(OutOfRange);
    };
    let fits = i2osp(&power, m);
    assert!(fits, "s^e mod n is below 256^k");
    Ok(())
}
