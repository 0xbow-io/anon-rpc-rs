//! `G`'s odd multiples `G, 3G, ..., (2 TABLE_ENTRIES - 1) G` in affine form, built at compile
//! time from the generator by the same field code that reads them, with one shared inversion.

use super::field::{ONE, invert, mul, square, to_montgomery};
use super::point::{Affine, Jacobian};
use crate::point::{GX, GY};

/// The width of `u1`'s NAF: its digits are odd and below `2^(G_WIDTH - 1)` in magnitude.
pub(crate) const G_WIDTH: u32 = 7;

pub(crate) const TABLE_ENTRIES: usize = 1 << (G_WIDTH - 2);

const GENERATOR: Affine = Affine {
    x: to_montgomery(&GX.to_canonical()),
    y: to_montgomery(&GY.to_canonical()),
};

#[expect(
    clippy::indexing_slicing,
    reason = "`entry` is in 1..TABLE_ENTRIES inside the loop"
)]
const fn jacobian_multiples() -> [Jacobian; TABLE_ENTRIES] {
    let twice = GENERATOR.jacobian().double();
    let mut out = [GENERATOR.jacobian(); TABLE_ENTRIES];
    let mut entry = 1;
    // Bound: `entry` rises by one each pass and stops at `TABLE_ENTRIES`.
    while entry < TABLE_ENTRIES {
        out[entry] = out[entry - 1].add(&twice);
        assert!(
            !out[entry].is_identity(),
            "no odd multiple of G below n is the identity"
        );
        entry += 1;
    }
    out
}

/// Montgomery's trick: one inversion of the product of every Z, then each Z^-1 from it.
#[expect(
    clippy::indexing_slicing,
    reason = "`entry` is below `TABLE_ENTRIES` inside both loops"
)]
const fn odd_multiples() -> [Affine; TABLE_ENTRIES] {
    let points = jacobian_multiples();
    let mut prefix = [ONE; TABLE_ENTRIES];
    let mut running = ONE;
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `TABLE_ENTRIES`.
    while entry < TABLE_ENTRIES {
        prefix[entry] = running;
        running = mul(&running, &points[entry].z);
        entry += 1;
    }
    let mut inverse = invert(&running);
    let mut out = [GENERATOR; TABLE_ENTRIES];
    // Bound: `entry` falls by one each pass and stops at 0.
    while entry > 0 {
        entry -= 1;
        let z_inv = mul(&inverse, &prefix[entry]);
        inverse = mul(&inverse, &points[entry].z);
        let z_inv2 = square(&z_inv);
        out[entry] = Affine {
            x: mul(&points[entry].x, &z_inv2),
            y: mul(&points[entry].y, &mul(&z_inv2, &z_inv)),
        };
        assert!(
            out[entry].jacobian().x_is(&out[entry].x),
            "the affine form keeps its x"
        );
    }
    out
}

/// `G_ODD[i]` is `(2 i + 1) G`.
pub(crate) static G_ODD: [Affine; TABLE_ENTRIES] = odd_multiples();

const _: () = assert!(TABLE_ENTRIES == 32, "width 7 keeps 32 odd multiples");
