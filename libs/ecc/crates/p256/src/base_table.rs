mod data;

use crate::field::FieldElement;
use crate::point::satisfies_equation_vartime;

pub(crate) const BASE_ROWS: usize = 33;
pub(crate) const ROW_ENTRIES: usize = 8;

pub(crate) static BASE_TABLE: [[[FieldElement; 2]; ROW_ENTRIES]; BASE_ROWS] = base_table();

#[expect(
    clippy::large_stack_arrays,
    reason = "the table is built by the compiler, for the static, and never on a stack"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `base_table_spec` proves every index in range"
)]
const fn base_table() -> [[[FieldElement; 2]; ROW_ENTRIES]; BASE_ROWS] {
    let mut table = [[[FieldElement::ZERO; 2]; ROW_ENTRIES]; BASE_ROWS];
    let mut row = 0;
    // Bound: `row` rises by one each pass and stops at `BASE_ROWS`.
    while row < BASE_ROWS {
        let mut entry = 0;
        // Bound: `entry` rises by one each pass and stops at `ROW_ENTRIES`.
        while entry < ROW_ENTRIES {
            let [x, y] = &data::BASE_POINTS[row][entry];
            let x = FieldElement::from_canonical_const(x);
            let y = FieldElement::from_canonical_const(y);
            assert!(
                satisfies_equation_vartime(&x, &y),
                "every entry is on the curve"
            );
            table[row][entry] = [x, y];
            entry += 1;
        }
        row += 1;
    }
    table
}
