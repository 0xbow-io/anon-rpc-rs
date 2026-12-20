use crate::barrier::hide_in_register;
use crate::{Choice, CtEq, CtSelect, hide};

#[kani::proof]
fn the_barrier_returns_its_word() {
    let word: u64 = kani::any();
    assert_eq!(hide(word), word);
    assert_eq!(hide_in_register(word), word);
}

#[kani::proof]
#[kani::unwind(3)]
fn a_hidden_mask_selects_its_operand() {
    let (a, b): (u64, u64) = (kani::any(), kani::any());
    let condition = Choice::from_eq(a, b);
    assert_eq!(condition.mask() == u64::MAX, a == b);
    let picked = u64::ct_select(&a, &b, condition);
    assert_eq!(picked, if a == b { b } else { a });
    let (x, y): ([u8; 2], [u8; 2]) = (kani::any(), kani::any());
    assert_eq!(x.ct_eq(&y).mask() == u64::MAX, x == y);
}
