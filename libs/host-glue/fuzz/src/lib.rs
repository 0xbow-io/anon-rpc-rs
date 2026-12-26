mod alloc;
mod counts;
mod input;
mod node;
mod wasm;

pub use counts::{CANARIES, CLASSES, Counts};
pub use input::MAX_INPUT_BYTES;

pub fn check(data: &[u8], counts: &mut Counts) {
    let mut input = input::Input::new(data);
    if input.byte() % 4 == 3 {
        wasm::check(&mut input, counts);
    } else {
        node::check(&mut input, counts);
    }
    counts.inputs += 1;
}
