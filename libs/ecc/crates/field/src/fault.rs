#[macro_export]
macro_rules! fault_point {
    ($name:expr, $value:expr) => {
        #[cfg(feature = "sim")]
        $crate::fault::hit($name, $crate::fault::Words::words($value));
        #[cfg(not(feature = "sim"))]
        let _ = $value;
    };
}

#[cfg(feature = "sim")]
pub use armed::{Bits, Words, arm, disarm, fired, hit, hits};

#[cfg(feature = "sim")]
mod armed {
    use core::cell::Cell;

    use crate::Fe;
    use crate::element::FieldParams;

    pub trait Words {
        fn words(&mut self) -> Bits<'_>;
    }

    pub enum Bits<'a> {
        Limbs(&'a mut [u64]),
        Octets(&'a mut [u8]),
    }

    impl<const N: usize, F: FieldParams<N>> Words for Fe<N, F> {
        fn words(&mut self) -> Bits<'_> {
            Bits::Limbs(self.limbs_mut())
        }
    }

    impl<const N: usize> Words for [u64; N] {
        fn words(&mut self) -> Bits<'_> {
            Bits::Limbs(self)
        }
    }

    impl<const N: usize> Words for [u8; N] {
        fn words(&mut self) -> Bits<'_> {
            Bits::Octets(self)
        }
    }

    #[derive(Clone, Copy)]
    struct State {
        armed: Option<(&'static str, usize, usize)>,
        seen: usize,
        fired: bool,
        counting: &'static str,
        counted: usize,
    }

    std::thread_local! {
        static STATE: Cell<State> = const {
            Cell::new(State {
                armed: None,
                seen: 0,
                fired: false,
                counting: "",
                counted: 0,
            })
        };
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "the hook is per thread, so that tests on other threads don't trip the fault"
    )]
    fn update(change: impl FnOnce(&mut State)) {
        STATE.with(|cell| {
            let mut state = cell.get();
            change(&mut state);
            cell.set(state);
        });
    }

    pub fn arm(name: &'static str, hit: usize, bit: usize) {
        update(|state| {
            state.armed = Some((name, hit, bit));
            state.seen = 0;
            state.fired = false;
        });
    }

    pub fn disarm(name: &'static str) {
        update(|state| {
            state.armed = None;
            state.counting = name;
            state.counted = 0;
        });
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "the hook is per thread, so that tests on other threads don't trip the fault"
    )]
    pub fn hits() -> usize {
        STATE.with(|cell| cell.get().counted)
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "the hook is per thread, so that tests on other threads don't trip the fault"
    )]
    pub fn fired() -> bool {
        STATE.with(|cell| cell.get().fired)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the bit is taken modulo the value's width"
    )]
    pub fn hit(name: &str, bits: Bits<'_>) {
        let mut flip = None;
        update(|state| {
            if state.counting == name {
                state.counted += 1;
            }
            if let Some((armed, hit, bit)) = state.armed
                && armed == name
            {
                if state.seen == hit {
                    flip = Some(bit);
                    state.fired = true;
                }
                state.seen += 1;
            }
        });
        if let Some(bit) = flip {
            match bits {
                Bits::Limbs(limbs) => {
                    let bit = bit % (64 * limbs.len());
                    limbs[bit / 64] ^= 1 << (bit % 64);
                }
                Bits::Octets(octets) => {
                    let bit = bit % (8 * octets.len());
                    octets[bit / 8] ^= 1 << (bit % 8);
                }
            }
        }
    }
}
