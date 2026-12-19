#![forbid(unsafe_code)]

use crate::sha256::{SHA224_LEN, SHA256_BLOCK_LEN, SHA256_LEN, Sha224, Sha256};
use crate::sha512::{
    SHA384_LEN, SHA512_224_LEN, SHA512_256_LEN, SHA512_BLOCK_LEN, SHA512_LEN, Sha384, Sha512,
    Sha512_224, Sha512_256,
};

pub(crate) const MAX_BLOCK_LEN: usize = SHA512_BLOCK_LEN;

pub(crate) mod sealed {
    pub trait Sealed: Sized {
        type State: Copy;

        fn first_block(block: &[u8]) -> Self::State;

        fn after_first_block(state: Self::State) -> Self;

        fn finish_second_block(state: &Self::State, tail: &[u8], out: &mut [u8]);

        fn wipe_state(state: &mut Self::State);

        fn keys_in_pairs() -> bool {
            false
        }

        fn first_block_pair(a: &[u8], b: &[u8]) -> (Self::State, Self::State) {
            (Self::first_block(a), Self::first_block(b))
        }

        fn counter_pairs_available() -> bool;

        fn hmac_chain(
            inner: &Self,
            outer: &Self::State,
            u: &mut [u8],
            t: &mut [u8],
            count: u32,
        ) -> bool;

        fn finish_tail(inner: &Self, outer: &Self::State, out: &mut [u8]) -> bool;

        fn xor_counter_pairs(&self, data: &mut [u8]);
    }
}

pub trait HashFunction: Clone + sealed::Sealed {
    const BLOCK_LEN: usize;
    const OUTPUT_LEN: usize;
    type Digest: Copy + AsRef<[u8]> + AsMut<[u8]> + core::fmt::Debug + PartialEq + Eq;

    fn new() -> Self;
    fn update(&mut self, data: &[u8]);
    fn finalize(self) -> Self::Digest;
    fn zero_digest() -> Self::Digest;
    #[doc(hidden)]
    fn update_unwiped(&mut self, data: &[u8]);
    #[doc(hidden)]
    fn finalize_unwiped(&mut self) -> Self::Digest;
}

macro_rules! hash_function {
    ($name:ident, $block:expr, $len:expr) => {
        impl HashFunction for $name {
            const BLOCK_LEN: usize = $block;
            const OUTPUT_LEN: usize = $len;
            type Digest = [u8; $len];

            #[inline]
            fn new() -> Self {
                $name::new()
            }

            #[inline]
            fn update(&mut self, data: &[u8]) {
                $name::update(self, data);
            }

            #[inline]
            fn finalize(self) -> Self::Digest {
                $name::finalize(self)
            }

            #[inline]
            fn zero_digest() -> Self::Digest {
                [0; $len]
            }

            #[inline]
            fn update_unwiped(&mut self, data: &[u8]) {
                $name::update_unwiped(self, data);
            }

            #[inline]
            fn finalize_unwiped(&mut self) -> Self::Digest {
                $name::finalize_unwiped(self)
            }
        }
    };
}

hash_function!(Sha224, SHA256_BLOCK_LEN, SHA224_LEN);
hash_function!(Sha256, SHA256_BLOCK_LEN, SHA256_LEN);
hash_function!(Sha384, SHA512_BLOCK_LEN, SHA384_LEN);
hash_function!(Sha512, SHA512_BLOCK_LEN, SHA512_LEN);
hash_function!(Sha512_224, SHA512_BLOCK_LEN, SHA512_224_LEN);
hash_function!(Sha512_256, SHA512_BLOCK_LEN, SHA512_256_LEN);
