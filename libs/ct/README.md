# ct

Four `no_std` crates for code that handles secrets. `ct-choice` and `ct-wipe` have no dependencies, and `ct-hex` and `ct-base64` depend only on `ct-choice`:

- `ct-choice`: a secret boolean, [`Choice`], and equality, ordering and selection that take no branch on the values. It replaces `subtle`.
- `ct-wipe`: the [`Wipe`] trait, whose writes the compiler keeps, and [`Secret`], which owns a value and wipes it when dropped. It replaces `zeroize`.
- `ct-hex`: hex decoding and encoding from one branch-free core, with a vectorized path for public data and a constant-time path for secrets.
- `ct-base64`: RFC 4648 Base64 in the standard alphabet with padding and without it and the URL-safe alphabet without it, with no branch or table lookup on a symbol or a byte.

```rust
use ct_choice::{CtEq, CtSelect};
use ct_wipe::{Secret, Wipe};

let key = Secret::new([0x42u8; 32]);
let expected = [0x42u8; 32];
let equal = key.ct_eq(&expected);
assert_eq!(u8::ct_select(&0, &1, equal), 1);

let mut scratch = [7u64; 8];
scratch.wipe();
assert_eq!(scratch, [0; 8]);
// Dropping `key` wipes its 32 octets.
```

This implementation is unaudited.

## Choice and selection

A `Choice` holds a 64-bit mask, `0` or `u64::MAX`. A selection is `a ^ (mask & (a ^ b))` on every word, so it reads both operands and its time doesn't depend on the choice. Every mask made from data passes through a barrier, so the optimizer can't prove a mask is one of two values and turn the selection back into a branch. On aarch64, x86-64, 32-bit Arm, x86, RISC-V and LoongArch the barrier is an empty inline-assembly block. It keeps the mask in its register and emits no instruction. On the other targets, WebAssembly included, and under Kani and Miri, which run no inline assembly, it is `core::hint::black_box`. `Choice::to_bool` is the only way to a branch, for a result the caller may reveal. `Choice` has no `PartialEq`, because `==` on a choice is a branch on it, and `CtEq` compares two choices without one. Its `Debug` output hides the boolean, and `Choice::from_mask` panics unless its argument is `0` or `u64::MAX`. `hide` passes any secret word through the same barrier: `ml-kem` passes each word of its ciphertext comparison and of its secret compression through it, so that code compiles to general-purpose registers and no secret leaves a vector register through `FMOV` (general), which Arm doesn't list among the instructions with data-independent timing.

- `CtEq::ct_difference` returns a word that is zero exactly when the values are equal. Slices and arrays OR the differences of their elements and make one mask at the end. Slices of different lengths are unequal without a read, because lengths are public. On the targets with the assembly barrier, a slice passes each element's difference through `hide`, so the loop stays in general-purpose registers and off `FMOV` (general). WebAssembly has no `FMOV`, so there the loop skips the barrier, whose `black_box` would add a store and a load per element.
- `CtOrd` compares unsigned integers through the upper half of their 128-bit difference, which is all ones exactly when the first is smaller.
- `CtSelect` selects integers of every width, `usize`, choices and arrays of them, and swaps and assigns by a choice.

The barrier is an inline-assembly block, not `core::hint::black_box`, where the target has one. `black_box` takes its argument's address, so the compiled code stores every mask to one stack slot and loads it back. On an Apple M5 Max with data-independent timing (DIT) off, a `babyjubjub-eddsa` scalar multiplication with that barrier took a different time for a fixed scalar than for random ones. dudect's largest |t| was 78 to 290, where `subtle` gave 1.8 to 20. The instruction count of both classes was the same, so no branch was taken; the time depended on the values stored and loaded. With DIT on, or with the register barrier, |t| stayed under 3. The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ct/constant-time-review) has the runs.

The combinators of `Choice` and `Choice::select` on `u64` are `const fn`. The constructors are not, because inline assembly can't run in a `const` context; a constant uses `Choice::TRUE` or `Choice::FALSE`, which skip the barrier because a constant is public. The traits' methods are not `const` either, because Rust has no stable `const` trait methods.

## Wiping

`Wipe::wipe` leaves a value valid and holding no secret: an integer zero, a vector or string empty with its allocation kept, an option `None`. A type whose `Default` is all zeros and that owns no memory elsewhere implements `Plain` and gets `Wipe` from it, and a slice, array or vector of a `Plain` type, or of arrays of one, is wiped in one pass.

A wipe is a write that nothing reads afterwards, which the optimizer may remove, so `ct-wipe` makes its writes observable in one of two ways:

- On aarch64, x86-64, 32-bit Arm, x86, RISC-V and LoongArch, a slice, a vector or an array longer than `SHORT_ARRAY_OCTETS` (32 octets) is filled with plain stores, which the compiler may merge into wide stores or a `memset`. The wipe then passes the memory's address to an empty inline-assembly block that the compiler must assume reads it, so the stores stay. `barrier` is that block on its own, for a caller that fills memory itself. It covers the memory of the value it's given, not memory that value points to, so pass it a slice, not a vector.
- A single value, an array of at most 32 octets, and every wipe on the other targets, WebAssembly included, or under Kani and Miri, take volatile stores and then a sequentially consistent compiler fence. The fence keeps the code after the wipe, such as freeing the memory, from moving above the stores. The stores are 16 octets wide, WebAssembly's widest store, for elements of one or two octets. Wider elements take one store each, because a volatile store of an array copies it through the stack.

Short arrays take volatile stores because the barrier takes the array's address, which limits what the compiler can prove about the array in the rest of the function. In `chacha20-poly1305`, wiping Poly1305's state through the barrier left a bounds check in the block loop, and volatile stores of the same state didn't. The limit of 32 octets is two volatile 128-bit stores or four 64-bit ones.

`wipe_vec` wipes a large vector in one fill of its whole allocation, spare capacity included, and then frees the allocation. The element type's `Default` value must be all zero bits.

A wipe reaches the memory the value owns when it runs. Copies the compiler made earlier, in registers or on the stack, and a vector's earlier allocations are out of its reach.

## Hex

`ct-hex` reads and writes unprefixed hex: two digits per byte, high nibble first, with no `0x` prefix, separators or whitespace. A decode takes an `Alphabet`, `Either` for digits of both cases or `Lower` for `0` to `9` and `a` to `f` only, and an encode takes a `Case`.

```rust
use ct_hex::{Alphabet, Case};

let mut key = [0u8; 2];
let valid = ct_hex::ct_decode_to_slice(b"0aff", &mut key, Alphabet::Lower).unwrap();
assert!(valid.to_bool());

let mut text = [0u8; 4];
assert_eq!(ct_hex::encode_to_str(&key, &mut text, Case::Upper).unwrap(), "0AFF");
```

Both paths compute each digit's value with masks, so no branch, index or table lookup depends on a digit or a byte. They differ in what they do with the result:

- The public functions, `decode_to_slice`, `decode`, `decode_array`, `decode_padded_to_slice`, `encode_to_str`, `encode` and `is_hex`, compile to vector code. When a decode refuses its input, it zeroes the output and searches for the first digit outside the alphabet, so `Error::InvalidDigit` can give its index. `decode_padded_to_slice` reads an odd number of digits as if a `0` led them. `nibble`, `nibble_in` and `digit` convert one digit and are `const fn`.
- The constant-time functions, `ct_decode_to_slice`, `ct_encode_to_slice` and `ct_encode_to_str`, read eight digits or bytes per 64-bit load and pass every word through `ct_choice::hide`, so they stay in general-purpose registers. `ct_decode_to_slice` reports validity as a `Choice` and zeroes a refused output with a mask applied either way, without a search. Their compiled code branches only on lengths and loop counts. Even so, on an Apple M5 Max with data-independent timing (DIT) off, a long repeated input takes a different time from random input. In 5,000,000 samples, decoding 4,096 zero digits against random ones gave |t| from 26 to 92, and encoding 2,048 zero bytes gave 49 to 142. With PSTATE.DIT set, the same tests stay under 3. A caller with secret digits must set DIT around the call, for example by holding an `ecc_field::dit::Guard` for as long as the call runs. No code outside the bench and examples of `ct-hex` calls these functions. The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ct/constant-time-review) has the earlier runs.

Lengths, the alphabet and the case are public on both paths: `Error::OddLength` and `Error::Length` come from the lengths alone.

## Base64

`ct-base64` reads and writes three RFC 4648 alphabets: `Alphabet::Standard`, `+` and `/` with `=` padding, `Alphabet::UrlUnpadded`, `-` and `_` without padding, and `Alphabet::StandardUnpadded`, `+` and `/` without padding, which Tor's directory documents use. `Base64`, `Base64UrlUnpadded` and `Base64Unpadded` give the same functions as an `Encoding` trait. `Encoding::encode_into` panics when the buffer has another length, where `encode_to_slice` returns `Error::InvalidLength`.

```rust
use ct_base64::{Alphabet, Base64, Encoding as _};

assert_eq!(Base64::encode_string(b"hi"), "aGk=");
assert_eq!(ct_base64::decode(b"-_8", Alphabet::UrlUnpadded).unwrap(), [0xfb, 0xff]);
assert!(Base64::decode_vec("aGl=").is_err());
```

Every function but one computes each symbol's value and each value's symbol with masks, so no branch, index or table lookup depends on a symbol or a byte:

- The constant-time functions are `decode`, `decode_padding_optional`, `encode`, `encode_to_slice` and the `Encoding` trait. Use them for keys, secrets and any text whose content timing must not reveal.
- `vartime_decode_in_place` takes the text as a `Vec<u8>` and returns the bytes in the same allocation. It looks each symbol up in a 256-entry table, so its memory accesses depend on the symbols, and it returns early when the padding is malformed. Use it only for public data, such as a request or response body, where the decode's cost matters and its timing reveals nothing. It accepts and refuses exactly the texts `decode` does and returns the same bytes. A refused text is lost, because the decode overwrites it as it goes. The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ct/constant-time-review) doesn't cover it.

A decode refuses a symbol outside the alphabet, padding anywhere but at the end of a padded text, a padded text whose length is not a multiple of 4, and a last symbol with bits set that no encoder writes, so every byte string has exactly one text. Whether a decode refuses, and the decoded length, which a padded text's last two symbols give, are public.

Tor's consensuses and microdescriptors carry ed25519 keys, curve25519 `ntor-onion-key` values and digests in the standard alphabet, some with padding and some without. `decode_padding_optional` reads them the way `tor-netdoc` 0.49's `B64` does: a text whose length is a multiple of 4 decodes with `Alphabet::Standard`, and any other with `Alphabet::StandardUnpadded`. So it takes a text exactly when it is the canonical padded or the canonical unpadded encoding of some bytes, and it refuses the same non-canonical last symbols. A PEM object's body decodes with `Alphabet::Standard` once its line breaks are dropped, as `tor-netdoc` reads it.

## Verification

Six kinds of check cover the four crates:

- **Lean proofs.** `lean/` holds a Lean specification of the safe core of `ct-choice`, which Charon and Aeneas extract from the Rust. The proofs cover every input:
  - Each constructor of `Choice` makes the mask of its flag, and `and`, `or`, `xor` and `complement` act on the flags, as do the operators `!`, `&`, `|`, `^` and their assigning forms. `bool::from` reads the flag back.
  - `Choice::select` and every `ct_select` return `if_true` for a true choice and `if_false` for a false one.
  - Every `ct_difference` is zero exactly when its operands are equal, and every `ct_lt` is the choice of `<`.
  - The slice and array implementations, and the traits' provided methods, meet the same specifications for any element type whose implementation does: `ct_gt`, `ct_le` and `ct_ge` are the choices of `>`, `<=` and `>=`.

  The barrier, which the extraction keeps opaque, is defined by hand as the identity, and `u64::wrapping_neg` as Rust documents it. The barrier is the only code that differs by target, and every form of it returns its word, so the theorems hold on every target. The axiom audit allows only Lean's three standard axioms. `lean/check.sh` runs the check.

  `crates/hex/lean/` does the same for every public function of `ct-hex`, and its constant-time proofs rest on those of `ct-choice`:
  - The digit functions of both paths match the alphabet on all 256 bytes and all 16 nibbles.
  - A decode returns the bytes whose nibbles are the digits, or zeroes its output and names the first digit outside the alphabet. `ct_decode_to_slice` returns a `Choice` that is true for exactly the inputs `decode_to_slice` accepts.
  - An encode writes the two digits of every byte, on both paths, and decoding them gives back the bytes.
  - Lengths that don't fit return the documented error and leave the output as it was.
  - The digits are ASCII, so the contract of `str::from_utf8_unchecked` holds where `encode_to_str` and `ct_encode_to_str` return them as text.

  The crate has no target `#[cfg]`, so the theorems hold on every target. `encode` and the constant-time proofs assume that a slice holds at most `isize::MAX` octets, as Rust guarantees, which keeps the index arithmetic from overflowing. The standard library's UTF-8 conversions are defined by hand as Rust documents them. `crates/hex/lean/check.sh` runs the check.

  `crates/base64/lean/` extracts the kernel and every public function of `ct-base64`, and states RFC 4648 Base64 on lists of octets:
  - The symbol and value functions match the alphabet on all 64 values and all 256 octets, for both alphabets.
  - An encode writes the RFC 4648 text of its input, padded or not as the alphabet says, and a text of the wrong length returns `InvalidLength` and leaves the output as it was.
  - A decode returns the bytes whose encoding the text is, and returns `InvalidEncoding` exactly when no bytes have that text, so a non-canonical last symbol, a lone symbol or misplaced padding is refused.
  - `decode_padding_optional` returns the bytes whose padded or unpadded standard encoding the text is, and returns `InvalidEncoding` exactly when neither encoding of any bytes is that text.
  - `vartime_decode_in_place` meets the specification of `decode`, so the two return the same bytes and refuse the same texts. Its tables match the alphabet on all 256 octets, for both alphabets.
  - The symbols are ASCII, so the `String` that `encode` returns holds the text.

  `encode` and the length arithmetic assume that a slice holds at most `isize::MAX` octets, as Rust guarantees. The standard library's UTF-8 conversion and `Vec::truncate` are defined by hand as Rust documents them, and the kernel's register barrier as the identity: on aarch64 it is `ct_choice::hide`, which `lean/` models as the identity, and elsewhere it returns its word. That barrier is the only code that differs by target, so the theorems hold on every target. `crates/base64/lean/check.sh` runs the check.

  `crates/wipe/lean/` extracts every wipe but those of vectors and strings, and `Secret`:
  - A wipe leaves the type's default value in every item of an array, a slice, a pair or a triple, zeros in a string slice, and `None` in an option. The proofs hold with the assembly barrier and without it, at any length.
  - Dropping a `Secret` wipes its value, and `clone_from` wipes it before the copy.
  - The definitions of a wipe that the other libraries' Lean packages use in place of the code of `ct-wipe` are equal to it.

  The volatile store loop, the barrier and the standard library's slice views are defined by hand, and the Kani proofs check the volatile loop. The array theorems assume that the octets of an array fit `usize`. Only the barrier and whether the target has it differ by target, and the proofs hold either way, so they hold on every target. `crates/wipe/lean/check.sh` runs the check.
- **Kani proofs.** Every `unsafe` block of `ct-wipe` but the assembly barrier runs in the Kani proofs of `crates/wipe/src/proofs.rs`, at fixed sizes: every octet a wipe covers is zero afterwards, no write leaves the value, and a wiped string is valid UTF-8. A vector's capacity is fixed because a symbolic one makes Kani's allocator model too large. `crates/choice/src/proofs.rs` runs the barrier of `ct-choice` as Kani sees it, `core::hint::black_box`: the barrier returns every word unchanged, and a mask made from a comparison selects the operand the comparison names, for words and for arrays. Kani can't run the inline assembly, which `scripts/ct_asm.sh` checks.
- **Stores the compiler keeps.** The proofs are about the source, and the optimizer may delete a store that nothing reads. Two checks cover release builds. `scripts/ct_asm.sh --wipes`, run from `libs/ct`, shows that the assembly of five targets keeps the stores of every wipe. The `residue` example of `ct-wipe` reads the stack and the freed heap blocks after a secret is wiped and finds no copy of it. Run it natively, for `x86_64-apple-darwin` on a Mac, and for `wasm32-wasip1` under Node.js. Each run repeats with one codegen unit and fat LTO, as the release profile builds:

  ```sh
  (cd libs/ct && sh scripts/ct_asm.sh --wipes)
  CARGO_INCREMENTAL=0 cargo run --release --locked -p ct-wipe --example residue --config profile.release.opt-level=3 --config profile.release.codegen-units=16 --config profile.release.lto=false
  CARGO_INCREMENTAL=0 cargo run --release --locked -p ct-wipe --example residue --config profile.release.opt-level=3 --config profile.release.codegen-units=16 --config profile.release.lto=false --target x86_64-apple-darwin
  CARGO_INCREMENTAL=0 cargo run --release --locked -p ct-wipe --example residue --config profile.release.opt-level=3 --config profile.release.codegen-units=1 --config 'profile.release.lto="fat"'
  CARGO_INCREMENTAL=0 cargo run --release --locked -p ct-wipe --example residue --config profile.release.opt-level=3 --config profile.release.codegen-units=1 --config 'profile.release.lto="fat"' --target x86_64-apple-darwin
  CARGO_INCREMENTAL=0 CARGO_TARGET_WASM32_WASIP1_RUNNER='node --no-warnings libs/ct/scripts/wasi_run.mjs' cargo run --release --locked -p ct-wipe --example residue --config profile.release.opt-level=3 --config profile.release.codegen-units=16 --config profile.release.lto=false --target wasm32-wasip1
  CARGO_INCREMENTAL=0 CARGO_TARGET_WASM32_WASIP1_RUNNER='node --no-warnings libs/ct/scripts/wasi_run.mjs' cargo run --release --locked -p ct-wipe --example residue --config profile.release.opt-level=3 --config profile.release.codegen-units=1 --config 'profile.release.lto="fat"' --target wasm32-wasip1
  ```

  The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ct/constant-time-review) describes both. They cover the call sites they compile, so a new caller's wipe isn't checked until it has a probe.
- **Known answers.** `vectors/choice.txt`, which `vectors/generate.py` computes with Python's integers, runs through every width's comparisons and selections in `crates/choice/tests/kat.rs`. `vectors/hex.txt` holds decodes, padded decodes, encodes and digit values for edge cases and a fixed random sample. `vectors/generate_hex.py` computes them from the alphabet written out in Python, and `crates/hex/tests/kat.rs` runs them through both paths. `vectors/base64.txt` holds encodes and decodes in the three alphabets and padding-optional decodes, refusals among them and Tor keys from a consensus and a microdescriptor, which `vectors/generate_base64.py` computes with Python's `base64` module, and `crates/base64/tests/kat.rs` runs them through every function. The first command runs all three natively, and the second on `wasm32-wasip1` under Node.js:

  ```sh
  cargo test --locked -p ct-choice -p ct-wipe -p ct-hex -p ct-base64
  CARGO_TARGET_WASM32_WASIP1_RUNNER="node --no-warnings $PWD/libs/ct/scripts/wasi_run.mjs --dir $PWD" cargo test --locked --target wasm32-wasip1 -p ct-choice -p ct-hex -p ct-base64 --test kat
  ```

- **Differential fuzzing.** The fuzz target in `fuzz/` checks every comparison, ordering and selection against `subtle` 2.6.1, against Rust's `==` and `<`, and against an `if`. It checks the wipes of every element type, of vectors with their spare capacity and of strings against `zeroize` 1.9.2, the copies and the debug text of a `Secret`, every hex decode and encode of both paths against the `hex` crate 0.4.3, and every Base64 decode and encode against `base64ct` 1.8.3, the padding-optional decode against `base64ct` with the alphabet `tor-netdoc` 0.49 picks, and `vartime_decode_in_place` against the constant-time decode of every text in each alphabet, output and refusal alike. Nine planted bugs, among them a selection that picks the wrong operand, a wipe that skips the last element, a lowercase decode that accepts `A` to `F`, a padded decode that accepts text without its padding, a padding-optional decode that requires padding and a variable-time decode that reads the wrong alphabet's table, must each be caught. A replay fails unless every check runs on every input, every canary is armed and caught, and the comparator passes its self-test. The digest covers the first-party outputs only, and the variable-time decode adds nothing to it, because its output must equal the constant-time decode's. It is FNV-1a, for comparing two runs of one seed, not a cryptographic hash. A replay takes at most 1,000,000 inputs, which run in seconds to minutes in a release build. The same digest must come from a `wasm32-wasip1` build, where the choices and the wipes run without inline assembly. Without the fuzz crate's `oracle` feature, the replay builds none of the four crates. It then checks each output against the other first-party outputs and the committed digest, and each canary against the first-party answer. Run 2,000 inputs from each of two seeds, natively and on `wasm32-wasip1`, from the repository root:

  ```sh
  cargo run --release --locked --manifest-path libs/ct/fuzz/Cargo.toml --example replay --no-default-features -- --seed 1 --digest 76cb0ca2a44f501d
  cargo run --release --locked --manifest-path libs/ct/fuzz/Cargo.toml --example replay --no-default-features -- --seed 2 --digest 2a2e3a47d9b8ef28
  CARGO_TARGET_WASM32_WASIP1_RUNNER='node --no-warnings libs/ct/scripts/wasi_run.mjs' cargo run --release --locked --manifest-path libs/ct/fuzz/Cargo.toml --example replay --no-default-features --target wasm32-wasip1 -- --seed 1 --digest 76cb0ca2a44f501d
  CARGO_TARGET_WASM32_WASIP1_RUNNER='node --no-warnings libs/ct/scripts/wasi_run.mjs' cargo run --release --locked --manifest-path libs/ct/fuzz/Cargo.toml --example replay --no-default-features --target wasm32-wasip1 -- --seed 2 --digest 2a2e3a47d9b8ef28
  ```

  With the oracles, the same seeds must give the same digests:

  ```sh
  cargo run --release --locked --manifest-path libs/ct/fuzz/Cargo.toml --example replay -- --seed 1 --digest 76cb0ca2a44f501d
  cargo run --release --locked --manifest-path libs/ct/fuzz/Cargo.toml --example replay -- --seed 2 --digest 2a2e3a47d9b8ef28
  ```

- **Constant time.** The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ct/constant-time-review) lists the branches and selects in the compiled code of every public operation of `ct-choice` and `ct-base64` and every constant-time operation of `ct-hex` on five targets, the stores each wipe keeps, and dudect timing tests of `ct-choice`, `ct-wipe` and `ct-hex`. `tools/ct-taint`, in the SDK repository, runs an encode and a decode of a 32-octet secret in both alphabets under its taint tracker. The timing programs `ct_choice_dudect` and `ct_hex_dudect` give both classes of each test one aligned slot. For each sample they read the entries of both classes, pick one with a mask and write it to the slot, so the memory traffic before the clock doesn't depend on the class. Each program also runs null checks, whose two classes hold the same values, one repeated and one varied. A null check that flags ends the run with exit code 3, which means the run can't tell, apart from exit code 1 for a leak. `ct_hex_dudect` counts its tests with DIT held, then prints the same tests with DIT off, which don't count toward its verdict.

## Differences from the incumbents

From `subtle` 2.6.1:

- `Choice` is a 64-bit mask, not a `u8` holding 0 or 1, so a selection of a 64-bit word needs no conversion. `Choice::from_bit` asserts that its argument is 0 or 1 in every build, where `subtle` asserts only in debug builds. There is no `From<u8>`. `mask` and `to_bool` replace `unwrap_u8`.
- The barrier is an empty inline-assembly block on a register, which costs no instruction, and `core::hint::black_box` on the targets without inline assembly. `subtle` without its `core_hint_black_box` feature, as the workspace builds it, reads the value back through a volatile load, which costs a store and a load per choice.
- `CtEq` requires `ct_difference`, and a slice makes one mask from the OR of its elements' differences, where `subtle` makes a `Choice` per element. The verdicts are the same.
- `CtOrd` covers `u8` to `u64` and `usize`, and `CtSelect` adds `usize`. There is no `CtOption`, `ConditionallyNegatable`, `BlackBox`, `u128` ordering or `Ordering` implementation: the callers return a value with a `Choice` beside it.

From `zeroize` 1.9.2:

- The names: `Wipe`, `Plain`, `Secret`, `WipeOnDrop` and `barrier` for `Zeroize`, `DefaultIsZeroes`, `Zeroizing`, `ZeroizeOnDrop` and `optimization_barrier`.
- There is no derive macro, because `zeroize_derive` brings `syn` into the build: a type implements `Wipe` by wiping its fields.
- A slice, a vector or an array of more than 32 octets of a `Plain` type, or of arrays of one, is wiped in one pass of plain stores and the barrier, on the targets that have it. `zeroize` writes each element with its own volatile store, as `ct-wipe` does for a short array of elements wider than two octets.
- The volatile path ends with a compiler fence, as `zeroize` did before 1.9.
- `Option::wipe` wipes the value in place and sets `None`; `zeroize` also zeroes the option's octets after taking the value out.
- `Secret<T>` needs a sized `T`, and its `Debug` prints `Secret { .. }`. Like `Zeroizing`, it is `Clone`, and its `PartialEq` compares as `T` does, in variable time.
- There are no implementations for `MaybeUninit`, the `NonZero` integers, `Wrapping`, `CString`, boxes, `PhantomData`, SIMD register types or iterators, and no `zeroize_flat_type`, `zeroize_stack`, `TryZeroize` or `serde` support. No caller in the workspace uses them.

## Benchmarks

`bench/` counts the instructions retired and cycles of each operation on the callers' hot paths, and the code size of the function that runs it, against `subtle` 2.6.1 and `zeroize` 1.9.2. It runs under `/usr/bin/time -l` on macOS. `measure` runs each operation's function, `case_<impl>_<op>`, with zero iterations and with `N`, and divides the difference by `N`, so setup and process start cancel. It keeps the smallest of `R` repetitions, because other load on the machine only adds. `--reps R` sets `R`, 3 by default and at most 20. The default `N` is 400,000,000 divided by the operation's length in octets plus 40, from 200 to 10,000,000. The code size is the distance from the function to the next symbol in the listing of `nm -n`, and a function that LLVM merged with an identical one has none. The benchmark is a workspace of its own, so the incumbents stay out of the repository's lockfile:

```sh
cargo build --release --manifest-path libs/ct/bench/Cargo.toml
libs/ct/bench/target/release/measure
```

On an Apple M5 Max, each operation takes these instructions, and its function this many octets of code:

| Operation | `ct-choice` or `ct-wipe` | `subtle` or `zeroize` | Code octets |
|---|---:|---:|---:|
| Wipe a ChaCha20 state, 16 words | 83 | 92 | 184 against 220 |
| Wipe AES-256 round keys, 15 rows of 16 octets | 122 | 352 | 464 against 1,384 |
| Wipe a 64-octet slice | 37 | 37 | 32 against 32 |
| Wipe a 4,096-octet slice | 353 | 351 | 32 against 32 |
| Wipe a 2 MiB slice | 131,301 | 131,283 | 32 against 32 |
| Wipe a 4,096-octet vector | 721 | 16,787 | 212 against 220 |
| Wipe a 2 MiB vector | 294,569 | 8,555,375 | 212 against 220 |
| Compare two 16-octet arrays | 19 | 207 | 44 against 456 |
| Compare two 32-octet arrays | 30 | 385 | 88 against 852 |
| Select a P-384 field element, six words | 29 | 49 | 88 against 160 |
| Look up one of 16 P-384 points by a secret index | 447 | 811 | 176 against 292 |
| Compare two P-384 scalars | 44 | 578 | 144 against 280 |

For hex, the benchmark compares `ct-hex` with a copy of `hex_bytes`, the codec the Privacy Pools SDK used before it. That codec has one decode and one encode, for public data and secrets alike. Each operation decodes into or encodes from a caller's buffer:

| Operation | `ct-hex` | `hex_bytes` | Code octets |
|---|---:|---:|---:|
| Decode 32 octets, public | 171 | 328 | 1,060 against 32 |
| Decode 4,096 octets, public | 6,911 | 31,953 | 1,060 against 32 |
| Encode 4,096 octets, public | 8,234 | 8,224 | 500 against 420 |
| Decode 32 octets, constant time | 2,484 | 328 | 1,060 |
| Encode 32 octets, constant time | 532 | 94 | 704 |
| Decode 4,096 octets, constant time | 307,942 | 31,954 | 1,060 |
| Encode 4,096 octets, constant time | 64,036 | 8,224 | 704 |

The public decode takes 1,653 cycles for 4,096 octets against 7,220 for `hex_bytes`, at load averages around 12. It checks every digit with byte-wide compares and decodes with three operations a digit, so LLVM vectorizes both. The constant-time paths take 5 to 10 times the instructions of the public ones, because every word and range bit passes through the barrier. A 32-octet key decodes in about 900 cycles.

For Base64, the benchmark compares `ct-base64` with a copy of the `base64` module the Privacy Pools SDK core held before it, which also computed symbols with masks. Each operation encodes into or decodes to a new buffer, in the standard alphabet; the URL-safe alphabet's counts are within 90 instructions of these:

| Operation | `ct-base64` | SDK `base64` | Code octets |
|---|---:|---:|---:|
| Encode 2 octets | 343 | 261 | 76 against 44 |
| Encode 32 octets | 343 | 433 | 76 against 44 |
| Encode 4,096 octets | 5,802 | 5,940 | 76 against 44 |
| Decode 2 octets | 1,212 | 1,002 | 156 against 160 |
| Decode 32 octets | 1,304 | 1,577 | 156 against 160 |
| Decode 4,096 octets | 44,807 | 60,855 | 156 against 160 |
| Decode 65,536 octets | 701,900 | 957,175 | 156 against 160 |

The kernel maps 16 blocks at a time, 48 bytes or 64 symbols, as many as four 16-lane vector registers hold, in a loop with a constant trip count. It maps symbols in byte lanes, not wider ones, so a vector register maps as many symbols as it holds bytes. On aarch64, LLVM vectorizes that loop whole, and interleaved loads and stores move the bytes and symbols between memory and the vector registers. Mapped one block at a time, LLVM gathered a block's values from the general-purpose registers into a vector register through `FMOV` (general), which Arm doesn't list among the instructions with data-independent timing. The bytes or symbols after the last whole chunk go through a chunk buffer, so every input runs the same vector code. The whole-chunk functions aren't inlined, so the whole chunks and the last part share one copy of it, and a 2-octet encode or decode costs about as much as a 32-octet one. The decode moves each block's value word out of the vector registers through `ct_choice::hide`, which LLVM compiles to a `UMOV` per word, ORs the words in a general-purpose register and tests the result once.

`ops` also runs `ct-base64` beside the crates it replaced in anon-rpc: `base64ct` 1.8.3, which Arti's `tor-netdoc` 0.49 decodes with, and `base64` 0.23.1 and 0.22.1, which anon-rpc and anon-rpc-wire used before it. Each operation decodes to or encodes into a new buffer. The cases are `ours`, `base64ct`, `base64-0.22` or `base64-0.23` with `r64-<form>-<decode|encode>-<octets>`, where the form is `tor-arg`, `tor-object`, `std`, `std-nopad` or `url-nopad`:

```sh
cargo build --release --manifest-path libs/ct/bench/Cargo.toml
libs/ct/bench/target/release/measure ours:r64-tor-arg-decode-32 base64ct:r64-tor-arg-decode-32
```

On 20 December 2026, at load averages near 17, the instructions per operation were:

| Operation | `ct-base64` | Replaced crate |
|---|---:|---:|
| Tor argument, 20 octets, against `base64ct` | 1,188 | 1,295 |
| Tor argument, 32 octets, against `base64ct` | 1,188 | 1,493 |
| Tor argument, 64 octets, against `base64ct` | 1,608 | 1,570 |
| Tor object, 140 octets, against `base64ct` | 2,205 | 2,461 |
| Tor object, 256 octets, against `base64ct` | 3,611 | 3,035 |
| Tor object, 1,024 octets, against `base64ct` | 11,299 | 8,685 |
| Decode 32 octets, against `base64` 0.23.1 | 1,206 | 836 |
| Decode 4,096 octets, against `base64` 0.23.1 | 41,998 | 32,388 |
| Decode 65,536 octets, against `base64` 0.23.1 | 657,893 | 507,371 |
| Encode 32 octets, against `base64` 0.23.1 | 933 | 858 |
| Encode 4,096 octets, against `base64` 0.23.1 | 9,699 | 23,860 |
| Encode 65,536 octets, against `base64` 0.23.1 | 140,578 | 369,909 |

The unpadded and URL-safe forms are within 1% of the standard one, and `base64` 0.22.1 within 2% of 0.23.1. `base64` decodes through a table indexed by the symbol, which this crate's constant-time design rules out. The padding-optional decode adds nothing measurable to the decode it picks.

Tor's documents carry keys, digests and certificates in the standard alphabet without padding, and Arti's `tor-netdoc` 0.49 reads and writes them with `base64ct` 1.8.3. The benchmark also runs `Alphabet::StandardUnpadded` against the `Base64Unpadded` of `base64ct` and against `STANDARD_NO_PAD` of `base64` 0.23.1, the most used base64 crate, whose decode looks symbols up in a table and so isn't constant time. On the same machine on 2026-12-20, at a load average near 7, the least of five runs took these cycles:

| Operation | `ct-base64` | `base64ct` | `base64` |
|---|---:|---:|---:|
| Encode 32 octets | 46 | 63 | 31 |
| Encode 43 octets | 52 | 85 | 43 |
| Encode 300 octets | 131 | 306 | 275 |
| Encode 1,400 octets | 543 | 1,305 | 1,222 |
| Decode 32 octets | 189 | 206 | 97 |
| Decode 43 octets | 193 | 264 | 110 |
| Decode 300 octets | 746 | 646 | 375 |
| Decode 1,400 octets | 2,849 | 2,556 | 1,396 |

`ct-base64` encodes faster than both from 300 octets and faster than `base64ct` at every length. It decodes a 32-octet key or digest faster than `base64ct`, and slower from 300 octets. `base64` decodes about twice as fast at every length. The unpadded alphabet adds no work over the padded one: both run the kernel above.

## License

MIT OR Apache-2.0.

[`Choice`]: https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ct
[`Wipe`]: https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ct
[`Secret`]: https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ct
