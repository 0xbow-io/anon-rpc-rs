# json

json is a JSON codec that reads, writes and reports errors as `serde_json` 1.0 does, with no third-party dependencies. It reads text into typed values through the `Decode` trait and writes them through `Encode`, with a `Value` tree, `RawValue` for text kept as written, and the `json!` macro.

`provisional-json` is a provisional package name. Dependents name the crate `json` through `package =`, and its library name is `json`, so the final name changes only manifests.

```rust
let text = r#"{"protocol": "groth16", "pi_a": ["1", "2", "1"]}"#;
let value: json::Value = json::from_str(text).expect("one JSON value");
assert_eq!(value["protocol"], "groth16");
assert_eq!(json::encode_string(&value), r#"{"pi_a":["1","2","1"],"protocol":"groth16"}"#);
```

## Matching serde_json

For the same input, json gives the same answer as `serde_json`, except in the cases that the changelog lists under [Known differences](CHANGELOG.md#known-differences):

- The text it writes, compact or pretty, with the same escapes and float layout.
- The values it reads. Integers and floats take the values `serde_json` gives them without its `float_roundtrip` feature, and an object keeps its entries in key order, as the `serde_json` default `Map` does.
- The error for text it refuses: the same category, message, line and column.

The text it reads is RFC 8259's, and `Value::pointer` reads an RFC 6901 JSON Pointer. `from_str_with_ignored` reports the path of the last ignored key as `serde_ignored` does, except inside an internally tagged enum's variant: there it names the last key the variant passed over, where `serde_ignored` reports none, because serde reads the variant from buffered content.

A type implements `Decode` and `Encode` by hand, or through a derive that its user supplies. `de::decode_struct` reads a struct's object field by field against a `de::StructShape`, which names the fields, the keys an unknown key's error lists, how a key maps to a field, and whether an unknown key fails.

## Features

| Feature | What it adds |
| --- | --- |
| `invariant-checks` | The codec's expensive internal invariant checks, for simulation and fuzzing. |

## Bounds

Every walk over a JSON value keeps a bounded frame stack, so input nested past 128 levels fails as it fails the `serde_json` recursion limit. `bounded::vec_up_to` pre-allocates only under a named maximum, so an untrusted length can't make a decoder allocate past it. A sequence reserves at most 1 MiB, serde's `cautious` size-hint bound, so a reservation matches serde's.

## Secrets in text

The host can pass a secret as JSON text, such as a passphrase. The parser keeps the last short escaped string it read for the next one and wipes it when it replaces or drops it. Whether a byte needs an escape is a comparison, not a table lookup, so a string's bytes never become a memory address. An error's message can quote input values, so `Error::redacted_detail` gives the failure without it, naming a repeated key only when the key is a plain name of at most 64 bytes.

## Assurance

The codec's checks are proofs on its scan of the text, bounded proofs on its tables, and a comparison of every result with `serde_json`:

- **Lean proofs on the scan.** `crates/json/lean` holds the proofs for `src/scan.rs` and `src/stack.rs`, on the code that Charon and Aeneas extract. `value_end`, which skips a value and finds the text of a `RawValue`, reads every RFC 8259 value to its end at any depth, and reads nothing else. The same holds for numbers, strings and escapes, and an escape gives the character that the RFC assigns to it. `digits` reads an integer's value or stops at the digit that takes it past a `u64`, and `decimal` writes a `u64` with no leading zeros. The frame stack fills at exactly its bound and refuses the push past it.
- **Lean proofs on the typed readers.** `from_slice_sound` in `crates/json/lean/Json/Proofs/Whole.lean` states that wherever `from_slice` answers `Ok`, the bytes are an RFC 8259 JSON text, and the answer is what the text's value denotes. The text is space, one value, and space. `Den` in `lean/Json/Proofs/Denote.lean` gives every value a `JVal`, and `Den.unique` and `Document.unique` in `lean/Json/Proofs/Unique.lean` state that the grammar is unambiguous: a value denotes one `JVal`, and a text one value. `from_slice_sound_unique` restates `from_slice_sound` of that one value. `text_number_sound` in `lean/Json/Proofs/Number.lean` states that a number read takes RFC 8259's `number` and answers the value `serde_json` gives it: a `u64` for a positive integer within one, an `i64` for a negative integer within one, and otherwise the float that `f64_from_parts` makes of the significand and exponent that `FloatParts` takes from the digits. The readers for `String`, `u64`, `Option`, `Vec`, arrays, and structs through `Fields` and `Elements` each carry such a theorem. A string reads as the UTF-8 its escapes stand for. A struct reads an object or an array. In an object, each key that the struct knows sets its field at most once, and the reader skips other keys unless the struct denies unknown fields. An array holds exactly the struct's fields, in order. For a `Fields` that keeps one slot per field, `slots_sound` in `lean/Json/Proofs/Slots.lean` states that each slot holds the value of the one member whose name or alias selects its field. Where no member's name does, the slot is left as it started. Names compare as the strings their escapes stand for, which one text fixes (`Unescapes.unique`). So the theorem covers a `Fields` written as a type. Derived decoders read through `decode_members`, the members reader that all of them share. On the web `decode_slots` reads every struct through its one `dyn FieldSlots` instance. The generic theorems hold for that instance, but Aeneas can't extract the cast that makes it. `members_sound` and `members_slots_sound` in `lean/Json/Proofs/Members.lean` state the same of it, for a struct table that `TableSpec` describes and slots that `SlotsSpec` describes. `index_spec` computes a table's index from its data, so `TableSpec.of_scan` describes a concrete table after each predicted field's words are checked. `unit_variant_text_sound` states that a unit enum's whole-text read gives a variant only for one quoted name with whitespace around it, and only the variant its table gives that name. A key that the reader predicts is compared as words, and is taken only where its octets spell the field's name and closing quote. `word_spells` proves this from the word compare's byte-by-byte definition. A struct that flattens a field, or whose fields name a generic type, keeps the closure form, which the extraction doesn't reach.
- **Lean proofs on `Value`.** `from_slice::<Value>` always answers, given that `f64_from_parts` returns finite floats. It answers `Ok` exactly when the bytes are UTF-8 and an RFC 8259 text that nests at most 127 deep, repeats no name in an object, and holds only numbers that fit a `u64`, an `i64` or a finite float. `encode_round_trip` in `lean/Json/Proofs/Encode.lean` states that what `encode_string` writes for a `Value` within those bounds is such a text, denotes the value, and reads back as a value that denotes the same. The text of a float comes from `write_finite_f64`, which the extraction leaves out, so the theorem takes as a premise that this text reads back as the float.
- **Lean proofs on the word scans.** `lean/Json/Proofs/Words.lean` proves the eight-byte search for an escape, the read of eight digits at once and the compare of a key with a predicted name against their byte-by-byte definitions. `lean/Json/Proofs/Wasm32.lean` proves that wasm32's writer writes the same escapes as other targets.
- **Kani proofs.** `cargo kani -p provisional-json` checks the value of every hexadecimal digit, which the Lean proofs assume. It also checks the eight-byte search for an escape and the read of eight digits at once on every word. The float writer tries `long_decimal` when its quick check fails, and the proofs check it against what the slow path prints: the nearest decimal at the places it's given, ties to even, where that decimal reads back as the float, and none otherwise. `long_decimal` writes the float times the power of ten as an integer. Kani checks the rounding of that integer for every integer, scale and distance, and the arithmetic that makes it for every float from 1e-5 up to 1e15 at each count of places that `plain_decimal` passes. It also checks that each escape the writer makes reads back as its byte, that wasm32's writer pushes the same two characters for each short escape as other targets, and that the parser and the value tree refuse input exactly at the depth bound.
- **Comparison with serde_json.** The workspace in `fuzz/` generates JSON text, damages some of it, and reads it as a `Value`, as typed values and as skipped values. It also writes strings, integers and floats from random bits. Every value, text and error must match what `serde_json` gives, its line and column included. Nine planted bugs, such as an error one byte off and a float rounded the wrong way, must each be caught. The workspace compiles the codec's sources a second time as `fuzz/reference`, whose `serde-reference` feature adds `Serialize` and `Deserialize` for the codec's types, so the root workspace never resolves `serde`.

  ```sh
  cargo run --release --locked --manifest-path libs/json/fuzz/Cargo.toml --example replay -- --seed 1 --digest cf77fa20b51a6995
  cargo run --release --locked --manifest-path libs/json/fuzz/Cargo.toml --example replay -- --seed 2 --digest f23fcb92ccf431fc
  ```

The extracted code keeps to the shapes Charon and Aeneas translate. A loop ends before it handles an overflow. A generic decoder uses `match` where `?` or `map_err` ties the error type's universe to the value's. A struct's key table is a constant of a type, not a borrowed static, and no loop carries a `'static` borrow. The pair decoder, which takes a closure, sits in a module that the extraction leaves out.

The Lean proofs assume that the text is at least 8 bytes shorter than the largest `usize`, which holds for every Rust slice. They work on bytes, so that a string's other characters are valid UTF-8 comes from Rust's `str`. The typed readers' theorems cover the texts they accept, and `Value`'s also the texts it refuses. `from_value`, `from_value_ref` and `from_value_with_ignored` walk a `Value` with a decoder of their own, which the theorems don't reach. For every value without a float, the fuzz replay checks that the walk gives what the text readers give for the value's text. A float's value is outside the theorems on either path. Where a value's text is at hand, `from_str_as_value` reads it with the text decoder and falls back to `from_value` of the text's `Value` only when that read fails. Its answer is the one `from_value` gives, with four exceptions. It keeps the text of a `RawValue` field as written and reads an integer past 64 bits exactly. Among the members it skips, it takes one nested past the depth bound of a `Value` and a repeated key, as `from_str` does. `RawSpan` and `RawMembers` borrow the text of a value, and of each member or element, at the bounds that `value_end` finds, and `RawSpan::decode` reads a span with the same readers. `RawMembers` refuses a repeated key with the error that reading a `Value` gives. The text that the writer gives for a type other than `Value` rests on the comparison. `crates/json/lean/Json/FunsExternal.lean` models a read of a buffered value as failing, so the theorems cover only reads that take none. An internally tagged or untagged enum's variant and a flattened struct read their fields from one. It states `f64_from_parts`, the one float computation of a read, in Lean's `Float`, which assumes that the conversion, products, quotients and tests are binary64's, rounding to nearest with ties to even as Rust's `f64` does. No theorem rests on the values they compute. Which texts the typed readers refuse, the positions in errors, those reads, and the layout of floats rest on the comparison.

## Performance

`bench/` counts the instructions of one call on an Apple M5 Max, beside `serde_json` 1.0.157. Each text is an array of 64 records, strings or numbers:

| Call | json | serde_json |
| --- | ---: | ---: |
| Read a `Value` | 684,493 | 682,377 |
| Read a `RawValue` | 130,392 | 300,868 |
| Read the elements as `RawSpan` values | 295,457 | 324,812 |
| Check a value's text | 375,708 | 682,224 |
| Read strings | 41,224 | 43,147 |
| Read strings with escapes | 84,180 | 86,313 |
| Read integers | 14,989 | 20,322 |
| Write a `Value` | 184,578 | 198,700 |
| Write strings with escapes | 32,397 | 31,823 |
| Write floats of at most 15 digits | 17,875 | 17,857 |
| Write floats of 16 and 17 digits | 42,745 | 19,254 |

A float of 16 or 17 digits takes about twice the instructions of `serde_json`.

This implementation is unaudited. Get an external audit before you use it in production.

## License

MIT OR Apache-2.0.
