# Changelog

## [Unreleased]

The json library has no release, and its API might change before 0.1.0.

### Added

- The codec, moved from this repository's SDK, which gives the text, values and errors of `serde_json` 1.0. It has `Decode`, `Encode`, `Parser`, `Writer`, `Value`, `Map`, `Number`, `RawValue` and `CanonicalJson`, the `json!` macro, and the `from_*`, `to_*` and `encode_*` functions.
- The `serde-reference` feature, the differential-oracle build with the serde bridge and `via_serde`, and the `invariant-checks` feature.
- The `Fields` and `Elements` traits, and `de::decode_struct_into`, `de::decode_tuple_into` and `de::decode_elements_into`, which read a struct, tuple or array into a type that owns its state, in place of a closure.
- `de::StructTable`, `de::FieldSlots` and `de::decode_members`: one members reader for every derived struct, which reads the keys against a table of data and fills the struct's slots by field index.
- `RawSpan`, a value's text borrowed from the input, and `RawMembers`, an object's members as names and spans, which refuses a repeated key as reading a `Value` does. The proved `value_end` sets the bounds of each span. A caller can read one member to choose a path, then decode the text with the proved readers and no `Value` between. Reading a 64-record array as spans takes 295,457 instructions, against 324,812 for a `Vec<&RawValue>` read by `serde_json`.
- `from_str_as_value`, which reads a text with the text decoder and, only where that read fails, reads it as a `Value` and calls `from_value`. It gives what `from_value(from_str::<Value>(text)?)` gives, except that it keeps a `RawValue` field and an integer past 64 bits as written. Like `from_str`, it also takes a skipped member nested past the depth bound and a repeated key among the skipped members. It costs what `from_str` costs when the read succeeds: 70,363 instructions per call on the benchmark record, against 144,704 for the read through a `Value`.

### Changed

- The codec reads and writes the hex digits of `\u` escapes with the ct library's `ct-hex` in place of its own digit table and match. The text and errors are unchanged.
- Skipping a value takes 4% fewer instructions, writing a `Value` 34% fewer and reading one 4% fewer. Strings with escapes take 16% fewer to read and 6% fewer to write.
- The text paths of struct, array, string, integer and `Option` decoding are plain functions and loops that Charon and Aeneas extract. A struct takes 2% to 3% fewer instructions to read, and strings 2% to 6% fewer.
- The reads of numbers with a fraction, an exponent, a minus sign or more than 64 bits are loops that Charon and Aeneas extract, and the Lean proofs cover them. The values and errors are unchanged.
- `de::decode_struct_ordered` takes a `StructTable` in place of `de::KeyOrder`, which is gone. A derived struct reads its object up to 1.4% faster on native targets. On the web every struct shares one copy of the members loop, through `de::decode_slots`, and the package shrinks 0.8% under brotli.
- `de::unit_variant_text` reads a variant's name against a `StructTable` of the enum's names in place of `de::Names`, and `StructTable::index_bytes` looks up a key's octets.
- `de::TaggedShape` has a `count` field, the number of variants, which bounds a tag given as a variant index. Its `variants` list, like those of `ExternalShape`, `AdjacentShape` and `Names`, holds each variant's name and aliases in sorted order.
- `de::StructShape` has an `expected` field, the keys an unknown field's error lists: each field's name and aliases in sorted order. Its `fields` list holds one name for each field, which a duplicate field's error reports, and `StructTable::keys` holds each field's keys in the same order as `expected`.
- `from_value_with_ignored` takes the value by reference. The walk of `from_value` and `from_value_ref` is outside the Lean theorems. For every value without a float, the fuzz replay and the SDK's serde parity tests check that the walk gives what the proved text readers give for the value's text.

### Fixed

- A float that lies halfway between its two shortest decimals is written with the even one, as `serde_json` and JavaScript write it: `14092705223842.0625` gives `14092705223842.062`. The codec used to write `14092705223842.063`.
- A pair `(A, B)` refuses an array of more than two elements as `serde_json` refuses it: from text at the trailing element, `trailing characters at line 1 column 8` for `[1,"a",2]`, and from a `Value` by the array's length, `invalid length 5, expected fewer elements in array` for five elements. The codec used to report `invalid length 3` for both, whatever the array held.
- A struct read from a `Value` refuses a field met through both its name and an alias, as `serde_json` does. Where `""` is an alias of `b`, `{"a":1,"b":null,"":null}` gives ``duplicate field `b` ``. The codec used to read the later of the two.
- `to_value` and `encode_value` of a derived type hold each float as written, as `serde_json::to_value` does. A struct whose field holds `9.273853454104845e26` gives that float, where the codec used to read it back from its digits as `9.273853454104843e26`. An `f32` is widened to `f64`, as `serde_json` holds it, and a float in a `RawValue` is still read from its digits, as `serde_json` reads it.
- An unknown variant's error lists each variant's name and aliases, in sorted order, as `serde` lists them. For `enum E { #[serde(alias = "Next")] Second }`, `"Third"` gives ``unknown variant `Third`, expected `Next` or `Second` ``. The SDK's derive used to list the names alone.
- An unknown field's error lists each field's name and aliases in sorted order, with the fields in declaration order, as `serde` lists them. Where `zone` has the alias `after` and unknown fields are denied, `{"other":1}` gives ``unknown field `other`, expected `after` or `zone` ``. The SDK's derive used to list each name before its aliases.
- A generic struct, or one whose names don't fit a key table, reports the right field when a `Value` gives it through both its name and an alias. Where `zone` has the alias `after`, and `middle`, declared next, has the alias `a_first`, `{"a_first":2,"middle":2}` gives ``duplicate field `middle` ``. The codec used to report the key at the field's index in the list of names and aliases, here `after`.

### Known differences

The comparison with `serde_json` finds these differences, which the codec keeps:

- From a `Value`, an externally tagged tuple variant given a map reports ``invalid type: map, expected tuple variant External::Pair``, where `serde_json` reports ``invalid type: map, expected tuple variant``. Given an empty array, it reports ``invalid length 0, expected tuple variant External::Pair with 2 elements``, where `serde_json` reports ``invalid type: null, expected tuple variant External::Pair``.
- From text, a field met through its name and then an alias is refused with the key met second. Where `b` has the alias `""`, `{"b":null,"":null}` gives a duplicate field error that names the empty key; `serde_json` gives ``duplicate field `b` ``.
- `RawValue::from_string` keeps the whitespace around the value, which `serde_json` trims.
- `to_value` of text that repeats a key, such as a `RawValue` or a derived value whose tag a payload field shares, gives `Null`, where `serde_json` keeps the later entry.
