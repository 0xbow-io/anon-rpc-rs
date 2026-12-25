#!/usr/bin/env bash
# json's Lean development: the Charon and Aeneas extraction of the frame stack (src/stack.rs), the
# text scan (src/scan.rs), the writer (src/ser.rs), the text parser with the decoders it serves
# (src/read.rs, src/de.rs, src/impls.rs), the `Value` decoder and the `Value` and `Map` encoders
# (src/value.rs, src/value/decode.rs, src/map.rs), every proof and the axiom list, through the
# workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Json
CRATE=$(dirname "$LEAN_PACKAGE")
# The extraction roots: the bounded frame stack every walk over a JSON value keeps (src/stack.rs),
# the scan the parser reads through (src/scan.rs), the writer's digits and escape table, and the
# text parser: `from_slice`, the struct and tuple decoders a derived decoder calls, and the
# decoders of src/impls.rs (Charon names an impl for a primitive or an array only through its
# module, so the module is the root and every impl no text decoder here reads is left out), the
# `Value` decoder and its `Decode`, and the `Value` encoder with `encode_string`, which the
# `Map` encoder is reached through.
readonly START_FROM=(
  crate::stack::Stack::push crate::stack::Stack::pop crate::stack::Stack::last_mut
  crate::stack::Stack::is_full crate::stack::Stack::depth
  '{impl core::default::Default for crate::stack::Stack<_>}::default'
  crate::scan::value_end crate::scan::escape crate::scan::digits crate::scan::decimal
  crate::ser::escape_of
  crate::from_slice crate::read::Parser::peek crate::de::decode_struct_into
  crate::de::decode_members crate::de::decode_slots crate::de::unit_variant_text
  crate::de::decode_tuple_into
  crate::de::take crate::de::fix
  crate::impls
  crate::value::decode::decode_value '{impl crate::de::Decode for crate::value::Value}'
  '{impl crate::ser::Encode for crate::value::Value}::encode' crate::encode_string
)
# Kani proves ct-hex's nibble on every byte (src/scan/proofs.rs), and Json/FunsExternal.lean
# states what it proves; the word search, the eight digits and a key's word compare are extracted
# and Json/Proofs/Words.lean proves them. A text parser never walks a `Value` or its tree,
# never checks a value as serde's buffered content would; it values a float through
# `f64_from_parts`, which Aeneas can't extract; its errors' messages
# and positions no theorem reads; `vec_up_to` checks a capacity, which Aeneas doesn't model;
# `insert_at` is `Vec::insert`, which Aeneas's library refuses at the length, where std inserts. A
# finite float's text is Ryu's shortest round trip, which no model computes: `write_finite_f64` and
# `write_finite_f32` stay opaque and a theorem over a written float names its text as a premise.
# `Number`'s `From` impls and `as_f64` are a match on float bits, and the default `encode_value`
# of `Encode`, which `Value` overrides, is never called on a `Value`. `Map`'s iterator is a macro
# over the small map's slice iterator and `btree_map::Iter`, and Charon doesn't extract the
# closure it maps with. The writers of src/impls.rs no theorem here reads, nor `MapKey`.
# Json/FunsExternal.lean says what each of these is.
CHARON_ARGS=(--opaque crate::tree --opaque 'crate::de::_::names'
  --opaque crate::de::ordered_fields --opaque crate::de::struct_from_value
  --opaque crate::de::value_elements --opaque crate::de::unsigned_value
  --opaque 'crate::error::_::custom' --opaque 'crate::error::_::missing_field'
  --opaque 'crate::error::_::duplicate_field' --opaque 'crate::error::_::unknown_field'
  --opaque 'crate::error::_::unknown_variant' --opaque 'crate::error::_::invalid_type'
  --opaque 'crate::error::_::invalid_value' --opaque 'crate::error::_::invalid_length'
  --opaque 'crate::error::_::at' --opaque 'crate::error::_::locate'
  --opaque 'crate::error::_::without_offset' --opaque 'crate::error::_::message'
  --opaque crate::number::f64_from_parts --opaque 'crate::read::_::check_value' --opaque 'crate::read::_::release'
  --opaque crate::bounded::vec_up_to --opaque crate::bounded::insert_at
  --opaque crate::de::members_from_value
  --opaque 'crate::de::_::unknown_field'
  --opaque crate::number::write_finite_f64 --opaque crate::number::write_finite_f32
  --opaque 'crate::value::_::encode_value' --opaque 'crate::map::_::next'
  --opaque 'crate::map::_::next_back' --opaque 'crate::number::_::from'
  --opaque 'crate::number::_::as_f64'
  --exclude 'crate::impls::{impl json::ser::Encode for _}'
  --exclude '{impl json::impls::MapKey for _}'
  --exclude crate::impls::pair)
for type in 'alloc::boxed::Box<_, _>' 'alloc::borrow::Cow<_>' char bool u8 u16 u32 usize i8 i16 \
  i32 i64 isize u128 i128 std::path::PathBuf 'core::num::nonzero::NonZero<_>' f64 f32 \
  'alloc::sync::Arc<_, _>' 'alloc::rc::Rc<_, _>' 'alloc::collections::btree::set::BTreeSet<_, _>' \
  'alloc::collections::btree::map::BTreeMap<_, _, _>'; do
  CHARON_ARGS+=(--exclude "{impl json::de::Decode for $type}")
done
readonly CHARON_ARGS
# Json/TypesExternal.lean and Json/FunsExternal.lean define each, as the Rust documents it: a
# `BTreeMap` as its entries in key order, its iterator and entries as what is left of them, and
# Json/LoopMono.lean proves `loop` monotone, which the encoders' `partial_fixpoint` needs.
readonly EXTERNAL_TYPES=(alloc.collections.btree.map.BTreeMap alloc.collections.btree.map.Iter
  alloc.collections.btree.map.entry.OccupiedEntry alloc.collections.btree.map.entry.VacantEntry
  alloc.string.FromUtf8Error core.array.iter.IntoIter core.str.error.Utf8Error tree.Tree)
readonly EXTERNAL_FUNS=(Array.Insts.CoreConvertTryFromVecVec.try_from
  Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  Char.Insts.CoreConvertFromU8.from I32.Insts.CoreConvertFromU8.from
  Pair.Insts.CoreCmpPartialEqPair.eq Pair.Insts.CoreFmtDebug.fmt
  Shared0Slice.Insts.CoreDefaultDefault.default Shared0Str.Insts.CoreDefaultDefault.default
  Shared0T.Insts.CoreFmtDisplay.fmt Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand
  Shared0U8.Insts.CoreOpsBitBitOrU8U8.bitor
  SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  Slice.Insts.CoreCmpOrd.cmp Str.Insts.AllocBorrowToOwnedString.to_owned Str.Insts.CoreCmpOrd.cmp
  Str.Insts.CoreCmpPartialEqStr.eq Str.Insts.CoreCmpPartialOrdStr.partial_cmp
  Str.Insts.CoreFmtDisplay.fmt U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref alloc.borrow.Cow.into_owned
  alloc.collections.btree.map.BTreeMap.contains_key alloc.collections.btree.map.BTreeMap.entry
  alloc.collections.btree.map.BTreeMap.insert alloc.collections.btree.map.BTreeMap.iter
  alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair.from_iter
  alloc.collections.btree.map.entry.Entry.or_insert alloc.fmt.format
  alloc.string.String.Insts.CoreBorrowBorrowStr.borrow alloc.string.String.Insts.CoreCmpOrd.cmp
  alloc.string.String.Insts.CoreCmpPartialEqString.eq
  alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp
  alloc.string.String.Insts.CoreDefaultDefault.default
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  alloc.string.String.Insts.Ct_wipeWipeWipe.wipe alloc.string.String.as_str
  alloc.string.String.capacity alloc.string.String.clear alloc.string.String.from_utf8
  alloc.string.String.len alloc.string.String.new alloc.string.String.push
  alloc.string.String.push_str alloc.string.String.reserve alloc.string.String.shrink_to_fit
  alloc.string.String.with_capacity
  alloc.string.ToString.Blanket.to_string alloc.vec.Vec.Insts.CoreDefaultDefault.default
  alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
  alloc.vec.Vec.as_slice alloc.vec.Vec.capacity alloc.vec.Vec.pop alloc.vec.Vec.split_off
  alloc.vec.Vec.truncate
  alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.size_hint bounded.insert_at bounded.vec_up_to
  core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next core.bool.Bool.then_some
  core.char.methods.Char.REPLACEMENT_CHARACTER core.char.methods.Char.from_u32
  core.cmp.Ordering.is_lt core.convert.TryFromTUNever.Blanket.try_from core.f64.F64.is_finite
  core.hint.must_use core.iter.traits.iterator.Iterator.position.default
  core.iter.traits.iterator.Iterator.size_hint.default core.mem.size_of core.mem.take
  core.num.I64.unsigned_abs core.num.U64.trailing_zeros core.num.U8.is_ascii
  core.num.U8.is_ascii_digit core.num.Usize.saturating_mul
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.and_then
  core.option.Option.as_deref core.option.Option.as_mut core.option.Option.map_or
  core.option.Option.unwrap_or_default core.option.OptionShared0T.copied core.result.Result.err
  core.result.Result.ok core.result.Result.unwrap_or_default core.slice.Slice.binary_search_by
  core.slice.Slice.first core.slice.Slice.first_chunk core.slice.Slice.is_sorted_by core.slice.Slice.last
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.size_hint core.str.Str.as_bytes
  core.str.Str.get core.str.Str.len core.str.converts.from_utf8
  core.str.error.Utf8Error.valid_up_to ct_hex.digit ct_hex.nibble de.Fields.unknown_field.default
  de.StructTable.unknown_field de.members_from_value de.struct_from_value de.unsigned_value
  de.value_elements error.Error.at error.Error.custom error.Error.duplicate_field
  error.Error.invalid_length error.Error.invalid_type error.Error.invalid_value error.Error.locate
  error.Error.missing_field error.Syntax.message
  map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next
  number.Number.Insts.CoreConvertFromNum.from number.Number.as_f64 number.f64_from_parts
  number.write_finite_f64 read.Parser.check_value read.Parser.release
  tree.Tree.array_len tree.Tree.enter
  tree.Tree.invalid_type tree.Tree.leave tree.Tree.next_element tree.Tree.next_key tree.Tree.peek
  tree.Tree.take tree.Tree.take_if_null tree.Tree.take_if_string tree.Tree.take_if_unsigned
  tree.Tree.take_number tree.Tree.take_string tree.Tree.take_value)
# wasm32 writes a short escape with one `push_str` of `short_escape` instead of two `push`es
# (ser.rs, `Writer::escape`); Json/Proofs/Wasm32.lean proves the two write the same text. Its
# `decode_slots` casts to `dyn FieldSlots`, which Aeneas can't translate, so it isn't extracted.
# Inside `json.wasm32`, `push_str` and `Writer::unicode_escape`, which has no `#[cfg]`, resolve to
# the host's, in Json/FunsExternal.lean and Json/Funs.lean. Aeneas prints `short_escape`'s `"\\\""`
# as `"\\""`, which doesn't parse, so Json/Wasm32/FunsExternal.lean states its seven arms.
readonly EXTRACTIONS=(Wasm32)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_NAMESPACE=json.wasm32
readonly Wasm32_START_FROM=(crate::ser::Writer::escape)
readonly Wasm32_CHARON_ARGS=(--opaque 'crate::ser::_::unicode_escape' --opaque crate::ser::short_escape)
readonly Wasm32_HOST_TYPES=(ser.Writer)
readonly Wasm32_EXTERNAL_TYPES=()
readonly Wasm32_EXTERNAL_FUNS=(alloc.string.String.push_str ser.Writer.unicode_escape
  ser.short_escape)

lean_check "$@"
