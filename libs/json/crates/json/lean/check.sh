#!/usr/bin/env bash
# json's Lean development: the Charon and Aeneas extraction of the frame stack (src/stack.rs), the
# text scan (src/scan.rs), the writer's escape table (src/ser.rs) and the text parser with the
# decoders it serves (src/read.rs, src/de.rs, src/impls.rs), every proof and the axiom list, through
# the workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Json
CRATE=$(dirname "$LEAN_PACKAGE")
# The extraction roots: the bounded frame stack every walk over a JSON value keeps (src/stack.rs),
# the scan the parser reads through (src/scan.rs), the writer's digits and escape table, and the
# text parser: `from_slice`, the struct and tuple decoders a derived decoder calls, and the
# decoders of src/impls.rs (Charon names an impl for a primitive or an array only through its
# module, so the module is the root and every impl no text decoder here reads is left out).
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
)
# Kani proves the eight-byte search on every word, ct-hex's nibble on every byte, the value of
# every eight digits and a key's word compare (src/scan/proofs.rs, src/read/proofs.rs), and
# Json/FunsExternal.lean states what it proves. A text parser never walks a `Value` or its tree,
# never checks a value as serde's buffered content would; it values a float through
# `f64_from_parts`, which Aeneas can't extract; its errors' messages
# and positions no theorem reads; `vec_up_to` checks a capacity, which Aeneas doesn't model. Json/FunsExternal.lean says
# what each of these is.
CHARON_ARGS=(--opaque crate::scan::first_escape --opaque crate::read::eight_digits
  --opaque crate::value --opaque crate::tree --opaque 'crate::de::_::names'
  --opaque crate::de::ordered_fields --opaque crate::de::struct_from_value
  --opaque crate::de::value_elements --opaque crate::de::unsigned_value
  --opaque 'crate::error::_::custom' --opaque 'crate::error::_::missing_field'
  --opaque 'crate::error::_::duplicate_field' --opaque 'crate::error::_::unknown_field'
  --opaque 'crate::error::_::unknown_variant' --opaque 'crate::error::_::invalid_type'
  --opaque 'crate::error::_::invalid_value' --opaque 'crate::error::_::invalid_length'
  --opaque 'crate::error::_::at' --opaque 'crate::error::_::locate'
  --opaque 'crate::error::_::without_offset' --opaque 'crate::error::_::message'
  --opaque crate::number::f64_from_parts --opaque 'crate::read::_::check_value' --opaque 'crate::read::_::release'
  --opaque crate::bounded::vec_up_to --opaque crate::de::members_from_value
  --opaque crate::read::word_hit --opaque crate::read::predicted_name
  --opaque 'crate::de::_::unknown_field'
  --exclude '{impl json::ser::Encode for _}' --exclude '{impl json::impls::MapKey for _}'
  --exclude crate::impls::pair)
for type in 'alloc::boxed::Box<_, _>' 'alloc::borrow::Cow<_>' char bool u8 u16 u32 usize i8 i16 \
  i32 i64 isize u128 i128 std::path::PathBuf 'core::num::nonzero::NonZero<_>' f64 f32 \
  'alloc::sync::Arc<_, _>' 'alloc::rc::Rc<_, _>' 'alloc::collections::btree::set::BTreeSet<_, _>' \
  'alloc::collections::btree::map::BTreeMap<_, _, _>'; do
  CHARON_ARGS+=(--exclude "{impl json::de::Decode for $type}")
done
readonly CHARON_ARGS
# Json/TypesExternal.lean and Json/FunsExternal.lean define each, as the Rust documents it.
readonly EXTERNAL_TYPES=(core.str.error.Utf8Error tree.Tree value.Value value.decode.Pools)
readonly EXTERNAL_FUNS=(Array.Insts.CoreConvertTryFromVecVec.try_from
  Char.Insts.CoreConvertFromU8.from I32.Insts.CoreConvertFromU8.from
  Shared0Str.Insts.CoreDefaultDefault.default Shared0T.Insts.CoreFmtDisplay.fmt
  Shared0U8.Insts.CoreOpsBitBitOrU8U8.bitor
  SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  Str.Insts.AllocBorrowToOwnedString.to_owned Str.Insts.CoreCmpPartialEqStr.eq
  Str.Insts.CoreFmtDisplay.fmt U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref alloc.borrow.Cow.into_owned alloc.fmt.format
  alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
  alloc.string.String.Insts.CoreDefaultDefault.default
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  alloc.string.String.Insts.Ct_wipeWipeWipe.wipe alloc.string.String.as_str
  alloc.string.String.capacity alloc.string.String.clear alloc.string.String.len
  alloc.string.String.new alloc.string.String.push alloc.string.String.push_str
  alloc.string.String.shrink_to_fit alloc.string.ToString.Blanket.to_string
  alloc.vec.Vec.pop bounded.vec_up_to
  core.char.methods.Char.REPLACEMENT_CHARACTER core.char.methods.Char.from_u32
  core.convert.TryFromTUNever.Blanket.try_from core.hint.must_use core.mem.size_of core.mem.take
  core.num.U8.is_ascii core.num.U8.is_ascii_digit
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.and_then
  core.option.Option.as_mut core.option.Option.map_or core.option.Option.unwrap_or_default
  core.option.OptionShared0T.copied core.result.Result.ok
  core.str.Str.as_bytes core.str.Str.get core.str.Str.len core.str.converts.from_utf8
  core.str.error.Utf8Error.valid_up_to ct_hex.nibble de.Fields.unknown_field.default
  de.StructTable.unknown_field de.members_from_value de.struct_from_value de.unsigned_value
  de.value_elements error.Error.at error.Error.custom error.Error.duplicate_field
  error.Error.invalid_length error.Error.invalid_type error.Error.invalid_value error.Error.locate
  error.Error.missing_field error.Syntax.message number.f64_from_parts read.Parser.check_value
  read.Parser.release read.eight_digits read.predicted_name read.word_hit scan.first_escape
  tree.Tree.array_len tree.Tree.enter tree.Tree.invalid_type tree.Tree.leave tree.Tree.next_element
  tree.Tree.next_key tree.Tree.peek tree.Tree.take tree.Tree.take_if_null tree.Tree.take_if_string
  tree.Tree.take_if_unsigned tree.Tree.take_number tree.Tree.take_string value.decode.Pools.new)

lean_check "$@"
