/-
The 32-bit field on 32-bit ARM. armv7 compiles `field::radix25`, which the pointer width selects,
as wasm32 does, so the wasm32 proofs of the field (`Ecc25519.Wasm32.Proofs.Backend` and the
modules it imports) are about the same code: `carry_field_armv7` replays each on the 32-bit ARM
extraction for the kernel to check. wasm32's `scalar::mac` is left, because 32-bit ARM compiles
the host's.
-/
import Ecc25519.Armv7.Transport
import Ecc25519.Wasm32.Proofs.Backend

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
carry_field_armv7
  ecc_25519.wasm32.wid ecc_25519.wasm32.limb ecc_25519.wasm32.col ecc_25519.wasm32.digits
  ecc_25519.wasm32.val25 ecc_25519.wasm32.Bounded ecc_25519.wasm32.Carried ecc_25519.wasm32.Loose
  ecc_25519.wasm32.Repr ecc_25519.wasm32.Elem ecc_25519.wasm32.LooseElem
  ecc_25519.wasm32.index_getD ecc_25519.wasm32.fill_step ecc_25519.wasm32.limbs_eq
  ecc_25519.wasm32.u32_lt ecc_25519.wasm32.wid_le ecc_25519.wasm32.wid_two
  ecc_25519.wasm32.limb_lt ecc_25519.wasm32.widths_spec ecc_25519.wasm32.mask26_spec
  ecc_25519.wasm32.mask25_spec ecc_25519.wasm32.mask_spec ecc_25519.wasm32.two_p_spec
  ecc_25519.wasm32.twoP ecc_25519.wasm32.two_p_getD ecc_25519.wasm32.two_p_room
  ecc_25519.wasm32.digits_two_p ecc_25519.wasm32.digits_add ecc_25519.wasm32.digits_congr
  ecc_25519.wasm32.into ecc_25519.wasm32.reduce_loop_spec ecc_25519.wasm32.reduce_spec
  ecc_25519.wasm32.carried_lt ecc_25519.wasm32.reduce_elem ecc_25519.wasm32.add_loop_spec
  ecc_25519.wasm32.add_uncarried_loop_spec ecc_25519.wasm32.sub_loop_spec
  ecc_25519.wasm32.sub_uncarried_loop_spec ecc_25519.wasm32.digits_sub ecc_25519.wasm32.sub_room
  ecc_25519.wasm32.fe_add_spec ecc_25519.wasm32.fe_sub_spec ecc_25519.wasm32.fe_add_uncarried_spec
  ecc_25519.wasm32.fe_sub_uncarried_spec ecc_25519.wasm32.arr10_cases
  ecc_25519.wasm32.index_make10_0 ecc_25519.wasm32.index_make10_1 ecc_25519.wasm32.index_make10_2
  ecc_25519.wasm32.index_make10_3 ecc_25519.wasm32.index_make10_4 ecc_25519.wasm32.index_make10_5
  ecc_25519.wasm32.index_make10_6 ecc_25519.wasm32.index_make10_7 ecc_25519.wasm32.index_make10_8
  ecc_25519.wasm32.index_make10_9 ecc_25519.wasm32.update_make10_0
  ecc_25519.wasm32.update_make10_1 ecc_25519.wasm32.update_make10_2
  ecc_25519.wasm32.update_make10_3 ecc_25519.wasm32.update_make10_4
  ecc_25519.wasm32.update_make10_5 ecc_25519.wasm32.update_make10_6
  ecc_25519.wasm32.update_make10_7 ecc_25519.wasm32.update_make10_8
  ecc_25519.wasm32.update_make10_9 ecc_25519.wasm32.val25_make ecc_25519.wasm32.digits_limb
  ecc_25519.wasm32.digits_col ecc_25519.wasm32.carried_make ecc_25519.wasm32.low_spec25
  ecc_25519.wasm32.order_spec ecc_25519.wasm32.digits_carry ecc_25519.wasm32.carry_loop_spec
  ecc_25519.wasm32.carry_spec25 ecc_25519.wasm32.spec_eq_ok ecc_25519.wasm32.product_eq
  ecc_25519.wasm32.add_eq ecc_25519.wasm32.scale_eq ecc_25519.wasm32.scale_two
  ecc_25519.wasm32.scale_19 ecc_25519.wasm32.scale_38 ecc_25519.wasm32.loose_make
  ecc_25519.wasm32.col5 ecc_25519.wasm32.col6 ecc_25519.wasm32.col10 ecc_25519.wasm32.column_eq
  ecc_25519.wasm32.mul_cols25
  ecc_25519.wasm32.fe_mul_spec ecc_25519.wasm32.sq_cols25 ecc_25519.wasm32.fe_square_spec
  ecc_25519.wasm32.mul_a24_loop_spec ecc_25519.wasm32.digits_mul ecc_25519.wasm32.fe_mul_a24_spec
  ecc_25519.wasm32.IsMask32 ecc_25519.wasm32.select_word32 ecc_25519.wasm32.swap_word32
  ecc_25519.wasm32.select_loop_spec ecc_25519.wasm32.cast_mask ecc_25519.wasm32.fe_select_spec
  ecc_25519.wasm32.swap_loop_spec ecc_25519.wasm32.fe_swap_spec ecc_25519.wasm32.bounded_make
  ecc_25519.wasm32.load4_spec ecc_25519.wasm32.window25 ecc_25519.wasm32.digits25
  ecc_25519.wasm32.load_window ecc_25519.wasm32.fe_from_bytes_spec ecc_25519.wasm32.carry_step
  ecc_25519.wasm32.to_bytes_loop0_spec ecc_25519.wasm32.off ecc_25519.wasm32.off_succ
  ecc_25519.wasm32.below ecc_25519.wasm32.below_succ ecc_25519.wasm32.below_ten
  ecc_25519.wasm32.to_bytes_loop1_spec ecc_25519.wasm32.to_bytes_loop2_spec
  ecc_25519.wasm32.octet_spec25 ecc_25519.wasm32.to_bytes_loop3_spec ecc_25519.wasm32.cast64_val
  ecc_25519.wasm32.words_digits ecc_25519.wasm32.fe_to_bytes_spec ecc_25519.wasm32.elem_loose
  ecc_25519.wasm32.bounded_carried ecc_25519.wasm32.zero_elem ecc_25519.wasm32.one_elem
  ecc_25519.wasm32.bits_spec ecc_25519.wasm32.from_words_loop_spec ecc_25519.wasm32.digits_windows
  ecc_25519.wasm32.fe_from_words_spec
