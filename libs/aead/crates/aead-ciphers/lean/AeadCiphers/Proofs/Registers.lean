import AeadCiphers.Proofs.Lanes
import AeadCiphers.Types

/-!
# A 16-octet array and a register

`src/sse.rs` and `src/chacha20/simd128.rs` load and store a register through `u128`'s
little-endian octets. Octet `i` of either form is bits `8 i` to `8 i + 7`, so the load is
`LD1 {Vt.16B}` (`from_le_bytes_bv`) and the store is `ST1` (`to_le_bytes_val`), which the NEON
proofs already cover.
-/

open Aeneas Aeneas.Std Result ArmA64 aead_ciphers

namespace AeadCiphers.Registers

/-- Bit `j` of a register is bit `j % 8` of its octet `j / 8`. -/
theorem getLsbD_octet (v : BitVec 128) (j : Nat) :
    v.getLsbD j = (elem v (j / 8) 8).getLsbD (j % 8) := by
  rw [elem, BitVec.getLsbD_extractLsb']
  simp only [show j % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 1
  omega

/-- A load reads the 16 octets from `at`, so it can read them from their own slice. -/
theorem ld1Octets_slice (l : List Std.U8) (at_ : Nat) (h : at_ + 16 ≤ l.length) :
    ld1Octets (l.slice at_ (at_ + 16)) 0 = ld1Octets l at_ := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_octet, getLsbD_octet (ld1Octets l at_), ld1Octets, ld1Octets, ArmA64.vld1q_u8,
    ArmA64.vld1q_u8, Lanes.elem_LD1 _ _ (by omega), Lanes.elem_LD1 _ _ (by omega), Nat.zero_add]
  have h1 : (l.slice at_ (at_ + 16)).getD (j / 8) 0#u8 = l.getD (at_ + j / 8) 0#u8 := by
    have := List.getElem!_slice at_ (at_ + 16) (j / 8) l ⟨by omega, by omega⟩
    simp only [List.getElem!_eq_getElem?_getD] at this
    simp only [List.getD_eq_getElem?_getD]
    exact this
  rw [h1]

theorem from_le_bytes_bv (a : Std.Array Std.U8 16#usize) :
    (core.num.U128.from_le_bytes a).bv = ld1Octets a.val 0 := by
  have hl : a.val.length = 16 := by simp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_octet (ld1Octets a.val 0), ld1Octets, ArmA64.vld1q_u8,
    Lanes.elem_LD1 _ _ (by omega), ← BitVec.testBit_toNat, ← BitVec.getElem!_eq_testBit_toNat]
  simp only [core.num.U128.from_le_bytes]
  rw [BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!, Nat.zero_add]
  rw [getElem!_pos _ _ (by simp [hl]; omega), List.getElem_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some, Byte.testBit, BitVec.testBit_toNat]

theorem from_le_bytes_lift (a : Std.Array Std.U8 16#usize) :
    lift (core.num.U128.from_le_bytes a) ⦃ r => r.bv = ld1Octets a.val 0 ⦄ := by
  simp only [lift, WP.spec_ok]
  exact from_le_bytes_bv a

theorem to_le_bytes_val (x : Std.U128) :
    (core.num.U128.to_le_bytes x).val = st1Octets x.bv := by
  have hl : x.bv.toLEBytes.length = 16 := by simp [BitVec.toLEBytes_length]
  apply List.ext_getElem (by simp [st1Octets_length])
  intro i h1 h2
  have hi : i < 16 := by rwa [st1Octets_length] at h2
  simp only [core.num.U128.to_le_bytes, Std.Array.from_val, st1Octets, List.getElem_map,
    List.getElem_range]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← getElem!_pos x.bv.toLEBytes i (by omega), ← BitVec.testBit_toNat, ← Byte.testBit,
    BitVec.toLEBytes_getElem!_testBit _ _ _ hj, BitVec.getElem!_eq_testBit_toNat,
    BitVec.testBit_toNat]
  change x.bv.getLsbD (8 * i + j) = (x.bv.extractLsb' (i * 8) 8).getLsbD j
  have hj8 : j < 8 := hj
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hj8, Bool.true_and, Nat.mul_comm]

/-- A register's two 64-bit halves, side by side again. -/
theorem halves_append (v : BitVec 128) : (v >>> 64).setWidth 64 ++ v.setWidth 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

/-- `u128::from(high) << 64 | u128::from(low)` puts the halves back. -/
theorem halves_or (v : BitVec 128) :
    (v.extractLsb' 64 64).setWidth 128 <<< 64 ||| (v.extractLsb' 0 64).setWidth 128 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h, hi]
  · simp [h, hi, show i - 64 < 64 by omega, show i - 64 < 128 by omega,
      show 64 + (i - 64) = i by omega]

end AeadCiphers.Registers
