/-
`Huffman::symbol`: the table lookup that decodes one literal from the top of a 64-bit register
and shifts its code out.
-/
module
public import ZstdDecoder.Proofs.Prefix
public import ZstdDecoder.Proofs.Bits
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- A Huffman table `of` built for a tree `full` with Max_Number_of_Bits `B` (`OfAgrees`). -/
def Table (self : Huffman) (full : List Nat) (B : Nat) : Prop :=
  self.longest.val = B ∧ Complete full B ∧ self.entries.val.map UScalar.val = treeTable full B

theorem u16_byte1 (x : Std.U16) :
    ((core.num.U16.to_le_bytes x).val[1]?).map UScalar.val = some (x.val / 256 % 256) := by
  have h : (core.num.U16.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    have := core.num.U16.to_le_bytes.step_spec x
    simpa [lift, WP.spec_ok] using this
  have hx : x.bv.toLEBytes = [x.bv.setWidth 8, ((x.bv >>> 8).setWidth 8).setWidth 8] := by
    rw [BitVec.toLEBytes, if_pos (by omega), BitVec.toLEBytes, if_pos (by omega), BitVec.toLEBytes,
      if_neg (by omega)]
  rw [h, hx]
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq]
  show (((x.bv >>> 8).setWidth 8).setWidth 8).toNat = x.bv.toNat / 256 % 256
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.bv.isLt
  omega

/-- `symbol` reads the top Max_Number_of_Bits bits of the register as RFC 8878 section 4.2.2
does, and shifts that symbol's code out. -/
theorem symbol_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (bits : Std.U64) :
    Huffman.symbol self bits ⦃ r => ∃ n, decodeWindow full B (bits.val / 2 ^ (64 - B)) =
      some (r.1.val, n) ∧ 1 ≤ n ∧ n ≤ B ∧ r.2.val = bits.val * 2 ^ n % 2 ^ 64 ⦄ := by
  obtain ⟨hl, hc, he⟩ := ht
  obtain ⟨hB1, hB, hle, htot⟩ := hc
  unfold Huffman.symbol
  have h11 := huffman_bits_11
  step
  step
  have hi1 : i1.val = bits.val / 2 ^ 53 := by rw [i1_post, i_post, h11, Nat.shiftRight_eq_div_pow]
  have hb := bits.hBounds
  have hy : i1.val < 2048 := by
    rw [hi1]; simp only [UScalar.size_def, UScalarTy.U64_numBits_eq] at hb; omega
  have hmax : i1.val ≤ UScalar.max .Usize := by
    have := usize_size_max; simp only [UScalar.max_def]; simp only [UScalar.size_def] at this; omega
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar,
    if_pos hmax, bind_ok, core.result.Result.unwrap_or_default]
  have hcv : (UScalar.cast .Usize i1).val = i1.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_bits_ge32; omega)
  step
  case hy => rw [h11]; rcases System.Platform.numBits_eq with h | h <;> omega
  have hi2 : i2.val = 2048 := by
    rw [i2_post, h11]; have := usize_ge32; rw [Nat.mod_eq_of_lt (by simp; omega)]; rfl
  step
  have hi3 : i3.val = i1.val := by rw [i3_post, hcv, hi2]; exact Nat.mod_eq_of_lt hy
  have hlen : self.entries.val.length = 2048 := by simp
  step as ⟨entry, entry_post⟩
  have hy' : i1.val < 2048 := hy
  obtain ⟨s, n, hdw, hent⟩ := treeTable_decode full B hB1 hB hle htot i1.val hy
  have hwin : i1.val / 2 ^ (11 - B) = bits.val / 2 ^ (64 - B) := by
    rw [hi1, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 53 + (11 - B) = 64 - B by omega]
  rw [hwin] at hdw
  obtain ⟨s', n', hdw', hn1, hnB, -⟩ := decode_prefix full B (bits.val / 2 ^ (64 - B)) ⟨hB1, hB, hle, htot⟩
    (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show B + (64 - B) = 64 by omega];
        simpa using hb)
  rw [hdw] at hdw'
  injection hdw' with h; injection h with hs hn; subst hs hn
  have hev : entry.val = n + 256 * s := by
    have h2 : (List.map UScalar.val self.entries.val)[i1.val]? = some (entryVal n s) := by rw [he]; exact hent
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    simp only [entry_post, hi3, h2, entryVal]
  have heb := entry.hBounds
  have hs256 : s < 256 := by
    simp only [UScalar.size_def, UScalarTy.U16_numBits_eq] at heb; omega
  simp only [lift, bind_ok]
  step*
  have hi4 : (core.convert.num.FromU32U16.from entry).val = n + 256 * s := by
    rw [core.convert.num.FromU32U16.from_val_eq, hev]
  refine ⟨n, ?_, hn1, hnB, ?_⟩
  · rw [hdw]
    have hb1 := u16_byte1 entry
    rw [List.getElem?_eq_getElem (by simp), ← i5_post] at hb1
    simp only [Option.map_some, Option.some.injEq] at hb1
    rw [hb1, hev]
    congr 2
    omega
  · show (core.num.U64.wrapping_shl bits _).bv.toNat = _
    rw [core.num.U64.wrapping_shl_bv_eq, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, hi4,
      show (n + 256 * s) % 64 = n by omega, Nat.shiftLeft_eq]
    rfl

end zstd_decoder
