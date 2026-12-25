/-
Four-stream literals (`Huffman::decode_four`): the `wild::Loads` model's windows and moves, the
four registers decoded in lockstep, and each quarter against RFC 8878's four-stream split.
-/
module
public import ZstdDecoder.Proofs.Stream
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- The reader a place and shift stand for. -/
abbrev rdOf (p : Std.Usize × Std.U32) : Reader := { pos := p.1, shift := p.2 }

/-- `window` is `Reader::load`'s window: inside the frame, the register holds the 63 frame bits
below the reader over its marker. -/
theorem load_window_spec (frame : Slice Std.U8) (p : Std.Usize × Std.U32) (q : Nat) (h : RdOk (rdOf p) q)
    (hin : p.1.val + 8 ≤ frame.length) :
    wild.window frame p ⦃ R => R.val % 2 ^ (p.2.val + 1) = 2 ^ p.2.val ∧
      Reg (spec.le (nats frame.val)) q (63 - p.2.val) R.val ⦄ := by
  obtain ⟨hs, hp, hq⟩ := h
  dsimp only [rdOf] at hs hp
  unfold wild.window
  rw [dif_pos hin]
  have hfl : frame.length = frame.val.length := rfl
  have hpw := usize_lt_w p.1
  have hnw : p.1.val + 8 < W := by have := frame.property; have := w_eq_max; omega
  rw [Nat.mod_eq_of_lt hnw] at hp
  have hX := from_le_bytes_val (Array.make 8#usize ((frame.val.drop p.1.val).take 8)
    (by simp only [Slice.length] at hin; simp; omega))
  have hv8 : (Array.make 8#usize ((frame.val.drop p.1.val).take 8)
      (by simp only [Slice.length] at hin; simp; omega)).val = (frame.val.drop p.1.val).take 8 := by
    simp [Array.make]
  rw [hv8, le_take, le_drop, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul] at hX
  step with U64.ShiftLeft_spec _ p.2 (by scalar_tac)
  rw [R_post, UScalar.val_or, hX, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
  set X := spec.le (nats frame.val) / 2 ^ (8 * p.1.val) % 2 ^ (8 * 8)
  have hY := or_one_mod X
  refine ⟨shl_marker _ _ hs hY, ⟨by omega, by omega, ?_⟩⟩
  rw [show 64 - (63 - p.2.val) = p.2.val + 1 by omega, shl_top _ _ hs,
    show (1#u64 : Std.U64).val = 1 from rfl, ← Nat.pow_one 2, or_one_div _ 1 (by norm_num), Nat.pow_one,
    show q - (63 - p.2.val) = 8 * p.1.val + 1 by omega]
  simp only [X, show 8 * 8 = 64 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  rw [show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
    (Nat.pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-- `wild`'s move, as `Reader::advance` (`reader_advance_spec`): the register's marker sits `c`
bits above the shift, so the reader moves down `c` bits, its place back `(shift + c) / 8` bytes. -/
theorem move_spec (p : Std.Usize × Std.U32) (q c : Nat) (h : RdOk (rdOf p) q) (R : Std.U64)
    (hR : R.val % 2 ^ (p.2.val + c + 1) = 2 ^ (p.2.val + c)) (hc : p.2.val + c < 64)
    (hcq : c ≤ q) :
    wild.move p R ⦃ p' => RdOk (rdOf p') (q - c) ∧
      p'.1.val = (p.1.val + (W - (p.2.val + c) / 8)) % W ⦄ := by
  obtain ⟨hs, hp, hq⟩ := h
  dsimp only [rdOf] at hs hp
  unfold wild.move
  have hw := w_ge
  have hsz : UScalar.size .Usize = W := by simp [UScalar.size_def]
  step with tz_spec R (p.2.val + c) hc hR
  step*
  simp only [RdOk, rdOf]
  have hcs : (UScalar.cast .Usize i).val = i.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show i.val < W by omega)
  have hpos : (core.num.Usize.wrapping_sub p.1 (UScalar.cast .Usize i)).val =
      (p.1.val + (W - (p.2.val + c) / 8)) % W := by
    rw [core.num.Usize.wrapping_sub_val_eq, hsz, hcs, i_post, read_post]
  refine ⟨⟨by omega, ?_, by omega⟩, hpos⟩
  rw [hpos, shift_post, read_post]
  have hpw := usize_lt_w p.1
  set P := (p.1.val + 8) % W
  set r := p.2.val + c
  have hPW : P < W := Nat.mod_lt _ (by omega)
  have hle : r / 8 ≤ P := by omega
  have hmod : ((p.1.val + (W - r / 8)) % W + 8) % W = P - r / 8 := wrap_down _ _ _ hpw hle (by omega)
  rw [hmod]
  omega

/-- A reader's place and shift say where it stands. -/
theorem rdOk_unique (p : Std.Usize × Std.U32) (q q' : Nat) (h : RdOk (rdOf p) q) (h' : RdOk (rdOf p) q') :
    q = q' := by
  obtain ⟨-, h1, -⟩ := h
  obtain ⟨-, h2, -⟩ := h'
  omega

end zstd_decoder
