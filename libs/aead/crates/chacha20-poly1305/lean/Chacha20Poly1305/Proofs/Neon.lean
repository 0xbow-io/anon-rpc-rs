import Chacha20Poly1305.Proofs.Encrypt

/-!
# ChaCha20 on NEON against RFC 8439 sections 2.3 and 2.4

`src/chacha20/neon.rs` holds a block's state as four rows, row `r` holding words `4 r` to
`4 r + 3` in lanes 0 to 3. Each intrinsic the rounds call acts lane by lane on words (`add_L` to
`ext3_L`), so `quarter_rounds` is section 2.2's column round, and `diagonalize`, `quarter_rounds`
and `undiagonalize` together are its diagonal round. Reinterpreted as octets, row `r` is octets
`16 r` to `16 r + 15` of the state's serialization (`row_octet`), so each 16-octet XOR is the
portable keystream's, and `apply_keystream` on aarch64 is section 2.4.1's encryption.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305 ArmA64
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)
open Chacha20Poly1305.ChaCha20 Chacha20Poly1305.Poly1305 Chacha20Poly1305.Keystream Chacha20Poly1305.Encrypt

namespace Chacha20Poly1305.Neon

open Aead.Spec.ChaCha20 (State rotl)

/-- The bound `load_octets` and `store_octets` assert is the one their models in
`Chacha20Poly1305/FunsExternal.lean` check, also where `at + 16` would wrap. -/
theorem holds_row_spec (len at_ : Std.Usize) :
    chacha20.holds_row len at_ ⦃ b => b = decide (at_.val + 16 ≤ len.val) ⦄ := by
  unfold chacha20.holds_row
  split
  · step as ⟨d, hd⟩
    simp only [WP.spec_ok, decide_eq_decide]; scalar_tac
  · simp only [WP.spec_ok]
    exact (decide_eq_false (by scalar_tac)).symm

/-- Four words as one register, word `a` in lane 0. -/
def L (a b c d : UInt32) : BitVec 128 := lanes32 a.toBitVec b.toBitVec c.toBitVec d.toBitVec

theorem add_L (a b c d e f g h : UInt32) :
    vaddq_u32 (L a b c d) (L e f g h) = L (a + e) (b + f) (c + g) (d + h) := by
  simp only [vaddq_u32, L, ADD32_lanes, UInt32.toBitVec_add]

theorem xor_lanes32 (a b c d e f g h : BitVec 32) :
    lanes32 a b c d ^^^ lanes32 e f g h = lanes32 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  bits

theorem eor_L (a b c d e f g h : UInt32) :
    EOR (L a b c d) (L e f g h) = L (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  simp only [EOR, Zeros, BitVec.zero_xor, BitVec.and_allOnes]
  rw [BitVec.xor_comm]
  simp only [L, UInt32.toBitVec_xor, xor_lanes32]

/-- Section 2.1's `<<<` on one word as a bit-vector rotation, for the four counts it uses. -/
macro "rotl_bits" : tactic => `(tactic| (
  simp only [rotl, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod, UInt32.toNat_toBitVec,
    UInt32.reduceToNat, UInt32.reduceSub, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  simp only [show BitVec.toNat (32 : BitVec 32) = 32 from rfl, Nat.reduceMod]
  bits))

theorem rotl16_bv (x : UInt32) : (rotl x 16).toBitVec = x.toBitVec.rotateLeft 16 := by rotl_bits
theorem rotl12_bv (x : UInt32) : (rotl x 12).toBitVec = x.toBitVec.rotateLeft 12 := by rotl_bits
theorem rotl8_bv (x : UInt32) : (rotl x 8).toBitVec = x.toBitVec.rotateLeft 8 := by rotl_bits
theorem rotl7_bv (x : UInt32) : (rotl x 7).toBitVec = x.toBitVec.rotateLeft 7 := by rotl_bits


theorem Reverse_32_16 (x : BitVec 32) : Reverse x 16 = x.rotateLeft 16 := by
  simp only [Reverse, Nat.reduceDiv, forLoop_two]
  bits

theorem rot16_L (a b c d : UInt32) :
    REV32 16 (L a b c d) = L (rotl a 16) (rotl b 16) (rotl c 16) (rotl d 16) := by
  simp only [L, rotl16_bv, REV32, REV, Nat.reduceDiv, forLoop_four, Zeros_lanes32, elem_lanes32_0,
    elem_lanes32_1, elem_lanes32_2, elem_lanes32_3, setElem_lanes32_0, setElem_lanes32_1,
    setElem_lanes32_2, setElem_lanes32_3, Reverse_32_16]

theorem shl_sri_12 (x : BitVec 32) :
    (LSL x 12 &&& ~~~(LSR (BitVec.allOnes 32) 20)) ||| LSR x 20 = x.rotateLeft 12 := by
  simp only [LSL_eq _ _ (by decide : 0 < 12), LSR_eq _ _ (by decide : 0 < 20)]
  bits

theorem shl_sri_7 (x : BitVec 32) :
    (LSL x 7 &&& ~~~(LSR (BitVec.allOnes 32) 25)) ||| LSR x 25 = x.rotateLeft 7 := by
  simp only [LSL_eq _ _ (by decide : 0 < 7), LSR_eq _ _ (by decide : 0 < 25)]
  bits

theorem rot12_L (a b c d : UInt32) :
    ArmA64.SRI 32 20 (ArmA64.SHL 32 12 (L a b c d)) (L a b c d) =
      L (rotl a 12) (rotl b 12) (rotl c 12) (rotl d 12) := by
  simp only [L, rotl12_bv, ArmA64.SRI, ArmA64.SHL, Nat.reduceDiv, forLoop_four,
    Zeros_lanes32, elem_lanes32_0, elem_lanes32_1, elem_lanes32_2, elem_lanes32_3,
    setElem_lanes32_0, setElem_lanes32_1, setElem_lanes32_2, setElem_lanes32_3, shl_sri_12]

theorem rot7_L (a b c d : UInt32) :
    ArmA64.SRI 32 25 (ArmA64.SHL 32 7 (L a b c d)) (L a b c d) =
      L (rotl a 7) (rotl b 7) (rotl c 7) (rotl d 7) := by
  simp only [L, rotl7_bv, ArmA64.SRI, ArmA64.SHL, Nat.reduceDiv, forLoop_four,
    Zeros_lanes32, elem_lanes32_0, elem_lanes32_1, elem_lanes32_2, elem_lanes32_3,
    setElem_lanes32_0, setElem_lanes32_1, setElem_lanes32_2, setElem_lanes32_3, shl_sri_7]

theorem ext1_L (a b c d : UInt32) : EXT (L a b c d) (L a b c d) 4 = L b c d a := by
  simp only [EXT, L]
  bits

theorem ext2_L (a b c d : UInt32) : EXT (L a b c d) (L a b c d) 8 = L c d a b := by
  simp only [EXT, L]
  bits

theorem ext3_L (a b c d : UInt32) : EXT (L a b c d) (L a b c d) 12 = L d a b c := by
  simp only [EXT, L]
  bits

theorem elem8_0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 0 8 = b0 := by bits
theorem elem8_1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 1 8 = b1 := by bits
theorem elem8_2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 2 8 = b2 := by bits
theorem elem8_3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 3 8 = b3 := by bits
theorem elem8_4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 4 8 = b4 := by bits
theorem elem8_5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 5 8 = b5 := by bits
theorem elem8_6 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 6 8 = b6 := by bits
theorem elem8_7 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 7 8 = b7 := by bits
theorem elem8_8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 8 8 = b8 := by bits
theorem elem8_9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 9 8 = b9 := by bits
theorem elem8_10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 10 8 = b10 := by bits
theorem elem8_11 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 11 8 = b11 := by bits
theorem elem8_12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 12 8 = b12 := by bits
theorem elem8_13 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 13 8 = b13 := by bits
theorem elem8_14 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 14 8 = b14 := by bits
theorem elem8_15 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 15 8 = b15 := by bits

/-- `ROTATE8`'s indices as a register. -/
def rot8Table : BitVec 128 := lanes8 3 0 1 2 7 4 5 6 11 8 9 10 15 12 13 14

theorem lanes32_bytes (a b c d : BitVec 32) :
    lanes32 a b c d = lanes8 (a.extractLsb' 0 8) (a.extractLsb' 8 8) (a.extractLsb' 16 8)
      (a.extractLsb' 24 8) (b.extractLsb' 0 8) (b.extractLsb' 8 8) (b.extractLsb' 16 8)
      (b.extractLsb' 24 8) (c.extractLsb' 0 8) (c.extractLsb' 8 8) (c.extractLsb' 16 8)
      (c.extractLsb' 24 8) (d.extractLsb' 0 8) (d.extractLsb' 8 8) (d.extractLsb' 16 8)
      (d.extractLsb' 24 8) := by
  bits

theorem rotl8_byte0 (x : BitVec 32) : (x.rotateLeft 8).extractLsb' 0 8 = x.extractLsb' 24 8 := by
  bits
theorem rotl8_byte1 (x : BitVec 32) : (x.rotateLeft 8).extractLsb' 8 8 = x.extractLsb' 0 8 := by
  bits
theorem rotl8_byte2 (x : BitVec 32) : (x.rotateLeft 8).extractLsb' 16 8 = x.extractLsb' 8 8 := by
  bits
theorem rotl8_byte3 (x : BitVec 32) : (x.rotateLeft 8).extractLsb' 24 8 = x.extractLsb' 16 8 := by
  bits

theorem rot8_L (a b c d : UInt32) :
    ArmA64.TBL (L a b c d) rot8Table = L (rotl a 8) (rotl b 8) (rotl c 8) (rotl d 8) := by
  simp only [ArmA64.TBL, rot8Table, forLoop_sixteen, elem8_0, elem8_1, elem8_2, elem8_3,
    elem8_4, elem8_5, elem8_6, elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13,
    elem8_14, elem8_15]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT,
    ↓reduceIte]
  simp only [Zeros_lanes8, setElem_lanes8_0, setElem_lanes8_1, setElem_lanes8_2, setElem_lanes8_3, setElem_lanes8_4, setElem_lanes8_5, setElem_lanes8_6, setElem_lanes8_7, setElem_lanes8_8, setElem_lanes8_9, setElem_lanes8_10, setElem_lanes8_11, setElem_lanes8_12, setElem_lanes8_13, setElem_lanes8_14, setElem_lanes8_15]
  simp only [L, rotl8_bv, lanes32_bytes, elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6, elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15, rotl8_byte0, rotl8_byte1, rotl8_byte2,
    rotl8_byte3]


/-! ## The rounds on rows -/

open Aead.Spec.ChaCha20 (quarterRound)

/-- Four rows of four words each. -/
abbrev Rows := Array (BitVec 128) 4#usize

/-- The rows of a state: row `r` holds words `4 r` to `4 r + 3`. -/
def rows (st : State) : Rows :=
  Array.make 4#usize [L st[0] st[1] st[2] st[3], L st[4] st[5] st[6] st[7],
    L st[8] st[9] st[10] st[11], L st[12] st[13] st[14] st[15]]

theorem vshl_12 (a : BitVec 128) : core.core_arch.arm_shared.neon.generated.vshlq_n_u32 12#i32 a =
    ok (ArmA64.SHL 32 12 a) := by
  unfold core.core_arch.arm_shared.neon.generated.vshlq_n_u32; rw [ite_eq_left (by decide)]; rfl
theorem vshl_7 (a : BitVec 128) : core.core_arch.arm_shared.neon.generated.vshlq_n_u32 7#i32 a =
    ok (ArmA64.SHL 32 7 a) := by
  unfold core.core_arch.arm_shared.neon.generated.vshlq_n_u32; rw [ite_eq_left (by decide)]; rfl
theorem vsri_20 (a b : BitVec 128) : core.core_arch.aarch64.neon.generated.vsriq_n_u32 20#i32 a b =
    ok (ArmA64.SRI 32 20 a b) := by
  unfold core.core_arch.aarch64.neon.generated.vsriq_n_u32; rw [ite_eq_left (by decide)]; rfl
theorem vsri_25 (a b : BitVec 128) : core.core_arch.aarch64.neon.generated.vsriq_n_u32 25#i32 a b =
    ok (ArmA64.SRI 32 25 a b) := by
  unfold core.core_arch.aarch64.neon.generated.vsriq_n_u32; rw [ite_eq_left (by decide)]; rfl
theorem vext_1 (a b : BitVec 128) : core.core_arch.arm_shared.neon.generated.vextq_u32 1#i32 a b =
    ok (EXT a b 4) := by
  unfold core.core_arch.arm_shared.neon.generated.vextq_u32; rw [ite_eq_left (by decide)]; rfl
theorem vext_2 (a b : BitVec 128) : core.core_arch.arm_shared.neon.generated.vextq_u32 2#i32 a b =
    ok (EXT a b 8) := by
  unfold core.core_arch.arm_shared.neon.generated.vextq_u32; rw [ite_eq_left (by decide)]; rfl
theorem vext_3 (a b : BitVec 128) : core.core_arch.arm_shared.neon.generated.vextq_u32 3#i32 a b =
    ok (EXT a b 12) := by
  unfold core.core_arch.arm_shared.neon.generated.vextq_u32; rw [ite_eq_left (by decide)]; rfl

theorem quarter_rounds_rows (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : UInt32) :
    chacha20.neon.quarter_rounds
      (Array.make 4#usize [L a0 a1 a2 a3, L b0 b1 b2 b3, L c0 c1 c2 c3, L d0 d1 d2 d3]) rot8Table
      ⦃ r => r = Array.make 4#usize [
        L (quarterRound a0 b0 c0 d0).1 (quarterRound a1 b1 c1 d1).1
          (quarterRound a2 b2 c2 d2).1 (quarterRound a3 b3 c3 d3).1,
        L (quarterRound a0 b0 c0 d0).2.1 (quarterRound a1 b1 c1 d1).2.1
          (quarterRound a2 b2 c2 d2).2.1 (quarterRound a3 b3 c3 d3).2.1,
        L (quarterRound a0 b0 c0 d0).2.2.1 (quarterRound a1 b1 c1 d1).2.2.1
          (quarterRound a2 b2 c2 d2).2.2.1 (quarterRound a3 b3 c3 d3).2.2.1,
        L (quarterRound a0 b0 c0 d0).2.2.2 (quarterRound a1 b1 c1 d1).2.2.2
          (quarterRound a2 b2 c2 d2).2.2.2 (quarterRound a3 b3 c3 d3).2.2.2] ⦄ := by
  unfold chacha20.neon.quarter_rounds chacha20.neon.rotate16 chacha20.neon.rotate12
    chacha20.neon.rotate8 chacha20.neon.rotate7
  simp only [core.core_arch.arm_shared.neon.generated.vaddq_u32,
    core.core_arch.arm_shared.neon.generated.veorq_u32,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u16_u32,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u16,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8,
    core.core_arch.arm_shared.neon.generated.vrev32q_u16,
    core.core_arch.aarch64.neon.generated.vqtbl1q_u8, ArmA64.vrev32q_u16, ArmA64.vqtbl1q_u8,
    vshl_12, vshl_7, vsri_20, vsri_25, bind_ok]
  step*
  subst_vars
  rw [Aeneas.Std.Array.eq_iff]
  simp [add_L, eor_L, veorq, vreinterpretq, rot16_L, rot12_L, rot8_L, rot7_L, quarterRound]

theorem diagonalize_rows (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : UInt32) :
    chacha20.neon.diagonalize
      (Array.make 4#usize [L a0 a1 a2 a3, L b0 b1 b2 b3, L c0 c1 c2 c3, L d0 d1 d2 d3])
      ⦃ r => r = Array.make 4#usize [L a0 a1 a2 a3, L b1 b2 b3 b0, L c2 c3 c0 c1,
        L d3 d0 d1 d2] ⦄ := by
  unfold chacha20.neon.diagonalize
  simp only [vext_1, vext_2, vext_3, bind_ok]
  step*
  subst_vars
  rw [Aeneas.Std.Array.eq_iff]
  simp [ext1_L, ext2_L, ext3_L]

theorem undiagonalize_rows (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : UInt32) :
    chacha20.neon.undiagonalize
      (Array.make 4#usize [L a0 a1 a2 a3, L b0 b1 b2 b3, L c0 c1 c2 c3, L d0 d1 d2 d3])
      ⦃ r => r = Array.make 4#usize [L a0 a1 a2 a3, L b3 b0 b1 b2, L c2 c3 c0 c1,
        L d1 d2 d3 d0] ⦄ := by
  unfold chacha20.neon.undiagonalize
  simp only [vext_1, vext_2, vext_3, bind_ok]
  step*
  subst_vars
  rw [Aeneas.Std.Array.eq_iff]
  simp [ext1_L, ext2_L, ext3_L]

theorem table_eq :
    ld1Octets chacha20.neon.ROTATE8.val 0 = rot8Table := by
  simp only [ld1Octets, vld1q_u8, LD1_8, chacha20.neon.ROTATE8, rot8Table, Array.make_val]
  rfl

theorem set_set {α : Type} {N : Std.Usize} (t : Array α N) (k : Std.Usize) (x y : α) :
    (t.set k x).set k y = t.set k y := by
  rw [Aeneas.Std.Array.eq_iff]
  simp [Array.set_val_eq, List.set_set]

theorem rounds_inner_spec {N : Std.Usize} (s : Array Rows N) (k : Std.Usize) (hk : k.val ≤ N.val)
    (sts : Nat → State)
    (h : ∀ j < N.val, s.val[j]! = rows (if j < k.val then Aead.Spec.ChaCha20.innerBlock (sts j)
      else sts j)) :
    chacha20.neon.rounds_loop0_loop0 s rot8Table k ⦃ r =>
      ∀ j < N.val, r.val[j]! = rows (Aead.Spec.ChaCha20.innerBlock (sts j)) ⦄ := by
  unfold chacha20.neon.rounds_loop0_loop0
  apply loop.spec_decr_nat (fun (p : Array Rows N × Std.Usize) => N.val - p.2.val)
    (fun p => p.2.val ≤ N.val ∧ ∀ j < N.val, p.1.val[j]! =
      rows (if j < p.2.val then Aead.Spec.ChaCha20.innerBlock (sts j) else sts j))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold chacha20.neon.rounds_loop0_loop0.body
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      clear hlt
      have hl : i.val < t.val.length := by simp; omega
      have hti : t.val[i.val] = rows (sts i.val) := by
        rw [← getElem!_pos t.val i.val hl, ht i.val hlt', ite_eq_right (by omega)]
      have hset : ∀ (u : Array Rows N) (x : Rows), (u.set i x).val[i.val]'(by simp; omega) = x := by
        intro u x; simp
      step as ⟨a, back, ha', hback⟩
      rw [hti, rows] at ha'
      subst ha' hback
      step with quarter_rounds_rows as ⟨a1, h1⟩
      subst h1
      step as ⟨a2, back1, ha2, hb1⟩
      rw [hset] at ha2
      subst ha2 hb1
      step with diagonalize_rows as ⟨a3, h3⟩
      subst h3
      step as ⟨a4, back2, ha4, hb2⟩
      rw [hset] at ha4
      subst ha4 hb2
      step with quarter_rounds_rows as ⟨a5, h5⟩
      subst h5
      step as ⟨a6, back3, ha6, hb3⟩
      rw [hset] at ha6
      subst ha6 hb3
      step with undiagonalize_rows as ⟨a7, h7⟩
      subst h7
      step as ⟨i1, hi1⟩
      simp only [set_set]
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; omega)]
      split
      · rename_i hji
        rw [ite_eq_left (by omega), hji]
        rw [Aeneas.Std.Array.eq_iff]
        simp [rows, Aead.Spec.ChaCha20.innerBlock, Aead.Spec.ChaCha20.qround, quarterRound]
      · rename_i hji
        rw [ht j hj]
        by_cases hj' : j < i.val
        · rw [ite_eq_left hj', ite_eq_left (by omega)]
        · rw [ite_eq_right hj', ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      intro j hj
      rw [ht j hj, ite_eq_left (by scalar_tac)]
  · exact ⟨hk, h⟩

theorem rounds_outer_spec {N : Std.Usize} (s : Array Rows N) (round : Std.Usize)
    (hr : round.val ≤ 10) (st : Nat → State)
    (h : ∀ j < N.val, s.val[j]! = rows (Nat.repeat Aead.Spec.ChaCha20.innerBlock round.val (st j))) :
    chacha20.neon.rounds_loop0 s rot8Table round ⦃ r =>
      ∀ j < N.val, r.val[j]! = rows (Aead.Spec.ChaCha20.rounds (st j)) ⦄ := by
  unfold chacha20.neon.rounds_loop0
  apply loop.spec_decr_nat (fun (p : Array Rows N × Std.Usize) => 10 - p.2.val)
    (fun p => p.2.val ≤ 10 ∧ ∀ j < N.val, p.1.val[j]! =
      rows (Nat.repeat Aead.Spec.ChaCha20.innerBlock p.2.val (st j)))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold chacha20.neon.rounds_loop0.body
    have hD : chacha20.DOUBLE_ROUNDS = 10#usize := by simp [chacha20.DOUBLE_ROUNDS]
    simp only [hD]
    split
    · step with rounds_inner_spec t 0#usize (by simp)
        (fun j => Nat.repeat Aead.Spec.ChaCha20.innerBlock i.val (st j))
        (fun j hj => by rw [ht j hj, ite_eq_right (by simp)]) as ⟨t1, ht1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [ht1 j hj, hi1]
      rfl
    · simp only [WP.spec_ok]
      have : i.val = 10 := by scalar_tac
      intro j hj
      rw [ht j hj, this]
      rfl
  · exact ⟨hr, h⟩

@[step] theorem neon_rounds_spec {N : Std.Usize} (s : Array Rows N) (st : Nat → State)
    (h : ∀ j < N.val, s.val[j]! = rows (st j)) :
    chacha20.neon.rounds s ⦃ r =>
      ∀ j < N.val, r.val[j]! = rows (Aead.Spec.ChaCha20.rounds (st j)) ⦄ := by
  unfold chacha20.neon.rounds chacha20.neon.load_octets
  have hl : (Array.to_slice chacha20.neon.ROTATE8).length = 16 := by simp
  simp only [lift, bind_ok]
  rw [ite_eq_left (by rw [hl]; simp)]
  have h0 : (0#usize).val = 0 := by simp
  simp only [bind_ok, Array.val_to_slice, h0, table_eq]
  exact rounds_outer_spec s 0#usize (by simp) st (fun j hj => by rw [h j hj, h0]; rfl)

/-! ## Octets of a row

`vreinterpretq_u8_u32` keeps the bits, so octet `e` of row `r` is octet `16 r + e` of the
state's little-endian serialization (section 2.3). -/

theorem eor_eq (a b : BitVec 128) : EOR a b = a ^^^ b := by
  simp only [EOR, Zeros, BitVec.zero_xor, BitVec.and_allOnes]
  rw [BitVec.xor_comm]

theorem elem_xor (a b : BitVec 128) (e : Nat) : elem (a ^^^ b) e 8 = elem a e 8 ^^^ elem b e 8 := by
  simp only [elem]
  ext i hi
  simp [hi]

theorem elem_ld1 (l : List Std.U8) (at_ e : Nat) (he : e < 16) :
    elem (ld1Octets l at_) e 8 = (l.getD (at_ + e) 0#u8).bv := by
  simp only [ld1Octets, vld1q_u8, LD1_8]
  interval_cases e <;>
  simp only [elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6, elem8_7, elem8_8,
    elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15]

theorem st1Into_eq (l : List Std.U8) (at_ : Nat) (v : BitVec 128) (h : at_ + 16 ≤ l.length) :
    st1Into l at_ v = l.setSlice! at_ (st1Octets v) := by
  simp only [st1Into, List.setSlice!, st1Octets_length]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (l := st1Octets v) (by rw [st1Octets_length])]

theorem st1Octets_getElem! (v : BitVec 128) (e : Nat) (he : e < 16) :
    (st1Octets v)[e]! = ⟨elem v e 8⟩ := by
  simp [st1Octets, he]

/-- Storing the XOR of a load and `w` where the load read. -/
theorem xor16 (l : List Std.U8) (at_ : Nat) (w : BitVec 128) (h : at_ + 16 ≤ l.length) (i : Nat) :
    (st1Into l at_ (EOR (ld1Octets l at_) w))[i]! =
      if at_ ≤ i ∧ i < at_ + 16 then l[i]! ^^^ ⟨elem w (i - at_) 8⟩ else l[i]! := by
  rw [st1Into_eq _ _ _ h]
  split
  · rename_i hi
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨hi.1, by rw [st1Octets_length]; omega, by omega⟩,
      st1Octets_getElem! _ _ (by omega), eor_eq, elem_xor, elem_ld1 _ _ _ (by omega),
      Nat.add_sub_cancel' hi.1, List.getD_eq_getElem _ _ (by omega), getElem!_pos l i (by omega)]
    rfl
  · rename_i hi
    rw [List.getElem!_setSlice!_same]
    rw [st1Octets_length]; omega

/-- `vst1q_u8(at, veorq_u8(vld1q_u8(at), w))` on a list of octets. -/
theorem veor16 (l : List Std.U8) (at_ : Nat) (w : BitVec 128) (h : at_ + 16 ≤ l.length) (i : Nat) :
    (st1Into l at_ (veorq (ld1Octets l at_) w))[i]! =
      if at_ ≤ i ∧ i < at_ + 16 then l[i]! ^^^ ⟨elem w (i - at_) 8⟩ else l[i]! :=
  xor16 l at_ w h i

theorem elem_L (a b c d : UInt32) (e : Nat) (he : e < 16) :
    elem (L a b c d) e 8 = ([a, b, c, d][e / 4]!).toBitVec.extractLsb' (8 * (e % 4)) 8 := by
  simp only [L, lanes32_bytes]
  interval_cases e <;>
  simp only [elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6, elem8_7, elem8_8,
    elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15] <;> rfl

theorem row_octet (st : State) (r e : Nat) (hr : r < 4) (he : e < 16) :
    (⟨elem ((rows st).val[r]!) e 8⟩ : Std.U8) = serS st (16 * r + e) := by
  have h4 : (16 * r + e) / 4 = 4 * r + e / 4 := by omega
  have hm : (16 * r + e) % 4 = e % 4 := by omega
  simp only [serS, h4, hm]
  congr 1
  have hq : e / 4 < 4 := by omega
  interval_cases r <;>
  · simp only [rows, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [elem_L _ _ _ _ _ he]
    generalize e / 4 = q at hq ⊢
    generalize e % 4 = m
    interval_cases q <;> simp [getElem!_pos]

/-! ## The input rows and the counter steps -/

open Chacha20Poly1305.ChaCha20 (wd initW)

@[step] theorem input_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    chacha20.neon.input key counter nonce ⦃ r => r = rows (initW key counter nonce) ⦄ := by
  unfold chacha20.neon.input chacha20.neon.load_words chacha20.CONSTANTS
  step*
  subst_vars
  rw [Aeneas.Std.Array.eq_iff]
  simp [rows, initW, L, vld1q_u32, LD1_32, wd, getElem!_pos, Aead.Spec.ChaCha20.constants]

theorem ctrAt_bv (c : Std.U32) (k : Nat) : (ctrAt c k).bv = c.bv + BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 32 (c.val + k)).toNat = _
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, UScalar.val, Nat.add_mod_mod]

theorem counter_row (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (k : Nat) (hk : k < 4) :
    (rows (initW key counter nonce)).set 3#usize
      (vaddq_u32 ((rows (initW key counter nonce)).val[3]!)
        (vld1q_u32 fun e => ((chacha20.neon.COUNTER_STEPS.val[k]!).val.getD e 0#u32).bv)) =
    rows (initW key (ctrAt counter k) nonce) := by
  rw [Aeneas.Std.Array.eq_iff]
  interval_cases k <;>
  simp [rows, initW, L, vld1q_u32, vaddq_u32, LD1_32, ADD32_lanes, wd, ctrAt_bv,
    chacha20.neon.COUNTER_STEPS]

theorem counter_loop_spec {N : Std.Usize} (hN : N.val ≤ 4) (key : Array Std.U32 8#usize)
    (counter : Std.U32) (nonce : Array Std.U32 3#usize) (s : Array Rows N) (k : Std.Usize)
    (hk : k.val ≤ N.val)
    (h : ∀ j < N.val, s.val[j]! =
      rows (initW key (ctrAt counter (if j < k.val then j else 0)) nonce)) :
    chacha20.neon.xor_blocks_loop0 (rows (initW key counter nonce)) s k ⦃ r =>
      ∀ j < N.val, r.val[j]! = rows (initW key (ctrAt counter j) nonce) ⦄ := by
  unfold chacha20.neon.xor_blocks_loop0
  apply loop.spec_decr_nat (fun (p : Array Rows N × Std.Usize) => N.val - p.2.val)
    (fun p => p.2.val ≤ N.val ∧ ∀ j < N.val, p.1.val[j]! =
      rows (initW key (ctrAt counter (if j < p.2.val then j else 0)) nonce))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold chacha20.neon.xor_blocks_loop0.body chacha20.neon.load_words
    simp only [core.core_arch.arm_shared.neon.generated.vaddq_u32, bind_ok]
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      clear hlt
      have hl : i.val < t.val.length := by simp; omega
      have hti : t.val[i.val] = rows (initW key counter nonce) := by
        rw [← getElem!_pos t.val i.val hl, ht i.val hlt', ite_eq_right (by omega), ctrAt_zero]
      step as ⟨uxt, huxt⟩
      step as ⟨a, ha⟩
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨a2, ha2⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [hti] at ha1
      subst hback ha2 ha1 huxt ha
      rw [Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; omega)]
      split
      · rename_i hji
        subst hji
        rw [ite_eq_left (by omega), ← getElem!_pos, ← getElem!_pos]
        exact counter_row key counter nonce i.val (by omega)
      · rename_i hji
        rw [ht j hj]
        by_cases hj' : j < i.val
        · rw [ite_eq_left hj', ite_eq_left (by omega)]
        · rw [ite_eq_right hj', ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      intro j hj
      rw [ht j hj, ite_eq_left (by scalar_tac)]
  · exact ⟨hk, h⟩

/-! ## One block of keystream on the buffer -/

@[step] theorem load_octets_spec (o : Slice Std.U8) (at_ : Std.Usize) (h : at_.val + 16 ≤ o.length) :
    chacha20.neon.load_octets o at_ ⦃ v => v = ld1Octets o.val at_.val ⦄ := by
  unfold chacha20.neon.load_octets
  rw [ite_eq_left h]
  simp

@[step] theorem store_octets_spec (o : Slice Std.U8) (at_ : Std.Usize) (v : BitVec 128)
    (h : at_.val + 16 ≤ o.length) :
    chacha20.neon.store_octets o at_ v ⦃ r => r.val = st1Into o.val at_.val v ⦄ := by
  unfold chacha20.neon.store_octets
  rw [dite_eq_left h]
  simp only [WP.spec_ok, Slice.from_val]

theorem add_rows (a b : State) (r : Nat) (hr : r < 4) :
    vaddq_u32 ((rows a).val[r]!) ((rows b).val[r]!) =
      (rows (Vector.zipWith (· + ·) a b)).val[r]! := by
  interval_cases r <;> simp [rows, add_L]

/-- `xor_rows` XORs block state `B`'s serialization onto a whole block. -/
theorem xor_rows_spec (chunk : Slice Std.U8) (s start : Rows) (B : State)
    (hB : ∀ r < 4, vaddq_u32 (s.val[r]!) (start.val[r]!) = (rows B).val[r]!)
    (hl : chunk.length = 64) :
    chacha20.neon.xor_rows chunk s start ⦃ r =>
      r.length = 64 ∧ ∀ i < 64, r.val[i]! = chunk.val[i]! ^^^ serS B i ⦄ := by
  unfold chacha20.neon.xor_rows chacha20.neon.xor_rows_loop
  simp only [Slice.length] at hl ⊢
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => 4 - p.2.val)
    (fun p => p.2.val ≤ 4 ∧ p.1.val.length = 64 ∧ ∀ i < 64, p.1.val[i]! =
      if i < 16 * p.2.val then chunk.val[i]! ^^^ serS B i else chunk.val[i]!)
  · rintro ⟨b, row⟩ ⟨hrow, hbl, hbv⟩
    simp only at hrow hbl hbv ⊢
    unfold chacha20.neon.xor_rows_loop.body
    simp only [core.core_arch.arm_shared.neon.generated.vaddq_u32,
      core.core_arch.arm_shared.neon.generated.veorq_u8,
      core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32, vreinterpretq, bind_ok]
    split
    · rename_i hlt
      have hlt' : row.val < 4 := by scalar_tac
      clear hlt
      step as ⟨v, hv⟩
      step as ⟨v1, hv1⟩
      have hw : vaddq_u32 v v1 = (rows B).val[row.val]! := by
        rw [← hB row.val hlt', hv, hv1, ← getElem!_pos, ← getElem!_pos]
      rw [hw]
      step as ⟨i, hi⟩
      step as ⟨text, htext⟩
      step as ⟨b2, hb2⟩
      step as ⟨row1, hrow1⟩
      refine ⟨by omega, ?_, fun j hj => ?_, by omega⟩
      · rw [hb2, st1Into_length _ _ _ (by omega)]
        exact hbl
      · rw [hb2, htext, veor16 _ _ _ (by omega), hbv j hj]
        by_cases hj1 : i.val ≤ j ∧ j < i.val + 16
        · rw [ite_eq_left hj1, ite_eq_right (by omega), ite_eq_left (by omega),
            row_octet B row.val _ hlt' (by omega),
            show 16 * row.val + (j - i.val) = j by omega]
        · rw [ite_eq_right hj1]
          by_cases hj2 : j < 16 * row.val
          · rw [ite_eq_left hj2, ite_eq_left (by omega)]
          · rw [ite_eq_right hj2, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have h4 : row.val = 4 := by scalar_tac
      refine ⟨hbl, fun i hi => ?_⟩
      rw [hbv i hi, h4, ite_eq_left (by omega)]
  · refine ⟨by simp, hl, fun i _ => ?_⟩
    rw [ite_eq_right (by simp)]

/-- XORing `B`'s serialization onto the 64 octets from `at_` through their own slice. -/
theorem setSlice_rows (l c : List Std.U8) (B : State) (at_ : Nat) (hat : at_ + 64 ≤ l.length)
    (hcl : c.length = 64)
    (hc : ∀ i < 64, c[i]! = (l.slice at_ (at_ + 64))[i]! ^^^ serS B i) (j : Nat) :
    (l.setSlice! at_ c)[j]! =
      if at_ ≤ j ∧ j < at_ + 64 then l[j]! ^^^ serS B (j - at_) else l[j]! := by
  by_cases hj : at_ ≤ j ∧ j < at_ + 64
  · rw [ite_eq_left hj, List.getElem!_setSlice!_middle _ _ _ _ ⟨hj.1, by omega, by omega⟩,
      hc _ (by omega), List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
      Nat.add_sub_cancel' hj.1]
  · rw [ite_eq_right hj, List.getElem!_setSlice!_same _ _ _ _ (by omega)]

/-- The keystream octet at offset `64 k + m` is octet `m` of block `counter + k`. -/
theorem ks_at (key : Array Std.U32 8#usize) (counter : Std.U32) (nonce : Array Std.U32 3#usize)
    (k m : Nat) (hm : m < 64) :
    ks key counter nonce (64 * k + m) = serS (blockW key (ctrAt counter k) nonce) m := by
  rw [ks, show (64 * k + m) / 64 = k by omega, show (64 * k + m) % 64 = m by omega]

/-- `xor_octets` XORs `text` onto the octets of `chunk` it covers. -/
theorem xor_octets_spec (chunk text : Slice Std.U8) (h : text.length ≤ chunk.length) :
    chacha20.neon.xor_octets chunk text ⦃ r =>
      r.length = chunk.length ∧ ∀ i, r.val[i]! =
        if i < text.length then chunk.val[i]! ^^^ text.val[i]! else chunk.val[i]! ⦄ := by
  unfold chacha20.neon.xor_octets chacha20.neon.xor_octets_loop
  simp only [Slice.len_val]
  step
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => text.length - p.2.val)
    (fun p => p.2.val ≤ text.length ∧ p.1.length = chunk.length ∧ ∀ i, p.1.val[i]! =
      if i < p.2.val then chunk.val[i]! ^^^ text.val[i]! else chunk.val[i]!)
  · rintro ⟨c, i⟩ ⟨hi, hcl, hcv⟩
    simp only at hi hcl hcv ⊢
    unfold chacha20.neon.xor_octets_loop.body
    simp only [Slice.len_val]
    split
    · rename_i hlt
      have hlt' : i.val < text.length := by scalar_tac
      clear hlt
      have hit : i.val < text.val.length := hlt'
      have hic : i.val < c.val.length := by
        have : c.val.length = c.length := rfl
        omega
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨x, hx⟩
      step as ⟨c2, hc2⟩
      step as ⟨i2, hi2⟩
      have hc2l : c2.length = chunk.length := by
        rw [hc2]
        simp only [Slice.length, Slice.set_val_eq, List.length_set]
        exact hcl
      refine ⟨by omega, hc2l, fun j => ?_, by omega⟩
      rw [hc2, Slice.set_val_eq]
      by_cases hji : j = i.val
      · subst hji
        rw [List.set_getElem!_eq _ _ _ _ ⟨hic, rfl⟩, ite_eq_left (by omega), UScalar.eq_of_val_eq hx,
          hb, ha, ← getElem!_pos c.val _ hic, ← getElem!_pos text.val _ hit, hcv,
          ite_eq_right (by omega)]
      · rw [List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega), hcv]
        by_cases hj : j < i.val
        · rw [ite_eq_left hj, ite_eq_left (by omega)]
        · rw [ite_eq_right hj, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have hge : i.val = text.length := by scalar_tac
      exact ⟨hcl, fun j => by rw [hcv, hge]⟩
  · exact ⟨by simp, rfl, fun j => by rw [ite_eq_right (by simp)]⟩

theorem zero_xor_swap (a b : Std.U8) : (0#u8 ^^^ a) ^^^ b = b ^^^ a :=
  UScalar.eq_of_val_eq (by simp [UScalar.val_xor, Nat.xor_comm])

/-- The loop over the pass's whole blocks, every block but the last. -/
theorem blocks_loop_spec {N : Std.Usize} (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buffer : Slice Std.U8) (at_ len : Std.Usize)
    (s start : Array Rows N) (i : Std.Usize)
    (hN4 : N.val ≤ 4) (hi : i.val = N.val - 1) (hlo : 64 * (N.val - 1) < len.val)
    (hb : at_.val + len.val ≤ buffer.length)
    (hB : ∀ j < N.val, ∀ r < 4, vaddq_u32 (s.val[j]!.val[r]!) (start.val[j]!.val[r]!) =
      (rows (blockW key (ctrAt counter j) nonce)).val[r]!) :
    chacha20.neon.xor_blocks_loop1 i buffer at_ s 0#usize start ⦃ r =>
      r.length = buffer.length ∧ ∀ j, r.val[j]! =
        if at_.val ≤ j ∧ j < at_.val + 64 * i.val then
          buffer.val[j]! ^^^ ks key counter nonce (j - at_.val)
        else buffer.val[j]! ⦄ := by
  unfold chacha20.neon.xor_blocks_loop1
  have hBB : chacha20.BLOCK_BYTES = 64#usize := by simp [chacha20.BLOCK_BYTES]
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => i.val - p.2.val)
    (fun p => p.2.val ≤ i.val ∧ p.1.length = buffer.length ∧ ∀ j, p.1.val[j]! =
      if at_.val ≤ j ∧ j < at_.val + 64 * p.2.val then
        buffer.val[j]! ^^^ ks key counter nonce (j - at_.val)
      else buffer.val[j]!)
  · rintro ⟨b, k⟩ ⟨hk, hbl, hbv⟩
    simp only at hk hbl hbv ⊢
    unfold chacha20.neon.xor_blocks_loop1.body
    simp only [hBB]
    split
    · rename_i hlt
      have hlt' : k.val < i.val := by scalar_tac
      clear hlt
      have hkN : k.val < N.val := by omega
      have hmax := Slice.property buffer
      simp only [Slice.length] at hb hbl
      have hkl : 64 * k.val + 64 < len.val := by
        have : 64 * k.val + 64 ≤ 64 * (N.val - 1) := by omega
        omega
      have hsk : k.val < s.val.length := by simp; omega
      have hstk : k.val < start.val.length := by simp; omega
      have hBk := hB k.val hkN
      rw [getElem!_pos s.val k.val hsk, getElem!_pos start.val k.val hstk] at hBk
      step as ⟨i0, hi0⟩
      step as ⟨block, hblock⟩
      step as ⟨i1, hi1⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec as
        ⟨s1, back, hs1, hs1l, hback⟩
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step with xor_rows_spec s1 a a1 (blockW key (ctrAt counter k.val) nonce)
        (by rw [ha, ha1]; exact hBk) (by rw [hs1l]; omega) as ⟨s2, hs2l, hs2⟩
      step as ⟨k1, hk1⟩
      simp only [Slice.length] at hs2l
      refine ⟨by omega, ?_, fun j => ?_, by omega⟩
      · rw [hback]
        simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]
        exact hbl
      · rw [hback, Slice.setSlice!_val,
          setSlice_rows _ _ (blockW key (ctrAt counter k.val) nonce) _ (by omega) hs2l
            (fun i hi64 => by rw [hs2 i hi64, hs1, hi1]), hbv j]
        by_cases hj : block.val ≤ j ∧ j < block.val + 64
        · rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_left (by omega),
            show j - at_.val = 64 * k.val + (j - block.val) by omega, ks_at _ _ _ _ _ (by omega)]
        · rw [ite_eq_right hj]
          by_cases hj2 : at_.val ≤ j ∧ j < at_.val + 64 * k.val
          · rw [ite_eq_left hj2, ite_eq_left (by omega)]
          · rw [ite_eq_right hj2, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have hki : k.val = i.val := by scalar_tac
      exact ⟨hbl, fun j => by rw [hbv j, hki]⟩
  · refine ⟨by simp, rfl, fun j => ?_⟩
    rw [ite_eq_right (by simp)]

/-- `xor_blocks::<N>` XORs the keystream from block `counter` onto the `len` octets from `at`. -/
@[step] theorem xor_blocks_spec (N : Std.Usize) (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buffer : Slice Std.U8) (at_ len : Std.Usize)
    (hN1 : 1 ≤ N.val) (hN4 : N.val ≤ 4) (hlo : 64 * (N.val - 1) < len.val)
    (hhi : len.val ≤ 64 * N.val) (hb : at_.val + len.val ≤ buffer.length) :
    chacha20.neon.xor_blocks N key counter nonce buffer at_ len ⦃ r =>
      r.length = buffer.length ∧ ∀ i, r.val[i]! =
        if at_.val ≤ i ∧ i < at_.val + len.val then
          buffer.val[i]! ^^^ ks key counter nonce (i - at_.val)
        else buffer.val[i]! ⦄ := by
  unfold chacha20.neon.xor_blocks
  have hBB : chacha20.BLOCK_BYTES = 64#usize := by simp [chacha20.BLOCK_BYTES]
  have hML : chacha20.neon.MAX_LANES = 4#usize := by simp [chacha20.neon.MAX_LANES]
  simp only [hBB, hML]
  step
  step
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step
  step as ⟨i2, hi2⟩
  step
  step as ⟨first, hfirst⟩
  subst hfirst
  step with counter_loop_spec hN4 key counter nonce (Array.repeat N (rows (initW key counter nonce)))
    0#usize (by simp) (fun j hj => by simp [hj, ctrAt_zero]) as ⟨s1, hs1⟩
  step with neon_rounds_spec s1 (fun j => initW key (ctrAt counter j) nonce) hs1 as ⟨s2, hs2⟩
  have hB : ∀ j < N.val, ∀ r < 4, vaddq_u32 (s2.val[j]!.val[r]!) (s1.val[j]!.val[r]!) =
      (rows (blockW key (ctrAt counter j) nonce)).val[r]! :=
    fun j hj r hr => by rw [hs2 j hj, hs1 j hj, add_rows _ _ _ hr]; rfl
  have hi' : i.val = N.val - 1 := by scalar_tac
  step with blocks_loop_spec key counter nonce buffer at_ len s2 s1 i hN4 hi' hlo hb hB as
    ⟨b1, hb1l, hb1⟩
  have hmax := Slice.property buffer
  simp only [Slice.length] at hb hb1l
  have hiN : i.val < N.val := by omega
  have hsi : i.val < s2.val.length := by simp; omega
  have hsti : i.val < s1.val.length := by simp; omega
  have hBi := hB i.val hiN
  rw [getElem!_pos s2.val i.val hsi, getElem!_pos s1.val i.val hsti] at hBi
  have hks : ∀ j, at_.val + 64 * i.val ≤ j → j < at_.val + len.val →
      ks key counter nonce (j - at_.val) =
        serS (blockW key (ctrAt counter i.val) nonce) (j - (at_.val + 64 * i.val)) := by
    intro j hj1 hj2
    rw [show j - at_.val = 64 * i.val + (j - (at_.val + 64 * i.val)) by omega,
      ks_at _ _ _ _ _ (by omega)]
  step as ⟨i3, hi3⟩
  step as ⟨block, hblock⟩
  step as ⟨i4, hi4⟩
  step as ⟨last, hlast⟩
  split
  · rename_i hl64
    have hl : last.val = 64 := by rw [hl64]; rfl
    step as ⟨i5, hi5⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec as
      ⟨s3, back, hs3, hs3l, hback⟩
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step with xor_rows_spec s3 a a1 (blockW key (ctrAt counter i.val) nonce)
      (by rw [ha, ha1]; exact hBi) (by rw [hs3l]; omega) as ⟨s4, hs4l, hs4⟩
    simp only [Slice.length] at hs4l
    refine ⟨?_, fun j => ?_⟩
    · rw [hback]
      simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]
      exact hb1l
    · rw [hback, Slice.setSlice!_val,
        setSlice_rows _ _ (blockW key (ctrAt counter i.val) nonce) _ (by omega) hs4l
          (fun i hi64 => by rw [hs4 i hi64, hs3, hi5]), hb1 j]
      by_cases hj : block.val ≤ j ∧ j < block.val + 64
      · rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_left (by omega),
          hks j (by omega) (by omega), show j - (at_.val + 64 * i.val) = j - block.val by omega]
      · rw [ite_eq_right hj]
        by_cases hj2 : at_.val ≤ j ∧ j < at_.val + 64 * i.val
        · rw [ite_eq_left hj2, ite_eq_left (by omega)]
        · rw [ite_eq_right hj2, ite_eq_right (by omega)]
  · rename_i hl64
    have hl : last.val ≠ 64 := fun h => hl64 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have hlp : last.val < 64 := by omega
    step with Array.to_slice_mut_spec as ⟨t, tback, ht, htback⟩
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step with xor_rows_spec t a a1 (blockW key (ctrAt counter i.val) nonce)
      (by rw [ha, ha1]; exact hBi) (by simp only [Slice.length, ht]; simp) as ⟨t1, ht1l, ht1⟩
    simp only [Slice.length] at ht1l
    have hfrom1 : (tback t1).val = t1.val := by
      rw [htback]
      exact Array.from_slice_val _ _ (by rw [ht1l]; rfl)
    step with Array.to_slice_mut_spec as ⟨u, uback, hu, huback⟩
    have hul : u.val.length = 64 := by rw [hu, hfrom1]; exact ht1l
    step as ⟨i5, hi5⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨s6, hs6, hs6l⟩
    simp only [Slice.length] at hs6l
    step with xor_octets_spec u s6 (by simp only [Slice.length]; omega) as ⟨s7, hs7l, hs7⟩
    simp only [Slice.length] at hs7l
    have hfrom2 : (uback s7).val = s7.val := by
      rw [huback]
      exact Array.from_slice_val _ _ (by rw [hs7l, hul]; rfl)
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec as
      ⟨s8, back, hs8, hs8l, hback⟩
    have hvl : last.val ≤ (uback s7).to_slice.length := by
      simp only [Slice.length, Array.val_to_slice]
      simp; omega
    step as ⟨s9, hs9, hs9l⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s8 s9
      (by rw [hs8l, hs9l]; omega) as ⟨s10, hs10⟩
    subst hs10
    simp only [Slice.length] at hs9l
    refine ⟨?_, fun j => ?_⟩
    · rw [hback]
      simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]
      exact hb1l
    · rw [hback, Slice.setSlice!_val]
      by_cases hj : block.val ≤ j ∧ j < block.val + last.val
      · have hjb : j - block.val < 64 := by omega
        rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨hj.1, by omega, by omega⟩, hs9,
          List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, Nat.zero_add,
          Array.val_to_slice, hfrom2, hs7, ite_eq_left (by simp only [Slice.length]; omega), hs6,
          List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
          show block.val + (j - block.val) = j by omega, hu, hfrom1, ht1 _ hjb, ht,
          Array.repeat_val, List.getElem!_replicate _ (show j - block.val < (64#usize).val from hjb), zero_xor_swap, hb1 j,
          ite_eq_right (by omega), ite_eq_left (by omega), hks j (by omega) (by omega),
          show j - (at_.val + 64 * i.val) = j - block.val by omega]
      · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), hb1 j]
        by_cases hj2 : at_.val ≤ j ∧ j < at_.val + 64 * i.val
        · rw [ite_eq_left hj2, ite_eq_left (by omega)]
        · rw [ite_eq_right hj2, ite_eq_right (by omega)]

/-! ## The keystream over a whole buffer -/

theorem ctrAt_ctrAt (c : Std.U32) (m n : Nat) : ctrAt (ctrAt c m) n = ctrAt c (m + n) := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat 32 ((BitVec.ofNat 32 (c.val + m)).toNat + n)).toNat =
    (BitVec.ofNat 32 (c.val + (m + n))).toNat
  simp only [BitVec.toNat_ofNat]
  omega

theorem ks_shift (key : Array Std.U32 8#usize) (c : Std.U32) (nonce : Array Std.U32 3#usize)
    (m n : Nat) : ks key (ctrAt c m) nonce n = ks key c nonce (64 * m + n) := by
  unfold ks
  rw [ctrAt_ctrAt, show (64 * m + n) / 64 = m + n / 64 by omega,
    show (64 * m + n) % 64 = n % 64 by omega]

theorem ctrAt_add4 (c : Std.U32) (n : Nat) :
    core.num.U32.wrapping_add (ctrAt c n) 4#u32 = ctrAt c (n + 4) := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U32.wrapping_add_val_eq]
  show _ = (BitVec.ofNat 32 (c.val + (n + 4))).toNat
  have e : (ctrAt c n).val = (c.val + n) % 2 ^ 32 := by
    show (BitVec.ofNat 32 (c.val + n)).toNat = _
    rw [BitVec.toNat_ofNat]
  rw [e, BitVec.toNat_ofNat]
  simp [U32.size, U32.numBits]
  omega

theorem pass_loop_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buffer : Slice Std.U8) (len : Std.Usize)
    (hlen : len.val = buffer.length) :
    chacha20.neon.xor_keystream_neon_loop key nonce buffer len counter 0#usize ⦃ r =>
      r.2.2.val ≤ len.val ∧ len.val - r.2.2.val < 256 ∧ r.2.2.val % 64 = 0 ∧
      r.2.1 = ctrAt counter (r.2.2.val / 64) ∧ r.1.length = buffer.length ∧
      ∀ i, r.1.val[i]! = if i < r.2.2.val then buffer.val[i]! ^^^ ks key counter nonce i
        else buffer.val[i]! ⦄ := by
  unfold chacha20.neon.xor_keystream_neon_loop
  have hPB : chacha20.neon.xor_keystream_neon.PASS_BYTES = 4#usize * 64#usize := by
    simp [chacha20.neon.xor_keystream_neon.PASS_BYTES, chacha20.neon.MAX_LANES,
      chacha20.BLOCK_BYTES]
  simp only [Slice.length] at hlen
  have hL : chacha20.neon.LANES = 4#u32 := by simp [chacha20.neon.LANES]
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U32 × Std.Usize) => len.val - p.2.2.val)
    (fun p => p.2.2.val ≤ len.val ∧ p.2.2.val % 64 = 0 ∧
      p.2.1 = ctrAt counter (p.2.2.val / 64) ∧ p.1.length = buffer.length ∧
      ∀ i, p.1.val[i]! = if i < p.2.2.val then buffer.val[i]! ^^^ ks key counter nonce i
        else buffer.val[i]!)
  · rintro ⟨b, ctr, off⟩ ⟨hoff, hmod, hctr, hbl, hbv⟩
    simp only at hoff hmod hctr hbl hbv ⊢
    unfold chacha20.neon.xor_keystream_neon_loop.body
    simp only [hPB, hL, bind_ok]
    step as ⟨i, hi⟩
    step as ⟨pb, hpb⟩
    split
    · rename_i hge
      have hge' : 256 ≤ len.val - off.val := by scalar_tac
      clear hge
      have hpb' : pb = 256#usize := by
        apply UScalar.eq_of_val_eq; rw [hpb]; rfl
      subst hpb'
      step with xor_blocks_spec 4#usize key ctr nonce b off 256#usize (by simp) (by simp)
        (by simp) (by simp) (by simp only [Slice.length] at hbl ⊢; omega) as ⟨b1, hb1l, hb1⟩
      step as ⟨ctr1, hctr1⟩
      step as ⟨off1, hoff1⟩
      refine ⟨by omega, by omega, ?_, by rw [hb1l]; exact hbl, fun j => ?_, by omega⟩
      · rw [hctr1, hctr, ctrAt_add4, hoff1]
        congr 1
        omega
      · rw [hb1 j, hbv j, hoff1]
        by_cases hj : off.val ≤ j ∧ j < off.val + 256
        · rw [ite_eq_left (by simpa using hj), ite_eq_right (by omega), ite_eq_left (by omega), hctr, ks_shift,
            show 64 * (off.val / 64) + (j - off.val) = j by omega]
        · rw [ite_eq_right (by simpa using hj)]
          by_cases hj2 : j < off.val
          · rw [ite_eq_left hj2, ite_eq_left (by omega)]
          · rw [ite_eq_right hj2, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      exact ⟨hoff, by scalar_tac, hmod, hctr, hbl, hbv⟩
  · refine ⟨by simp, by simp, by simp [ctrAt_zero], rfl, fun i => ?_⟩
    rw [ite_eq_right (by simp)]

/-- The NEON keystream: octet `k` of the result is octet `k` of the buffer XOR octet `k` of the
keystream from block `counter`, block counters wrapping modulo `2^32`. -/
@[step] theorem xor_keystream_neon_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buffer : Slice Std.U8) :
    chacha20.neon.xor_keystream_neon key counter nonce buffer ⦃ r =>
      r.length = buffer.length ∧
        ∀ k < buffer.length, r.val[k]! = buffer.val[k]! ^^^ ks key counter nonce k ⦄ := by
  unfold chacha20.neon.xor_keystream_neon
  have hBB : chacha20.BLOCK_BYTES = 64#usize := by simp [chacha20.BLOCK_BYTES]
  simp only [hBB]
  have hlen : (Slice.len buffer).val = buffer.length := by simp
  step with pass_loop_spec key counter nonce buffer (Slice.len buffer) hlen as
    ⟨b, ctr, off, hoff, hrest, hmod, hctr, hbl, hbv⟩
  rw [hlen] at hoff hrest
  step as ⟨rest, hr⟩
  rw [hlen] at hr
  simp only [Slice.length] at hoff hrest hr
  step with core.num.Usize.div_ceil.spec rest 64#usize (by simp) as ⟨d, hd⟩
  have hd' : d.val = (rest.val + 63) / 64 := by
    rw [hd, Nat.ceilDiv_eq_add_pred_div]; rfl
  have fin : ∀ n : Std.Usize, 1 ≤ n.val → n.val ≤ 4 → 64 * (n.val - 1) < rest.val →
      rest.val ≤ 64 * n.val →
      chacha20.neon.xor_blocks n key ctr nonce b off rest ⦃ r =>
        r.length = buffer.length ∧
          ∀ k < buffer.length, r.val[k]! = buffer.val[k]! ^^^ ks key counter nonce k ⦄ := by
    intro n h1 h4 hlo hhi
    apply WP.spec_mono (xor_blocks_spec n key ctr nonce b off rest h1 h4 hlo hhi
      (by simp only [Slice.length] at hbl ⊢; omega))
    rintro r ⟨hrl, hrv⟩
    refine ⟨by rw [hrl]; exact hbl, fun k hk => ?_⟩
    simp only [Slice.length] at hk
    rw [hrv k, hbv k]
    by_cases hko : k < off.val
    · rw [ite_eq_right (by omega), ite_eq_left hko]
    · rw [ite_eq_left (by omega), ite_eq_right hko, hctr, ks_shift,
        show 64 * (off.val / 64) + (k - off.val) = k by omega]
  obtain h | h | h | h | h : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 := by
    omega
  · simp only [h, WP.spec_ok]
    refine ⟨hbl, fun k hk => ?_⟩
    simp only [Slice.length] at hk
    rw [hbv k, ite_eq_left (by omega)]
  · simp only [h]; exact fin 1#usize (by simp) (by simp) (by simp; omega) (by simp; omega)
  · simp only [h]; exact fin 2#usize (by simp) (by simp) (by simp; omega) (by simp; omega)
  · simp only [h]; exact fin 3#usize (by simp) (by simp) (by simp; omega) (by simp; omega)
  · simp only [h]; exact fin 4#usize (by simp) (by simp) (by simp; omega) (by simp; omega)

/-- `xor_keystream` checks the block budget and runs the NEON keystream. -/
@[step] theorem xor_keystream_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buf : Slice Std.U8)
    (hfit : counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32) :
    chacha20.xor_keystream key counter nonce buf ⦃ r =>
      r.length = buf.length ∧
        ∀ k < buf.length, r.val[k]! = buf.val[k]! ^^^ ks key counter nonce k ⦄ := by
  unfold chacha20.xor_keystream chacha20.neon.xor_keystream
  step as ⟨b, hb⟩
  have hl : (Slice.len buf).val = buf.length := by simp
  rw [hb, hl, decide_eq_true hfit]
  step
  exact xor_keystream_neon_spec key counter nonce buf

theorem st1Into_getElem! (l : List Std.U8) (at_ : Nat) (v : BitVec 128) (h : at_ + 16 ≤ l.length)
    (i : Nat) : (st1Into l at_ v)[i]! =
      if at_ ≤ i ∧ i < at_ + 16 then ⟨elem v (i - at_) 8⟩ else l[i]! := by
  rw [st1Into_eq _ _ _ h]
  split
  · rename_i hi
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨hi.1, by rw [st1Octets_length]; omega, by omega⟩,
      st1Octets_getElem! _ _ (by omega)]
  · rw [List.getElem!_setSlice!_same]
    rw [st1Octets_length]; omega

/-- `first_half_block`: octets 0 to 31 of block `counter`'s serialization (section 2.6). -/
@[step] theorem first_half_block_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    chacha20.first_half_block key counter nonce ⦃ out =>
      ∀ i < 32, out.val[i]! = serS (blockW key counter nonce) i ⦄ := by
  unfold chacha20.first_half_block chacha20.neon.first_half_block
    chacha20.neon.first_half_block_neon
  step as ⟨start, hstart⟩
  subst hstart
  step with neon_rounds_spec (Array.make 1#usize [rows (initW key counter nonce)])
    (fun _ => initW key counter nonce) (by
      intro j hj
      have : j = 0 := by simp at hj; omega
      subst this; simp) as ⟨s, hs⟩
  step with Array.to_slice_mut_spec as ⟨o1, back1, hp1, hback1⟩
  step as ⟨a, ha⟩
  step as ⟨u, hu⟩
  step as ⟨u1, hu1⟩
  simp only [core.core_arch.arm_shared.neon.generated.vaddq_u32,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32, bind_ok]
  step with store_octets_spec o1 0#usize _ (by simp [Slice.length, hp1]) as ⟨o2, ho2⟩
  step with Array.to_slice_mut_spec as ⟨o3, back3, hp3, hback3⟩
  step as ⟨u4, hu4⟩
  step as ⟨u5, hu5⟩
  have hl1 : o2.val.length = 32 := by
    rw [ho2, st1Into_length _ _ _ (by simp [hp1]), hp1]; simp
  have hl3 : o3.val.length = 32 := by
    rw [hp3, hback1, Array.from_slice_val _ _ (by rw [hl1]; rfl), hl1]
  step with store_octets_spec o3 16#usize _ (by simp [Slice.length, hl3]) as ⟨o4, ho4⟩
  intro i hi
  have hs0 : s.val[0]! = rows (Aead.Spec.ChaCha20.rounds (initW key counter nonce)) := hs 0 (by simp)
  have hW : ∀ r < 2, vaddq_u32 ((rows (Aead.Spec.ChaCha20.rounds (initW key counter nonce))).val[r]!)
      ((rows (initW key counter nonce)).val[r]!) = (rows (blockW key counter nonce)).val[r]! := by
    intro r hr; rw [add_rows _ _ _ (by omega)]; rfl
  rw [hback3, Array.from_slice_val _ _ (by rw [ho4, st1Into_length _ _ _ (by omega), hl3]; rfl), ho4,
    st1Into_getElem! _ _ _ (by omega), hp3, hback1, Array.from_slice_val _ _ (by rw [hl1]; rfl),
    ho2, st1Into_getElem! _ _ _ (by simp [hp1])]
  have e0 : vaddq_u32 u u1 = (rows (blockW key counter nonce)).val[0]! := by
    subst hu hu1 ha
    rw [← getElem!_pos, ← getElem!_pos, ← getElem!_pos, hs0]
    exact hW 0 (by omega)
  have e1 : vaddq_u32 u4 u5 = (rows (blockW key counter nonce)).val[1]! := by
    subst hu4 hu5 ha
    rw [← getElem!_pos, ← getElem!_pos, ← getElem!_pos, hs0]
    exact hW 1 (by omega)
  rw [e0, e1]
  simp only [vreinterpretq]
  by_cases hi16 : i < 16
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), row_octet _ 0 _ (by omega) (by omega),
      show 16 * 0 + (i - 0) = i by omega]
  · rw [ite_eq_left (by omega), row_octet _ 1 _ (by omega) (by omega),
      show 16 * 1 + (i - 16) = i by omega]

/-- `apply_keystream`: section 2.4.1's `chacha20_encrypt` of the buffer, or `CounterExhausted`
with the buffer untouched where the spec has no encryption. -/
theorem apply_keystream_spec (key : Array Std.U8 32#usize) (counter : Std.U32)
    (nonce : Array Std.U8 12#usize) (buf : Slice Std.U8) :
    chacha20.apply_keystream key counter nonce buf ⦃ r =>
      match Aead.Spec.ChaCha20.encrypt (octVec key) (wd counter) (octVec nonce)
          (bytesOf buf.val) with
      | some out => r.1 = .Ok () ∧ bytesOf r.2.val = out
      | none => r.1 = .Err aead_ciphers.error.Error.CounterExhausted ∧ r.2 = buf ⦄ := by
  unfold chacha20.apply_keystream
  step as ⟨b, hb⟩
  have hl : (Slice.len buf).val = buf.length := by simp
  rw [hl] at hb
  split
  · rename_i hbt
    have hfit : counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32 := by
      rw [hb] at hbt; simpa using hbt
    step as ⟨kw, hkw⟩
    step as ⟨nw, hnw⟩
    step with xor_keystream_spec kw counter nw buf hfit as ⟨r, hrl, hr⟩
    rw [encrypt_bytes key nonce kw nw counter hkw hnw buf.val r.val hfit hrl hr]
  · rename_i hbf
    have hnf : ¬ (counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32) := by
      rw [hb] at hbf; simpa using hbf
    simp only [WP.spec_ok]
    have hnone : Aead.Spec.ChaCha20.encrypt (octVec key) (wd counter) (octVec nonce)
        (bytesOf buf.val) = none := by
      unfold Aead.Spec.ChaCha20.encrypt
      rw [ite_eq_left (by rw [bytesOf_size, wd_toNat]; simp only [Slice.length] at hnf; omega)]
    rw [hnone]
    simp

end Chacha20Poly1305.Neon
