import AesGcm.Proofs.BitslicedEncrypt
import AesGcm.Proofs.BitslicedMix
import AeadCiphers.Proofs.Lanes
import Aead.Spec.Tables

/-!
# The AES instructions as FIPS 197's round steps

A register holds a state with octet `i` in element `i` of eight bits, the order `LD1` and `ST1`
of sixteen octets give it (`vs`). On that form `AESE` is `SHIFTROWS(SUBBYTES(s ⊕ k))`, `AESMC`
is `MIXCOLUMNS()` and `EOR` is the octet-wise exclusive-or (FIPS 197 sections 5.1.1 to 5.1.4),
so `AESMC(AESE(s, k))` is a middle round of Algorithm 1 with its round key added first, and
`EOR(AESE(s, k), k')` its last round.
-/

namespace AesGcm.Armv8

open Aead.Spec ArmA64 AeadCiphers.Lanes

/-- The state a register holds: octet `i` is element `i` of eight bits. -/
def vs (v : BitVec 128) : Aes.State := Vector.ofFn fun i => UInt8.ofBitVec (elem v i.val 8)

theorem vs_getElem (v : BitVec 128) (i : Nat) (hi : i < 16) :
    (vs v)[i] = UInt8.ofBitVec (elem v i 8) := by
  simp [vs]

/-! ## Octets of a register -/

/-- Every register is the sixteen octets it holds. -/
theorem lanes8_eta (v : BitVec 128) :
    v = lanes8 (elem v 0 8) (elem v 1 8) (elem v 2 8) (elem v 3 8) (elem v 4 8) (elem v 5 8)
      (elem v 6 8) (elem v 7 8) (elem v 8 8) (elem v 9 8) (elem v 10 8) (elem v 11 8)
      (elem v 12 8) (elem v 13 8) (elem v 14 8) (elem v 15 8) := by bits

theorem xor_lanes8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    lanes8 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ^^^
        lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =
      lanes8 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) (a4 ^^^ b4) (a5 ^^^ b5)
        (a6 ^^^ b6) (a7 ^^^ b7) (a8 ^^^ b8) (a9 ^^^ b9) (a10 ^^^ b10) (a11 ^^^ b11)
        (a12 ^^^ b12) (a13 ^^^ b13) (a14 ^^^ b14) (a15 ^^^ b15) := by bits

theorem elem_xor (a b : BitVec 128) (i : Nat) : elem (a ^^^ b) i 8 = elem a i 8 ^^^ elem b i 8 := by
  simp only [elem]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj]

theorem EOR_eq (a b : BitVec 128) : EOR a b = a ^^^ b := by
  simp only [EOR, Zeros, BitVec.zero_xor, BitVec.and_allOnes]
  exact BitVec.xor_comm _ _

/-- `EOR` is the octet-wise exclusive-or of the states. -/
theorem vs_eor (a b : BitVec 128) : vs (EOR a b) = Vector.zipWith (· ^^^ ·) (vs a) (vs b) := by
  apply Vector.ext
  intro i hi
  simp only [vs_getElem _ _ hi, Vector.getElem_zipWith, EOR_eq, elem_xor]
  rfl

/-! ## `SUBBYTES()` -/

/-- Arm's `GF2_sbox` table is FIPS 197's `SBOX()` (Table 4). -/
theorem sbox_table : ∀ n : Fin 256,
    (ArmA64.sbox.getD n.val 0) = (Tables.sboxTable[n]).toBitVec := by
  decide +kernel

theorem sbox_eq (x : BitVec 8) :
    UInt8.ofBitVec (ArmA64.sbox.getD x.toNat 0) = Aes.sboxValues[(UInt8.ofBitVec x).toFin] := by
  rw [Tables.sbox_eq_table]
  have := sbox_table x.toFin
  simp only [BitVec.val_toFin] at this
  rw [this]
  rfl

theorem AESSubBytes_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    AESSubBytes (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      lanes8 (sbox.getD b0.toNat 0) (sbox.getD b1.toNat 0) (sbox.getD b2.toNat 0)
        (sbox.getD b3.toNat 0) (sbox.getD b4.toNat 0) (sbox.getD b5.toNat 0)
        (sbox.getD b6.toNat 0) (sbox.getD b7.toNat 0) (sbox.getD b8.toNat 0)
        (sbox.getD b9.toNat 0) (sbox.getD b10.toNat 0) (sbox.getD b11.toNat 0)
        (sbox.getD b12.toNat 0) (sbox.getD b13.toNat 0) (sbox.getD b14.toNat 0)
        (sbox.getD b15.toNat 0) := by
  simp only [AESSubBytes, forLoop_sixteen, Zeros_lanes8, elem8_0, elem8_1, elem8_2, elem8_3,
    elem8_4, elem8_5, elem8_6, elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13,
    elem8_14, elem8_15, setElem_lanes8_0, setElem_lanes8_1, setElem_lanes8_2, setElem_lanes8_3,
    setElem_lanes8_4, setElem_lanes8_5, setElem_lanes8_6, setElem_lanes8_7, setElem_lanes8_8,
    setElem_lanes8_9, setElem_lanes8_10, setElem_lanes8_11, setElem_lanes8_12, setElem_lanes8_13,
    setElem_lanes8_14, setElem_lanes8_15]

theorem AESShiftRows_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    AESShiftRows (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      lanes8 b0 b5 b10 b15 b4 b9 b14 b3 b8 b13 b2 b7 b12 b1 b6 b11 := by
  simp only [AESShiftRows, elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6,
    elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15]
  rfl

theorem vs_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (i : Nat)
    (hi : i < 16) :
    (vs (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15))[i] =
      UInt8.ofBitVec ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15][i]'
        (by simpa using hi)) := by
  rw [vs_getElem _ _ hi]
  interval_cases i <;> simp only [elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6,
    elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15] <;> rfl

theorem elem_subBytes (v : BitVec 128) (i : Nat) (hi : i < 16) :
    elem (AESSubBytes v) i 8 = sbox.getD (elem v i 8).toNat 0 := by
  rw [lanes8_eta v, AESSubBytes_lanes8]
  interval_cases i <;> simp only [elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6, elem8_7, elem8_8,
    elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15]

theorem elem_shiftRows (v : BitVec 128) (i : Nat) (hi : i < 16) :
    elem (AESShiftRows v) i 8 = elem v (i % 4 + 4 * ((i / 4 + i % 4) % 4)) 8 := by
  rw [lanes8_eta v, AESShiftRows_lanes8]
  interval_cases i <;> simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul,
    elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6, elem8_7, elem8_8,
    elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15]

theorem vs_subBytes (v : BitVec 128) : vs (AESSubBytes v) = Aes.subBytes (vs v) := by
  apply Vector.ext
  intro i hi
  rw [vs_getElem _ _ hi, elem_subBytes _ _ hi, Aes.subBytes, Vector.getElem_map, vs_getElem _ _ hi,
    sbox_eq]

theorem vs_shiftRows (v : BitVec 128) : vs (AESShiftRows v) = Aes.shiftRows (vs v) := by
  apply Vector.ext
  intro i hi
  rw [vs_getElem _ _ hi, elem_shiftRows _ _ hi, Aes.shiftRows, Vector.getElem_ofFn,
    vs_getElem v (i % 4 + 4 * ((i / 4 + i % 4) % 4)) (by omega)]

/-- `SUBBYTES()` acts on each octet, so it commutes with `SHIFTROWS()`. -/
theorem subBytes_shiftRows (s : Aes.State) :
    Aes.subBytes (Aes.shiftRows s) = Aes.shiftRows (Aes.subBytes s) := by
  apply Vector.ext
  intro i hi
  simp only [Aes.subBytes, Aes.shiftRows, Vector.getElem_map, Vector.getElem_ofFn]

/-- `AESE` on a state and a round key: `SHIFTROWS(SUBBYTES(s ⊕ k))` (sections 5.1.1, 5.1.2 and
5.1.4). -/
theorem vs_aese (d k : BitVec 128) :
    vs (AESE d k) = Aes.shiftRows (Aes.subBytes (Vector.zipWith (· ^^^ ·) (vs d) (vs k))) := by
  rw [← vs_eor, EOR_eq, AESE, vs_subBytes, vs_shiftRows, subBytes_shiftRows]

/-! ## `MIXCOLUMNS()` -/

theorem ffmul02_fin : ∀ n : Fin 256,
    FFmul02 (BitVec.ofFin n) = (Gf256.mul 0x02 (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec := by
  decide +kernel

theorem ffmul02_eq (u : UInt8) : FFmul02 u.toBitVec = (Gf256.mul 0x02 u).toBitVec :=
  ffmul02_fin u.toBitVec.toFin

theorem AESMixColumns_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    AESMixColumns (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      lanes8 (FFmul02 b0 ^^^ FFmul03 b1 ^^^ b2 ^^^ b3) (FFmul02 b1 ^^^ FFmul03 b2 ^^^ b3 ^^^ b0)
        (FFmul02 b2 ^^^ FFmul03 b3 ^^^ b0 ^^^ b1) (FFmul02 b3 ^^^ FFmul03 b0 ^^^ b1 ^^^ b2)
        (FFmul02 b4 ^^^ FFmul03 b5 ^^^ b6 ^^^ b7) (FFmul02 b5 ^^^ FFmul03 b6 ^^^ b7 ^^^ b4)
        (FFmul02 b6 ^^^ FFmul03 b7 ^^^ b4 ^^^ b5) (FFmul02 b7 ^^^ FFmul03 b4 ^^^ b5 ^^^ b6)
        (FFmul02 b8 ^^^ FFmul03 b9 ^^^ b10 ^^^ b11) (FFmul02 b9 ^^^ FFmul03 b10 ^^^ b11 ^^^ b8)
        (FFmul02 b10 ^^^ FFmul03 b11 ^^^ b8 ^^^ b9) (FFmul02 b11 ^^^ FFmul03 b8 ^^^ b9 ^^^ b10)
        (FFmul02 b12 ^^^ FFmul03 b13 ^^^ b14 ^^^ b15) (FFmul02 b13 ^^^ FFmul03 b14 ^^^ b15 ^^^ b12)
        (FFmul02 b14 ^^^ FFmul03 b15 ^^^ b12 ^^^ b13)
        (FFmul02 b15 ^^^ FFmul03 b12 ^^^ b13 ^^^ b14) := by
  simp only [AESMixColumns, forLoop_sixteen, Zeros_lanes8, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceMul, elem8_0, elem8_1, elem8_2, elem8_3,
    elem8_4, elem8_5, elem8_6, elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13,
    elem8_14, elem8_15, setElem_lanes8_0, setElem_lanes8_1, setElem_lanes8_2, setElem_lanes8_3,
    setElem_lanes8_4, setElem_lanes8_5, setElem_lanes8_6, setElem_lanes8_7, setElem_lanes8_8,
    setElem_lanes8_9, setElem_lanes8_10, setElem_lanes8_11, setElem_lanes8_12, setElem_lanes8_13,
    setElem_lanes8_14, setElem_lanes8_15]

theorem ofBitVec_xor (a b : BitVec 8) :
    UInt8.ofBitVec (a ^^^ b) = UInt8.ofBitVec a ^^^ UInt8.ofBitVec b := rfl

theorem mix_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    vs (AESMixColumns (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) =
      Aes.mixColumns (vs (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) := by
  rw [AESMixColumns_lanes8]
  apply Vector.ext
  intro i hi
  rw [vs_lanes8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi, Bitsliced.mixColumns_get _ _ hi]
  apply UInt8.toBitVec_inj.mp
  interval_cases i <;> simp only [vs_lanes8, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceSub, List.getElem_cons_zero, List.getElem_cons_succ,
    Vector.getElem_mk, List.getElem_toArray, Bitsliced.mul1_eq, Bitsliced.mul3_eq,
    UInt8.toBitVec_xor, ← ffmul02_eq, FFmul03, UInt8.toBitVec_zero,
    BitVec.zero_xor] <;> ac_rfl

/-- `AESMC` is `MIXCOLUMNS()` (section 5.1.3). -/
theorem vs_aesmc (x : BitVec 128) : vs (AESMC x) = Aes.mixColumns (vs x) := by
  rw [AESMC, lanes8_eta x, mix_lanes8]

end AesGcm.Armv8
