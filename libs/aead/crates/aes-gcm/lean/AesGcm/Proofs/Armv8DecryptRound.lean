import AesGcm.Proofs.Armv8Lanes
import ArmA64.AesInverse

/-!
# The AES decryption instructions as FIPS 197's inverse round steps

On the register form `vs` of `Armv8Round`, `AESD` is `INVSUBBYTES(INVSHIFTROWS(s ⊕ k))` and
`AESIMC` is `INVMIXCOLUMNS()` (FIPS 197 sections 5.3.1 to 5.3.4). `INVMIXCOLUMNS()` is linear
over the exclusive-or, which is what section 5.3.5's equivalent inverse cipher rests on: with
round keys `1` to `Nr - 1` passed through `INVMIXCOLUMNS()` (`eqKey`), the hardware's rounds give
`INVCIPHER()` (Algorithm 3). `aft j` is Algorithm 3's state after its first key addition and `j`
of its middle rounds.
-/

namespace AesGcm.Armv8Dec

open Aead.Spec ArmA64 AeadCiphers.Lanes AesGcm.Armv8 AesGcm.Bitsliced

/-! ## `INVSUBBYTES()` and `INVSHIFTROWS()` -/

theorem invSbox_table : ∀ n : Fin 256,
    (ArmA64.invSbox.getD n.val 0) = (Tables.invSboxTable[n]).toBitVec := by
  decide +kernel

theorem invSbox_eq (x : BitVec 8) :
    UInt8.ofBitVec (ArmA64.invSbox.getD x.toNat 0) =
      Aes.invSboxValues[(UInt8.ofBitVec x).toFin] := by
  rw [Tables.invSbox_eq_table]
  have := invSbox_table x.toFin
  simp only [BitVec.val_toFin] at this
  rw [this]
  rfl

theorem AESInvSubBytes_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    AESInvSubBytes (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      lanes8 (invSbox.getD b0.toNat 0) (invSbox.getD b1.toNat 0) (invSbox.getD b2.toNat 0)
        (invSbox.getD b3.toNat 0) (invSbox.getD b4.toNat 0) (invSbox.getD b5.toNat 0)
        (invSbox.getD b6.toNat 0) (invSbox.getD b7.toNat 0) (invSbox.getD b8.toNat 0)
        (invSbox.getD b9.toNat 0) (invSbox.getD b10.toNat 0) (invSbox.getD b11.toNat 0)
        (invSbox.getD b12.toNat 0) (invSbox.getD b13.toNat 0) (invSbox.getD b14.toNat 0)
        (invSbox.getD b15.toNat 0) := by
  simp only [AESInvSubBytes, forLoop_sixteen, Zeros_lanes8, elem8_0, elem8_1, elem8_2, elem8_3,
    elem8_4, elem8_5, elem8_6, elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13,
    elem8_14, elem8_15, setElem_lanes8_0, setElem_lanes8_1, setElem_lanes8_2, setElem_lanes8_3,
    setElem_lanes8_4, setElem_lanes8_5, setElem_lanes8_6, setElem_lanes8_7, setElem_lanes8_8,
    setElem_lanes8_9, setElem_lanes8_10, setElem_lanes8_11, setElem_lanes8_12, setElem_lanes8_13,
    setElem_lanes8_14, setElem_lanes8_15]

theorem AESInvShiftRows_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    AESInvShiftRows (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      lanes8 b0 b13 b10 b7 b4 b1 b14 b11 b8 b5 b2 b15 b12 b9 b6 b3 := by
  simp only [AESInvShiftRows, elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6,
    elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15]
  rfl

theorem elem_invSubBytes (v : BitVec 128) (i : Nat) (hi : i < 16) :
    elem (AESInvSubBytes v) i 8 = invSbox.getD (elem v i 8).toNat 0 := by
  rw [lanes8_eta v, AESInvSubBytes_lanes8]
  interval_cases i <;> simp only [elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6,
    elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15]

theorem elem_invShiftRows (v : BitVec 128) (i : Nat) (hi : i < 16) :
    elem (AESInvShiftRows v) i 8 = elem v (i % 4 + 4 * ((i / 4 + 4 - i % 4) % 4)) 8 := by
  rw [lanes8_eta v, AESInvShiftRows_lanes8]
  interval_cases i <;> simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceSub, elem8_0, elem8_1, elem8_2, elem8_3, elem8_4, elem8_5, elem8_6, elem8_7,
    elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13, elem8_14, elem8_15]

theorem vs_invSubBytes (v : BitVec 128) : vs (AESInvSubBytes v) = Aes.invSubBytes (vs v) := by
  apply Vector.ext
  intro i hi
  rw [vs_getElem _ _ hi, elem_invSubBytes _ _ hi, Aes.invSubBytes, Vector.getElem_map,
    vs_getElem _ _ hi, invSbox_eq]

theorem vs_invShiftRows (v : BitVec 128) : vs (AESInvShiftRows v) = Aes.invShiftRows (vs v) := by
  apply Vector.ext
  intro i hi
  rw [vs_getElem _ _ hi, elem_invShiftRows _ _ hi, Aes.invShiftRows, Vector.getElem_ofFn,
    vs_getElem v (i % 4 + 4 * ((i / 4 + 4 - i % 4) % 4)) (by omega)]

theorem vs_xor (a b : BitVec 128) :
    vs (a ^^^ b) = Vector.zipWith (· ^^^ ·) (vs a) (vs b) := by
  rw [← vs_eor, EOR_eq]

/-- `AESD` on a state and a round key: `INVSUBBYTES(INVSHIFTROWS(s ⊕ k))` (sections 5.3.1,
5.3.2 and 5.3.4). -/
theorem vs_aesd (d k : BitVec 128) :
    vs (AESD d k) =
      Aes.invSubBytes (Aes.invShiftRows (Vector.zipWith (· ^^^ ·) (vs d) (vs k))) := by
  rw [AESD, vs_invSubBytes, vs_invShiftRows, vs_xor]

/-! ## `INVMIXCOLUMNS()` -/

theorem mul0e_fin : ∀ n : Fin 256,
    (Gf256.mul 0x0e (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec = FFmul0E (BitVec.ofFin n) := by
  decide +kernel

theorem mul0b_fin : ∀ n : Fin 256,
    (Gf256.mul 0x0b (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec = FFmul0B (BitVec.ofFin n) := by
  decide +kernel

theorem mul0d_fin : ∀ n : Fin 256,
    (Gf256.mul 0x0d (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec = FFmul0D (BitVec.ofFin n) := by
  decide +kernel

theorem mul09_fin : ∀ n : Fin 256,
    (Gf256.mul 0x09 (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec = FFmul09 (BitVec.ofFin n) := by
  decide +kernel

theorem mul0e_eq (u : UInt8) : (Gf256.mul 0x0e u).toBitVec = FFmul0E u.toBitVec :=
  mul0e_fin u.toBitVec.toFin

theorem mul0b_eq (u : UInt8) : (Gf256.mul 0x0b u).toBitVec = FFmul0B u.toBitVec :=
  mul0b_fin u.toBitVec.toFin

theorem mul0d_eq (u : UInt8) : (Gf256.mul 0x0d u).toBitVec = FFmul0D u.toBitVec :=
  mul0d_fin u.toBitVec.toFin

theorem mul09_eq (u : UInt8) : (Gf256.mul 0x09 u).toBitVec = FFmul09 u.toBitVec :=
  mul09_fin u.toBitVec.toFin

theorem AESInvMixColumns_lanes8
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    AESInvMixColumns (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      lanes8 (FFmul0E b0 ^^^ FFmul0B b1 ^^^ FFmul0D b2 ^^^ FFmul09 b3)
        (FFmul0E b1 ^^^ FFmul0B b2 ^^^ FFmul0D b3 ^^^ FFmul09 b0)
        (FFmul0E b2 ^^^ FFmul0B b3 ^^^ FFmul0D b0 ^^^ FFmul09 b1)
        (FFmul0E b3 ^^^ FFmul0B b0 ^^^ FFmul0D b1 ^^^ FFmul09 b2)
        (FFmul0E b4 ^^^ FFmul0B b5 ^^^ FFmul0D b6 ^^^ FFmul09 b7)
        (FFmul0E b5 ^^^ FFmul0B b6 ^^^ FFmul0D b7 ^^^ FFmul09 b4)
        (FFmul0E b6 ^^^ FFmul0B b7 ^^^ FFmul0D b4 ^^^ FFmul09 b5)
        (FFmul0E b7 ^^^ FFmul0B b4 ^^^ FFmul0D b5 ^^^ FFmul09 b6)
        (FFmul0E b8 ^^^ FFmul0B b9 ^^^ FFmul0D b10 ^^^ FFmul09 b11)
        (FFmul0E b9 ^^^ FFmul0B b10 ^^^ FFmul0D b11 ^^^ FFmul09 b8)
        (FFmul0E b10 ^^^ FFmul0B b11 ^^^ FFmul0D b8 ^^^ FFmul09 b9)
        (FFmul0E b11 ^^^ FFmul0B b8 ^^^ FFmul0D b9 ^^^ FFmul09 b10)
        (FFmul0E b12 ^^^ FFmul0B b13 ^^^ FFmul0D b14 ^^^ FFmul09 b15)
        (FFmul0E b13 ^^^ FFmul0B b14 ^^^ FFmul0D b15 ^^^ FFmul09 b12)
        (FFmul0E b14 ^^^ FFmul0B b15 ^^^ FFmul0D b12 ^^^ FFmul09 b13)
        (FFmul0E b15 ^^^ FFmul0B b12 ^^^ FFmul0D b13 ^^^ FFmul09 b14) := by
  simp only [AESInvMixColumns, forLoop_sixteen, Zeros_lanes8, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceMul, elem8_0, elem8_1, elem8_2, elem8_3,
    elem8_4, elem8_5, elem8_6, elem8_7, elem8_8, elem8_9, elem8_10, elem8_11, elem8_12, elem8_13,
    elem8_14, elem8_15, setElem_lanes8_0, setElem_lanes8_1, setElem_lanes8_2, setElem_lanes8_3,
    setElem_lanes8_4, setElem_lanes8_5, setElem_lanes8_6, setElem_lanes8_7, setElem_lanes8_8,
    setElem_lanes8_9, setElem_lanes8_10, setElem_lanes8_11, setElem_lanes8_12, setElem_lanes8_13,
    setElem_lanes8_14, setElem_lanes8_15]

theorem invMixColumns_get (s : Aes.State) (i : Nat) (hi : i < 16) :
    (Aes.invMixColumns s)[i] =
      (((0 ^^^ Gf256.mul (#v[0x0e, 0x09, 0x0d, 0x0b] : Aes.Word)[(i % 4 + 4 - 0) % 4]
          s[0 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[0x0e, 0x09, 0x0d, 0x0b] : Aes.Word)[(i % 4 + 4 - 1) % 4] s[1 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[0x0e, 0x09, 0x0d, 0x0b] : Aes.Word)[(i % 4 + 4 - 2) % 4] s[2 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[0x0e, 0x09, 0x0d, 0x0b] : Aes.Word)[(i % 4 + 4 - 3) % 4]
          s[3 + 4 * (i / 4)] := by
  have hf : List.finRange 4 = [0, 1, 2, 3] := rfl
  simp only [Aes.invMixColumns, Aes.ofColumns, Aes.matMul, Aes.column, Vector.getElem_ofFn, hf,
    List.foldl_cons, List.foldl_nil, Gf256.add]
  rfl

theorem invMix_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    vs (AESInvMixColumns (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) =
      Aes.invMixColumns (vs (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) := by
  rw [AESInvMixColumns_lanes8]
  apply Vector.ext
  intro i hi
  rw [vs_lanes8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi, invMixColumns_get _ _ hi]
  apply UInt8.toBitVec_inj.mp
  interval_cases i <;> simp only [vs_lanes8, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceSub, List.getElem_cons_zero, List.getElem_cons_succ,
    Vector.getElem_mk, List.getElem_toArray, UInt8.toBitVec_xor, mul0e_eq, mul0b_eq, mul0d_eq,
    mul09_eq, UInt8.toBitVec_zero, BitVec.zero_xor] <;> ac_rfl

/-- `AESIMC` is `INVMIXCOLUMNS()` (section 5.3.3). -/
theorem vs_aesimc (x : BitVec 128) : vs (AESIMC x) = Aes.invMixColumns (vs x) := by
  rw [AESIMC, lanes8_eta x, invMix_lanes8]

/-! ## `INVMIXCOLUMNS()` is linear -/

theorem FFmul02_xor_fin : ∀ x y : Fin 256,
    FFmul02 (BitVec.ofFin x ^^^ BitVec.ofFin y) =
      FFmul02 (BitVec.ofFin x) ^^^ FFmul02 (BitVec.ofFin y) := by
  decide +kernel

theorem FFmul02_xor (a b : BitVec 8) : FFmul02 (a ^^^ b) = FFmul02 a ^^^ FFmul02 b :=
  FFmul02_xor_fin a.toFin b.toFin

theorem FFmul0E_xor (a b : BitVec 8) : FFmul0E (a ^^^ b) = FFmul0E a ^^^ FFmul0E b := by
  simp only [FFmul0E, FFmul02_xor]; ac_rfl

theorem FFmul0B_xor (a b : BitVec 8) : FFmul0B (a ^^^ b) = FFmul0B a ^^^ FFmul0B b := by
  simp only [FFmul0B, FFmul02_xor]; ac_rfl

theorem FFmul0D_xor (a b : BitVec 8) : FFmul0D (a ^^^ b) = FFmul0D a ^^^ FFmul0D b := by
  simp only [FFmul0D, FFmul02_xor]; ac_rfl

theorem FFmul09_xor (a b : BitVec 8) : FFmul09 (a ^^^ b) = FFmul09 a ^^^ FFmul09 b := by
  simp only [FFmul09, FFmul02_xor]; ac_rfl

theorem column_xor (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 8) :
    FFmul0E (a0 ^^^ b0) ^^^ FFmul0B (a1 ^^^ b1) ^^^ FFmul0D (a2 ^^^ b2) ^^^ FFmul09 (a3 ^^^ b3) =
      (FFmul0E a0 ^^^ FFmul0B a1 ^^^ FFmul0D a2 ^^^ FFmul09 a3) ^^^
        (FFmul0E b0 ^^^ FFmul0B b1 ^^^ FFmul0D b2 ^^^ FFmul09 b3) := by
  simp only [FFmul0E_xor, FFmul0B_xor, FFmul0D_xor, FFmul09_xor]
  ac_rfl

theorem AESInvMixColumns_xor (a b : BitVec 128) :
    AESInvMixColumns (a ^^^ b) = AESInvMixColumns a ^^^ AESInvMixColumns b := by
  rw [lanes8_eta a, lanes8_eta b, xor_lanes8, AESInvMixColumns_lanes8, AESInvMixColumns_lanes8,
    AESInvMixColumns_lanes8, xor_lanes8]
  simp only [column_xor]

/-- The register that holds a state. -/
def rv (s : Aes.State) : BitVec 128 :=
  lanes8 s[0].toBitVec s[1].toBitVec s[2].toBitVec s[3].toBitVec s[4].toBitVec s[5].toBitVec
    s[6].toBitVec s[7].toBitVec s[8].toBitVec s[9].toBitVec s[10].toBitVec s[11].toBitVec
    s[12].toBitVec s[13].toBitVec s[14].toBitVec s[15].toBitVec

theorem vs_rv (s : Aes.State) : vs (rv s) = s := by
  apply Vector.ext
  intro i hi
  rw [rv, vs_lanes8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi]
  interval_cases i <;> rfl

/-- `INVMIXCOLUMNS(a ⊕ b) = INVMIXCOLUMNS(a) ⊕ INVMIXCOLUMNS(b)`, the property section 5.3.5's
equivalent inverse cipher rests on. -/
theorem invMix_xor (a b : Aes.State) :
    Aes.invMixColumns (Vector.zipWith (· ^^^ ·) a b) =
      Vector.zipWith (· ^^^ ·) (Aes.invMixColumns a) (Aes.invMixColumns b) := by
  calc Aes.invMixColumns (Vector.zipWith (· ^^^ ·) a b)
      = vs (AESIMC (rv a ^^^ rv b)) := by rw [vs_aesimc, vs_xor, vs_rv, vs_rv]
    _ = vs (AESIMC (rv a) ^^^ AESIMC (rv b)) := by
      rw [AESIMC, AESIMC, AESIMC, AESInvMixColumns_xor]
    _ = _ := by rw [vs_xor, vs_aesimc, vs_aesimc, vs_rv, vs_rv]

/-! ## Algorithm 3 round by round -/

/-- Algorithm 3's state after its first `ADDROUNDKEY` and `j` middle rounds, rounds `Nr - 1`
down to `Nr - j`. -/
def aft (W : _root_.Array Aes.Word) (B : Aes.State) (Nr : Nat) : Nat → Aes.State
  | 0 => Aes.addRoundKey B W Nr
  | j + 1 => Aes.invMixColumns
      (Aes.addRoundKey (Aes.invSubBytes (Aes.invShiftRows (aft W B Nr j))) W (Nr - 1 - j))

theorem fold_aft (W : _root_.Array Aes.Word) (B : Aes.State) (Nr j : Nat) (hj : j ≤ Nr) :
    (List.range' (Nr - j) j).reverse.foldl (fun state round =>
      Aes.invMixColumns (Aes.addRoundKey (Aes.invSubBytes (Aes.invShiftRows state)) W round))
      (Aes.addRoundKey B W Nr) = aft W B Nr j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range'_succ, show Nr - (j + 1) + 1 = Nr - j by omega, List.reverse_cons,
      List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, aft]
    congr 2
    omega

/-- `INVCIPHER()` (Algorithm 3): the last round after `Nr - 1` middle rounds. -/
theorem invCipher_eq (W : _root_.Array Aes.Word) (B : Aes.State) (Nr : Nat) (hN : 1 ≤ Nr) :
    Aes.invCipher B Nr W =
      Aes.addRoundKey (Aes.invSubBytes (Aes.invShiftRows (aft W B Nr (Nr - 1)))) W 0 := by
  have h := fold_aft W B Nr (Nr - 1) (by omega)
  rw [show Nr - (Nr - 1) = 1 by omega] at h
  unfold Aes.invCipher
  simp only
  rw [h]

/-- Section 5.3.5's round keys in the order the inverse cipher uses them: round key `Nr` first,
round keys `Nr - 1` down to `1` through `INVMIXCOLUMNS()`, and round key `0` last. -/
def eqKey (W : _root_.Array Aes.Word) (Nr j : Nat) : Aes.State :=
  if j = 0 then roundKey W Nr
  else if j = Nr then roundKey W 0
  else Aes.invMixColumns (roundKey W (Nr - j))

theorem eqKey_zero (W : _root_.Array Aes.Word) (Nr : Nat) : eqKey W Nr 0 = roundKey W Nr := by
  simp [eqKey]

theorem eqKey_last (W : _root_.Array Aes.Word) (Nr : Nat) (h : 1 ≤ Nr) :
    eqKey W Nr Nr = roundKey W 0 := by
  simp [eqKey, show Nr ≠ 0 by omega]

theorem eqKey_mid (W : _root_.Array Aes.Word) (Nr j : Nat) (h1 : 1 ≤ j) (h2 : j < Nr) :
    eqKey W Nr j = Aes.invMixColumns (roundKey W (Nr - j)) := by
  simp [eqKey, show j ≠ 0 by omega, show j ≠ Nr by omega]

theorem aft_zero (W : _root_.Array Aes.Word) (B : Aes.State) (Nr : Nat) :
    Vector.zipWith (· ^^^ ·) B (eqKey W Nr 0) = aft W B Nr 0 := by
  rw [eqKey_zero, aft, addRoundKey_eq]

/-- The middle step of Algorithm 4: `INVMIXCOLUMNS(INVSUBBYTES(INVSHIFTROWS(s)))` with the
round key through `INVMIXCOLUMNS()` added is Algorithm 3's middle round. -/
theorem aft_succ (W : _root_.Array Aes.Word) (B : Aes.State) (Nr j : Nat) (hj : j + 1 < Nr)
    (s : Aes.State) (h : s = aft W B Nr j) :
    Vector.zipWith (· ^^^ ·) (Aes.invMixColumns (Aes.invSubBytes (Aes.invShiftRows s)))
      (eqKey W Nr (j + 1)) = aft W B Nr (j + 1) := by
  rw [eqKey_mid W Nr (j + 1) (by omega) hj, ← invMix_xor, aft, addRoundKey_eq, h,
    show Nr - 1 - j = Nr - (j + 1) by omega]

/-- The last step of Algorithm 4 is Algorithm 3's. -/
theorem aft_last (W : _root_.Array Aes.Word) (B : Aes.State) (Nr : Nat) (hN : 1 ≤ Nr)
    (s : Aes.State) (h : s = aft W B Nr (Nr - 1)) :
    Vector.zipWith (· ^^^ ·) (Aes.invSubBytes (Aes.invShiftRows s)) (eqKey W Nr Nr) =
      Aes.invCipher B Nr W := by
  rw [eqKey_last W Nr hN, invCipher_eq W B Nr hN, addRoundKey_eq, h]

/-! ## The ARMv8 rounds -/

/-- `AESIMC(AESD(s, k))` with `s ⊕ k` Algorithm 3's state after `j` middle rounds leaves
Algorithm 3's state after `j + 1` of them once the next key is added. -/
theorem dec_step (v k : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (Nr j : Nat)
    (hj : j + 1 < Nr) (h : Vector.zipWith (· ^^^ ·) (vs v) (vs k) = aft W B Nr j) :
    Vector.zipWith (· ^^^ ·) (vs (AESIMC (AESD v k))) (eqKey W Nr (j + 1)) =
      aft W B Nr (j + 1) := by
  rw [vs_aesimc, vs_aesd]
  exact aft_succ W B Nr j hj _ h

/-- `EOR(AESD(s, k), k')` is the last round: the result is `INVCIPHER(B)`. -/
theorem dec_final (v k k' : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (Nr : Nat)
    (hN : 1 ≤ Nr) (h : Vector.zipWith (· ^^^ ·) (vs v) (vs k) = aft W B Nr (Nr - 1))
    (hk' : vs k' = eqKey W Nr Nr) :
    vs (EOR (AESD v k) k') = Aes.invCipher B Nr W := by
  rw [vs_eor, vs_aesd, hk']
  exact aft_last W B Nr hN _ h

end AesGcm.Armv8Dec
