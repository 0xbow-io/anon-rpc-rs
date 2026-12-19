import AesGcm.Proofs.Armv8Encrypt

/-!
# Round keys as registers of four words

The expansions in `src/aes/armv8.rs` keep a round key as four 32-bit lanes, lane `c` the word
`w[4r + c]` (FIPS 197 section 5.2) with its octet 0 lowest (`wb`). On that form the instructions
are Algorithm 2's word operations: `EOR` is the exclusive-or of words, `AESE` with a zero key on
four copies of a word is `SUBWORD()`, `SHL 24` with `SRI 8` is `ROTWORD()`, and the `EXT` pair is
the prefix exclusive-or that unrolls `w[i] = w[i - Nk] ⊕ w[i - 1]` across a round key.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Armv8

open Aead.Spec ArmA64 AesGcm.Bitsliced AesGcm.AesKey

/-! ## Algorithm 2 as a recurrence -/

theorem kpre_getD (Nk : Nat) (key : ByteArray) (n N : Nat) (h : Nk ≤ n) (hN : n ≤ N) (m : Nat)
    (hm : m < n) : (kpre Nk key N).getD m zw = (kpre Nk key n).getD m zw := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [kpre_succ _ _ _ (by omega), kstep_eq,
      getD_push_lt _ _ _ _ (by rw [kpre_size _ _ _ (by omega)]; omega), ih]

/-- Algorithm 2's first `Nk` words are the key's. -/
theorem W_base (Nk Nr : Nat) (key : ByteArray) (h : Nk ≤ 4 * Nr + 4) (m : Nat) (hm : m < Nk) :
    (Aes.keyExpansion Nk Nr key).getD m zw = (w0 Nk key).getD m zw := by
  rw [keyExpansion_eq, kpre_getD _ _ Nk _ le_rfl h _ hm, kpre_nk]

/-- Algorithm 2's word `m ≥ Nk` from the words before it. -/
theorem W_rec (Nk Nr : Nat) (key : ByteArray) (h0 : 1 ≤ Nk) (m : Nat) (h1 : Nk ≤ m)
    (h2 : m < 4 * Nr + 4) :
    (Aes.keyExpansion Nk Nr key).getD m zw =
      Aes.xorWord ((Aes.keyExpansion Nk Nr key).getD (m - Nk) zw)
        (tempSpec Nk m ((Aes.keyExpansion Nk Nr key).getD (m - 1) zw)) := by
  simp only [keyExpansion_eq]
  rw [kpre_getD Nk key (m + 1) _ (by omega) (by omega) m (by omega), kpre_succ _ _ _ h1, kstep_eq,
    getD_push_eq _ _ _ _ (by rw [kpre_size _ _ _ h1]),
    ← kpre_getD Nk key m (4 * Nr + 4) h1 (by omega) (m - Nk) (by omega),
    ← kpre_getD Nk key m (4 * Nr + 4) h1 (by omega) (m - 1) (by omega)]

/-! ## Words as lanes -/

/-- A word as a 32-bit lane, octet 0 lowest. -/
def wb (a : Aes.Word) : BitVec 32 :=
  a[3].toBitVec ++ a[2].toBitVec ++ a[1].toBitVec ++ a[0].toBitVec

theorem wb_xor (a b : Aes.Word) : wb (Aes.xorWord a b) = wb a ^^^ wb b := by
  simp only [wb, Aes.xorWord, Vector.getElem_zipWith, UInt8.toBitVec_xor]
  bits

theorem lanes32_wb (a b c d : Aes.Word) :
    lanes32 (wb a) (wb b) (wb c) (wb d) =
      lanes8 a[0].toBitVec a[1].toBitVec a[2].toBitVec a[3].toBitVec b[0].toBitVec b[1].toBitVec
        b[2].toBitVec b[3].toBitVec c[0].toBitVec c[1].toBitVec c[2].toBitVec c[3].toBitVec
        d[0].toBitVec d[1].toBitVec d[2].toBitVec d[3].toBitVec := by
  simp only [wb]
  bits

theorem vs_inj (x y : BitVec 128) (h : vs x = vs y) : x = y := by
  have he : ∀ i < 16, elem x i 8 = elem y i 8 := by
    intro i hi
    have := congrArg (fun s : Aes.State => s[i]'hi) h
    simp only [vs_getElem _ _ hi] at this
    exact congrArg UInt8.toBitVec this
  rw [lanes8_eta x, lanes8_eta y]
  simp only [he 0 (by omega), he 1 (by omega), he 2 (by omega), he 3 (by omega), he 4 (by omega),
    he 5 (by omega), he 6 (by omega), he 7 (by omega), he 8 (by omega), he 9 (by omega),
    he 10 (by omega), he 11 (by omega), he 12 (by omega), he 13 (by omega), he 14 (by omega),
    he 15 (by omega)]

/-- Words `4r` to `4r + 3` of `w` as a register. -/
def Lw (w : Nat → Aes.Word) (r : Nat) : BitVec 128 :=
  lanes32 (wb (w (4 * r))) (wb (w (4 * r + 1))) (wb (w (4 * r + 2))) (wb (w (4 * r + 3)))

theorem vs_lanes32_wb (a b c d : Aes.Word) (i : Nat) (hi : i < 16) :
    (vs (lanes32 (wb a) (wb b) (wb c) (wb d)))[i] = ([a, b, c, d][i / 4]'(by simp; omega))[i % 4] := by
  rw [lanes32_wb, vs_lanes8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi]
  interval_cases i <;> simp

theorem vs_Lw (W : _root_.Array Aes.Word) (r : Nat) :
    vs (Lw (fun m => W.getD m zw) r) = roundKey W r := by
  apply Vector.ext
  intro i hi
  rw [Lw, vs_lanes32_wb _ _ _ _ _ hi]
  simp only [roundKey, Aes.ofColumns, Vector.getElem_ofFn]
  interval_cases i <;> rfl

theorem Lw_of_vs (W : _root_.Array Aes.Word) (r : Nat) (v : BitVec 128) (h : vs v = roundKey W r) :
    v = Lw (fun m => W.getD m zw) r :=
  vs_inj _ _ (by rw [h, vs_Lw])

/-! ## The instructions on lanes -/

theorem DUP32 (x : BitVec 32) : DUP 32 x = lanes32 x x x x := by
  simp only [DUP, Nat.reduceDiv, forLoop_four, Zeros_lanes32, setElem_lanes32_0, setElem_lanes32_1,
    setElem_lanes32_2, setElem_lanes32_3]

theorem DUPElement32_3 (a b c d : BitVec 32) : DUPElement 32 3 (lanes32 a b c d) = lanes32 d d d d := by
  simp only [DUPElement, Nat.reduceDiv, forLoop_four, Zeros_lanes32, elem_lanes32_3,
    setElem_lanes32_0, setElem_lanes32_1, setElem_lanes32_2, setElem_lanes32_3]

theorem xor_lanes32 (a b c d e f g h : BitVec 32) :
    lanes32 a b c d ^^^ lanes32 e f g h = lanes32 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by bits

theorem EOR_lanes32 (a b c d e f g h : BitVec 32) :
    EOR (lanes32 a b c d) (lanes32 e f g h) = lanes32 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  rw [EOR_eq, xor_lanes32]

theorem EXT_zero_12 (a b c d : BitVec 32) :
    EXT (lanes32 0 0 0 0) (lanes32 a b c d) 12 = lanes32 0 a b c := by
  simp only [EXT]
  bits

theorem EXT_zero_8 (a b c d : BitVec 32) :
    EXT (lanes32 0 0 0 0) (lanes32 a b c d) 8 = lanes32 0 0 a b := by
  simp only [EXT]
  bits

theorem SHL32_24 (a b c d : BitVec 32) :
    SHL 32 24 (lanes32 a b c d) = lanes32 (a <<< 24) (b <<< 24) (c <<< 24) (d <<< 24) := by
  simp only [SHL, Nat.reduceDiv, forLoop_four, Zeros_lanes32, elem_lanes32_0, elem_lanes32_1,
    elem_lanes32_2, elem_lanes32_3, setElem_lanes32_0, setElem_lanes32_1, setElem_lanes32_2,
    setElem_lanes32_3, LSL_eq _ _ (show 0 < 24 by omega)]

theorem SRI32_8 (a b c d e f g h : BitVec 32) :
    SRI 32 8 (lanes32 a b c d) (lanes32 e f g h) =
      lanes32 ((a &&& ~~~(BitVec.allOnes 32 >>> 8)) ||| e >>> 8)
        ((b &&& ~~~(BitVec.allOnes 32 >>> 8)) ||| f >>> 8)
        ((c &&& ~~~(BitVec.allOnes 32 >>> 8)) ||| g >>> 8)
        ((d &&& ~~~(BitVec.allOnes 32 >>> 8)) ||| h >>> 8) := by
  simp only [SRI, Nat.reduceDiv, forLoop_four, Zeros_lanes32, elem_lanes32_0, elem_lanes32_1,
    elem_lanes32_2, elem_lanes32_3, setElem_lanes32_0, setElem_lanes32_1, setElem_lanes32_2,
    setElem_lanes32_3, LSR_eq _ _ (show 0 < 8 by omega)]

theorem rot_lane (a : Aes.Word) :
    ((wb a <<< 24) &&& ~~~(BitVec.allOnes 32 >>> 8)) ||| wb a >>> 8 = wb (Aes.rotWord a) := by
  simp only [wb, Aes.rotWord, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ]
  bits

theorem subWord_getElem (a : Aes.Word) (j : Nat) (hj : j < 4) :
    (Aes.subWord a)[j].toBitVec = sbox.getD a[j].toNat 0 := by
  simp only [Aes.subWord, Vector.getElem_map]
  rw [← sbox_eq]
  rfl

theorem rotWord_subWord (a : Aes.Word) : Aes.rotWord (Aes.subWord a) = Aes.subWord (Aes.rotWord a) := by
  apply Vector.ext
  intro i hi
  simp only [Aes.subWord, Aes.rotWord, Vector.getElem_map]
  interval_cases i <;> simp

/-- `AESE` with a zero key on four copies of a word is `SUBWORD()` in every lane: with equal
columns `SHIFTROWS()` moves nothing. -/
theorem AESE_splat (a : Aes.Word) :
    AESE (lanes32 (wb a) (wb a) (wb a) (wb a)) (DUP 8 0) =
      lanes32 (wb (Aes.subWord a)) (wb (Aes.subWord a)) (wb (Aes.subWord a)) (wb (Aes.subWord a)) := by
  have hz : DUP 8 0 = lanes8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
    simp only [DUP, Nat.reduceDiv, forLoop_sixteen, Zeros_lanes8, setElem_lanes8_0,
      setElem_lanes8_1, setElem_lanes8_2, setElem_lanes8_3, setElem_lanes8_4, setElem_lanes8_5,
      setElem_lanes8_6, setElem_lanes8_7, setElem_lanes8_8, setElem_lanes8_9, setElem_lanes8_10,
      setElem_lanes8_11, setElem_lanes8_12, setElem_lanes8_13, setElem_lanes8_14,
      setElem_lanes8_15]
  have hx : ∀ x : BitVec 8, x ^^^ 0 = x := fun x => by simp
  rw [hz, lanes32_wb, lanes32_wb, AESE, xor_lanes8]
  simp only [hx, AESShiftRows_lanes8, AESSubBytes_lanes8,
    subWord_getElem _ 0 (by omega), subWord_getElem _ 1 (by omega), subWord_getElem _ 2 (by omega),
    subWord_getElem _ 3 (by omega)]
  rfl

/-- Algorithm 2's four words of round key `r`, from round key `s` (`Nk` words before) and the
temp word `T` of `w[4r]`. -/
theorem Lw_next (w : Nat → Aes.Word) (r s : Nat) (T : Aes.Word)
    (h0 : w (4 * r) = Aes.xorWord (w (4 * s)) T)
    (h1 : w (4 * r + 1) = Aes.xorWord (w (4 * s + 1)) (w (4 * r)))
    (h2 : w (4 * r + 2) = Aes.xorWord (w (4 * s + 2)) (w (4 * r + 1)))
    (h3 : w (4 * r + 3) = Aes.xorWord (w (4 * s + 3)) (w (4 * r + 2))) :
    lanes32 (wb (w (4 * s)) ^^^ wb T)
      ((wb (w (4 * s + 1)) ^^^ wb (w (4 * s))) ^^^ wb T)
      (((wb (w (4 * s + 2)) ^^^ wb (w (4 * s + 1))) ^^^ wb (w (4 * s))) ^^^ wb T)
      ((((wb (w (4 * s + 3)) ^^^ wb (w (4 * s + 2))) ^^^ wb (w (4 * s + 1))) ^^^
        wb (w (4 * s))) ^^^ wb T) = Lw w r := by
  rw [Lw, h3, h2, h1, h0]
  simp only [wb_xor]
  congr 1 <;> ac_rfl

end AesGcm.Armv8
