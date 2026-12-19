import Chacha20Poly1305.Proofs.Keystream
import Chacha20Poly1305.Proofs.Poly1305
import Aead.Spec.XChaCha20

/-!
# ChaCha20's keystream against RFC 8439 section 2.4

`KeyWords::new` and `nonce_words` read the key and nonce as section 2.3's little-endian words, so
the extracted state is `Aead.Spec.ChaCha20.initState` (`initW_eq`), and the portable keystream
path XORs the octets `Aead.Spec.ChaCha20.encrypt` does (`encrypt_bytes`).
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305 ArmA64
open Chacha20Poly1305.ChaCha20 Chacha20Poly1305.Poly1305 Chacha20Poly1305.Keystream

namespace Chacha20Poly1305.Encrypt

/-- An extracted fixed-length octet string as the spec's. -/
def octVec {N : Std.Usize} (a : Array Std.U8 N) : Vector UInt8 N.val :=
  ⟨(a.val.map toU8).toArray, by simp⟩

theorem toBytes_octVec {N : Std.Usize} (a : Array Std.U8 N) :
    Aead.Spec.toBytes (octVec a) = bytesOf a.val := rfl

theorem keyVec_eq (k : Array Std.U8 32#usize) : keyVec k = octVec k := rfl

theorem u32_of_octets (a b c d : UInt8) :
    (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toBitVec =
      d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt32.toNat_toBitVec, UInt32.reduceToNat,
    BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  simp only [show BitVec.toNat (32 : BitVec 32) = 32 from rfl, Nat.reduceMod]
  bits

theorem bytesOf_get! (l : List Std.U8) (i : Nat) (h : i < l.length) :
    (bytesOf l).get! i = toU8 l[i]! := by
  simp [bytesOf, ByteArray.get!, h]

/-- Section 2.3's little-endian word at `i` of extracted octets. -/
theorem le32At_bytesOf (l : List Std.U8) (i : Nat) (h : i + 4 ≤ l.length) :
    (Aead.Spec.le32At (bytesOf l) i).toBitVec =
      l[i + 3]!.bv ++ l[i + 2]!.bv ++ l[i + 1]!.bv ++ l[i]!.bv := by
  rw [Aead.Spec.le32At, bytesOf_get! l i (by omega), bytesOf_get! l (i + 1) (by omega),
    bytesOf_get! l (i + 2) (by omega), bytesOf_get! l (i + 3) (by omega), u32_of_octets]
  rfl


theorem wd_le32 (l : List Std.U8) (i : Nat) (h : i + 4 ≤ l.length) (w : Std.U32)
    (hw : w.bv = l[i + 3]!.bv ++ l[i + 2]!.bv ++ l[i + 1]!.bv ++ l[i]!.bv) :
    wd w = Aead.Spec.le32At (bytesOf l) i := by
  apply UInt32.eq_of_toBitVec_eq
  rw [le32At_bytesOf l i h, ← hw]
  rfl

theorem key_words_loop_spec (key : Array Std.U8 32#usize) (words : Array Std.U32 8#usize)
    (i : Std.Usize) (hi : i.val ≤ 8)
    (hw : ∀ j < i.val, wd words.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j)) :
    chacha20.KeyWords.new_loop key words i ⦃ r =>
      ∀ j < 8, wd r.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j) ⦄ := by
  unfold chacha20.KeyWords.new_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U32 8#usize × Std.Usize) => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧
      ∀ j < p.2.val, wd p.1.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
  · rintro ⟨w, k⟩ ⟨hk, hwk⟩
    simp only at hk hwk
    unfold chacha20.KeyWords.new_loop.body
    have hK : chacha20.KEY_WORDS = 8#usize := by simp [chacha20.KEY_WORDS]
    simp only [hK]
    split
    · rename_i hlt
      have hlt' : k.val < 8 := by scalar_tac
      clear hlt
      step as ⟨s, hs⟩
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      step as ⟨a, ha⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [ha, Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; omega)]
      split
      · rename_i hjk
        subst hjk
        rw [hs, hi1, Array.val_to_slice] at hx
        exact wd_le32 key.val (4 * k.val) (by simp; omega) x hx
      · exact hwk j (by omega)
    · simp only [WP.spec_ok]
      intro j hj
      exact hwk j (by scalar_tac)
  · exact ⟨hi, hw⟩

@[step] theorem key_words_new_spec (key : Array Std.U8 32#usize) :
    chacha20.KeyWords.new key ⦃ r =>
      ∀ j < 8, wd r.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j) ⦄ := by
  unfold chacha20.KeyWords.new
  step with key_words_loop_spec key _ 0#usize (by simp) (by simp) as ⟨r, hr⟩
  exact hr

@[step] theorem nonce_words_spec (nonce : Array Std.U8 12#usize) :
    chacha20.nonce_words nonce ⦃ r =>
      ∀ j < 3, wd r.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j) ⦄ := by
  unfold chacha20.nonce_words
  step*
  rw [s_post, Array.val_to_slice] at i_post
  rw [s1_post, Array.val_to_slice] at i1_post
  rw [s2_post, Array.val_to_slice] at i2_post
  have hl : nonce.val.length = 12 := by simp
  intro j hj
  interval_cases j
  · exact wd_le32 nonce.val 0 (by omega) i i_post
  · exact wd_le32 nonce.val 4 (by omega) i1 i1_post
  · exact wd_le32 nonce.val 8 (by omega) i2 i2_post


/-- With the key and nonce words `KeyWords::new` and `nonce_words` return, the extracted initial
state is section 2.3's. -/
theorem initW_eq (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize) (c : Std.U32)
    (hk : ∀ j < 8, wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j)) :
    initW kw c nw = Aead.Spec.ChaCha20.initState (octVec key) (wd c) (octVec nonce) := by
  apply Vector.ext
  intro i hi
  simp only [initW, Aead.Spec.ChaCha20.initState, Vector.getElem_ofFn, toBytes_octVec]
  by_cases h1 : i < 4
  · rw [if_pos h1, dif_pos h1, getElem!_pos _ _ (by simpa using h1)]
  · rw [if_neg h1, dif_neg h1]
    by_cases h2 : i < 12
    · rw [if_pos h2, if_pos h2, hk _ (by omega)]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : i = 12
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3, hn _ (by omega)]

theorem toU8_serS (st : Aead.Spec.ChaCha20.State) (i : Nat) (hi : i < 64) :
    toU8 (serS st i) = (Aead.Spec.ChaCha20.serialize st)[i] := by
  apply UInt8.eq_of_toBitVec_eq
  show ((st[i / 4]!).toBitVec.extractLsb' (8 * (i % 4)) 8) = _
  rw [getElem!_pos st (i / 4) (by omega)]
  simp only [Aead.Spec.ChaCha20.serialize, Vector.getElem_ofFn]
  generalize st[i / 4] = w
  have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i % 4 = r at hr ⊢
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.toNat_umod, Nat.toUInt32, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
  interval_cases r <;> simp only [Nat.reduceMul, Nat.reduceMod, Nat.reducePow,
    show BitVec.toNat (32 : BitVec 32) = 32 from rfl] <;> bits

theorem wd_ctrAt (c : Std.U32) (n : Nat) : wd (ctrAt c n) = UInt32.ofNat (c.val + n) := rfl

/-- Octet `k` of the extracted keystream is octet `k mod 64` of block `counter + ⌊k / 64⌋`. -/
theorem ks_eq (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize) (c : Std.U32)
    (hk : ∀ j < 8, wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j)) (k : Nat) :
    toU8 (ks kw c nw k) = (Aead.Spec.ChaCha20.block (octVec key)
      (UInt32.ofNat (c.val + k / 64)) (octVec nonce))[k % 64]'(Nat.mod_lt _ (by decide)) := by
  rw [ks, toU8_serS _ _ (Nat.mod_lt _ (by decide)), Aead.Spec.ChaCha20.block,
    Aead.Spec.ChaCha20.blockState, blockW, initW_eq key nonce kw nw _ hk hn, wd_ctrAt]


/-! ## Section 2.4.1's encryption, octet by octet -/

section Spec
open Aead.Spec Aead.Spec.ChaCha20

/-- Octet `k` of `encrypt`'s output: octet `k` of the plaintext XORed with octet `k mod 64` of
block `counter + ⌊k / 64⌋`. -/
def encOctet (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) (pt : ByteArray)
    (k : Nat) : UInt8 :=
  pt.get! k ^^^
    (block key (UInt32.ofNat (counter.toNat + k / 64)) nonce)[k % 64]'(Nat.mod_lt _ (by decide))

theorem toBytes_get! {n : Nat} (v : Vector UInt8 n) (i : Nat) (hi : i < n) :
    (toBytes v).get! i = v[i] := by
  simp [toBytes, ByteArray.get!, hi]

theorem slice_size (pt : ByteArray) (a b : Nat) :
    (Aead.Spec.slice pt a b).size = min b pt.size - a := by
  simp [Aead.Spec.slice]

theorem slice_get (pt : ByteArray) (a b i : Nat) (hi : i < (Aead.Spec.slice pt a b).size) :
    (Aead.Spec.slice pt a b).get i hi = pt.get! (a + i) := by
  have h : a + i < pt.size := by rw [slice_size] at hi; omega
  have h' : a + i < pt.data.size := h
  show (pt.extract a b).data[i]'hi = pt.data[a + i]!
  simp only [ByteArray.data_extract, Array.getElem_extract]
  rw [getElem!_pos pt.data (a + i) h']

theorem xorBytes_toList (a k : ByteArray) :
    (xorBytes a k).data.toList = List.ofFn (n := a.size) fun i => a.get i ^^^ k.get! i.val := by
  simp [xorBytes]

theorem encrypt_fold (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12)
    (pt : ByteArray) (j : Nat) (hj : 64 * j ≤ pt.size + 63) :
    ((List.range j).foldl (fun out j =>
      let keyStream := toBytes (block key (UInt32.ofNat (counter.toNat + j)) nonce)
      out ++ xorBytes (Aead.Spec.slice pt (64 * j) (64 * j + 64)) keyStream)
        ByteArray.empty).data.toList =
    ((List.range pt.size).map (encOctet key counter nonce pt)).take (64 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only
    rw [ByteArray.data_append, Array.toList_append, ih (by omega), Nat.mul_succ, List.take_add,
      xorBytes_toList]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn, slice_size, List.length_take, List.length_drop, List.length_map,
        List.length_range]
      omega
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_map,
        List.getElem_range, slice_get, encOctet]
      have hi : i < 64 := by simp at h2; omega
      have e1 : (64 * j + i) / 64 = j := by omega
      have e2 : (64 * j + i) % 64 = i := by omega
      simp only [e1, e2, toBytes_get! _ i hi]

theorem encrypt_some (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12)
    (pt : ByteArray) (h : counter.toNat + (pt.size + 63) / 64 ≤ 2 ^ 32) :
    encrypt key counter nonce pt =
      some ⟨((List.range pt.size).map (encOctet key counter nonce pt)).toArray⟩ := by
  have hf := encrypt_fold key counter nonce pt ((pt.size + 63) / 64) (by omega)
  rw [List.take_of_length_le (by simp; omega)] at hf
  simp only [encrypt]
  rw [if_neg (by omega)]
  congr 1
  apply ByteArray.ext
  rw [← Array.toList_inj, hf]

end Spec

theorem wd_toNat (c : Std.U32) : (wd c).toNat = c.val := rfl

/-- The portable keystream's postcondition is section 2.4.1's encryption of the buffer. -/
theorem encrypt_bytes (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize) (c : Std.U32)
    (hk : ∀ j < 8, wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j))
    (buf r : List Std.U8) (hfit : c.val + (buf.length + 63) / 64 ≤ 2 ^ 32)
    (hl : r.length = buf.length) (hr : ∀ k < buf.length, r[k]! = buf[k]! ^^^ ks kw c nw k) :
    Aead.Spec.ChaCha20.encrypt (octVec key) (wd c) (octVec nonce) (bytesOf buf) =
      some (bytesOf r) := by
  rw [encrypt_some _ _ _ _ (by rw [wd_toNat, bytesOf_size]; exact hfit)]
  congr 1
  apply ByteArray.ext
  rw [← Array.toList_inj]
  show _ = r.map toU8
  simp only [List.toList_toArray]
  apply List.ext_getElem
  · simp [bytesOf_size, hl]
  · intro k h1 h2
    have hk' : k < buf.length := by simpa [bytesOf_size] using h1
    simp only [List.getElem_map, List.getElem_range, encOctet]
    rw [bytesOf_get! buf k hk', ← getElem!_pos r k (by omega), hr k hk', wd_toNat]
    rw [← ks_eq key nonce kw nw c hk hn k]
    rfl


/-! ## HChaCha20 (draft-irtf-cfrg-xchacha-03 section 2.2) -/

/-- A word's four little-endian octets, read back as a word. -/
theorem le32At_octets (w : UInt32) (b : ByteArray) (i : Nat)
    (h0 : b.get! i = (w >>> (8 * 0 : Nat).toUInt32).toUInt8)
    (h1 : b.get! (i + 1) = (w >>> (8 * 1 : Nat).toUInt32).toUInt8)
    (h2 : b.get! (i + 2) = (w >>> (8 * 2 : Nat).toUInt32).toUInt8)
    (h3 : b.get! (i + 3) = (w >>> (8 * 3 : Nat).toUInt32).toUInt8) :
    Aead.Spec.le32At b i = w := by
  apply UInt32.eq_of_toBitVec_eq
  rw [Aead.Spec.le32At, h0, h1, h2, h3, u32_of_octets]
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.toNat_umod, Nat.toUInt32, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.reduceMul,
    Nat.reduceMod, Nat.reducePow, show BitVec.toNat (32 : BitVec 32) = 32 from rfl]
  bits

theorem hInitW_eq (key : Array Std.U8 32#usize) (nonce : Array Std.U8 16#usize)
    (kw : Array Std.U32 8#usize) (c n1 n2 n3 : Std.U32)
    (hk : ∀ j < 8, wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hc : wd c = Aead.Spec.le32At (bytesOf nonce.val) 0)
    (h1 : wd n1 = Aead.Spec.le32At (bytesOf nonce.val) 4)
    (h2 : wd n2 = Aead.Spec.le32At (bytesOf nonce.val) 8)
    (h3 : wd n3 = Aead.Spec.le32At (bytesOf nonce.val) 12) :
    initW kw c (Array.make 3#usize [n1, n2, n3]) =
      Aead.Spec.XChaCha20.hInitState (octVec key) (octVec nonce) := by
  apply Vector.ext
  intro i hi
  simp only [initW, Aead.Spec.XChaCha20.hInitState, Vector.getElem_ofFn, toBytes_octVec]
  by_cases g1 : i < 4
  · rw [if_pos g1, dif_pos g1, getElem!_pos _ _ (by simpa using g1)]
  · rw [if_neg g1, dif_neg g1]
    by_cases g2 : i < 12
    · rw [if_pos g2, if_pos g2, hk _ (by omega)]
    · rw [if_neg g2, if_neg g2]
      by_cases g3 : i = 12
      · rw [if_pos g3, hc, g3]
      · rw [if_neg g3]
        have : i = 13 ∨ i = 14 ∨ i = 15 := by omega
        rcases this with rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3

theorem le32_wd (l : List Std.U8) (i : Nat) (h : i + 4 ≤ l.length) (w : Std.U32)
    (hw : w.bv = l[i + 3]!.bv ++ l[i + 2]!.bv ++ l[i + 1]!.bv ++ l[i]!.bv) :
    wd w = Aead.Spec.le32At (bytesOf l) i := wd_le32 l i h w hw

/-- Word `j` of the subkey, read back from its octets: row 0's word `j`, or row 3's word `j - 4`. -/
theorem hchacha20_word (key : Vector UInt8 32) (nonce : Vector UInt8 16) (j : Nat) (hj : j < 8) :
    Aead.Spec.le32At (Aead.Spec.toBytes (Aead.Spec.XChaCha20.hchacha20 key nonce)) (4 * j) =
      (Aead.Spec.ChaCha20.rounds (Aead.Spec.XChaCha20.hInitState key nonce))[
        if j < 4 then j else 12 + (j - 4)]! := by
  generalize hs : Aead.Spec.ChaCha20.rounds (Aead.Spec.XChaCha20.hInitState key nonce) = s
  apply le32At_octets <;>
  · rw [toBytes_get! _ _ (by omega)]
    simp only [Aead.Spec.XChaCha20.hchacha20, hs, Vector.getElem_ofFn]
    by_cases hj4 : j < 4
    · simp only [hj4, if_true, show 4 * j + 0 < 16 by omega, show 4 * j + 1 < 16 by omega,
        show 4 * j + 2 < 16 by omega, show 4 * j + 3 < 16 by omega, show 4 * j < 16 by omega]
      congr <;> omega
    · simp only [hj4, if_false, show ¬ 4 * j + 1 < 16 by omega, show ¬ 4 * j + 2 < 16 by omega,
        show ¬ 4 * j + 3 < 16 by omega, show ¬ 4 * j < 16 by omega]
      congr <;> omega

/-- `hchacha20` returns the words of the draft's subkey, read little-endian. -/
@[step] theorem hchacha20_spec (key : Array Std.U8 32#usize) (kw : Array Std.U32 8#usize)
    (hk : ∀ j < 8, wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 16#usize) :
    chacha20.hchacha20 kw nonce ⦃ out => ∀ j < 8, wd out.val[j]! =
      Aead.Spec.le32At (Aead.Spec.toBytes
        (Aead.Spec.XChaCha20.hchacha20 (octVec key) (octVec nonce))) (4 * j) ⦄ := by
  unfold chacha20.hchacha20 chacha20.hchacha_rows_portable
  have hl : nonce.val.length = 16 := by simp
  step as ⟨s0, hs0⟩
  step as ⟨c, hc⟩
  step as ⟨s1, hs1⟩
  step as ⟨n1, hn1⟩
  step as ⟨s2, hs2⟩
  step as ⟨n2, hn2⟩
  step as ⟨s3, hs3⟩
  step as ⟨n3, hn3⟩
  step as ⟨input, hin⟩
  step as ⟨r, hr⟩
  step as ⟨a0, ha0⟩
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  step as ⟨a6, ha6⟩
  step as ⟨a7, ha7⟩
  step with wipe_u32_spec r
  step with wipe_u32_spec input
  rw [hs0, Array.val_to_slice] at hc
  rw [hs1, Array.val_to_slice] at hn1
  rw [hs2, Array.val_to_slice] at hn2
  rw [hs3, Array.val_to_slice] at hn3
  rw [hInitW_eq key nonce kw c n1 n2 n3 hk (wd_le32 _ 0 (by omega) c hc)
    (wd_le32 _ 4 (by omega) n1 hn1) (wd_le32 _ 8 (by omega) n2 hn2)
    (wd_le32 _ 12 (by omega) n3 hn3)] at hin
  rw [hin] at hr
  have hw : ∀ k (hk : k < 16), wd (r.val[k]'(by simp; omega)) =
      (Aead.Spec.ChaCha20.rounds (Aead.Spec.XChaCha20.hInitState (octVec key) (octVec nonce)))[k]! := by
    intro k hk
    rw [← hr, getElem!_pos _ k hk, ChaCha20.getElem_sv r k hk]
  intro j hj
  rw [hchacha20_word _ _ j hj, ← hw _ (by split <;> omega)]
  congr 1
  subst ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  interval_cases j <;> rfl

end Chacha20Poly1305.Encrypt
