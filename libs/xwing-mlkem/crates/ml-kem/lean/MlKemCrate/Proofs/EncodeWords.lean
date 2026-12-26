/-
The word helpers of `src/mlkem/encode.rs` and the invariants the encoders and decoders share.
`put` and `put_wide` store the low `B` bytes of a word little-endian at a byte offset, and `get`
and `get_wide` load `B` bytes from an offset as a little-endian word. `put` is stated byte by
byte and `get` bit by bit because every packing proof compares single bits (see `EncodeSpec`).
`Packed` and `EncOk` describe a word or a byte prefix holding consecutive `d`-bit fields, and
`dv` is the `d`-bit field a decoder reads, so that one lemma per direction (`encOk_put`,
`extract_dv`) serves every width.
-/
import MlKemCrate.Proofs.Common
import MlKemCrate.Proofs.EncodeScalar

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem ml_kem

namespace MlKemCrate.Encode

theorem put_loop_spec (B : Std.Usize) {L : Std.Usize} (out : Array Std.U8 L) («at» : Std.Usize)
    (bytes : Array Std.U8 8#usize) (j : Std.Usize) (hB : B.val ≤ 8) (hat : «at».val + B.val ≤ L.val)
    (hj : j.val ≤ B.val) (out0 : Array Std.U8 L)
    (hinv : ∀ k, out.val[k]! = if «at».val ≤ k ∧ k < «at».val + j.val then bytes.val[k - «at».val]!
      else out0.val[k]!) :
    mlkem.encode.put_loop B out «at» bytes j ⦃ out' => ∀ k, out'.val[k]! =
      if «at».val ≤ k ∧ k < «at».val + B.val then bytes.val[k - «at».val]! else out0.val[k]! ⦄ := by
  unfold mlkem.encode.put_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 L × Std.Usize) => B.val - x.2.val)
    (fun x => x.2.val ≤ B.val ∧ ∀ k, x.1.val[k]! = if «at».val ≤ k ∧ k < «at».val + x.2.val
      then bytes.val[k - «at».val]! else out0.val[k]!)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold mlkem.encode.put_loop.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k
      rw [a_post, Array.set_val_eq, list_set_get! _ _ _ _ (by simp; scalar_tac), ho k, i_post,
        ← getElem!_pos]
      by_cases e : i1.val = k
      · rw [itePos e]
        have : k - «at».val = j.val := by scalar_tac
        rw [this, itePos (by scalar_tac)]
      · rw [iteNeg e]
        by_cases h1 : «at».val ≤ k ∧ k < «at».val + j.val
        · rw [itePos h1, itePos (by scalar_tac)]
        · rw [iteNeg h1, iteNeg (by scalar_tac)]
    · rw [WP.spec_ok]
      have : j.val = B.val := by scalar_tac
      rw [← this]; exact ho
  · exact ⟨hj, hinv⟩

/-- `put` writes the low `B` bytes of `word`, least significant first, from `at`, and leaves the
other bytes of `out`. -/
@[step] theorem put_spec (B : Std.Usize) {L : Std.Usize} (out : Array Std.U8 L) («at» : Std.Usize)
    (word : Std.U64) (hB : B.val ≤ 8) (hat : «at».val + B.val ≤ L.val) :
    mlkem.encode.put B out «at» word ⦃ out' => ∀ k, (out'.val[k]!).val =
      if «at».val ≤ k ∧ k < «at».val + B.val then word.val / 2 ^ (8 * (k - «at».val)) % 256
      else (out.val[k]!).val ⦄ := by
  unfold mlkem.encode.put
  step as ⟨bytes, hbytes⟩
  apply WP.spec_mono (put_loop_spec B out «at» bytes 0#usize hB hat (by simp) out (fun k => by
    rw [iteNeg (by simp)]))
  intro out' h k
  rw [h k]
  split
  · rename_i hk
    rw [hbytes, le_byte_val word (k - «at».val) (by simp; omega)]
  · rfl

theorem put_wide_loop_spec (B : Std.Usize) {L : Std.Usize} (out : Array Std.U8 L)
    («at» : Std.Usize) (bytes : Array Std.U8 16#usize) (j : Std.Usize) (hB : B.val ≤ 16)
    (hat : «at».val + B.val ≤ L.val) (hj : j.val ≤ B.val) (out0 : Array Std.U8 L)
    (hinv : ∀ k, out.val[k]! = if «at».val ≤ k ∧ k < «at».val + j.val then bytes.val[k - «at».val]!
      else out0.val[k]!) :
    mlkem.encode.put_wide_loop B out «at» bytes j ⦃ out' => ∀ k, out'.val[k]! =
      if «at».val ≤ k ∧ k < «at».val + B.val then bytes.val[k - «at».val]! else out0.val[k]! ⦄ := by
  unfold mlkem.encode.put_wide_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 L × Std.Usize) => B.val - x.2.val)
    (fun x => x.2.val ≤ B.val ∧ ∀ k, x.1.val[k]! = if «at».val ≤ k ∧ k < «at».val + x.2.val
      then bytes.val[k - «at».val]! else out0.val[k]!)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold mlkem.encode.put_wide_loop.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k
      rw [a_post, Array.set_val_eq, list_set_get! _ _ _ _ (by simp; scalar_tac), ho k, i_post,
        ← getElem!_pos]
      by_cases e : i1.val = k
      · rw [itePos e]
        have : k - «at».val = j.val := by scalar_tac
        rw [this, itePos (by scalar_tac)]
      · rw [iteNeg e]
        by_cases h1 : «at».val ≤ k ∧ k < «at».val + j.val
        · rw [itePos h1, itePos (by scalar_tac)]
        · rw [iteNeg h1, iteNeg (by scalar_tac)]
    · rw [WP.spec_ok]
      have : j.val = B.val := by scalar_tac
      rw [← this]; exact ho
  · exact ⟨hj, hinv⟩

/-- `put_wide` is `put` for a 128-bit word. -/
@[step] theorem put_wide_spec (B : Std.Usize) {L : Std.Usize} (out : Array Std.U8 L)
    («at» : Std.Usize) (word : Std.U128) (hB : B.val ≤ 16) (hat : «at».val + B.val ≤ L.val) :
    mlkem.encode.put_wide B out «at» word ⦃ out' => ∀ k, (out'.val[k]!).val =
      if «at».val ≤ k ∧ k < «at».val + B.val then word.val / 2 ^ (8 * (k - «at».val)) % 256
      else (out.val[k]!).val ⦄ := by
  unfold mlkem.encode.put_wide
  step as ⟨bytes, hbytes⟩
  apply WP.spec_mono (put_wide_loop_spec B out «at» bytes 0#usize hB hat (by simp) out (fun k => by
    rw [iteNeg (by simp)]))
  intro out' h k
  rw [h k]
  split
  · rename_i hk
    rw [hbytes, le_byte_val word (k - «at».val) (by simp; omega)]
  · rfl

theorem get_loop_spec (B : Std.Usize) {L : Std.Usize} (bytes : Array Std.U8 L) («at» : Std.Usize)
    (w : Array Std.U8 8#usize) (j : Std.Usize) (hB : B.val ≤ 8) (hat : «at».val + B.val ≤ L.val)
    (hj : j.val ≤ B.val)
    (hinv : ∀ k < 8, w.val[k]! = if k < j.val then bytes.val[«at».val + k]! else 0#u8) :
    mlkem.encode.get_loop B bytes «at» w j ⦃ w' => ∀ k < 8, w'.val[k]! =
      if k < B.val then bytes.val[«at».val + k]! else 0#u8 ⦄ := by
  unfold mlkem.encode.get_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 8#usize × Std.Usize) => B.val - x.2.val)
    (fun x => x.2.val ≤ B.val ∧ ∀ k < 8, x.1.val[k]! = if k < x.2.val
      then bytes.val[«at».val + k]! else 0#u8)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold mlkem.encode.get_loop.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [a_post, Array.set_val_eq, list_set_get! _ _ _ _ (by simp; scalar_tac), i1_post,
        ← getElem!_pos, i_post]
      by_cases e : j.val = k
      · rw [itePos e, itePos (by scalar_tac), e]
      · rw [iteNeg e, ho k hk]
        by_cases h1 : k < j.val
        · rw [itePos h1, itePos (by scalar_tac)]
        · rw [iteNeg h1, iteNeg (by scalar_tac)]
    · rw [WP.spec_ok]
      have : j.val = B.val := by scalar_tac
      rw [← this]; exact ho
  · exact ⟨hj, hinv⟩

theorem from_le_bytes_testBit (w : Array Std.U8 8#usize) (m : Nat) :
    (core.num.U64.from_le_bytes w).val.testBit m =
      (decide (m < 64) && (w.val[m / 8]!).val.testBit (m % 8)) := by
  simp only [core.num.U64.from_le_bytes, UScalar.val]
  rw [← BitVec.getElem!_eq_testBit_toNat, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
  by_cases hm : m < 64
  · have hl : m / 8 < w.val.length := by simp; omega
    rw [getElem!_pos (w.val.map U8.bv) (m / 8) (by simpa using hl), getElem!_pos w.val (m / 8) hl,
      List.getElem_map]
    simp [hm, Byte.testBit]
  · simp only [hm, decide_false, Bool.false_and]
    have hl : ¬ m / 8 < (w.val.map U8.bv).length := by simp; omega
    rw [getElem!_neg (w.val.map U8.bv) (m / 8) hl]
    simp

/-- `get` reads `B` bytes from `at` as a little-endian word: bit `m` of the word is bit `m mod 8`
of byte `at + m / 8` below `8B`, and zero above. -/
@[step] theorem get_spec (B : Std.Usize) {L : Std.Usize} (bytes : Array Std.U8 L)
    («at» : Std.Usize) (hB : B.val ≤ 8) (hat : «at».val + B.val ≤ L.val) :
    mlkem.encode.get B bytes «at» ⦃ r => ∀ m, r.val.testBit m =
      (decide (m < 8 * B.val) && (bytes.val[«at».val + m / 8]!).val.testBit (m % 8)) ⦄ := by
  unfold mlkem.encode.get
  apply WP.spec_bind (get_loop_spec B bytes «at» _ 0#usize hB hat (by simp) (fun k hk => by
    rw [iteNeg (by simp)]
    simp only [Array.repeat, Array.from_val]
    rw [getElem!_pos _ k (by simp; omega), List.getElem_replicate]))
  intro w hw
  rw [WP.spec_ok]
  intro m
  rw [from_le_bytes_testBit]
  by_cases hm : m < 8 * B.val
  · rw [hw (m / 8) (by omega), itePos (by omega)]
    simp [hm, show m < 64 by omega]
  · simp only [hm, decide_false, Bool.false_and]
    by_cases h64 : m < 64
    · rw [hw (m / 8) (by omega), iteNeg (by omega)]
      simp
    · simp [h64]

theorem get_wide_loop_spec (B : Std.Usize) {L : Std.Usize} (bytes : Array Std.U8 L)
    («at» : Std.Usize) (w : Array Std.U8 16#usize) (j : Std.Usize) (hB : B.val ≤ 16)
    (hat : «at».val + B.val ≤ L.val) (hj : j.val ≤ B.val)
    (hinv : ∀ k < 16, w.val[k]! = if k < j.val then bytes.val[«at».val + k]! else 0#u8) :
    mlkem.encode.get_wide_loop B bytes «at» w j ⦃ w' => ∀ k < 16, w'.val[k]! =
      if k < B.val then bytes.val[«at».val + k]! else 0#u8 ⦄ := by
  unfold mlkem.encode.get_wide_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 16#usize × Std.Usize) => B.val - x.2.val)
    (fun x => x.2.val ≤ B.val ∧ ∀ k < 16, x.1.val[k]! = if k < x.2.val
      then bytes.val[«at».val + k]! else 0#u8)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold mlkem.encode.get_wide_loop.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [a_post, Array.set_val_eq, list_set_get! _ _ _ _ (by simp; scalar_tac), i1_post,
        ← getElem!_pos, i_post]
      by_cases e : j.val = k
      · rw [itePos e, itePos (by scalar_tac), e]
      · rw [iteNeg e, ho k hk]
        by_cases h1 : k < j.val
        · rw [itePos h1, itePos (by scalar_tac)]
        · rw [iteNeg h1, iteNeg (by scalar_tac)]
    · rw [WP.spec_ok]
      have : j.val = B.val := by scalar_tac
      rw [← this]; exact ho
  · exact ⟨hj, hinv⟩

theorem from_le_bytes_wide_testBit (w : Array Std.U8 16#usize) (m : Nat) :
    (core.num.U128.from_le_bytes w).val.testBit m =
      (decide (m < 128) && (w.val[m / 8]!).val.testBit (m % 8)) := by
  simp only [core.num.U128.from_le_bytes, UScalar.val]
  rw [← BitVec.getElem!_eq_testBit_toNat, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
  by_cases hm : m < 128
  · have hl : m / 8 < w.val.length := by simp; omega
    rw [getElem!_pos (w.val.map U8.bv) (m / 8) (by simpa using hl), getElem!_pos w.val (m / 8) hl,
      List.getElem_map]
    simp [hm, Byte.testBit]
  · simp only [hm, decide_false, Bool.false_and]
    have hl : ¬ m / 8 < (w.val.map U8.bv).length := by simp; omega
    rw [getElem!_neg (w.val.map U8.bv) (m / 8) hl]
    simp

/-- `get_wide` is `get` into a 128-bit word. -/
@[step] theorem get_wide_spec (B : Std.Usize) {L : Std.Usize} (bytes : Array Std.U8 L)
    («at» : Std.Usize) (hB : B.val ≤ 16) (hat : «at».val + B.val ≤ L.val) :
    mlkem.encode.get_wide B bytes «at» ⦃ r => ∀ m, r.val.testBit m =
      (decide (m < 8 * B.val) && (bytes.val[«at».val + m / 8]!).val.testBit (m % 8)) ⦄ := by
  unfold mlkem.encode.get_wide
  apply WP.spec_bind (get_wide_loop_spec B bytes «at» _ 0#usize hB hat (by simp) (fun k hk => by
    rw [iteNeg (by simp)]
    simp only [Array.repeat, Array.from_val]
    rw [getElem!_pos _ k (by simp; omega), List.getElem_replicate]))
  intro w hw
  rw [WP.spec_ok]
  intro m
  rw [from_le_bytes_wide_testBit]
  by_cases hm : m < 8 * B.val
  · rw [hw (m / 8) (by omega), itePos (by omega)]
    simp [hm, show m < 128 by omega]
  · simp only [hm, decide_false, Bool.false_and]
    by_cases h128 : m < 128
    · rw [hw (m / 8) (by omega), iteNeg (by omega)]
      simp
    · simp [h128]

/-! Bit-packing invariants shared by the encoders.

`Packed d n c w` says `w` holds `c 0, ..., c (n-1)` as consecutive `d`-bit fields and is zero
above them; `EncOk d C out n` says the first `n` bytes of `out` hold the `ByteEncode_d` bit
stream of `C`. Both are stated per bit because that is how `ByteEncode` is characterized. -/

def Packed (d n : Nat) (c : Nat → Nat) (w : Nat) : Prop :=
  ∀ m, w.testBit m = (decide (m < d * n) && (c (m / d)).testBit (m % d))

theorem packed_zero (d : Nat) (c : Nat → Nat) : Packed d 0 c 0 := by
  intro m; simp

theorem packed_step (d n : Nat) (c : Nat → Nat) (w : Nat) (hd : 0 < d) (hc : c n < 2 ^ d)
    (hw : Packed d n c w) : Packed d (n + 1) c (w ||| (c n <<< (d * n))) := by
  intro m
  rw [Nat.testBit_or, hw m, Nat.testBit_shiftLeft]
  have hmd := Nat.mod_add_div m d
  have hml := Nat.mod_lt m hd
  by_cases h1 : m < d * n
  · have : m / d < n := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact h1)
    simp [h1, show m < d * (n + 1) by rw [Nat.mul_succ]; omega, show ¬ (m ≥ d * n) by omega]
  · by_cases h2 : m < d * (n + 1)
    · have e : m / d = n := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
        (by rw [Nat.mul_comm]; exact h2)
      rw [e] at hmd
      simp [h1, h2, show m ≥ d * n by omega, e, show m - d * n = m % d by omega]
    · have hge : d ≤ m - d * n := by rw [Nat.mul_succ] at h2; omega
      have : c n < 2 ^ (m - d * n) :=
        Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hge)
      simp [h1, h2, Nat.testBit_lt_two_pow this]

def EncOk (d : Nat) (C : Nat → Nat) (out : List Std.U8) (n : Nat) : Prop :=
  ∀ k < n, ∀ j < 8, (out[k]!).val.testBit j = (C ((8 * k + j) / d)).testBit ((8 * k + j) % d)

theorem encOk_zero (d : Nat) (C : Nat → Nat) (out : List Std.U8) : EncOk d C out 0 := by
  intro k hk; omega

theorem byte_testBit (w t j : Nat) (hj : j < 8) :
    (w / 2 ^ (8 * t) % 256).testBit j = w.testBit (8 * t + j) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hj, Nat.add_comm]

theorem encOk_put (d G B g : Nat) (hd : 0 < d) (hdG : d * G = 8 * B) (C : Nat → Nat)
    (out out' : List Std.U8) (w : Nat) (hok : EncOk d C out (B * g))
    (hw : Packed d G (fun i => C (G * g + i)) w)
    (hput : ∀ k, (out'[k]!).val = if B * g ≤ k ∧ k < B * g + B then w / 2 ^ (8 * (k - B * g)) % 256
      else (out[k]!).val) :
    EncOk d C out' (B * (g + 1)) := by
  intro k hk j hj
  rw [hput k]
  split
  · rename_i h
    rw [byte_testBit _ _ _ hj, hw]
    have e1 : d * (G * g) = 8 * (B * g) := by rw [← Nat.mul_assoc, hdG, Nat.mul_assoc]
    have e2 : 8 * k + j = d * (G * g) + (8 * (k - B * g) + j) := by omega
    have hlt : 8 * (k - B * g) + j < d * G := by omega
    simp only [hlt, decide_true, Bool.true_and]
    rw [e2, Nat.mul_add_div hd, Nat.mul_add_mod]
  · rename_i h
    rw [Nat.mul_succ] at hk
    exact hok k (by omega) j hj

theorem encOk_final (d : Nat) (hd : 0 < d) {m : Nat} (F : Vector (Fin m) 256) (C : Nat → Nat)
    (hC : ∀ i < 256, C i = vf F i) (out : List Std.U8) (hlen : out.length = 32 * d)
    (hok : EncOk d C out (32 * d)) : specBytes out = ByteEncode d F := by
  apply specBytes_eq_byteEncode d hd F out hlen
  intro k hk j hj
  rw [hok k hk j hj, hC]
  rw [Nat.div_lt_iff_lt_mul hd]
  omega


/-- The compressed value of coefficient `i`. -/
def cval (d : Nat) (p : mlkem.poly.Poly) (i : Nat) : Nat := (Compress d (coeff (p.val[i]!))).val

theorem bounded_get (p : mlkem.poly.Poly) (hp : Bounded p 3329) (i : Nat) (hi : i < 256)
    (h : i < p.val.length) : -3329 < (p.val[i]).val ∧ (p.val[i]).val < 3329 := by
  rw [← getElem!_pos p.val i h]; exact hp i hi

theorem shl_lt (c s n N : Nat) (hc : c < 2 ^ n) (hN : n + s ≤ N) : c <<< s < 2 ^ N := by
  rw [Nat.shiftLeft_eq]
  calc c * 2 ^ s < 2 ^ n * 2 ^ s := Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos s)
    _ = 2 ^ (n + s) := (Nat.pow_add 2 n s).symm
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hN

theorem N_val : mlkem.poly.N.val = 256 := by simp [mlkem.poly.N]

theorem cval_vf (d : Nat) (p : mlkem.poly.Poly) (i : Nat) (hi : i < 256) :
    cval d p i = vf ((polyOf p).map (Compress d)) i := by
  simp [vf, hi, cval, polyOf]

theorem encOk_set (d G g : Nat) (hd : 0 < d) (hdG : d * G = 8) (C : Nat → Nat)
    (out out' : List Std.U8) (b : Nat) (hok : EncOk d C out g)
    (hw : Packed d G (fun i => C (G * g + i)) b) (hb : b < 256)
    (hput : ∀ k, (out'[k]!).val = if k = g then b else (out[k]!).val) :
    EncOk d C out' (g + 1) := by
  have := encOk_put d G 1 g hd (by omega) C out out' b (by simpa using hok) hw (fun k => by
    rw [hput k]
    by_cases h : k = g
    · rw [itePos h, itePos (by omega), h]; simp [Nat.mod_eq_of_lt hb]
    · rw [iteNeg h, iteNeg (by omega)])
  simpa using this

theorem array_set_val (L : Std.Usize) (out : Array Std.U8 L) (i : Std.Usize) (x : Std.U8)
    (hi : i.val < L.val) (k : Nat) :
    ((out.set i x).val[k]!).val = if k = i.val then x.val else (out.val[k]!).val := by
  rw [Array.set_val_eq, list_set_get! _ _ _ _ (by simpa using hi)]
  by_cases h : k = i.val
  · rw [itePos h.symm, itePos h]
  · rw [iteNeg (Ne.symm h), iteNeg h]


/-! Bit-unpacking lemmas shared by the decoders.

`dv d bytes i` is the `i`-th `d`-bit value of the little-endian bit stream of `bytes`, the value
`ByteDecode_d` reads before reducing it. -/

def dv (d : Nat) (bytes : List Std.U8) (i : Nat) : Nat :=
  bitsVal (fun j => (bytes[(i * d + j) / 8]!).val.testBit ((i * d + j) % 8)) d

theorem dv_lt (d : Nat) (bytes : List Std.U8) (i : Nat) : dv d bytes i < 2 ^ d := bitsVal_lt _ _

theorem byteDecode_dv (d : Nat) (bytes : List Std.U8) (hlen : bytes.length = 32 * d) (i : Nat)
    (hi : i < 256) : ((ByteDecode d (specBytes bytes))[i]).val = dv d bytes i := by
  rw [ByteDecode, byteDecodeMod_get d _ _ (by rw [specBytes_length, hlen]) i hi,
    Nat.mod_eq_of_lt (bitsVal_lt _ _), dv]
  apply bitsVal_congr
  intro j _
  rw [specBytes_get!]

theorem extract_dv (d G B g : Nat) (hdG : d * G = 8 * B) (bytes : List Std.U8)
    (w : Nat) (hw : ∀ m, w.testBit m =
      (decide (m < 8 * B) && (bytes[B * g + m / 8]!).val.testBit (m % 8)))
    (i : Nat) (hi : i < G) : w / 2 ^ (d * i) % 2 ^ d = dv d bytes (G * g + i) := by
  apply eq_bitsVal _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos d))
  intro t ht
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hw]
  have h1 : d * i + d ≤ d * G := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have e : (G * g + i) * d + t = 8 * (B * g) + (t + d * i) := by
    rw [Nat.add_mul, Nat.mul_comm (G * g), ← Nat.mul_assoc, hdG]; ring
  rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
  simp [ht, show t + d * i < 8 * B by omega]

theorem list_set_get!' {α : Type _} [Inhabited α] (l : List α) (i k : Nat) (x : α)
    (hi : i < l.length) : (l.set i x)[k]! = if k = i then x else l[k]! := by
  by_cases h : k < l.length
  · rw [getElem!_pos (l.set i x) k (by simpa using h), getElem!_pos l k h, List.getElem_set]
    by_cases e : k = i
    · simp [e]
    · simp [e, Ne.symm e]
  · rw [getElem!_neg (l.set i x) k (by simpa using h), getElem!_neg l k h]
    simp [show k ≠ i by omega]

theorem byte_hw (bytes : List Std.U8) (i : Nat) : ∀ m, (bytes[i]!).val.testBit m =
    (decide (m < 8 * 1) && (bytes[1 * i + m / 8]!).val.testBit (m % 8)) := by
  intro m
  by_cases hm : m < 8
  · simp [hm, Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm]
  · simp only [show ¬ m < 8 * 1 by omega, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u8_lt _)
      (Nat.pow_le_pow_right (by omega) (by omega)))

@[step] theorem enc_i16_from_u8 (x : Std.U8) :
    I16.Insts.CoreConvertFromU8.from x ⦃ y => y.val = (x.val : Int) ⦄ := by
  simp only [I16.Insts.CoreConvertFromU8.from, WP.spec_ok]
  have h : x.val < 256 := by have := x.hBounds; simpa using this
  show (BitVec.zeroExtend 16 x.bv).toInt = (x.bv.toNat : Int)
  rw [BitVec.toInt_eq_toNat_of_lt]
  · simp [BitVec.toNat_setWidth]; omega
  · simp [BitVec.toNat_setWidth]; omega

/-- `cast_unsigned` keeps a non-negative value. -/
@[step] theorem enc_cast_unsigned_nonneg (x : Std.I16) (h : 0 ≤ x.val) :
    core.num.I16.cast_unsigned x ⦃ y => (y.val : Int) = x.val ⦄ := by
  simp only [core.num.I16.cast_unsigned, WP.spec_ok]
  have e1 : (UScalar.val (⟨x.bv⟩ : Std.U16) : Int) = x.bv.toNat := rfl
  have e2 : x.val = x.bv.toInt := rfl
  rw [e1, e2, BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · rename_i hc
    exfalso
    have : x.val = x.bv.toInt := rfl
    rw [BitVec.toInt_eq_toNat_cond, iteNeg hc] at this
    have := x.bv.isLt
    omega


theorem arr_set_get! {α : Type _} [Inhabited α] {L : Std.Usize} (out : Array α L) (i : Std.Usize)
    (x : α) (hi : i.val < L.val) (k : Nat) :
    (out.set i x).val[k]! = if k = i.val then x else out.val[k]! := by
  rw [Array.set_val_eq, list_set_get!' _ _ _ _ (by simpa using hi)]

end MlKemCrate.Encode
