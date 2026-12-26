import Chacha20Poly1305.Proofs.ChaCha20
import ArmA64.Lanes

open Aeneas Aeneas.Std Result
open chacha20_poly1305 ArmA64

namespace Chacha20Poly1305.Keystream

theorem toLE32 (x : BitVec 32) : x.toLEBytes =
    [x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8] := by
  simp only [BitVec.toLEBytes, show (32:Nat) > 0 by decide, show (32 - 8 : Nat) > 0 by decide,
    show (32 - 8 - 8 : Nat) > 0 by decide, show (32 - 8 - 8 - 8 : Nat) > 0 by decide,
    show ¬ (32 - 8 - 8 - 8 - 8 : Nat) > 0 by decide, ↓reduceIte, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bits

theorem fromLE4 (a b c d : BitVec 8) : BitVec.fromLEBytes [a, b, c, d] = d ++ c ++ b ++ a := by
  unfold BitVec.fromLEBytes BitVec.fromLEBytes BitVec.fromLEBytes BitVec.fromLEBytes BitVec.fromLEBytes
  simp only [List.length_cons, List.length_nil]
  bits

theorem fromLE4_cast (l : List Byte) (h : 8 * l.length = 32) (a b c d : BitVec 8)
    (hl : l = [a, b, c, d]) : (BitVec.fromLEBytes l).cast h = d ++ c ++ b ++ a := by
  subst hl
  rw [BitVec.cast_eq, fromLE4]

theorem xor_bytes (a b c d : BitVec 8) (s : BitVec 32) :
    ((d ++ c ++ b ++ a) ^^^ s).toLEBytes =
      [a ^^^ s.extractLsb' 0 8, b ^^^ s.extractLsb' 8 8, c ^^^ s.extractLsb' 16 8,
        d ^^^ s.extractLsb' 24 8] := by
  rw [toLE32]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bits

theorem slice_four (l : List Std.U8) (a : Nat) (h : a + 4 ≤ l.length) :
    l.slice a (a + 4) = [l[a]!, l[a + 1]!, l[a + 2]!, l[a + 3]!] := by
  apply List.ext_getElem
  · simp only [List.slice, List.length_take, List.length_drop, List.length_cons, List.length_nil]
    omega
  · intro n h1 h2
    have hn : n < 4 := by simpa using h2
    simp only [List.slice, List.getElem_take, List.getElem_drop]
    interval_cases n <;>
      simp [show a < l.length by omega, show a + 1 < l.length by omega,
        show a + 2 < l.length by omega, show a + 3 < l.length by omega]

/-- `le32(bytes, at)`: the four octets from `at`, least significant first. -/
@[step] theorem le32_spec (bytes : Slice Std.U8) (at_ : Std.Usize)
    (h : at_.val + 4 ≤ bytes.length) :
    chacha20.le32 bytes at_ ⦃ w => w.bv = bytes.val[at_.val + 3]!.bv ++ bytes.val[at_.val + 2]!.bv ++
      bytes.val[at_.val + 1]!.bv ++ bytes.val[at_.val]!.bv ⦄ := by
  unfold chacha20.le32
  step*
  have hl : s2.val.length = 4 := by rw [s2_post, s1_post]; simp [List.slice]; scalar_tac
  rw [to_slice_mut_back_post]
  have hlist : List.map U8.bv ((Array.repeat 4#usize 0#u8).from_slice s2).val =
      [bytes.val[at_.val]!.bv, bytes.val[at_.val + 1]!.bv, bytes.val[at_.val + 2]!.bv,
        bytes.val[at_.val + 3]!.bv] := by
    rw [Array.from_slice_val _ _ hl, s2_post, s1_post, i_post, slice_four _ _ (by scalar_tac)]
    rfl
  simp only [core.num.U32.from_le_bytes]
  exact fromLE4_cast _ (by simp) _ _ _ _ hlist


theorem getElem!_set' {α : Type _} [Inhabited α] (l : List α) (i k : Nat) (x : α)
    (hi : i < l.length) : (l.set i x)[k]! = if k = i then x else l[k]! := by
  by_cases h : k = i
  · subst h; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, hi]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, h, Ne.symm h]

/-- Octet `i` of a state's serialization (RFC 8439 section 2.3): octet `i % 4`, least
significant first, of word `i / 4`. -/
def ser (s : Array Std.U32 16#usize) (i : Nat) : Std.U8 :=
  ⟨(s.val[i / 4]!).bv.extractLsb' (8 * (i % 4)) 8⟩

theorem u8_xor_mk (a b : BitVec 8) : (⟨a ^^^ b⟩ : Std.U8) = ⟨a⟩ ^^^ ⟨b⟩ := rfl

theorem xor_word_octet (c : List Std.U8) (s : Array Std.U32 16#usize) (j m : Nat) (hj : j < 16)
    (hm : m < 4) (a0 a1 a2 a3 : Std.U8)
    (ha : a0 = c[4 * j]! ∧ a1 = c[4 * j + 1]! ∧ a2 = c[4 * j + 2]! ∧ a3 = c[4 * j + 3]!) :
    (((a3.bv ++ a2.bv ++ a1.bv ++ a0.bv) ^^^ (s.val[j]!).bv).toLEBytes.map
      (@UScalar.mk UScalarTy.U8))[m]! = c[4 * j + m]! ^^^ ser s (4 * j + m) := by
  obtain ⟨h0, h1, h2, h3⟩ := ha
  rw [xor_bytes]
  have e1 : (4 * j + m) / 4 = j := by omega
  have e2 : (4 * j + m) % 4 = m := by omega
  simp only [ser, e1, e2]
  interval_cases m <;> simp [h0, h1, h2, h3] <;> rfl

theorem xor_full_block_loop_spec (s : Array Std.U32 16#usize) (chunk c : Slice Std.U8)
    (j : Std.Usize) (hc : chunk.length = 64) (hl : c.length = 64) (hj : j.val ≤ 16)
    (h : ∀ k < 64, c.val[k]! = if k < 4 * j.val then chunk.val[k]! ^^^ ser s k else chunk.val[k]!) :
    chacha20.xor_full_block_loop s c j ⦃ r => r.length = 64 ∧
      ∀ k < 64, r.val[k]! = chunk.val[k]! ^^^ ser s k ⦄ := by
  unfold chacha20.xor_full_block_loop
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => 16 - p.2.val)
    (fun p => p.1.length = 64 ∧ p.2.val ≤ 16 ∧ ∀ k < 64, p.1.val[k]! =
      if k < 4 * p.2.val then chunk.val[k]! ^^^ ser s k else chunk.val[k]!)
  · rintro ⟨t, i⟩ ⟨htl, hi, ht⟩
    simp only at htl hi ht ⊢
    unfold chacha20.xor_full_block_loop.body
    have hW : chacha20.STATE_WORDS = 16#usize := by simp [chacha20.STATE_WORDS]
    simp only [hW]
    split
    · rename_i hlt
      have hi16 : i.val < 16 := by scalar_tac
      clear hlt
      step as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨b, hb⟩
      step as ⟨b0, hb0⟩
      step as ⟨t1, ht1⟩
      have hl1 : t1.length = 64 := by rw [ht1]; simp [htl]
      step as ⟨b1, hb1⟩
      step as ⟨i7, hi7⟩
      step as ⟨t2, ht2⟩
      have hl2 : t2.length = 64 := by rw [ht2]; simp [hl1]
      step as ⟨b2, hb2⟩
      step as ⟨i9, hi9⟩
      step as ⟨t3, ht3⟩
      have hl3 : t3.length = 64 := by rw [ht3]; simp [hl2]
      step as ⟨b3, hb3⟩
      step as ⟨i11, hi11⟩
      step as ⟨t4, ht4⟩
      step as ⟨i12, hi12⟩
      have htl' : t.val.length = 64 := htl
      have hbl : b.val.length = 4 := by simp
      have hbm : ∀ m < 4, (b.val)[m]! = t.val[4 * i.val + m]! ^^^ ser s (4 * i.val + m) := by
        intro m hm
        rw [hb]
        have hy' : y.bv = (w.bv ^^^ (s.val[i.val]!).bv) := by
          rw [‹y.bv = w.bv ^^^ x.bv›, hx, getElem!_pos s.val i.val (by simp; omega)]
        rw [hy', hw, hi1]
        exact xor_word_octet t.val s i.val m hi16 hm _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨by simp [ht4, ht3, ht2, ht1, htl], by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      have e0 : b0 = (b.val)[0]! := by rw [hb0, getElem!_pos b.val 0 (by simp)]
      have e1 : b1 = (b.val)[1]! := by rw [hb1, getElem!_pos b.val 1 (by simp)]
      have e2 : b2 = (b.val)[2]! := by rw [hb2, getElem!_pos b.val 2 (by simp)]
      have e3 : b3 = (b.val)[3]! := by rw [hb3, getElem!_pos b.val 3 (by simp)]
      simp only [ht4, ht3, ht2, ht1, Slice.set_val_eq]
      rw [getElem!_set' _ _ _ _ (by simp; omega), getElem!_set' _ _ _ _ (by simp; omega),
        getElem!_set' _ _ _ _ (by simp; omega), getElem!_set' _ _ _ _ (by omega)]
      rw [hi11, hi9, hi7, hi1, hi12]
      have hc' : ∀ m < 4, t.val[4 * i.val + m]! = chunk.val[4 * i.val + m]! := by
        intro m hm
        rw [ht _ (by omega), if_neg (by omega)]
      split
      · rename_i e; subst e
        rw [e3, hbm 3 (by omega), hc' 3 (by omega)]
        rw [if_pos (by omega)]
      split
      · rename_i e; subst e
        rw [e2, hbm 2 (by omega), hc' 2 (by omega)]
        rw [if_pos (by omega)]
      split
      · rename_i e; subst e
        rw [e1, hbm 1 (by omega), hc' 1 (by omega)]
        rw [if_pos (by omega)]
      split
      · rename_i e; subst e
        rw [e0, hbm 0 (by omega), hc' 0 (by omega)]
        rw [if_pos (by omega)]
        rfl
      rw [ht k hk]
      by_cases hk' : k < 4 * i.val
      · simp only [hk', show k < 4 * (i.val + 1) by omega, ↓reduceIte]
      · simp only [hk', show ¬ k < 4 * (i.val + 1) by omega, ↓reduceIte]
    · simp only [WP.spec_ok]
      have : i.val = 16 := by scalar_tac
      refine ⟨htl, fun k hk => ?_⟩
      rw [ht k hk, this]
      simp only [show k < 4 * 16 by omega, ↓reduceIte]
  · exact ⟨hl, hj, h⟩


@[step] theorem xor_full_block_spec (s : Array Std.U32 16#usize) (chunk : Slice Std.U8)
    (hc : chunk.length = 64) :
    chacha20.xor_full_block s chunk ⦃ r => r.length = 64 ∧
      ∀ k < 64, r.val[k]! = chunk.val[k]! ^^^ ser s k ⦄ := by
  unfold chacha20.xor_full_block
  have hB : chacha20.BLOCK_BYTES = 64#usize := by simp [chacha20.BLOCK_BYTES]
  simp only [hB]
  step
  exact xor_full_block_loop_spec s chunk chunk 0#usize hc hc (by simp) (by intro k hk; simp)

theorem octet_ser (s : Array Std.U32 16#usize) (i : Nat) (hi : i < 64) :
    ((s.val[i / 4]!).bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[i % 4]! = ser s i := by
  rw [toLE32]
  simp only [ser]
  have : i % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i % 4 = m at this ⊢
  interval_cases m <;> rfl

theorem xor_block_loop_spec (s : Array Std.U32 16#usize) (chunk c : Slice Std.U8)
    (j : Std.Usize) (hc : chunk.length ≤ 64) (hl : c.length = chunk.length) (hj : j.val ≤ chunk.length)
    (h : ∀ k < chunk.length, c.val[k]! = if k < j.val then chunk.val[k]! ^^^ ser s k else chunk.val[k]!) :
    chacha20.xor_block_loop s c j ⦃ r => r.length = chunk.length ∧
      ∀ k < chunk.length, r.val[k]! = chunk.val[k]! ^^^ ser s k ⦄ := by
  unfold chacha20.xor_block_loop
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => chunk.length - p.2.val)
    (fun p => p.1.length = chunk.length ∧ p.2.val ≤ chunk.length ∧ ∀ k < chunk.length,
      p.1.val[k]! = if k < p.2.val then chunk.val[k]! ^^^ ser s k else chunk.val[k]!)
  · rintro ⟨t, i⟩ ⟨htl, hi, ht⟩
    simp only at htl hi ht ⊢
    unfold chacha20.xor_block_loop.body
    dsimp only
    split
    · rename_i hlt
      have hil : i.val < chunk.length := by have := Slice.len_val t; scalar_tac
      clear hlt
      step as ⟨i2, hi2⟩
      step as ⟨x, hx⟩
      step as ⟨a, ha⟩
      step as ⟨i4, hi4⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨w, hw⟩
      step as ⟨t1, ht1⟩
      step as ⟨i8, hi8⟩
      refine ⟨by simp [ht1, htl], by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      have htv : t.val.length = chunk.length := htl
      simp only [ht1, Slice.set_val_eq]
      rw [getElem!_set' _ _ _ _ (by rw [htv]; exact hil), hi8]
      split
      · rename_i e; subst e
        have hx' : x = s.val[i2.val]! := by rw [hx, getElem!_pos s.val _ (by simp; omega)]
        have hy' : y = a.val[i4.val]! := by rw [hy, getElem!_pos a.val _ (by simp; omega)]
        have hyv : y = ser s i.val := by
          rw [hy', ha, hi4, hx', hi2, octet_ser s i.val (by omega)]
        have hw' : w = z ^^^ y := UScalar.eq_of_val_eq hw
        have hz' : z = t.val[i.val]! := by rw [hz, getElem!_pos t.val i.val (by rw [htv]; exact hil)]
        rw [hw', hz', hyv, ht _ hk, if_neg (by omega), if_pos (by omega)]
      · rw [ht k hk]
        by_cases hk' : k < i.val
        · rw [if_pos hk', if_pos (by omega)]
        · rw [if_neg hk', if_neg (by omega)]
    · simp only [WP.spec_ok]
      have : i.val = chunk.length := by have := Slice.len_val t; scalar_tac
      refine ⟨htl, fun k hk => ?_⟩
      rw [ht k hk, this, if_pos hk]
  · exact ⟨hl, hj, h⟩

@[step] theorem xor_block_spec (s : Array Std.U32 16#usize) (chunk : Slice Std.U8)
    (hc : chunk.length ≤ 64) :
    chacha20.xor_block s chunk ⦃ r => r.length = chunk.length ∧
      ∀ k < chunk.length, r.val[k]! = chunk.val[k]! ^^^ ser s k ⦄ := by
  unfold chacha20.xor_block
  have hB : chacha20.BLOCK_BYTES = 64#usize := by simp [chacha20.BLOCK_BYTES]
  simp only [hB]
  step
  exact xor_block_loop_spec s chunk chunk 0#usize hc rfl (by simp) (by intro k hk; simp)


/-! ## The keystream -/

open Chacha20Poly1305.ChaCha20 (wd sv initW)
open Aead.Spec.ChaCha20 (State)

/-- Section 2.3's block state for extracted key and nonce words. -/
def blockW (key : Array Std.U32 8#usize) (c : Std.U32) (nonce : Array Std.U32 3#usize) : State :=
  Vector.zipWith (· + ·) (Aead.Spec.ChaCha20.rounds (initW key c nonce)) (initW key c nonce)

/-- Octet `i` of a state's serialization, as an extracted octet. -/
def serS (st : State) (i : Nat) : Std.U8 := ⟨(st[i / 4]!).toBitVec.extractLsb' (8 * (i % 4)) 8⟩

/-- The block counter `n` blocks after `counter`, modulo `2^32`. -/
def ctrAt (counter : Std.U32) (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 (counter.val + n)⟩

/-- Octet `k` of the keystream from block `counter`. -/
def ks (key : Array Std.U32 8#usize) (counter : Std.U32) (nonce : Array Std.U32 3#usize)
    (k : Nat) : Std.U8 :=
  serS (blockW key (ctrAt counter (k / 64)) nonce) (k % 64)

theorem ser_eq (t : Array Std.U32 16#usize) (st : State) (h : sv t = st) (i : Nat) (hi : i < 64) :
    ser t i = serS st i := by
  subst h
  have hl : t.val.length = 16 := by simp
  have e : (sv t)[i / 4]! = wd t.val[i / 4]! := by
    rw [getElem!_pos (sv t) (i / 4) (by omega), ChaCha20.getElem_sv t (i / 4) (by omega),
      getElem!_pos t.val (i / 4) (by omega)]
  simp only [ser, serS, e]
  rfl

theorem ctrAt_zero (c : Std.U32) : ctrAt c 0 = c := by
  apply UScalar.eq_of_val_eq
  have := c.hBounds
  simp only [ctrAt, Nat.add_zero]
  show (BitVec.ofNat 32 c.val).toNat = c.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa using this)

theorem ctrAt_succ (c : Std.U32) (n : Nat) :
    core.num.U32.wrapping_add (ctrAt c n) 1#u32 = ctrAt c (n + 1) := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U32.wrapping_add_val_eq]
  show _ = (BitVec.ofNat 32 (c.val + (n + 1))).toNat
  have e : (ctrAt c n).val = (c.val + n) % 2 ^ 32 := by
    show (BitVec.ofNat 32 (c.val + n)).toNat = _
    rw [BitVec.toNat_ofNat]
  rw [e, BitVec.toNat_ofNat]
  simp [U32.size, U32.numBits]
  omega

/-- `fits(counter, len)`: `counter + ceil(len / 64) ≤ 2^32`. -/
@[step] theorem fits_spec (counter : Std.U32) (len : Std.Usize) :
    chacha20.fits counter len ⦃ b => b = decide (counter.val + (len.val + 63) / 64 ≤ 2 ^ 32) ⦄ := by
  unfold chacha20.fits chacha20.blocks_for chacha20.BLOCKS
  have hB : chacha20.BLOCK_BYTES = 64#usize := by simp [chacha20.BLOCK_BYTES]
  simp only [hB]
  have hn := len.hBounds
  have h64 : len.val < 2 ^ 64 := by
    have : UScalarTy.Usize.numBits ≤ 64 := by
      simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
    calc len.val < 2 ^ UScalarTy.Usize.numBits := hn
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this
  have hc := counter.hBounds
  have hcast : (UScalar.cast UScalarTy.U64 len).val = len.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using h64)
  have hcast64 : (UScalar.cast UScalarTy.U64 (64#usize)).val = 64 := by
    rw [UScalar.cast_val_eq]; simp
  simp only [lift, core.num.U64.div_ceil, UScalar.div_ceil]
  simp only [Aeneas.Std.bind_ok]
  rw [dif_neg (by rw [hcast64]; decide)]
  simp only [Aeneas.Std.bind_ok]
  have hcd : (UScalar.cast UScalarTy.U64 len).val ⌈/⌉ (UScalar.cast UScalarTy.U64 64#usize).val =
      (len.val + 63) / 64 := by
    rw [hcast, hcast64, Nat.ceilDiv_eq_add_pred_div]; rfl
  have hc' : counter.val < 2 ^ 32 := by simpa using hc
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  rw [hcd, core.convert.num.FromU64U32.from_val_eq] at hi2
  have h3 : i3.val = 2 ^ 32 := by rw [hi3]; simp [U64.size, U64.numBits]
  have : (i2 ≤ i3) ↔ i2.val ≤ i3.val := Iff.rfl
  simp only [decide_eq_decide, this, hi2, h3]


/-- ct-wipe's wipe of an array of words returns: each word's wipe is its default. -/
@[step] theorem wipe_u32_spec {N : Std.Usize} (a : Array Std.U32 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U32.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  have hm : ∀ l : List Std.U32,
      l.mapM (ct_wipe.wipe.Wipe.Blanket U32.Insts.Ct_wipeWipePlain).wipe =
        ok (l.map fun _ => core.default.DefaultU32.default) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.mapM_cons, ih, ct_wipe.wipe.Wipe.Blanket.wipe, U32.Insts.Ct_wipeWipePlain,
        core.default.DefaultU32]
      simp [Functor.map]
  rw [hm]
  simp only [Aeneas.Std.bind_ok]
  split
  · simp only [WP.spec_ok]
  · rename_i h; exact absurd (by simp) h

/-- What the keystream loops keep: the octets before `off` XORed with the keystream, the rest as
they were, and the counter `off / 64` blocks on. -/
structure Streaming (key : Array Std.U32 8#usize) (counter : Std.U32) (nonce : Array Std.U32 3#usize)
    (buf0 buf : Slice Std.U8) (cur : Std.U32) (off : Nat) : Prop where
  len : buf.length = buf0.length
  aligned : off % 64 = 0
  le : off ≤ buf0.length
  cur : cur = ctrAt counter (off / 64)
  octets : ∀ k < buf0.length,
    buf.val[k]! = if k < off then buf0.val[k]! ^^^ ks key counter nonce k else buf0.val[k]!

theorem ks_block (key : Array Std.U32 8#usize) (counter : Std.U32) (nonce : Array Std.U32 3#usize)
    (t : Array Std.U32 16#usize) (off k : Nat) (ha : off % 64 = 0) (hk1 : off ≤ k) (hk2 : k < off + 64)
    (ht : sv t = blockW key (ctrAt counter (off / 64)) nonce) :
    ser t (k - off) = ks key counter nonce k := by
  rw [ser_eq t _ ht _ (by omega), ks]
  have e1 : k / 64 = off / 64 := by omega
  have e2 : k % 64 = k - off := by omega
  rw [e1, e2]

/-- One block of the keystream into `buf` at `off`, by a step that XORs `chunk = buf[off..]` with
`ser t`: the octets of the new buffer. -/
theorem stream_step (key : Array Std.U32 8#usize) (counter : Std.U32) (nonce : Array Std.U32 3#usize)
    (buf0 buf : Slice Std.U8) (off n : Nat) (out : List Std.U8) (t : Array Std.U32 16#usize)
    (ha : off % 64 = 0) (hn : n ≤ 64) (hle : off + n ≤ buf0.length) (hlen : buf.length = buf0.length)
    (ht : sv t = blockW key (ctrAt counter (off / 64)) nonce) (hol : out.length = n)
    (hout : ∀ i < n, out[i]! = buf.val[off + i]! ^^^ ser t i)
    (hb : ∀ k < buf0.length, buf.val[k]! = if k < off then buf0.val[k]! ^^^ ks key counter nonce k
      else buf0.val[k]!) :
    ∀ k < buf0.length, (buf.setSlice! off out).val[k]! =
      if k < off + n then buf0.val[k]! ^^^ ks key counter nonce k else buf0.val[k]! := by
  intro k hk
  rw [← Slice.getElem!_Nat_eq]
  by_cases h1 : k < off
  · rw [Slice.setSlice!_getElem!_prefix _ _ _ _ h1, Slice.getElem!_Nat_eq, hb k hk, if_pos h1,
      if_pos (by omega)]
  · by_cases h2 : k < off + n
    · rw [Slice.setSlice!_getElem!_middle _ _ _ _ ⟨by omega, by rw [hol]; omega, by rw [hlen]; omega⟩,
        hout _ (by omega), show off + (k - off) = k by omega, hb k hk, if_neg h1, if_pos h2,
        ks_block key counter nonce t off k ha (by omega) (by omega) ht]
    · rw [Slice.setSlice!_getElem!_suffix _ _ _ _ (by rw [hol]; omega), Slice.getElem!_Nat_eq, hb k hk,
        if_neg h1, if_neg h2]

theorem take_drop_getElem! {α : Type} [Inhabited α] (l : List α) (o n i : Nat) (hi : i < n) :
    ((l.drop o).take n)[i]! = l[o + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, hi, if_true, List.getElem?_drop]

theorem xor_keystream_portable_loop_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buf0 buf : Slice Std.U8) (len : Std.Usize) (cur : Std.U32)
    (off : Std.Usize) (hlen : len.val = buf0.length)
    (h : Streaming key counter nonce buf0 buf cur off.val) :
    chacha20.xor_keystream_portable_loop key nonce buf len cur off ⦃ r =>
      Streaming key counter nonce buf0 r.1 r.2.1 r.2.2.val ∧ buf0.length - r.2.2.val < 64 ⦄ := by
  unfold chacha20.xor_keystream_portable_loop
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.U32 × Std.Usize) => buf0.length - p.2.2.val)
    (fun p => Streaming key counter nonce buf0 p.1 p.2.1 p.2.2.val)
  · rintro ⟨b, c, o⟩ hs
    simp only at hs ⊢
    unfold chacha20.xor_keystream_portable_loop.body
    have hB : chacha20.BLOCK_BYTES = 64#usize := by simp [chacha20.BLOCK_BYTES]
    simp only [hB]
    have hle := hs.le
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have hge' : o.val + 64 ≤ buf0.length := by scalar_tac
      clear hge
      step with ChaCha20.block_state_spec key c nonce as ⟨t, ht⟩
      step as ⟨i1, hi1⟩
      step as ⟨s1, back, hs1, hs1l, hback⟩
      · rw [hs.len]; scalar_tac
      step with xor_full_block_spec t s1 (by rw [hs1l]; scalar_tac) as ⟨s2, hs2l, hs2⟩
      step with wipe_u32_spec t
      step as ⟨c1, hc1⟩
      refine ⟨⟨by rw [hback]; simp [hs.len], by rw [hi1]; have := hs.aligned; omega,
        by rw [hi1]; omega, ?_, ?_⟩, by scalar_tac⟩
      · rw [hc1, hs.cur, ctrAt_succ, hi1]
        congr 1; have := hs.aligned; omega
      · rw [hback, hi1]
        refine stream_step key counter nonce buf0 b o.val 64 s2.val t hs.aligned (by omega) hge'
          hs.len (by rw [ht, hs.cur]; rfl) hs2l ?_ hs.octets
        intro i hi
        rw [hs2 i hi, hs1, List.slice]
        congr 1
        exact take_drop_getElem! _ _ _ _ (by omega)
    · simp only [WP.spec_ok]
      exact ⟨hs, by scalar_tac⟩
  · exact h


/-- The portable path XORs `buffer` with the keystream from block `counter` on, when the buffer
fits in the blocks the 32-bit counter has left. -/
@[step] theorem xor_keystream_portable_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buf : Slice Std.U8)
    (hfit : counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32) :
    chacha20.xor_keystream_portable key counter nonce buf ⦃ r =>
      r.length = buf.length ∧
        ∀ k < buf.length, r.val[k]! = buf.val[k]! ^^^ ks key counter nonce k ⦄ := by
  unfold chacha20.xor_keystream_portable
  step as ⟨b, hb⟩
  have hl : (Slice.len buf).val = buf.length := by simp
  rw [hb, hl, decide_eq_true hfit]
  step
  have h0 : Streaming key counter nonce buf buf counter (0#usize).val :=
    ⟨rfl, by simp, by simp, by simp [ctrAt_zero], fun k hk => by simp⟩
  step with xor_keystream_portable_loop_spec key counter nonce buf buf (Slice.len buf) counter
    0#usize (by simp) h0 as ⟨b1, c1, o, hs, hlt⟩
  split
  · rename_i hol
    have hol' : o.val < buf.length := by scalar_tac
    clear hol
    step with ChaCha20.block_state_spec key c1 nonce as ⟨t, ht⟩
    step as ⟨s1, back, hs1, hs1l, hback⟩
    · rw [hs.len]; scalar_tac
    step with xor_block_spec t s1 (by rw [hs1l, hs.len]; omega) as ⟨s2, hs2l, hs2⟩
    step with wipe_u32_spec t
    have hv : back s2 = b1.setSlice! o.val s2.val := by
      apply Slice.ext; rw [hback, Slice.setSlice!_val]
    rw [hv]
    refine ⟨by simp [hs.len], fun k hk => ?_⟩
    have hn : s2.val.length = buf.length - o.val := by
      have : s2.val.length = s2.length := rfl
      rw [this, hs2l, hs1l, hs.len]
    have := stream_step key counter nonce buf b1 o.val (buf.length - o.val) s2.val t hs.aligned
      (by omega) (by have := hs.le; omega) hs.len (by rw [ht, hs.cur]; rfl) hn ?_ hs.octets k hk
    · rw [this, if_pos (by omega)]
    · intro i hi
      rw [hs2 i (by rw [hs1l, hs.len]; omega), hs1, List.getElem!_drop]
  · rename_i hol
    have hol' : buf.length ≤ o.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hs.len, fun k hk => ?_⟩
    rw [hs.octets k hk, if_pos (by omega)]

end Chacha20Poly1305.Keystream
