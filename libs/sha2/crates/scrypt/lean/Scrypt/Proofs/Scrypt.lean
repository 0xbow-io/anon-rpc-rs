import Scrypt.Proofs.RoMix
import Pbkdf2.Proofs.Pbkdf2

/-!
# scrypt

`block_in` and `block_out` move a 64-octet block between its octets and the diagonal row layout:
the octets are the block's sixteen words, each little-endian (`uw (words b)`). `expand` is step 1
of RFC 7914 section 6 written block by block, `absorb` feeds step 3's salt to the PRF, and
`scrypt_spec` puts them together with `ro_mix_spec`.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec Sha2Hmac Sha2Hmac.Model

namespace Scrypt.ScryptP

theorem toLEBytes_cast {w w' : Nat} (h : w = w') (x : BitVec w) :
    (BitVec.cast h x).toLEBytes = x.toLEBytes := by
  subst h; rfl

theorem toLEBytes_fromLEBytes (v : List Byte) : (BitVec.fromLEBytes v).toLEBytes = v := by
  apply List.ext_getElem
  · rw [BitVec.toLEBytes_length]; omega
  · intro i h1 h2
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · have e1 := BitVec.toLEBytes_getElem!_testBit (BitVec.fromLEBytes v) i j hj
      rw [getElem!_pos _ i h1] at e1
      have e2 := BitVec.fromLEBytes_getElem! v (8 * i + j)
      rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
        getElem!_pos v i h2] at e2
      simp only [Byte.testBit] at e1 e2
      rw [e1, e2]
    · have hb1 := (BitVec.fromLEBytes v).toLEBytes[i].isLt
      have hb2 := v[i].isLt
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- `to_le_bytes` gives the word's octets, least significant first. -/
theorem le_bytes_w8 (x : Std.U32) :
    (x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).map w8 = ub (w32 x) := by
  have hle := toLEBytes_toNat _ x.bv
  have hlen : x.bv.toLEBytes.length = 4 := by rw [BitVec.toLEBytes_length]
  apply List.ext_getElem
  · simp [hlen, ub_length]
  · intro i h1 h2
    have hi : i < 4 := by simpa [hlen] using h1
    apply UInt8.toNat_inj.mp
    have hj := congrArg (fun l => l[i]?) hle
    simp only [List.getElem?_map, List.getElem?_range (by omega : i < (32 + 7) / 8),
      Option.map_some] at hj
    rw [List.getElem?_eq_getElem (by omega)] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    have hv : x.bv.toNat = x.val := rfl
    rw [hv] at hj
    simp only [List.getElem_map, w8, UInt8.toNat_ofBitVec]
    show (x.bv.toLEBytes[i]).toNat = _
    rw [hj]
    interval_cases i <;> simp [ub, w32_toNat', UInt32.toNat_shiftRight] <;> omega

theorem from_le_bytes_ub (a : Std.Array Std.U8 4#usize) :
    ub (w32 (core.num.U32.from_le_bytes a)) = a.val.map w8 := by
  rw [← le_bytes_w8]
  have h : (core.num.U32.from_le_bytes a).bv.toLEBytes = a.val.map U8.bv := by
    simp only [core.num.U32.from_le_bytes]
    exact (toLEBytes_cast (by simp) _).trans (toLEBytes_fromLEBytes _)
  rw [h, List.map_map, List.map_map]
  rfl

theorem take4 (l : List UInt8) (n : Nat) (h : n + 4 ≤ l.length) :
    (l.drop n).take 4 = [l[n], l[n + 1], l[n + 2], l[n + 3]] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < 4 := by simpa using h2
    simp only [List.getElem_take, List.getElem_drop]
    interval_cases i <;> rfl

open sha2_hmac in
/-- `word` reads word `i` of the block, little-endian: its octets are octets `4i` to `4i + 3`. -/
theorem word_spec (bytes : Std.Array Std.U8 64#usize) (i : Std.Usize) (hi : i.val < 16) :
    scrypt.word bytes i ⦃ w => ub (w32 w) = ((bytes.val.map w8).drop (4 * i.val)).take 4 ⦄ := by
  have hl : bytes.val.length = 64 := by simp
  unfold scrypt.word
  step as ⟨i1, hi1⟩
  step as ⟨b0, hb0⟩
  step as ⟨i3, hi3⟩
  step as ⟨b1, hb1⟩
  step as ⟨i5, hi5⟩
  step as ⟨b2, hb2⟩
  step as ⟨i7, hi7⟩
  step as ⟨b3, hb3⟩
  rw [from_le_bytes_ub, take4 _ _ (by simp; omega)]
  simp only [Std.Array.make_val, List.map_cons, List.map_nil, List.getElem_map, hb0, hb1, hb2, hb3]
  have e3 : i3.val = 4 * i.val + 1 := by omega
  have e5 : i5.val = 4 * i.val + 2 := by omega
  have e7 : i7.val = 4 * i.val + 3 := by omega
  simp only [hi1, e3, e5, e7]

theorem chunk_drop (l : List UInt8) (n : Nat) : (l.drop n).take 4 ++ l.drop (n + 4) = l.drop n := by
  have : l.drop (n + 4) = (l.drop n).drop 4 := by simp [List.drop_drop]
  rw [this, List.take_append_drop]

open sha2_hmac in
/-- `block_in` loads a block from its 64 octets: the block's words, little-endian, are those
octets. -/
theorem block_in_spec (bytes : Std.Array Std.U8 64#usize) :
    scrypt.block_in bytes ⦃ b => uw (words b).toList = bytes.val.map w8 ⦄ := by
  have hl : (bytes.val.map w8).length = 64 := by simp
  unfold scrypt.block_in
  step with word_spec bytes 0#usize (by simp) as ⟨w0, h0⟩
  step with word_spec bytes 5#usize (by simp) as ⟨w5, h5⟩
  step with word_spec bytes 10#usize (by simp) as ⟨w10, h10⟩
  step with word_spec bytes 15#usize (by simp) as ⟨w15, h15⟩
  step with word_spec bytes 4#usize (by simp) as ⟨w4, h4⟩
  step with word_spec bytes 9#usize (by simp) as ⟨w9, h9⟩
  step with word_spec bytes 14#usize (by simp) as ⟨w14, h14⟩
  step with word_spec bytes 3#usize (by simp) as ⟨w3, h3⟩
  step with word_spec bytes 8#usize (by simp) as ⟨w8', h8⟩
  step with word_spec bytes 13#usize (by simp) as ⟨w13, h13⟩
  step with word_spec bytes 2#usize (by simp) as ⟨w2, h2⟩
  step with word_spec bytes 7#usize (by simp) as ⟨w7, h7⟩
  step with word_spec bytes 12#usize (by simp) as ⟨w12, h12⟩
  step with word_spec bytes 1#usize (by simp) as ⟨w1, h1⟩
  step with word_spec bytes 6#usize (by simp) as ⟨w6, h6⟩
  step with word_spec bytes 11#usize (by simp) as ⟨w11, h11⟩
  simp only [words, diag, Std.Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ,
    uw, List.flatMap_cons, List.flatMap_nil]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Nat.reduceMul]
  generalize List.map w8 bytes.val = L at hl ⊢
  have e := chunk_drop L
  rw [show ([] : List UInt8) = L.drop 64 by simp [hl], e 60, e 56, e 52, e 48, e 44, e 40, e 36,
    e 32, e 28, e 24, e 20, e 16, e 12, e 8, e 4, e 0, List.drop_zero]

theorem uw_take (W : List UInt32) (k : Nat) : (uw W).take (4 * k) = uw (W.take k) := by
  induction W generalizing k with
  | nil => simp [uw]
  | cons a W ih =>
    cases k with
    | zero => simp [uw]
    | succ k =>
      simp only [uw, List.flatMap_cons, List.take_succ_cons] at ih ⊢
      rw [show 4 * (k + 1) = 4 + 4 * k by omega, List.take_append, ub_length,
        List.take_of_length_le (by rw [ub_length]; omega), Nat.add_sub_cancel_left, ih]

theorem uw_take_succ (W : List UInt32) (k : Nat) (hk : k < W.length) :
    (uw W).take (4 * (k + 1)) = (uw W).take (4 * k) ++ ub W[k] := by
  rw [uw_take, uw_take, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  simp only [uw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

open sha2_hmac in
theorem block_out_loop_spec (bytes : Std.Array Std.U8 64#usize) (W : Std.Array Std.U32 16#usize) :
    scrypt.block_out_loop bytes W 0#usize ⦃ out => out.val.map w8 = uw (W.val.map w32) ⦄ := by
  have hWl : (W.val.map w32).length = 16 := by simp
  unfold scrypt.block_out_loop
  apply loop.spec_decr_nat (fun (x : Std.Array Std.U8 64#usize × Std.Usize) => 16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧
      (x.1.val.take (4 * x.2.val)).map w8 = (uw (W.val.map w32)).take (4 * x.2.val))
  · rintro ⟨o, k⟩ ⟨hk, hpre⟩
    simp only at hk hpre ⊢
    unfold scrypt.block_out_loop.body
    split
    case isTrue hlt =>
      have hlt' : k.val < 16 := hlt
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨sd, back, hsd1, hsd2, hback⟩
      step as ⟨i2, hi2⟩
      step as ⟨a, ha⟩
      step as ⟨s1, hs1⟩
      have hs1v : s1.val = a.val := by rw [hs1, Array.val_to_slice]
      step with core.slice.Slice.copy_from_slice.step_spec _ sd s1
        (by simp only [Slice.length, hs1v, Std.Array.length_eq] at hsd2 ⊢; rw [hsd2, hi1, hi]; simp)
        as ⟨s2, hs2⟩
      step as ⟨k1, hk1⟩
      have hol : o.val.length = 64 := by simp
      have hav : a.val.length = 4 := by simp
      refine ⟨by omega, ?_, by omega⟩
      rw [hback s2, hs2, hs1v, hk1, hi, show 4 * (k.val + 1) = 4 * k.val + a.val.length by omega,
        Common.setSlice_take o.val a.val _ (by omega), List.map_append, hpre, hav,
        show 4 * k.val + 4 = 4 * (k.val + 1) by omega,
        uw_take_succ _ _ (by rw [hWl]; omega), ha, le_bytes_w8]
      simp [hi2]
    case isFalse hge =>
      rw [WP.spec_ok]
      have hk16 : k.val = 16 := by have := hge; scalar_tac
      rw [hk16] at hpre
      have hol : o.val.length = 64 := by simp
      rw [List.take_of_length_le (by omega)] at hpre
      show List.map w8 o.val = _
      rw [hpre, List.take_of_length_le (by rw [uw_length, hWl])]
  · exact ⟨by simp, by simp⟩

open sha2_hmac in
/-- `block_out` stores a block as its 64 octets: its words, each little-endian. -/
theorem block_out_spec (block : Std.Array (Std.Array Std.U32 4#usize) 4#usize)
    (bytes : Std.Array Std.U8 64#usize) :
    scrypt.block_out block bytes ⦃ out => out.val.map w8 = uw (words block).toList ⦄ := by
  unfold scrypt.block_out
  step*
  apply WP.spec_mono (block_out_loop_spec bytes _)
  intro out hout
  rw [hout]
  have hb : block.val.length = 4 := by simp
  have hrow : ∀ (x : Std.Array Std.U32 4#usize), x.val.length = 4 := by simp
  congr 1
  simp only [Std.Array.make_val, List.map_cons, List.map_nil, words, diag, List.toList_toArray]
  subst_vars
  simp (disch := simp [hrow, hb]) only [getElem!_pos]

theorem wipe_bytes_spec (s : Slice Std.U8) : scrypt.wipe.wipe_bytes s ⦃ _ => True ⦄ := by
  unfold scrypt.wipe.wipe_bytes
  step*

attribute [local step] wipe_bytes_spec

/-- sha2-hmac's SHA-256 instance, and what `Lawful` says of it. -/
abbrev I256 := sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328

/-- `mac` is HMAC-SHA-256 keyed with `K` after the message `m`. -/
abbrev Mac (K m : List Std.U8)
    (mac : sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256 (Std.Array Std.U8 32#usize)
      (Std.Array Std.U32 8#usize)) : Prop :=
  HmacP.HAbs Sha2.Spec.HashFunction.sha256
    (fun m h => Sha2Hmac.C256.PAbs Sha2.Spec.Sha256.H0_256 m h.engine)
    (Sha2Hmac.C256.KS Sha2.Spec.Sha256.H0_256) K m mac

theorem cw_take_succ (L : List Blk) (k : Nat) (hk : k < L.length) :
    cw (lw (L.take (k + 1))) = cw (lw (L.take k)) ++ uw (words L[k]).toList := by
  have e : L.take (k + 1) = L.take k ++ [L[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  rw [e, lw, lw, List.map_append, cw_append]
  simp [cw]

open sha2_hmac in
theorem absorb_loop_spec (K m : List Std.U8) (salted : sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256
      (Std.Array Std.U8 32#usize) (Std.Array Std.U32 8#usize)) (h : Mac K m salted)
    (lanes : Slice Blk) (hb : m.length + 64 * lanes.length < 2 ^ 63) (bt : Std.Array Std.U8 64#usize) :
    scrypt.absorb_loop salted lanes bt 0#usize ⦃ x => ∃ M : List Std.U8,
      M.map w8 = cw (lw lanes.val) ∧ M.length = 64 * lanes.length ∧ Mac K (m ++ M) x.1 ⦄ := by
  have law := Sha2Hmac.C256.lawful256
  have hll : lanes.val.length = lanes.length := rfl
  unfold scrypt.absorb_loop
  apply loop.spec_decr_nat (fun (x : sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256
      (Std.Array Std.U8 32#usize) (Std.Array Std.U32 8#usize) × Std.Array Std.U8 64#usize ×
      Std.Usize) => lanes.length - x.2.2.val)
    (fun x => x.2.2.val ≤ lanes.length ∧ ∃ M : List Std.U8,
      M.map w8 = cw (lw (lanes.val.take x.2.2.val)) ∧ M.length = 64 * x.2.2.val ∧
      Mac K (m ++ M) x.1)
  · rintro ⟨sd, bt, k⟩ ⟨hk, M, hM, hMl, hmac⟩
    simp only at hk hM hMl hmac ⊢
    unfold scrypt.absorb_loop.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : k.val < lanes.length := by scalar_tac
      step as ⟨a, ha⟩
      step with block_out_spec a bt as ⟨bt1, hbt1⟩
      step as ⟨s, hs⟩
      have hsv : s.val = bt1.val := by rw [hs, Array.val_to_slice]
      have hsl : s.length = 64 := by simp [Slice.length, hsv]
      have hkb : 64 * k.val ≤ 64 * lanes.length := Nat.mul_le_mul_left _ hk
      step with HmacP.update_spec law K (m ++ M) sd s hmac
        (by rw [List.length_append, hMl, hsl]; omega) as ⟨sd1, hsd1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ⟨M ++ s.val, ?_, ?_, by rw [← List.append_assoc]; exact hsd1⟩, by omega⟩
      · rw [List.map_append, hM, hsv, hbt1, hk1, cw_take_succ _ _ (by omega), ha]
      · have : s.val.length = 64 := hsl
        rw [List.length_append, hMl, this, hk1]; ring
    case isFalse hge =>
      rw [WP.spec_ok]
      have hkn : k.val = lanes.length := by have := hge; scalar_tac
      refine ⟨M, ?_, by rw [hMl, hkn], hmac⟩
      rw [hM, hkn, ← hll, List.take_length]
  · exact ⟨by simp, [], by simp [lw, cw], by simp, by simpa using h⟩

open sha2_hmac in
/-- `absorb` feeds the octets of the lanes to the PRF after what it has absorbed. -/
theorem absorb_spec (K m : List Std.U8) (salted : sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256
      (Std.Array Std.U8 32#usize) (Std.Array Std.U32 8#usize)) (h : Mac K m salted)
    (lanes : Slice Blk) (hb : m.length + 64 * lanes.length < 2 ^ 63) :
    scrypt.absorb salted lanes ⦃ s' => ∃ M : List Std.U8, M.map w8 = cw (lw lanes.val) ∧
      M.length = 64 * lanes.length ∧ Mac K (m ++ M) s' ⦄ := by
  unfold scrypt.absorb
  apply WP.spec_bind (absorb_loop_spec K m salted h lanes hb _)
  rintro ⟨sd, bt⟩ hpost
  step as ⟨s, back, _, _⟩
  step
  exact hpost

theorem set_halves (l a b : List Std.U8) (hl : l.length = 64) (ha : a.length = 32)
    (hb : b.length = 32) : (l.setSlice! 0 a).setSlice! 32 b = a ++ b := by
  have h1 : l.setSlice! 0 a = a ++ l.drop 32 := by
    simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add, ha, hl]
    rw [List.take_of_length_le (by omega)]
    rfl
  rw [h1]
  simp only [List.setSlice!, List.length_append, ha, List.length_drop, hl, hb]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by simp [ha, hl])]
  simp

theorem bL_two (Hs : Sha2.Spec.HashFunction) (K S : List UInt8) (k : Nat) :
    Pbkdf2.Pbkdf2P.bL Hs K S 1 (2 * (k + 1)) =
      Pbkdf2.Pbkdf2P.bL Hs K S 1 (2 * k) ++ (Pbkdf2.Pbkdf2P.fL Hs K S 1 (2 * k + 1) ++
        Pbkdf2.Pbkdf2P.fL Hs K S 1 (2 * k + 2)) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Pbkdf2.Pbkdf2P.bL, Pbkdf2.Pbkdf2P.bL, List.append_assoc]

open sha2_hmac in
theorem expand_loop_spec (K Sl : List Std.U8) (prf salted : sha2_hmac.hmac.Hmac
      sha2_hmac.sha256.Sha256 (Std.Array Std.U8 32#usize) (Std.Array Std.U32 8#usize))
    (hp : Mac K [] prf) (hs : Mac K Sl salted) (hS : Sl.length < 2 ^ 62) (lanes : Slice Blk)
    (hn : 2 * lanes.length ≤ 2 ^ 32 - 1) (bt : Std.Array Std.U8 64#usize) :
    scrypt.expand_loop prf lanes salted bt 0#usize ⦃ x => x.1.length = lanes.length ∧
      cw (lw x.1.val) = Pbkdf2.Pbkdf2P.bL Sha2.Spec.HashFunction.sha256 (K.map w8) (Sl.map w8) 1
        (2 * lanes.length) ⦄ := by
  have law := Sha2Hmac.C256.lawful256
  unfold scrypt.expand_loop
  apply loop.spec_decr_nat (fun (x : Slice Blk × Std.Array Std.U8 64#usize × Std.Usize) =>
      lanes.length - x.2.2.val)
    (fun x => x.2.2.val ≤ lanes.length ∧ x.1.length = lanes.length ∧
      cw (lw (x.1.val.take x.2.2.val)) =
        Pbkdf2.Pbkdf2P.bL Sha2.Spec.HashFunction.sha256 (K.map w8) (Sl.map w8) 1 (2 * x.2.2.val))
  · rintro ⟨ln, bt, k⟩ ⟨hk, hln, hpre⟩
    simp only at hk hln hpre ⊢
    unfold scrypt.expand_loop.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : k.val < lanes.length := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨idx, hidx⟩
      have hidxv : idx.val = 2 * k.val + 1 := by
        rw [hidx, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega), hi2, hi1]
      step with Pbkdf2.Pbkdf2P.block_spec law K Sl prf salted hp hs hS 1#u32 idx as ⟨first, hf1, hf2⟩
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = 2 * k.val + 2 := by rw [hi3, hidxv]
      step with Pbkdf2.Pbkdf2P.block_spec law K Sl prf salted hp hs hS 1#u32 i3 as ⟨second, hs1, hs2⟩
      step as ⟨sa, back, hsa1, hsa2, hback⟩
      step as ⟨t1, ht1⟩
      have ht1v : t1.val = first.val := by rw [ht1, Array.val_to_slice]
      step with core.slice.Slice.copy_from_slice.step_spec _ sa t1
        (by simp only [Slice.length, ht1v] at hsa2 ⊢; rw [hsa2]; exact hf1.symm.trans (by rfl))
        as ⟨t2, ht2⟩
      step as ⟨sb, back1, hsb1, hsb2, hback1⟩
      step as ⟨t4, ht4⟩
      have ht4v : t4.val = second.val := by rw [ht4, Array.val_to_slice]
      step with core.slice.Slice.copy_from_slice.step_spec _ sb t4
        (by simp only [Slice.length, ht4v] at hsb2 ⊢; rw [hsb2]; simp)
        as ⟨t5, ht5⟩
      have hb2 : (back1 t5).val = first.val ++ second.val := by
        rw [hback1, ht5, ht4v, hback, ht2, ht1v]
        exact set_halves _ _ _ (by simp) hf1 hs1
      step with block_in_spec (back1 t5) as ⟨a, ha⟩
      step as ⟨ln1, hln1⟩
      step as ⟨w1, _, _, _⟩
      step
      step as ⟨w2, _, _, _⟩
      step
      step as ⟨k1, hk1⟩
      have hkl : k.val < ln.val.length := by have : ln.val.length = ln.length := rfl; omega
      refine ⟨by omega, by rw [hln1]; simp [hln], ?_, by omega⟩
      rw [hln1, Slice.set_val_eq, hk1, cw_take_succ _ _ (by simp; omega), List.take_set_of_le (by omega),
        List.getElem_set_self, hpre, ha, hb2, List.map_append, hf2, hs2, hidxv, hi3v, bL_two]
    case isFalse hge =>
      rw [WP.spec_ok]
      have hkn : k.val = lanes.length := by have := hge; scalar_tac
      refine ⟨hln, ?_⟩
      rw [← hkn, ← hpre, List.take_of_length_le (by have : ln.val.length = ln.length := rfl; omega)]
  · exact ⟨by simp, rfl, by simp [lw, cw, Pbkdf2.Pbkdf2P.bL]⟩

open sha2_hmac in
theorem k_clone256 (K m : List Std.U8) (mac : sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256
      (Std.Array Std.U8 32#usize) (Std.Array Std.U32 8#usize)) (h : Mac K m mac) :
    sha2_hmac.hmac.Hmac.Insts.CoreCloneClone.clone sha256.Sha256.Insts.CoreCloneClone I256 mac
      ⦃ mac' => Mac K m mac' ⦄ :=
  Common.clone_spec Sha2Hmac.C256.lawful256 K m mac h

open sha2_hmac in
/-- `expand` is step 1 of RFC 7914 section 6 with `prf` HMAC-SHA-256 keyed with `P`: the lanes'
octets are `T_1 || … || T_(2n)` of `PBKDF2-HMAC-SHA256 (P, S, 1, 64 n)` for `n` blocks. -/
theorem expand_spec (K : List Std.U8) (prf : sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256
      (Std.Array Std.U8 32#usize) (Std.Array Std.U32 8#usize)) (hp : Mac K [] prf)
    (salt : Slice Std.U8) (hS : salt.length < 2 ^ 62) (lanes : Slice Blk)
    (hn : 2 * lanes.length ≤ 2 ^ 32 - 1) :
    scrypt.expand prf salt lanes ⦃ lanes' => lanes'.length = lanes.length ∧
      cw (lw lanes'.val) = Pbkdf2.Pbkdf2P.bL Sha2.Spec.HashFunction.sha256 (K.map w8) (salt.val.map w8) 1
        (2 * lanes.length) ⦄ := by
  have law := Sha2Hmac.C256.lawful256
  unfold scrypt.expand
  step with k_clone256 K [] prf hp as ⟨sd, hsd⟩
  step with HmacP.update_spec law K [] sd salt hsd (by rw [List.length_nil]; omega)
    as ⟨sd1, hsd1⟩
  apply WP.spec_bind (expand_loop_spec K salt.val prf sd1 hp hsd1 hS lanes hn _)
  rintro ⟨ln, bt⟩ hpost
  step as ⟨s, back, _, _⟩
  step
  exact hpost

/-- The costs `scratch_blocks` accepts, and the blocks it asks for. -/
def Good (c : scrypt.ScryptCost) (v : Nat) : Prop :=
  1 ≤ c.log_n.val ∧ c.log_n.val < UScalarTy.Usize.numBits ∧ 1 ≤ c.r.val ∧ 1 ≤ c.p.val ∧
    c.p.val * (2 * c.r.val) * 64 ≤ (2 ^ 32 - 1) * 32 ∧
    v = (2 ^ c.log_n.val + 1 + c.p.val) * (2 * c.r.val) ∧ v * 64 ≤ Usize.max

open sha2_hmac in
theorem chk_bind (o : Option Std.Usize) {β : Type}
    (f : Std.Usize → Result (core.result.Result β scrypt.ScryptError))
    (P : core.result.Result β scrypt.ScryptError → Prop) (hn : o = none → P (.Err .Cost))
    (hs : ∀ z, o = some z → f z ⦃ P ⦄) :
    (do
      let r ← scrypt.checked o
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => f val
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β
          (core.convert.FromSame scrypt.ScryptError) residual) ⦃ P ⦄ := by
  cases o with
  | none =>
    simp only [scrypt.checked, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simpa using hn rfl
  | some z =>
    simp only [scrypt.checked, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact hs z rfl

open sha2_hmac in
/-- `scratch_blocks` accepts exactly the costs of `Good` and asks for `(N + 1 + p) * 2r` blocks;
otherwise it refuses with `Cost`. -/
theorem scratch_blocks_spec (c : scrypt.ScryptCost) :
    scrypt.ScryptCost.scratch_blocks c ⦃ r =>
      r = .Err .Cost ∨ ∃ v : Std.Usize, r = .Ok v ∧ Good c v.val ⦄ := by
  have law := Sha2Hmac.C256.lawful256
  unfold scrypt.ScryptCost.scratch_blocks
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  rename_i h0 hb hr hp
  have h0' : 1 ≤ c.log_n.val := by
    have : c.log_n ≠ 0#u32 := h0
    scalar_tac
  have hb' : c.log_n.val < UScalarTy.Usize.numBits := by
    have := hb
    simp only [core.num.Usize.BITS, ge_iff_le, UScalar.le_equiv, not_le, UScalar.ofNat,
      UScalar.ofNatCore_val_eq] at this
    exact this
  have hr' : 1 ≤ c.r.val := by
    have : c.r ≠ 0#usize := hr
    scalar_tac
  have hp' : 1 ≤ c.p.val := by
    have : c.p ≠ 0#usize := hp
    scalar_tac
  have hBB : scrypt.BLOCK_BYTES.val = 64 := by simp [scrypt.BLOCK_BYTES]
  step as ⟨o, ho⟩
  apply chk_bind
  · intro; simp
  intro w hw
  rw [hw] at ho
  step as ⟨o1, ho1⟩
  apply chk_bind
  · intro; simp
  intro w1 hw1
  rw [hw1] at ho1
  step as ⟨o2, ho2⟩
  apply chk_bind
  · intro; simp
  intro w2 hw2
  rw [hw2] at ho2
  step with Pbkdf2.Pbkdf2P.length_accepted_spec law as ⟨b, hbb⟩
  split
  case isFalse hbf => simp
  case isTrue hbt =>
    have hacc : w2.val ≤ (2 ^ 32 - 1) * 32 := by
      rw [hbt] at hbb
      exact of_decide_eq_true hbb.symm
    step as ⟨i, hi⟩
    have hiv : i.val = 2 ^ c.log_n.val := by
      rw [hi, Nat.one_shiftLeft]
      apply Nat.mod_eq_of_lt
      simp only [Usize.size, Usize.numBits]
      exact Nat.pow_lt_pow_right (by omega) hb'
    step as ⟨o3, ho3⟩
    apply chk_bind
    · intro; simp
    intro w3 hw3
    rw [hw3] at ho3
    step as ⟨o4, ho4⟩
    apply chk_bind
    · intro; simp
    intro w4 hw4
    rw [hw4] at ho4
    step as ⟨o5, ho5⟩
    apply chk_bind
    · intro; simp
    intro w5 hw5
    rw [hw5] at ho5
    step as ⟨o6, ho6⟩
    apply chk_bind
    · intro; simp
    intro w6 hw6
    rw [hw6] at ho6
    rw [WP.spec_ok]
    right
    refine ⟨w5, rfl, h0', hb', hr', hp', ?_, ?_, ?_⟩
    · have e2 : w2.val = c.p.val * (2 * c.r.val) * 64 := by
        rw [ho2.2.1, ho1.2.1, ho.2.1, hBB]; ring
      omega
    · rw [ho5.2.1, ho4.2.1, ho3.2.1, hiv, ho.2.1]; ring
    · have := ho6.1
      rw [hBB] at this
      exact this

theorem lb_append (A B : List Blk) : lb (A ++ B) = lb A ++ lb B := by
  simp only [lb, lw, List.map_append, cw_append, bytes_append]

theorem concat_snoc (l : List ByteArray) (x : ByteArray) :
    Scrypt.concat (l ++ [x]) = Scrypt.concat l ++ x := by
  simp [Scrypt.concat, List.foldl_append]

theorem cw_take (X : List (Array UInt32)) (hs : ∀ x ∈ X, x.size = 16) (k : Nat) :
    (cw X).take (64 * k) = cw (X.take k) := by
  induction X generalizing k with
  | nil => simp [cw]
  | cons a X ih =>
    have ha : (uw a.toList).length = 64 := by
      rw [uw_length]; simp [hs a (List.mem_cons_self ..)]
    cases k with
    | zero => simp [cw]
    | succ k =>
      rw [show cw (a :: X) = uw a.toList ++ cw X by simp [cw], List.take_succ_cons,
        show cw (a :: X.take k) = uw a.toList ++ cw (X.take k) by simp [cw],
        show 64 * (k + 1) = 64 + 64 * k by omega, List.take_append, ha,
        List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
        ih (fun x hx => hs x (List.mem_cons_of_mem a hx))]

theorem cw_drop (X : List (Array UInt32)) (hs : ∀ x ∈ X, x.size = 16) (k : Nat) :
    (cw X).drop (64 * k) = cw (X.drop k) := by
  induction X generalizing k with
  | nil => simp [cw]
  | cons a X ih =>
    have ha : (uw a.toList).length = 64 := by
      rw [uw_length]; simp [hs a (List.mem_cons_self ..)]
    cases k with
    | zero => simp
    | succ k =>
      rw [show cw (a :: X) = uw a.toList ++ cw X by simp [cw], List.drop_succ_cons,
        show 64 * (k + 1) = 64 + 64 * k by omega, List.drop_append, ha,
        List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
        ih (fun x hx => hs x (List.mem_cons_of_mem a hx))]

/-- Lane `i` of the specification's `B`, `w` blocks wide, is the octets of that lane's blocks. -/
theorem lb_slice (L : List Blk) (w i : Nat) :
    (lb L).extract (64 * (w * i)) (64 * (w * (i + 1))) = lb (List.slice (w * i) (w * (i + 1)) L) := by
  rw [lb, extract_bytes, lb, List.slice]
  congr 1
  rw [← Nat.mul_sub, cw_drop _ (lw_size L),
    cw_take _ (fun x hx => lw_size L x (List.mem_of_mem_drop hx)), lw, lw, List.map_take,
    List.map_drop]

theorem drop_setSlice {α} (l s : List α) (o : Nat) (h : o + s.length ≤ l.length) :
    (l.setSlice! o s).drop (o + s.length) = l.drop (o + s.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _)]
  rw [List.drop_append_of_le_length (by simp; omega)]
  simp

/-- The lanes' octets after the first `j` passes of step 2. -/
def mixed (h N : Nat) (B : ByteArray) (j : Nat) : ByteArray :=
  Scrypt.concat ((List.range j).map fun i => Scrypt.roMix h N (B.extract (128 * h * i) (128 * h * (i + 1))))

open sha2_hmac in
/-- The loop of step 2: `B[i] = scryptROMix (r, B[i], N)` for each of the `p` lanes. -/
theorem scrypt_loop_spec (p width rounds : Std.Usize) (lanes table next : Slice Blk) (h k : Nat)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hN : rounds.val = 2 ^ k) (hw : width.val = 2 * h)
    (hl : lanes.length = p.val * width.val) (hT : table.length = rounds.val * width.val)
    (hn : next.length = width.val) :
    scrypt.scrypt_loop p width rounds lanes table next 0#usize ⦃ res =>
      res.1.length = lanes.length ∧ res.2.1.length = table.length ∧ res.2.2.length = next.length ∧
      lb res.1.val = mixed h rounds.val (lb lanes.val) p.val ⦄ := by
  have hmax : lanes.length ≤ Usize.max := lanes.property
  have hw1 : 1 ≤ width.val := by omega
  unfold scrypt.scrypt_loop
  apply loop.spec_decr_nat (fun (x : Slice Blk × Slice Blk × Slice Blk × Std.Usize) =>
      p.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ p.val ∧ x.1.length = lanes.length ∧ x.2.1.length = table.length ∧
      x.2.2.1.length = next.length ∧ x.1.val.drop (x.2.2.2.val * width.val) =
        lanes.val.drop (x.2.2.2.val * width.val) ∧
      lb (x.1.val.take (x.2.2.2.val * width.val)) = mixed h rounds.val (lb lanes.val) x.2.2.2.val)
  · rintro ⟨L, T, X, j⟩ ⟨hj, hL, hT', hX, hdrop, hmix⟩
    simp only at hj hL hT' hX hdrop hmix ⊢
    unfold scrypt.scrypt_loop.body
    split
    case isTrue hlt =>
      have hlt' : j.val < p.val := hlt
      have hjw : (j.val + 1) * width.val ≤ p.val * width.val := Nat.mul_le_mul_right _ hlt'
      have hLl : L.val.length = p.val * width.val := by
        have : L.val.length = L.length := rfl; omega
      step as ⟨i1, hi1⟩
      have hj1 : j.val + 1 ≤ Usize.max := by
        have : p.val ≤ p.val * width.val := Nat.le_mul_of_pos_right _ hw1
        omega
      step as ⟨i2, hi2⟩
      have hm2 : i2.val * width.val ≤ Usize.max := by rw [hi2]; omega
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = j.val * width.val + width.val := by rw [hi3, hi2, Nat.succ_mul]
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := i1, «end» := i3 } L (by simp only [UScalar.le_equiv]; omega)
        (by simp only [Slice.length]; rw [hLl]; rw [Nat.succ_mul] at hjw; omega)
        as ⟨sl, back, hsl1, hsl2, hback⟩
      have hsll : sl.length = 2 * h := by rw [hsl2, hi3v, hi1]; omega
      have hslv : sl.val = List.slice (width.val * j.val) (width.val * (j.val + 1)) lanes.val := by
        rw [hsl1, hi1, hi3v, List.slice, List.slice, Nat.mul_comm width.val j.val,
          show width.val * (j.val + 1) = j.val * width.val + width.val by ring, hdrop]
      step with ro_mix_spec sl T X rounds h k hh hk hN hsll (by rw [hT', hT, hw])
        (by omega) as ⟨s1, T1, X1, hs1, hs1l, hT1, hX1⟩
      have hs1l' : s1.val.length = width.val := by have : s1.val.length = s1.length := rfl; omega
      have hjw' : j.val * width.val + width.val ≤ p.val * width.val := by
        rw [Nat.succ_mul] at hjw; exact hjw
      have hbv : (back s1).val = L.val.setSlice! (j.val * width.val) s1.val := by
        rw [hback, Slice.setSlice!_val, hi1]
      refine ⟨by omega, ?_, by rw [hT1, hT'], by omega, ?_, ?_, by omega⟩
      · simp only [Slice.length, hbv, List.length_setSlice!]; exact hL
      · have dd : ∀ (l : List Blk) (a b : Nat), l.drop (a + b) = (l.drop a).drop b := by
          intros; simp [List.drop_drop]
        rw [hbv, show i2.val * width.val = j.val * width.val + s1.val.length by rw [hi2, hs1l']; ring,
          drop_setSlice _ _ _ (by omega), dd, dd lanes.val, hdrop]
      · rw [hbv, show i2.val * width.val = j.val * width.val + s1.val.length by rw [hi2, hs1l']; ring,
          Common.setSlice_take _ _ _ (by omega), lb_append, hmix, hs1, hslv, ← lb_slice, hi2, mixed,
          mixed, List.range_succ, List.map_append, List.map_singleton, concat_snoc]
        congr 3 <;> rw [hw] <;> ring
    case isFalse hge =>
      rw [WP.spec_ok]
      have hjp : j.val = p.val := by have : ¬ j.val < p.val := hge; omega
      refine ⟨hL, hT', hX, ?_⟩
      show lb L.val = _
      rw [← hjp, ← hmix, List.take_of_length_le]
      have : L.val.length = L.length := rfl
      rw [this, hL, hl, hjp]
  · exact ⟨by simp, rfl, rfl, rfl, rfl, by simp [mixed, lb, lw, cw, Scrypt.concat]; rfl⟩

/-- An all-zero block. -/
abbrev zeroBlk : Blk := Std.Array.repeat 4#usize (Std.Array.repeat 4#usize 0#u32)

open sha2_hmac in
/-- `scrypt` is `scrypt (P, S, N, r, p, dkLen)` of RFC 7914 section 6 with `N = 2^log_n` and
`dkLen` the output's length, and leaves the scratch all zeros. It refuses a cost outside
`scratch_blocks`'s range, a scratch of another length, and a key longer than
`(2^32 - 1) * 32` octets, with the scratch and output untouched. The salt is shorter than `2^62`
octets, so that HMAC's message fits SHA-256's length field. -/
theorem scrypt_spec (password salt : Slice Std.U8) (hS : salt.length < 2 ^ 62)
    (cost : scrypt.ScryptCost) (scratch : Slice Blk) (output : Slice Std.U8) :
    scrypt.scrypt password salt cost scratch output ⦃ r scratch' output' =>
      (r = .Ok () ∧ scratch'.val = List.replicate scratch.length zeroBlk ∧
        output'.length = output.length ∧
        Scrypt.scrypt (bytes (password.val.map w8)) (bytes (salt.val.map w8)) (2 ^ cost.log_n.val)
          cost.r.val cost.p.val output.length = some (bytes (output'.val.map w8))) ∨
      ((r = .Err .Cost ∨ r = .Err .ScratchLength ∨ r = .Err .OutputTooLong) ∧
        scratch' = scratch ∧ output' = output) ⦄ := by
  have law := Sha2Hmac.C256.lawful256
  unfold scrypt.scrypt
  step with scratch_blocks_spec cost as ⟨r, hr⟩
  rcases hr with hr | ⟨v, hv, hgood⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  subst hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  split
  case isTrue hne =>
    rw [WP.spec_ok]
    exact Or.inr ⟨Or.inr (Or.inl rfl), rfl, rfl⟩
  case isFalse heq =>
  have hsv : scratch.length = v.val := by
    have : ¬ (scratch.len != v) = true := heq
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    rw [← Slice.len_val, this]
  obtain ⟨hl1, hlb, hr1, hp1, hacc, hvv, hv64⟩ := hgood
  step with Pbkdf2.Pbkdf2P.length_accepted_spec law as ⟨b, hb⟩
  split
  case isFalse hbf =>
    rw [WP.spec_ok]
    exact Or.inr ⟨Or.inr (Or.inr rfl), rfl, rfl⟩
  case isTrue hbt =>
  have hLo : output.length ≤ (2 ^ 32 - 1) * 32 := by
    rw [hbt] at hb; simp only [Slice.len_val] at hb; exact of_decide_eq_true hb.symm
  have hN1 : 1 ≤ 2 ^ cost.log_n.val := Nat.one_le_two_pow
  have hw : 2 * cost.r.val ≤ v.val := by
    rw [hvv]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hvmax : v.val ≤ Usize.max := by omega
  step as ⟨width, hwidth⟩
  step as ⟨rounds, hrounds⟩
  have hNv : rounds.val = 2 ^ cost.log_n.val := by
    rw [hrounds, Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    simp only [Usize.size, Usize.numBits]
    exact Nat.pow_lt_pow_right (by omega) hlb
  step with HmacP.new_spec law password as ⟨prf, hprf⟩
  have hpw : cost.p.val * width.val ≤ v.val := by
    rw [hvv, hwidth]; exact Nat.mul_le_mul_right _ (by omega)
  step as ⟨i2, hi2⟩
  step as ⟨lanes, rest, bk, hla, hre, hlav, hrev, hbk⟩
  have hNw : rounds.val * width.val ≤ v.val := by
    rw [hvv, hwidth, hNv]; exact Nat.mul_le_mul_right _ (by omega)
  step as ⟨i3, hi3⟩
  have hrest : i3.val ≤ rest.length := by
    rw [hre, hi3, hi2, hsv, hvv, hNv, hwidth]
    have : (2 ^ cost.log_n.val + 1 + cost.p.val) * (2 * cost.r.val) =
      cost.p.val * (2 * cost.r.val) + 2 ^ cost.log_n.val * (2 * cost.r.val) + 2 * cost.r.val := by ring
    omega
  step as ⟨table, next, bk1, hta, hne, htav, hnev, hbk1⟩
  have hlanes : 2 * lanes.length ≤ 2 ^ 32 - 1 := by
    rw [hla, hi2, hwidth]; omega
  step with expand_spec password.val prf hprf salt hS lanes hlanes as ⟨lanes1, hl1len, hcw⟩
  have hnext : next.length = width.val := by
    rw [hne, hre, hi3, hi2, hsv, hvv, hNv, hwidth]
    have : (2 ^ cost.log_n.val + 1 + cost.p.val) * (2 * cost.r.val) =
      cost.p.val * (2 * cost.r.val) + 2 ^ cost.log_n.val * (2 * cost.r.val) + 2 * cost.r.val := by ring
    omega
  step with scrypt_loop_spec cost.p width rounds lanes1 table next cost.r.val cost.log_n.val hr1 hl1
    hNv hwidth (by rw [hl1len, hla, hi2]) (by rw [hta, hi3]) hnext
    as ⟨lanes2, table1, next1, hA, hB, hC, hD⟩
  step with k_clone256 password.val [] prf hprf as ⟨sd, hsd⟩
  have hab : ([] : List Std.U8).length + 64 * lanes2.length < 2 ^ 63 := by
    rw [hA, hl1len, hla, hi2, hwidth]; simp; omega
  step with absorb_spec password.val [] sd hsd lanes2 hab as ⟨sd1, M, hM, hMl, hMac⟩
  have hl4 : lanes.length = cost.p.val * (2 * cost.r.val) := by rw [hla, hi2, hwidth]
  have hMlen : M.length < 2 ^ 62 := by rw [hMl, hA, hl1len, hl4]; omega
  step with Pbkdf2.Pbkdf2P.derive_spec law password.val M prf sd1 hprf (by simpa using hMac) hMlen 1#u32
    output hLo as ⟨out, ho1, ho2⟩
  simp only [scrypt.wipe.wipe_blocks, scrypt.wipe.wipe_frames, bind_ok, WP.spec_ok]
  left
  have hrest1 := hbk1 table1 next1 (by rw [hB, hta]) (by rw [hC, hne])
  have hscr := hbk lanes2 (bk1 (table1, next1)) (by rw [hA, hl1len, hla])
    (by rw [hrest1.2, hre])
  refine ⟨rfl, by rw [Slice.from_val, hscr.2], ho1, ?_⟩
  have e128 : cost.p.val * 128 * cost.r.val = cost.p.val * (2 * cost.r.val) * 64 := by ring
  have hL32 : Sha2.Spec.HashFunction.sha256.L = 32 := rfl
  have e1 : Pbkdf2.pbkdf2 Sha2.Spec.HashFunction.sha256 (bytes (password.val.map w8))
      (bytes (salt.val.map w8)) 1 (cost.p.val * 128 * cost.r.val) = some (lb lanes1.val) := by
    have hle : ¬ (cost.p.val * 128 * cost.r.val > (2 ^ 32 - 1) * Sha2.Spec.HashFunction.sha256.L) := by
      rw [hL32, e128]; omega
    rw [Pbkdf2.Pbkdf2P.pbkdf2_eq _ _ _ law.hLB law.hHL, Pbkdf2.Pbkdf2P.ite_f hle]
    have hd : (cost.p.val * 128 * cost.r.val + Sha2.Spec.HashFunction.sha256.L - 1) /
        Sha2.Spec.HashFunction.sha256.L = 2 * lanes.length := by
      rw [hL32, hl4, e128]; omega
    have hbl := Pbkdf2.Pbkdf2P.bL_len Sha2.Spec.HashFunction.sha256 (password.val.map w8)
      (salt.val.map w8) law.hHL 1 (2 * lanes.length)
    have hcov : (Pbkdf2.Pbkdf2P.bL Sha2.Spec.HashFunction.sha256 (password.val.map w8) (salt.val.map w8) 1
        (2 * lanes.length)).length ≤ cost.p.val * 128 * cost.r.val := by
      rw [hbl, hL32, hl4, e128]; omega
    rw [hd, List.take_of_length_le hcov, lb, hcw]
  have e2 : mixed cost.r.val (2 ^ cost.log_n.val) (lb lanes1.val) cost.p.val = lb lanes2.val := by
    rw [← hNv]; exact hD.symm
  unfold Scrypt.scrypt
  rw [e1]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold mixed at e2
  rw [e2, lb, ← hM]
  exact ho2

end Scrypt.ScryptP
