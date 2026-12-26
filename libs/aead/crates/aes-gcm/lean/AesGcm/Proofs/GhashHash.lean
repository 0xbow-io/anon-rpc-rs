import AesGcm.Proofs.Gf128Reduce

/-!
# GHASH against SP 800-38D sections 6.4 and 7.1

On a key of the portable form, `Key.mul` (`src/ghash/mod.rs`) returns `int(X • H)`
(`key_mul_spec`), `Ghash::block` runs one step of Algorithm 2, `Ghash::padded` absorbs a string
padded with zeros to whole blocks, and `Key::hash` returns section 7.1 step 5's
`S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64)` (`hash_spec`).

The carry-less product of the soft backend (`src/ghash/soft.rs`) is proved separately; here it is
the hypothesis `ClmulSpec`, the interface that proof provides.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GhashHash

open Aead.Spec Aead.Spec.Gcm AesGcm.Clmul AesGcm.Gf128

/-! ## Octets and blocks -/

/-- An extracted octet as a Lean `UInt8`. -/
def toU8 (x : Std.U8) : UInt8 := ⟨x.bv⟩

/-- An extracted 16-octet array as a block. -/
def blk (a : Array Std.U8 16#usize) : Block := ⟨(a.val.map toU8).toArray, by simp⟩

theorem blk_getElem (a : Array Std.U8 16#usize) (k : Nat) (hk : k < 16) :
    (blk a)[k] = toU8 (a.val[k]'(by simp; omega)) := by
  simp [blk]

theorem fromBEBytes_toNat (a : Array Std.U8 16#usize) (h : 8 * (a.val.map U8.bv).length = 128) :
    ((BitVec.fromBEBytes (a.val.map U8.bv)).cast h).toNat = int (blk a) := by
  have hl : a.val.length = 16 := by simp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [BitVec.toNat_cast, ← BitVec.getElem!_eq_testBit_toNat, BitVec.fromBEBytes,
    BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
  by_cases hj : j < 128
  · rw [testBit_eq_digit, show j / 8 = 15 - (15 - j / 8) by omega,
      int_digit _ (15 - j / 8) (by omega), blk_getElem _ _ (by omega)]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, hl, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.getD_some,
      show 16 - 1 - (15 - (15 - j / 8)) = 15 - j / 8 by omega]
    rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (int_lt _)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp

/-- `u128::from_be_bytes` is `int`. -/
theorem from_be_bytes_val (a : Array Std.U8 16#usize) :
    (core.num.U128.from_be_bytes a).val = int (blk a) := by
  exact fromBEBytes_toNat a (by simp)

/-- `u128::to_be_bytes` is `[x]_128`. -/
theorem blk_to_be_bytes (y : Std.U128) : blk (core.num.U128.to_be_bytes y) = ofInt y.val := by
  apply Vector.ext
  intro k hk
  rw [blk_getElem _ k hk]
  apply UInt8.toNat_inj.mp
  rw [ofInt_getElem _ k hk]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_digit]
  simp only [core.num.U128.to_be_bytes, Array.from_val, List.getElem_map, BitVec.toBEBytes]
  show ((y.bv.toLEBytes.reverse[k]'_)).toNat.testBit i = _
  rw [List.getElem_reverse]
  by_cases hi : i < 8
  · have := BitVec.toLEBytes_getElem!_testBit y.bv (y.bv.toLEBytes.length - 1 - k) i hi
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)] at this
    simp only [Option.getD_some] at this
    simp only [Byte.testBit] at this
    rw [this, BitVec.getElem!_eq_testBit_toNat]
    simp only [BitVec.toLEBytes_length, hi, decide_true, Bool.true_and]
    rw [show (128 + 7) / 8 - 1 - k = 15 - k by omega]
    rfl
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-! ## The portable key and `Key::mul` -/

/-- The interface of the soft backend's carry-less product (`src/ghash/soft.rs`): for the key
`soft::Key::new(h)` builds, `clmul(x, key)` returns `(high, low)` with
`high · 2^128 + low = clmul 128 x h`. -/
def ClmulSpec : Prop :=
  ∀ h : Std.U128, ghash.soft.Key.new h ⦃ key =>
    ∀ x : Std.U128, ghash.soft.clmul x key ⦃ r =>
      r.1.val * 2 ^ 128 + r.2.val = clmul 128 x.val h.val ⦄ ⦄

theorem eq_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) :
    ∃ r, m = ok r ∧ p r := by
  cases m with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- `soft::Key::new` always returns. -/
theorem soft_key_new_total (h : Std.U128) : ghash.soft.Key.new h ⦃ _ => True ⦄ := by
  unfold ghash.soft.Key.new ghash.soft.halves core.num.U64.reverse_bits
  step*

/-- `ClmulSpec` from the interface stated on the value `soft::Key::new(h)` returns. -/
theorem clmulSpec_of_eq
    (hc : ∀ (x h : Std.U128) (key : ghash.soft.Key), ghash.soft.Key.new h = ok key →
      ghash.soft.clmul x key ⦃ r => r.1.val * 2 ^ 128 + r.2.val = clmul 128 x.val h.val ⦄) :
    ClmulSpec := by
  intro h
  obtain ⟨key, heq, -⟩ := eq_ok_of_spec (soft_key_new_total h)
  rw [heq, WP.spec_ok]
  exact fun x => hc x h key heq

/-- A key of the portable form whose carry-less products are by the hash subkey `H`. -/
def PortableKey (k : ghash.Key) (H : Block) : Prop :=
  ∃ key, k = ghash.Form.Portable key ∧
    ∀ x : Std.U128, ghash.soft.clmul x key ⦃ r =>
      r.1.val * 2 ^ 128 + r.2.val = clmul 128 x.val (int H) ⦄

/-- `Key::new(h, Portable)` keys GHASH with the subkey `H = h`. -/
theorem key_new_spec (hc : ClmulSpec) (hb : Array Std.U8 16#usize) :
    ghash.Key.new hb ghash.Backend.Portable ⦃ k => PortableKey k (blk hb) ⦄ := by
  unfold ghash.Key.new
  step as ⟨h1, hh1⟩
  have hv : h1.val = int (blk hb) := by
    rw [← fromBEBytes_toNat hb (by simp), ← hh1]; rfl
  step with hc h1 as ⟨key, hkey⟩
  exact ⟨key, rfl, fun x => by rw [← hv]; exact hkey x⟩

/-- SP 800-38D section 6.3: on a portable key for `H`, `Key::mul(x)` returns `int(X • H)` for
`x = int(X)`. -/
theorem key_mul_spec (k : ghash.Key) (H : Block) (hk : PortableKey k H) (x : Std.U128) (X : Block)
    (hx : x.val = int X) :
    ghash.Key.mul k x ⦃ r => r.val = int (mul X H) ⦄ := by
  obtain ⟨key, rfl, hkey⟩ := hk
  unfold ghash.Key.mul
  simp only
  step with hkey x as ⟨high, low, hp⟩
  step with reduce_mul X H high low (by rw [hp, hx]) as ⟨r, hr⟩
  exact hr

/-! ## The running hash -/

/-- Algorithm 2's step `Y_i = (Y_{i-1} ⊕ X_i) • H`. -/
def gstep (H Y Xi : Block) : Block := mul (Vector.zipWith (· ^^^ ·) Y Xi) H

theorem ghashBlocks_eq (H : Block) (Xs : List Block) :
    ghashBlocks H Xs = Xs.foldl (gstep H) (ofInt 0) := rfl

/-- `Ghash::new(key)`: `Y_0 = 0^128`. -/
theorem new_spec (k : ghash.Key) :
    ghash.Ghash.new k ⦃ g => g.key = k ∧ g.y.val = int (ofInt 0) ⦄ := by
  unfold ghash.Ghash.new
  simp [int_ofInt_zero]

/-- `Ghash::block(X_i)`: Algorithm 2's step on a portable key for `H`. -/
theorem block_spec (g : ghash.Ghash) (H Y : Block) (hk : PortableKey g.key H)
    (hy : g.y.val = int Y) (b : Array Std.U8 16#usize) :
    ghash.Ghash.block g b ⦃ g' => g'.key = g.key ∧ g'.y.val = int (gstep H Y (blk b)) ⦄ := by
  unfold ghash.Ghash.block
  step as ⟨i, hi⟩
  have hiv : i.val = int (blk b) := by
    rw [← fromBEBytes_toNat b (by simp), ← hi]; rfl
  step as ⟨i1, hi1⟩
  have hx : i1.val = int (Vector.zipWith (· ^^^ ·) Y (blk b)) := by
    rw [hi1, UScalar.val_xor, hy, hiv, int_xor]
  step with key_mul_spec g.key H hk i1 _ hx as ⟨i2, hi2⟩
  exact hi2

/-- `Ghash::finish()`: `[Y]_128`. -/
theorem finish_spec (g : ghash.Ghash) :
    ghash.Ghash.finish g ⦃ out => blk out = ofInt g.y.val ⦄ := by
  unfold ghash.Ghash.finish
  simp [blk_to_be_bytes]

/-! ## Absorbing a padded string -/

/-- Extracted octets as `UInt8`s. -/
def u8s (l : List Std.U8) : List UInt8 := l.map toU8

/-- Block `i` of `l` padded with zeros: octets `16i` to `16i + 15`. -/
def chunk (l : List UInt8) (i : Nat) : Block := Vector.ofFn fun j => l.getD (16 * i + j.val) 0

/-- `l` padded with zeros to whole blocks, as blocks. -/
def padBlocks (l : List UInt8) : List Block := (List.range ((l.length + 15) / 16)).map (chunk l)

theorem blk_eq_chunk (a : Array Std.U8 16#usize) (L : List UInt8) (i : Nat)
    (h : ∀ j (hj : j < 16), toU8 (a.val[j]'(by simp; omega)) = L.getD (16 * i + j) 0) :
    blk a = chunk L i := by
  apply Vector.ext
  intro j hj
  rw [blk_getElem _ _ hj, h j hj]
  simp [chunk]

theorem getD_u8s (l : List Std.U8) (k : Nat) (hk : k < l.length) :
    (u8s l).getD k 0 = toU8 (l[k]) := by
  simp [u8s, List.getD_eq_getElem?_getD, hk]

theorem getD_u8s_ge (l : List Std.U8) (k : Nat) (hk : l.length ≤ k) : (u8s l).getD k 0 = 0 := by
  simp [u8s, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ k from hk)]

/-- What `padded`'s first loop keeps: the key, an aligned offset, and `Y` after the blocks before
the offset. -/
def Absorbed (k0 : ghash.Key) (H Y0 : Block) (l : List Std.U8)
    (p : ghash.Key × Std.U128 × Std.Usize) : Prop :=
  p.1 = k0 ∧ p.2.2.val % 16 = 0 ∧ p.2.2.val ≤ l.length ∧
    p.2.1.val = int (((List.range (p.2.2.val / 16)).map (chunk (u8s l))).foldl (gstep H) Y0)

theorem padded_loop0_spec (k0 : ghash.Key) (H Y0 : Block) (hk : PortableKey k0 H)
    (data : Slice Std.U8) (len : Std.Usize) (hlen : len.val = data.length)
    (y : Std.U128) (off : Std.Usize) (h : Absorbed k0 H Y0 data.val (k0, y, off)) :
    ghash.Ghash.padded_loop0 k0 y data len off ⦃ p =>
      Absorbed k0 H Y0 data.val p ∧ data.length - p.2.2.val < 16 ⦄ := by
  unfold ghash.Ghash.padded_loop0
  apply loop.spec_decr_nat
    (fun (p : ghash.Key × Std.U128 × Std.Usize) => data.length - p.2.2.val)
    (fun p => Absorbed k0 H Y0 data.val p)
  · rintro ⟨k, yy, o⟩ ⟨hk0, hal, hle, hy⟩
    simp only at hk0 hal hle hy ⊢
    subst k
    unfold ghash.Ghash.padded_loop0.body
    have hdl : data.val.length = data.length := rfl
    step as ⟨i1, hi1⟩
    split
    · rename_i hge
      have hat : o.val + 16 ≤ data.length := by scalar_tac
      step as ⟨s, back, hs, hback⟩
      step as ⟨i2, hi2⟩
      step as ⟨s1, hs1, hs1l⟩
      step as ⟨s2, hs2⟩
      have hb : (back s2).val = data.val.slice o.val (o.val + 16) := by
        have hl16 : s2.val.length = 16 := by
          rw [hs2]; have := hs1l; simp only [Slice.length] at this; omega
        rw [hback, Array.from_slice_val _ _ (by rw [hl16]; rfl)]
        rw [hs2, hs1, hi2]
      have hchunk : blk (back s2) = chunk (u8s data.val) (o.val / 16) := by
        apply blk_eq_chunk
        intro j hj
        rw [show 16 * (o.val / 16) + j = o.val + j by omega, getD_u8s _ _ (by omega)]
        simp only [hb, List.slice, List.getElem_take, List.getElem_drop]
      step with block_spec { key := k0, y := yy } H _ hk hy (back s2) as ⟨g, hgk, hgy⟩
      refine ⟨⟨hgk, by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
      rw [hgy, hi2, show (o.val + 16) / 16 = o.val / 16 + 1 by omega, List.range_succ,
        List.map_append, List.foldl_append, hchunk]
      rfl
    · rename_i hlt
      simp only [WP.spec_ok]
      exact ⟨⟨rfl, hal, hle, hy⟩, by scalar_tac⟩
  · exact h

theorem padded_loop1_spec (data : Slice Std.U8) (len : Std.Usize) (hlen : len.val = data.length)
    (o : Std.Usize) (ho : o.val ≤ len.val) (hlt : len.val - o.val < 16)
    (block : Array Std.U8 16#usize) (i : Std.Usize) (hi : i.val ≤ len.val - o.val)
    (hb : block.val = (data.val.drop o.val).take i.val ++ List.replicate (16 - i.val) 0#u8) :
    ghash.Ghash.padded_loop1 data len o block i ⦃ b =>
      b.val = data.val.drop o.val ++ List.replicate (16 - (len.val - o.val)) 0#u8 ⦄ := by
  unfold ghash.Ghash.padded_loop1
  have hdl : data.val.length = data.length := rfl
  apply loop.spec_decr_nat (fun (p : Array Std.U8 16#usize × Std.Usize) => len.val - o.val - p.2.val)
    (fun p => p.2.val ≤ len.val - o.val ∧
      p.1.val = (data.val.drop o.val).take p.2.val ++ List.replicate (16 - p.2.val) 0#u8)
  · rintro ⟨b, j⟩ ⟨hj, hbj⟩
    simp only at hj hbj ⊢
    unfold ghash.Ghash.padded_loop1.body
    step as ⟨i1, hi1⟩
    split
    · rename_i hlt'
      have hlt2 : i1.val < len.val := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ha, Array.set_val_eq, hbj, hj1, List.set_append_right _ _ (by simp)]
      have hlen' : (List.take j.val (data.val.drop o.val)).length = j.val := by
        rw [List.length_take, List.length_drop]; omega
      rw [hlen', Nat.sub_self, show 16 - j.val = (16 - (j.val + 1)) + 1 by omega,
        List.replicate_succ, List.set_cons_zero, hx, show 16 - (j.val + 1) = 15 - j.val by omega,
        List.take_add_one, List.getElem?_drop,
        List.getElem?_eq_getElem (show o.val + j.val < data.val.length by omega)]
      simp only [Option.toList, List.append_assoc, List.cons_append, List.nil_append]
      simp [hi1]
    · rename_i hge
      have hj' : j.val = len.val - o.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hbj, hj', List.take_of_length_le (by simp; omega)]
  · exact ⟨hi, hb⟩

/-- `Ghash::padded(data)` on a portable key for `H`: Algorithm 2's steps over `data` padded with
zeros to whole blocks, section 7.1 step 5's `A || 0^v` or `C || 0^u`. -/
theorem padded_spec (g : ghash.Ghash) (H Y : Block) (hk : PortableKey g.key H)
    (hy : g.y.val = int Y) (data : Slice Std.U8) :
    ghash.Ghash.padded g data ⦃ g' => g'.key = g.key ∧
      g'.y.val = int ((padBlocks (u8s data.val)).foldl (gstep H) Y) ⦄ := by
  obtain ⟨key, hkey, _⟩ := id hk
  rw [hkey] at hk
  have hdl : data.val.length = data.length := rfl
  unfold ghash.Ghash.padded
  rw [hkey]
  step with padded_loop0_spec (ghash.Form.Portable key) H Y hk data data.len (by simp) g.y 0#usize
    ⟨rfl, by simp, by simp, by simpa using hy⟩ as ⟨k1, y1, o1, hA, hlt⟩
  obtain ⟨hk1, hal, hle, hy1⟩ := hA
  simp only at hk1 hal hle hy1 hlt
  subst hk1
  have hnb : ∀ m, (data.length + 15) / 16 = m → padBlocks (u8s data.val) =
      (List.range m).map (chunk (u8s data.val)) := by
    intro m hm
    simp only [padBlocks, u8s, List.length_map, hdl, hm]
  split
  · rename_i hol
    have hol' : o1.val < data.length := by scalar_tac
    step with padded_loop1_spec data data.len (by simp) o1 (by simp; omega) (by simp; omega)
      (Array.repeat 16#usize 0#u8) 0#usize (by simp) (by simp [Array.repeat_val]) as ⟨b, hb⟩
    have hchunk : blk b = chunk (u8s data.val) (o1.val / 16) := by
      apply blk_eq_chunk
      intro j hj
      rw [show 16 * (o1.val / 16) + j = o1.val + j by omega]
      have hbl : b.val.length = 16 := by simp
      simp only [hb, Slice.len_val] at hbl ⊢
      by_cases hjl : o1.val + j < data.length
      · rw [getD_u8s _ _ (by omega), List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_drop]
      · rw [getD_u8s_ge _ _ (by omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_replicate]
        rfl
    step with block_spec { key := ghash.Form.Portable key, y := y1 } H _ hk hy1 b as
      ⟨g', hgk, hgy⟩
    refine ⟨hgk, ?_⟩
    rw [hgy, hnb (o1.val / 16 + 1) (by omega), List.range_succ, List.map_append, List.foldl_append,
      hchunk]
    rfl
  · rename_i hge
    have heq : o1.val = data.length := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨by trivial, ?_⟩
    rw [hy1, hnb (o1.val / 16) (by omega)]

/-- `Key::hash(aad, ciphertext, lengths)` on a portable key for `H`: Algorithm 2 over `A` and `C`
each padded with zeros to whole blocks, then the block `lengths`. -/
theorem hash_blocks_spec (k : ghash.Key) (H : Block) (hk : PortableKey k H)
    (aad ct : Slice Std.U8) (lengths : Array Std.U8 16#usize) :
    ghash.Key.hash k aad ct lengths ⦃ out =>
      blk out = ghashBlocks H (padBlocks (u8s aad.val) ++ padBlocks (u8s ct.val) ++ [blk lengths]) ⦄ := by
  obtain ⟨key, hkey, _⟩ := id hk
  subst hkey
  unfold ghash.Key.hash
  simp only
  step with new_spec (ghash.Form.Portable key) as ⟨g0, hg0k, hg0y⟩
  step with padded_spec g0 H (ofInt 0) (by rw [hg0k]; exact hk) hg0y aad as ⟨g1, hg1k, hg1y⟩
  step with padded_spec g1 H _ (by rw [hg1k, hg0k]; exact hk) hg1y ct as ⟨g2, hg2k, hg2y⟩
  step with block_spec g2 H _ (by rw [hg2k, hg1k, hg0k]; exact hk) hg2y lengths as
    ⟨g3, hg3k, hg3y⟩
  step with finish_spec g3 as ⟨out, hout⟩
  rw [hout, hg3y, ofInt_int, ghashBlocks_eq, List.foldl_append, List.foldl_append]
  rfl

/-! ## Section 7.1 step 5's `S` -/

/-- The whole blocks of `l`, as `blocksOf` cuts them. -/
def lblocks (l : List UInt8) : List Block := (List.range (l.length / 16)).map (chunk l)

theorem get!_eq_getD (X : ByteArray) (k : Nat) : X.get! k = X.data.toList.getD k 0 := by
  obtain ⟨bs⟩ := X
  simp only [ByteArray.get!, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [getElem!_def]
  cases bs[k]? <;> rfl

theorem blocksOf_eq (X : ByteArray) : blocksOf X = lblocks X.data.toList := by
  unfold blocksOf lblocks
  have hs : X.data.toList.length = X.size := Array.length_toList
  rw [hs]
  apply List.map_congr_left
  intro i _
  apply Vector.ext
  intro j hj
  simp [chunk, get!_eq_getD]

theorem chunk_append_left (l1 l2 : List UInt8) (i : Nat) (hi : 16 * i + 16 ≤ l1.length) :
    chunk (l1 ++ l2) i = chunk l1 i := by
  apply Vector.ext
  intro j hj
  simp only [chunk, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

theorem chunk_append_right (l1 l2 : List UInt8) (i : Nat) (h : l1.length % 16 = 0) :
    chunk (l1 ++ l2) (l1.length / 16 + i) = chunk l2 i := by
  apply Vector.ext
  intro j hj
  simp only [chunk, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show 16 * (l1.length / 16 + i) + j - l1.length =
    16 * i + j by omega]

theorem lblocks_append (l1 l2 : List UInt8) (h : l1.length % 16 = 0) :
    lblocks (l1 ++ l2) = lblocks l1 ++ lblocks l2 := by
  unfold lblocks
  rw [List.length_append, show (l1.length + l2.length) / 16 = l1.length / 16 + l2.length / 16 by
    omega, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    exact chunk_append_left l1 l2 i (by omega)
  · apply List.map_congr_left
    intro i _
    exact chunk_append_right l1 l2 i h

theorem lblocks_pad (l : List UInt8) :
    lblocks (l ++ List.replicate (16 * ((l.length + 15) / 16) - l.length) 0) = padBlocks l := by
  unfold lblocks padBlocks
  rw [List.length_append, List.length_replicate,
    show (l.length + (16 * ((l.length + 15) / 16) - l.length)) / 16 = (l.length + 15) / 16 by
      omega]
  apply List.map_congr_left
  intro i _
  apply Vector.ext
  intro j hj
  simp only [chunk, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  by_cases hk : 16 * i + j < l.length
  · rw [List.getElem?_append_left hk]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show l.length ≤ 16 * i + j by omega),
      List.getElem?_replicate]
    split <;> rfl

theorem lblocks_block (L : Block) : lblocks L.toList = [chunk L.toList 0] := by
  simp [lblocks]

theorem chunk_toList (L : Block) : chunk L.toList 0 = L := by
  apply Vector.ext
  intro j hj
  simp [chunk, List.getD_eq_getElem?_getD]

/-- Section 7.1 step 5: `S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64)` is
Algorithm 2 over `A` and `C` each padded with zeros to whole blocks, then the length block. -/
theorem S_eq (H : Block) (A C : ByteArray) (L : Block)
    (hL : (numToBeBytes (8 * A.size) 8 ++ numToBeBytes (8 * C.size) 8).data.toList = L.toList) :
    Aead.Spec.Gcm.S H A C =
      some (ghashBlocks H (padBlocks A.data.toList ++ padBlocks C.data.toList ++ [L])) := by
  have hv : ∀ n : Nat, (128 * ((8 * n + 127) / 128) - 8 * n) / 8 = 16 * ((n + 15) / 16) - n := by
    intro n; omega
  have hA : A.data.toList.length = A.size := Array.length_toList
  have hC : C.data.toList.length = C.size := Array.length_toList
  have hn : ∀ n len, (numToBeBytes n len).size = len := by
    intro n len; simp [numToBeBytes, ByteArray.size]
  have hz : ∀ n, (zeros n).size = n := by
    intro n; show (Array.replicate n (0 : UInt8)).size = n; simp
  rw [ByteArray.data_append, Array.toList_append] at hL
  unfold Aead.Spec.Gcm.S ghash
  simp only [hv]
  split
  · rename_i h
    exfalso
    simp only [ByteArray.size_append, hn, hz] at h
    omega
  · congr 2
    rw [blocksOf_eq]
    simp only [ByteArray.data_append, Array.toList_append, zeros, Array.toList_replicate,
      List.append_assoc]
    rw [hL, ← List.append_assoc A.data.toList,
      lblocks_append (A.data.toList ++ List.replicate _ 0) _ (by
        simp only [List.length_append, List.length_replicate, hA]; omega),
      ← List.append_assoc C.data.toList,
      lblocks_append (C.data.toList ++ List.replicate _ 0) L.toList (by
        simp only [List.length_append, List.length_replicate, hC]; omega),
      ← hA, lblocks_pad, ← hC, lblocks_pad, lblocks_block, chunk_toList]

/-- Extracted octets as the spec's `ByteArray`. -/
def bytesOf (l : List Std.U8) : ByteArray := ⟨(u8s l).toArray⟩

/-- SP 800-38D section 7.1 step 5 (and section 7.2 step 6): on a portable key for `H`, with
`lengths = [len(A)]_64 || [len(C)]_64` in bits, `Key::hash(A, C, lengths)` returns
`S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64)`. -/
theorem hash_spec (k : ghash.Key) (H : Block) (hk : PortableKey k H)
    (aad ct : Slice Std.U8) (lengths : Array Std.U8 16#usize)
    (hlen : u8s lengths.val =
      (numToBeBytes (8 * aad.length) 8 ++ numToBeBytes (8 * ct.length) 8).data.toList) :
    ghash.Key.hash k aad ct lengths ⦃ out =>
      Aead.Spec.Gcm.S H (bytesOf aad.val) (bytesOf ct.val) = some (blk out) ⦄ := by
  step with hash_blocks_spec k H hk aad ct lengths as ⟨out, hout⟩
  have hsz : ∀ l : List Std.U8, (bytesOf l).size = l.length := by
    intro l; show ((u8s l).toArray).size = l.length; simp [u8s]
  rw [S_eq H _ _ (blk lengths) (by rw [hsz, hsz]; exact hlen.symm.trans (by simp [blk, u8s])),
    hout]
  rfl

end AesGcm.GhashHash
