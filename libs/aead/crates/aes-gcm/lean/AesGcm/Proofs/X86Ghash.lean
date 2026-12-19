import AesGcm.Proofs.GhashPortable
import AesGcm.Proofs.X86Sse

/-!
# GHASH on x86_64

`PCLMULQDQ` returns the 127-bit carry-less product of two quadwords (`pclmul128_toNat`), so
`clmul_pclmul` (`src/ghash/clmul.rs`) returns the same 256-bit product as the soft backend
(`clmul_pclmul_spec`). The x86_64 extraction's hash loop runs on either form of the key: with a
key that multiplies by `H` (`KeyHolds`), `Key::hash` returns SP 800-38D section 7.1 step 5's `S`
(`hash_spec`). The soft product and the reduction are the host extraction's, whose proofs this
module uses.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.X86

open Aead.Spec Aead.Spec.Gcm ArmA64 X86_64 AesGcm.Clmul AesGcm.ClmulSoft
  AesGcm.Gf128 AesGcm.GhashHash

/-! ## `PCLMULQDQ` -/

/-- A column's term, as `clmul`'s column count has it. -/
def term (X Y : BitVec 64) (i j : Nat) : Nat :=
  (X.toNat.testBit j && decide (j ≤ i) && Y.toNat.testBit (i - j)).toNat

/-- Intel's loop of exclusive-ors returns the parity of the terms it covers. -/
theorem xorTerms_parity (X Y : BitVec 64) (i first count : Nat) (tmp : Bool)
    (h : first + count ≤ i + 1) :
    xorTerms X Y i first count tmp =
      (tmp ^^ decide ((∑ k ∈ Finset.range count, term X Y i (first + k)) % 2 = 1)) := by
  induction count with
  | zero => simp [xorTerms, forLoop]
  | succ n ih =>
    have e : xorTerms X Y i first (n + 1) tmp =
        (xorTerms X Y i first n tmp ^^ (X.getLsbD (first + n) && Y.getLsbD (i - (first + n)))) := by
      simp [xorTerms, forLoop, List.range_succ, List.foldl_append]
    rw [e, ih (by omega), Finset.sum_range_succ]
    have ht : term X Y i (first + n) =
        (X.getLsbD (first + n) && Y.getLsbD (i - (first + n))).toNat := by
      simp [term, show first + n ≤ i by omega, BitVec.testBit_toNat]
    rw [ht]
    generalize ∑ k ∈ Finset.range n, term X Y i (first + k) = m
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> cases tmp <;>
      cases X.getLsbD (first + n) <;> cases Y.getLsbD (i - (first + n)) <;>
      simp [Nat.add_mod, hm]

theorem cc_terms (X Y : BitVec 64) (i : Nat) :
    cc 64 X.toNat Y.toNat i = ∑ j ∈ Finset.range 64, term X Y i j := rfl

theorem term_high (X Y : BitVec 64) (i j : Nat) (h : j + 64 ≤ i) : term X Y i j = 0 := by
  have : Y.toNat.testBit (i - j) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le Y.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  simp [term, this]

theorem term_low (X Y : BitVec 64) (i j : Nat) (h : i < j) : term X Y i j = 0 := by
  simp [term, show ¬ j ≤ i by omega]

/-- Bit `i` of `PCLMUL128(X, Y)` is bit `i` of the carry-less product. -/
theorem pclmulBit_eq (X Y : BitVec 64) (i : Nat) :
    pclmulBit X Y i = (clmul 64 X.toNat Y.toNat).testBit i := by
  rw [testBit_clmul, cc_terms, pclmulBit]
  split
  · rename_i h
    rw [xorTerms_parity _ _ _ _ _ _ (by omega)]
    have hs : ∑ j ∈ Finset.range 64, term X Y i j = ∑ j ∈ Finset.range (i + 1), term X Y i j := by
      symm
      apply Finset.sum_subset (by intro j; simp; omega)
      intro j _ hj
      exact term_low X Y i j (by simpa using hj)
    rw [hs, Finset.sum_range_succ']
    have h0 : term X Y i 0 = (X.getLsbD 0 && Y.getLsbD i).toNat := by
      simp only [term, BitVec.testBit_toNat, Nat.zero_le, decide_true, Bool.and_true, Nat.sub_zero]
    rw [h0]
    have hc : ∑ k ∈ Finset.range i, term X Y i (1 + k) = ∑ k ∈ Finset.range i, term X Y i (k + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
    rw [hc]
    generalize ∑ k ∈ Finset.range i, term X Y i (k + 1) = m
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      cases X.getLsbD 0 && Y.getLsbD i <;> simp [Nat.add_mod, hm]
  · rename_i h
    split
    · rename_i h126
      rw [xorTerms_parity _ _ _ _ _ _ (by omega)]
      have hs : ∑ j ∈ Finset.range 64, term X Y i j =
          ∑ k ∈ Finset.range (127 - i), term X Y i (i - 63 + k) := by
        rw [show 64 = (i - 63) + (127 - i) by omega, Finset.sum_range_add,
          Finset.sum_eq_zero (s := Finset.range (i - 63)), zero_add]
        intro j hj
        rw [Finset.mem_range] at hj
        exact term_high X Y i j (by omega)
      rw [hs]
      simp
    · rw [Finset.sum_eq_zero]
      · simp
      · intro j hj
        rw [Finset.mem_range] at hj
        exact term_high X Y i j (by omega)

theorem clmul64_lt (a b : Nat) (hb : b < 2 ^ 64) : clmul 64 a b < 2 ^ 128 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_clmul, cc, Finset.sum_eq_zero]
  · simp
  · intro j hj
    rw [Finset.mem_range] at hj
    have : b.testBit (i - j) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this]

/-- `PCLMUL128(X, Y)` is the carry-less product of `X` and `Y`. -/
theorem pclmul128_toNat (X Y : BitVec 64) :
    (PCLMUL128 X Y).toNat = clmul 64 X.toNat Y.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · rw [BitVec.testBit_toNat, PCLMUL128_getLsbD _ _ _ hi, pclmulBit_eq]
  · have h : ∀ n : Nat, n < 2 ^ 128 → n.testBit i = false := fun n hn =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h _ (BitVec.isLt _), h _ (clmul64_lt _ _ Y.isLt)]

@[step] theorem set_epi64x_step (e1 e0 : Std.I64) :
    core.core_arch.x86.sse2._mm_set_epi64x e1 e0 ⦃ r =>
      elem r 1 64 = e1.bv ∧ elem r 0 64 = e0.bv ⦄ := by
  simp only [core.core_arch.x86.sse2._mm_set_epi64x, WP.spec_ok]
  exact ⟨set_epi64x_high _ _, set_epi64x_low _ _⟩

@[step] theorem clmulepi64_11 (a b : BitVec 128) :
    core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128 17#i32 a b ⦃ r =>
      r.toNat = clmul 64 (elem a 1 64).toNat (elem b 1 64).toNat ⦄ := by
  have h : X86_64._mm_clmulepi64_si128 17 a b = PCLMUL128 (elem a 1 64) (elem b 1 64) := rfl
  simp [core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128, h, pclmul128_toNat]

@[step] theorem clmulepi64_00 (a b : BitVec 128) :
    core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128 0#i32 a b ⦃ r =>
      r.toNat = clmul 64 (elem a 0 64).toNat (elem b 0 64).toNat ⦄ := by
  have h : X86_64._mm_clmulepi64_si128 0 a b = PCLMUL128 (elem a 0 64) (elem b 0 64) := rfl
  simp [core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128, h, pclmul128_toNat]

/-- The bits of a `u64` cast to `i64`. -/
theorem hcast_bv (x : Std.U64) : I64.bv (UScalar.hcast .I64 x) = U64.bv x :=
  BitVec.setWidth_eq x.bv

/-- `clmul::clmul_pclmul(x, h)` returns the high and low 128-bit halves of the 256-bit carry-less
product of `x` and `h`, as `soft::clmul` does (SP 800-38D section 6.3's product of 128-bit
polynomials, before reduction). -/
theorem clmul_pclmul_spec (x h : Std.U128) :
    x86.ghash.clmul.clmul_pclmul x h ⦃ r =>
      r.1.val = clmul 128 x.val h.val / 2 ^ 128 ∧
        r.2.val = clmul 128 x.val h.val % 2 ^ 128 ⦄ := by
  unfold x86.ghash.clmul.clmul_pclmul
  simp only [lift, bind_ok]
  step with halves_spec x as ⟨x1, x0, hx1, hx0⟩
  step with halves_spec h as ⟨h1, h0, hh1, hh0⟩
  step as ⟨xs, hxs1, hxs0⟩
  step as ⟨hs, hhs1, hhs0⟩
  step as ⟨xm, _, hxm⟩
  step as ⟨hm, _, hhm⟩
  step as ⟨p, hp⟩
  step as ⟨high, _, hhigh⟩
  step as ⟨q, hq⟩
  step as ⟨low, _, hlow⟩
  step as ⟨m, hm'⟩
  step as ⟨mm, _, hmm⟩
  rw [hxs1, hhs1, hcast_bv, hcast_bv] at hp
  rw [hxs0, hhs0, hcast_bv, hcast_bv] at hq
  rw [hxm, hhm, hcast_bv, hcast_bv] at hm'
  rw [hp] at hhigh
  rw [hq] at hlow
  rw [hm'] at hmm
  have hi : high.val = clmul 64 x1.val h1.val := hhigh
  have lo : low.val = clmul 64 x0.val h0.val := hlow
  have md : mm.val = clmul 64 (x1 ^^^ x0).val (h1 ^^^ h0).val := hmm
  obtain ⟨k1, k2⟩ := karatsuba x.val h.val
  rw [← hx1, ← hx0, ← hh1, ← hh0, ← UScalar.val_xor x1 x0, ← UScalar.val_xor h1 h0, ← hi, ← lo,
    ← md, ← UScalar.val_xor mm high, ← UScalar.val_xor _ low] at k1 k2
  step as ⟨i10, hi10⟩
  step as ⟨i12, hi12⟩
  rw [← Nat.shiftRight_eq_div_pow, UScalar.val_xor, UScalar.val_xor, hi10, hi12, u128_size]
  exact ⟨k1, k2⟩

/-! ## Either backend -/

/-- `k` multiplies by the hash subkey `H`: `Key::mul(x)` returns `int(X • H)` for `x = int(X)`
(SP 800-38D section 6.3). -/
def KeyHolds (k : x86.ghash.Key) (H : Block) : Prop :=
  ∀ (x : Std.U128) (X : Block), x.val = int X →
    x86.ghash.Key.mul k x ⦃ r => r.val = int (mul X H) ⦄

/-- `Key::new(h, backend)` keys GHASH with the subkey `H = h`. -/
theorem key_new_spec (hb : Std.Array Std.U8 16#usize) (b : x86.ghash.Backend)
    (hcpu : b = .Clmul → x86.cpuHasPclmulqdq = true) :
    x86.ghash.Key.new hb b ⦃ k => KeyHolds k (blk hb) ⦄ := by
  unfold x86.ghash.Key.new
  step as ⟨h1, hh1⟩
  have hv : h1.val = int (blk hb) := by
    rw [← fromBEBytes_toNat hb (by simp), ← hh1]; rfl
  cases b with
  | Portable =>
    simp only
    step with GhashPortable.clmulSpec h1 as ⟨key, hkey⟩
    intro x X hx
    unfold x86.ghash.Key.mul
    simp only
    step with hkey x as ⟨high, low, hp⟩
    step with reduce_mul X (blk hb) high low (by rw [hp, hx, hv]) as ⟨r, hr⟩
    exact hr
  | Clmul =>
    simp only [WP.spec_ok]
    intro x X hx
    unfold x86.ghash.Key.mul x86.ghash.clmul.clmul x86.ghash.clmul.available
    simp only [hcpu rfl, bind_ok, massert, ↓reduceIte]
    step with clmul_pclmul_spec x h1 as ⟨high, low, hp1, hp2⟩
    step with reduce_mul X (blk hb) high low (by
      rw [hp1, hp2, Nat.div_add_mod', hx, hv]) as ⟨r, hr⟩
    exact hr

theorem ghash_detect_spec :
    x86.ghash.Backend.detect ⦃ b => b = .Clmul → x86.cpuHasPclmulqdq = true ⦄ := by
  unfold x86.ghash.Backend.detect x86.ghash.clmul.available
  cases h : x86.cpuHasPclmulqdq <;> simp

/-! ## The running hash -/

/-- `Ghash::block(X_i)`: Algorithm 2's step. -/
theorem block_spec (g : x86.ghash.Ghash) (H Y : Block) (hk : KeyHolds g.key H)
    (hy : g.y.val = int Y) (b : Std.Array Std.U8 16#usize) :
    x86.ghash.Ghash.block g b ⦃ g' =>
      g'.key = g.key ∧ g'.y.val = int (gstep H Y (blk b)) ⦄ := by
  unfold x86.ghash.Ghash.block
  step as ⟨i, hi⟩
  have hiv : i.val = int (blk b) := by
    rw [← fromBEBytes_toNat b (by simp), ← hi]; rfl
  step as ⟨i1, hi1⟩
  have hx : i1.val = int (Vector.zipWith (· ^^^ ·) Y (blk b)) := by
    rw [hi1, UScalar.val_xor, hy, hiv, int_xor]
  step with hk i1 _ hx as ⟨i2, hi2⟩
  exact hi2

/-- What `padded`'s first loop keeps: the key, an aligned offset, and `Y` after the blocks before
the offset. -/
def Absorbed (k0 : x86.ghash.Key) (H Y0 : Block) (l : List Std.U8)
    (p : x86.ghash.Key × Std.U128 × Std.Usize) : Prop :=
  p.1 = k0 ∧ p.2.2.val % 16 = 0 ∧ p.2.2.val ≤ l.length ∧
    p.2.1.val = int (((List.range (p.2.2.val / 16)).map (chunk (u8s l))).foldl (gstep H) Y0)

theorem padded_loop0_spec (k0 : x86.ghash.Key) (H Y0 : Block) (hk : KeyHolds k0 H)
    (data : Slice Std.U8) (len : Std.Usize) (hlen : len.val = data.length)
    (y : Std.U128) (off : Std.Usize) (h : Absorbed k0 H Y0 data.val (k0, y, off)) :
    x86.ghash.Ghash.padded_loop0 k0 y data len off ⦃ p =>
      Absorbed k0 H Y0 data.val p ∧ data.length - p.2.2.val < 16 ⦄ := by
  unfold x86.ghash.Ghash.padded_loop0
  apply loop.spec_decr_nat
    (fun (p : x86.ghash.Key × Std.U128 × Std.Usize) => data.length - p.2.2.val)
    (fun p => Absorbed k0 H Y0 data.val p)
  · rintro ⟨k, yy, o⟩ ⟨hk0, hal, hle, hy⟩
    simp only at hk0 hal hle hy ⊢
    subst k
    unfold x86.ghash.Ghash.padded_loop0.body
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
        rw [hback, Std.Array.from_slice_val _ _ (by rw [hl16]; rfl)]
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

/-- The copy of the last octets mentions no type that differs from the host extraction's. -/
theorem padded_loop1_eq : x86.ghash.Ghash.padded_loop1 = ghash.Ghash.padded_loop1 := rfl

/-- `Ghash::padded(data)`: Algorithm 2's steps over `data` padded with zeros to whole blocks,
section 7.1 step 5's `A || 0^v` or `C || 0^u`. -/
theorem padded_spec (g : x86.ghash.Ghash) (H Y : Block) (hk : KeyHolds g.key H)
    (hy : g.y.val = int Y) (data : Slice Std.U8) :
    x86.ghash.Ghash.padded g data ⦃ g' => g'.key = g.key ∧
      g'.y.val = int ((padBlocks (u8s data.val)).foldl (gstep H) Y) ⦄ := by
  have hdl : data.val.length = data.length := rfl
  unfold x86.ghash.Ghash.padded
  rw [padded_loop1_eq]
  step with padded_loop0_spec g.key H Y hk data data.len (by simp) g.y 0#usize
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
      (Std.Array.repeat 16#usize 0#u8) 0#usize (by simp) (by simp [Std.Array.repeat_val]) as ⟨b, hb⟩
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
    step with block_spec { key := g.key, y := y1 } H _ hk hy1 b as ⟨g', hgk, hgy⟩
    refine ⟨hgk, ?_⟩
    rw [hgy, hnb (o1.val / 16 + 1) (by omega), List.range_succ, List.map_append, List.foldl_append,
      hchunk]
    rfl
  · rename_i hge
    have heq : o1.val = data.length := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨by trivial, ?_⟩
    rw [hy1, hnb (o1.val / 16) (by omega)]

/-- `Key::hash(aad, ciphertext, lengths)`: Algorithm 2 over `A` and `C` each padded with zeros to
whole blocks, then the block `lengths`. -/
theorem hash_blocks_spec (k : x86.ghash.Key) (H : Block) (hk : KeyHolds k H)
    (aad ct : Slice Std.U8) (lengths : Std.Array Std.U8 16#usize) :
    x86.ghash.Key.hash k aad ct lengths ⦃ out =>
      blk out = ghashBlocks H (padBlocks (u8s aad.val) ++ padBlocks (u8s ct.val) ++ [blk lengths]) ⦄ := by
  unfold x86.ghash.Key.hash x86.ghash.Ghash.new x86.ghash.Ghash.finish
  simp only [bind_ok]
  step with padded_spec { key := k, y := 0#u128 } H (ofInt 0) hk (by simp [int_ofInt_zero]) aad as
    ⟨g1, hg1k, hg1y⟩
  step with padded_spec g1 H _ (by rw [hg1k]; exact hk) hg1y ct as ⟨g2, hg2k, hg2y⟩
  step with block_spec g2 H _ (by rw [hg2k, hg1k]; exact hk) hg2y lengths as ⟨g3, hg3k, hg3y⟩
  rw [blk_to_be_bytes, hg3y, ofInt_int, ghashBlocks_eq, List.foldl_append, List.foldl_append]
  rfl

/-- SP 800-38D section 7.1 step 5 on either backend: with `lengths = [len(A)]_64 || [len(C)]_64`
in bits, `Key::hash(A, C, lengths)` returns
`S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64)`. -/
theorem hash_spec (k : x86.ghash.Key) (H : Block) (hk : KeyHolds k H)
    (aad ct : Slice Std.U8) (lengths : Std.Array Std.U8 16#usize)
    (hlen : u8s lengths.val =
      (numToBeBytes (8 * aad.length) 8 ++ numToBeBytes (8 * ct.length) 8).data.toList) :
    x86.ghash.Key.hash k aad ct lengths ⦃ out =>
      Aead.Spec.Gcm.S H (bytesOf aad.val) (bytesOf ct.val) = some (blk out) ⦄ := by
  step with hash_blocks_spec k H hk aad ct lengths as ⟨out, hout⟩
  have hsz : ∀ l : List Std.U8, (bytesOf l).size = l.length := by
    intro l; show ((u8s l).toArray).size = l.length; simp [u8s]
  rw [S_eq H _ _ (blk lengths) (by rw [hsz, hsz]; exact hlen.symm.trans (by simp [blk, u8s])),
    hout]
  rfl

end AesGcm.X86
