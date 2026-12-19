import Sha2Hmac.Proofs.SimdLoad
import Sha2Hmac.Proofs.Arm512
import Sha2Hmac.Proofs.Hw512

/-!
# The SHA-512 schedule in `simd128` vectors

`hw.wasm32.sha512_compress` (`src/hw/wasm32.rs`) equals the specification's compression folded over
the 128-byte blocks of its input, with each intrinsic the model of `lean/wasm-simd128`. `P a b` is
the vector with the words `a` and `b` in lanes 0 and 1, and `W2 M t` holds the schedule words `W_t`
and `W_{t+1}`. The shape of the argument is `Simd256`'s.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec ArmA64 WasmSimd128
open sha2_hmac.simd128

namespace Sha2Hmac.Simd512

open C512 (sch hv blockOf vars BcOk)
open Hw256 (lift_eq usize_val index_ok next_some next_none_spec)
open Hw512 (word_bits kk kk_eq w64_bv Hk)
open SimdLoad (make_get bytes)

/-- The vector with the words `a` and `b` in lanes 0 and 1. -/
def P (a b : UInt64) : V128 := WasmSimd128.u64x2 a.toBitVec b.toBitVec

/-- The schedule words `W_t` and `W_{t+1}` of block `M`. -/
def W2 (M : Block64) (t : Nat) : V128 := P (sch M t) (sch M (t + 1))

theorem ext64 (v : V128) (a b : UInt64) (h0 : v 0 = a.toBitVec) (h1 : v 1 = b.toBitVec) :
    v = P a b := by
  funext k
  match k with
  | 0 => exact h0
  | 1 => exact h1

/-! ## The intrinsics on words -/

theorem add_P (a b c d : UInt64) :
    core.core_arch.wasm32.simd128.i64x2_add (P a b) (P c d) = ok (P (a + c) (b + d)) :=
  congrArg ok (ext64 _ _ _ rfl rfl)

theorem u64x2_P (a b : Std.U64) :
    core.core_arch.wasm32.simd128.u64x2 a b = ok (P (w64 a) (w64 b)) := rfl

theorem shuffle_12 (a b c d : UInt64) :
    core.core_arch.wasm32.simd128.i64x2_shuffle 1#usize 2#usize (P a b) (P c d) = ok (P b c) := by
  unfold core.core_arch.wasm32.simd128.i64x2_shuffle
  simp [WasmSimd128.i64x2_shuffle, usize_val]
  rfl

theorem extract_lane (N : Std.Usize) (hN : N.val < 2) (a b : UInt64) :
    core.core_arch.wasm32.simd128.u64x2_extract_lane N (P a b) ⦃ r => w64 r = [a, b][N.val] ⦄ := by
  unfold core.core_arch.wasm32.simd128.u64x2_extract_lane
  rw [dite_eq_left hN, WP.spec_ok]
  apply UInt64.toBitVec_inj.mp
  show (P a b) ⟨N.val, hN⟩ = _
  generalize N.val = k at hN ⊢
  match k, hN with
  | 0, _ => rfl
  | 1, _ => rfl

/-! ## The schedule -/

theorem sigma0_shifts (x : BitVec 64) :
    (x >>> 1 ^^^ x <<< 63) ^^^ (x >>> 8 ^^^ x <<< 56) ^^^ x >>> 7 = sigma0_64 x := by
  rw [sigma0_64, ROR_eq _ _ (by decide) (by decide), ROR_eq _ _ (by decide) (by decide)]
  bits
  simp only [Bool.xor_false, Bool.false_xor, and_self]

theorem sigma1_shifts (x : BitVec 64) :
    (x >>> 19 ^^^ x <<< 45) ^^^ (x >>> 61 ^^^ x <<< 3) ^^^ x >>> 6 = sigma1_64 x := by
  rw [sigma1_64, ROR_eq _ _ (by decide) (by decide), ROR_eq _ _ (by decide) (by decide)]
  bits
  simp only [Bool.xor_false, Bool.false_xor, and_self]

theorem small_sigma0_eq (a b : UInt64) :
    hw.wasm32.sha512.small_sigma0 (P a b) = ok (P (Sha512.sigma0 a) (Sha512.sigma0 b)) := by
  unfold hw.wasm32.sha512.small_sigma0
  simp only [core.core_arch.wasm32.simd128.u64x2_shr, core.core_arch.wasm32.simd128.i64x2_shl,
    core.core_arch.wasm32.simd128.v128_xor, bind_ok]
  exact congrArg ok (ext64 _ _ _ ((sigma0_shifts _).trans (Arm512.sigma0_eq a))
    ((sigma0_shifts _).trans (Arm512.sigma0_eq b)))

theorem small_sigma1_eq (a b : UInt64) :
    hw.wasm32.sha512.small_sigma1 (P a b) = ok (P (Sha512.sigma1 a) (Sha512.sigma1 b)) := by
  unfold hw.wasm32.sha512.small_sigma1
  simp only [core.core_arch.wasm32.simd128.u64x2_shr, core.core_arch.wasm32.simd128.i64x2_shl,
    core.core_arch.wasm32.simd128.v128_xor, bind_ok]
  exact congrArg ok (ext64 _ _ _ ((sigma1_shifts _).trans (Arm512.sigma1_eq a))
    ((sigma1_shifts _).trans (Arm512.sigma1_eq b)))

theorem sch_next (M : Block64) (j : Nat) :
    sch M (j + 16) = sch M j + sch M (j + 9) + (Sha512.sigma0 (sch M (j + 1)) +
      Sha512.sigma1 (sch M (j + 14))) := by
  rw [C512.sch_ge M (j + 16) (by omega), show j + 16 - 2 = j + 14 by omega,
    show j + 16 - 7 = j + 9 by omega, show j + 16 - 15 = j + 1 by omega,
    show j + 16 - 16 = j by omega]
  ac_rfl

/-- The sixteen schedule words from `W_t` give `W_{t+16}` and `W_{t+17}`. -/
theorem next_words_spec (M : Block64) (t a b c d e : Nat) (ha : a = t + 2) (hb : b = t + 8)
    (hc : c = t + 10) (hd : d = t + 14) (he : e = t + 16) :
    hw.wasm32.sha512.next_words (W2 M t) (W2 M a) (W2 M b) (W2 M c) (W2 M d) = ok (W2 M e) := by
  subst ha hb hc hd he
  unfold hw.wasm32.sha512.next_words
  simp only [W2, shuffle_12, small_sigma0_eq, small_sigma1_eq, add_P, bind_ok]
  have e0 := sch_next M t
  have e1 := sch_next M (t + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e0 e1 ⊢
  rw [← e0, ← e1]

/-- Words `2 i` and `2 i + 1` of the block, big-endian, from its bytes `16 i` to `16 i + 15`. -/
theorem load_words_spec (s : Slice Std.U8) (hs : s.length = 128) (i : Std.Usize) (hi : i.val < 8) :
    hw.wasm32.sha512.load_words s i ⦃ r => r = W2 (blockOf s.val) (2 * i.val) ⦄ := by
  unfold hw.wasm32.sha512.load_words
  step with SimdLoad.load_bytes_spec s i (by omega) as ⟨v, hv⟩
  subst hv
  unfold core.core_arch.wasm32.simd128.i8x16_shuffle
  simp only
  rw [dite_eq_left (by decide), WP.spec_ok]
  have hl : 128 ≤ s.val.length := by scalar_tac
  simp only [W2, P, word_bits s.val hl (2 * i.val) (by omega),
    word_bits s.val hl (2 * i.val + 1) (by omega), Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc,
    Nat.reduceMul, Nat.reduceAdd]
  exact SimdLoad.reverse64 (fun k => s.val.getD (16 * i.val + k) 0#u8) _ (by decide)

/-! ## The rounds -/

theorem round_spec (v : sha2_hmac.sha512.Vars) (kw : Std.U64) (Kt Wt : UInt64)
    (hkw : w64 kw = Wt + Kt) (hbc : BcOk v) :
    sha512.round v kw ⦃ v' => vars v' = Sha512.round (vars v) Kt Wt ∧ BcOk v' ⦄ := by
  rw [sha512.round.host_eq]
  exact C512.round_spec v kw Kt Wt (by rw [hkw, UInt64.add_comm]) hbc

theorem rounds_succ' (H : Sha512.HashValue) (M : Block64) (n : Nat) (hn : n < 80) :
    Sha512.rounds (n + 1) H M = Sha512.round (Sha512.rounds n H M) (kk n) (sch M n) := by
  rw [C512.rounds_succ H M n hn, kk_eq n hn]

theorem K_index (j : Std.Usize) (t : Nat) (ht : j.val = t) (h : t < 80) :
    Array.index_usize sha512.K j ⦃ k => w64 k = kk t ⦄ := by
  subst ht
  rw [sha512.K.host_eq, index_ok _ _ (by scalar_tac), WP.spec_ok, kk,
    getElem!_pos _ _ (by scalar_tac), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]

/-- The rounds before round `t`. -/
def At (H : Sha512.HashValue) (M : Block64) (t : Nat) (v : sha2_hmac.sha512.Vars) : Prop :=
  vars v = Sha512.rounds t H M ∧ BcOk v

theorem two_rounds_spec (H : Sha512.HashValue) (M : Block64) (v : sha2_hmac.sha512.Vars)
    (t u : Nat) (tu : Std.Usize) (htu : tu.val = t) (hu : u = t + 2) (hle : u ≤ 80)
    (h : At H M t v) :
    hw.wasm32.sha512.two_rounds v sha512.K (W2 M t) tu ⦃ v' => At H M u v' ⦄ := by
  subst hu
  obtain ⟨hv, hbc⟩ := h
  unfold hw.wasm32.sha512.two_rounds
  step with K_index tu t htu (by omega) as ⟨k0, hk0⟩
  step as ⟨i1, hi1⟩
  step with K_index i1 (t + 1) (by rw [hi1, htu]) (by omega) as ⟨k1, hk1⟩
  simp only [u64x2_P, W2, add_P, bind_ok, hk0, hk1]
  step with extract_lane 0#usize (by decide) as ⟨w0, hw0⟩
  step with round_spec v w0 (kk t) (sch M t) hw0 hbc as ⟨v1, hv1, hb1⟩
  step with extract_lane 1#usize (by decide) as ⟨w1, hw1⟩
  step with round_spec v1 w1 (kk (t + 1)) (sch M (t + 1)) hw1 hb1 as ⟨v2, hv2, hb2⟩
  refine ⟨?_, hb2⟩
  rw [hv2, hv1, hv, show t + 2 = t + 1 + 1 from rfl, rounds_succ' H M (t + 1) (by omega),
    rounds_succ' H M t (by omega)]

/-- The sixteen schedule words from `W_t`, in eight vectors. -/
def X (M : Block64) (t : Nat) : Std.Array V128 8#usize :=
  Array.make 8#usize [W2 M t, W2 M (t + 2), W2 M (t + 4), W2 M (t + 6), W2 M (t + 8),
    W2 M (t + 10), W2 M (t + 12), W2 M (t + 14)] (by simp)

theorem X0 (M : Block64) (t : Nat) :
    Array.index_usize (X M t) 0#usize = ok (W2 M t) :=
  make_get _ _ _ (by simp [usize_val])

theorem X1 (M : Block64) (t : Nat) :
    Array.index_usize (X M t) 1#usize = ok (W2 M (t + 2)) :=
  make_get _ _ _ (by simp [usize_val])

theorem X2 (M : Block64) (t : Nat) :
    Array.index_usize (X M t) 2#usize = ok (W2 M (t + 4)) :=
  make_get _ _ _ (by simp [usize_val])

theorem X3 (M : Block64) (t : Nat) :
    Array.index_usize (X M t) 3#usize = ok (W2 M (t + 6)) :=
  make_get _ _ _ (by simp [usize_val])

theorem X4 (M : Block64) (t : Nat) :
    Array.index_usize (X M t) 4#usize = ok (W2 M (t + 8)) :=
  make_get _ _ _ (by simp [usize_val])

theorem X5 (M : Block64) (t : Nat) :
    Array.index_usize (X M t) 5#usize = ok (W2 M (t + 10)) :=
  make_get _ _ _ (by simp [usize_val])

theorem X6 (M : Block64) (t : Nat) :
    Array.index_usize (X M t) 6#usize = ok (W2 M (t + 12)) :=
  make_get _ _ _ (by simp [usize_val])

theorem X7 (M : Block64) (t : Nat) :
    Array.index_usize (X M t) 7#usize = ok (W2 M (t + 14)) :=
  make_get _ _ _ (by simp [usize_val])

theorem sixteen_rounds_spec (H : Sha512.HashValue) (M : Block64) (v : sha2_hmac.sha512.Vars)
    (t u : Nat) (tu : Std.Usize) (htu : tu.val = t) (hu : u = t + 16) (hle : u ≤ 80)
    (h : At H M t v) :
    hw.wasm32.sha512.sixteen_rounds v sha512.K (X M t) tu ⦃ v' x' =>
      At H M u v' ∧ x' = X M u ⦄ := by
  subst hu
  unfold hw.wasm32.sha512.sixteen_rounds
  simp only [X0, X1, X2, X3, X4, X5, X6, X7, bind_ok]
  step with two_rounds_spec H M v t (t + 2) tu htu rfl (by omega) h
    as ⟨v1, h1⟩
  rw [next_words_spec M t (t + 2) (t + 8) (t + 10) (t + 14) (t + 16) rfl rfl rfl rfl rfl,
    bind_ok]
  step as ⟨i1, hi1⟩
  step with two_rounds_spec H M v1 (t + 2) (t + 4) i1 (by rw [hi1, htu]) rfl (by omega) h1
    as ⟨v2, h2⟩
  rw [next_words_spec M (t + 2) (t + 4) (t + 10) (t + 12) (t + 16) (t + 18) rfl rfl rfl rfl rfl,
    bind_ok]
  step as ⟨i2, hi2⟩
  step with two_rounds_spec H M v2 (t + 4) (t + 6) i2 (by rw [hi2, htu]) rfl (by omega) h2
    as ⟨v3, h3⟩
  rw [next_words_spec M (t + 4) (t + 6) (t + 12) (t + 14) (t + 18) (t + 20) rfl rfl rfl rfl rfl,
    bind_ok]
  step as ⟨i3, hi3⟩
  step with two_rounds_spec H M v3 (t + 6) (t + 8) i3 (by rw [hi3, htu]) rfl (by omega) h3
    as ⟨v4, h4⟩
  rw [next_words_spec M (t + 6) (t + 8) (t + 14) (t + 16) (t + 20) (t + 22) rfl rfl rfl rfl rfl,
    bind_ok]
  step as ⟨i4, hi4⟩
  step with two_rounds_spec H M v4 (t + 8) (t + 10) i4 (by rw [hi4, htu]) rfl (by omega) h4
    as ⟨v5, h5⟩
  rw [next_words_spec M (t + 8) (t + 10) (t + 16) (t + 18) (t + 22) (t + 24) rfl rfl rfl rfl rfl,
    bind_ok]
  step as ⟨i5, hi5⟩
  step with two_rounds_spec H M v5 (t + 10) (t + 12) i5 (by rw [hi5, htu]) rfl (by omega) h5
    as ⟨v6, h6⟩
  rw [next_words_spec M (t + 10) (t + 12) (t + 18) (t + 20) (t + 24) (t + 26) rfl rfl rfl rfl rfl,
    bind_ok]
  step as ⟨i6, hi6⟩
  step with two_rounds_spec H M v6 (t + 12) (t + 14) i6 (by rw [hi6, htu]) rfl (by omega) h6
    as ⟨v7, h7⟩
  rw [next_words_spec M (t + 12) (t + 14) (t + 20) (t + 22) (t + 26) (t + 28) rfl rfl rfl rfl rfl,
    bind_ok]
  step as ⟨i7, hi7⟩
  step with two_rounds_spec H M v7 (t + 14) (t + 16) i7 (by rw [hi7, htu]) rfl (by omega) h7
    as ⟨v8, h8⟩
  rw [next_words_spec M (t + 14) (t + 16) (t + 22) (t + 24) (t + 28) (t + 30) rfl rfl rfl rfl rfl,
    bind_ok,
    WP.spec_ok]
  exact ⟨h8, rfl⟩

/-! ## Blocks -/

theorem words_eq (s : Slice Std.U8) (hs : s.length = 128) (i : Std.Usize) (hi : i.val < 8) :
    hw.wasm32.sha512.load_words s i = ok (W2 (blockOf s.val) (2 * i.val)) :=
  eq_ok (load_words_spec s hs i hi)

theorem compress_block_spec (state : Array Std.U64 8#usize) (block : Array Std.U8 128#usize) :
    hw.wasm32.sha512.compress_block state block ⦃ r =>
      hv r = Sha512.compress (hv state) (blockOf block.val) ⦄ := by
  have hl : (Array.to_slice block).length = 128 := by simp [Slice.length, Array.val_to_slice]
  unfold hw.wasm32.sha512.compress_block
  simp only [lift_eq, bind_ok, words_eq _ hl 0#usize (by decide),
    words_eq _ hl 1#usize (by decide),
    words_eq _ hl 2#usize (by decide),
    words_eq _ hl 3#usize (by decide),
    words_eq _ hl 4#usize (by decide),
    words_eq _ hl 5#usize (by decide),
    words_eq _ hl 6#usize (by decide),
    words_eq _ hl 7#usize (by decide), Array.val_to_slice,
    core.hint.black_box]
  generalize blockOf block.val = M
  rw [sha512.Vars.new.host_eq]
  step with C512.vars_new_spec state as ⟨v0, hv0, hb0⟩
  have h0 : At (hv state) M 0 v0 := ⟨by rw [C512.rounds_zero, hv0], hb0⟩
  show WP.spec (do
    let (v9, x) ← hw.wasm32.sha512.sixteen_rounds v0 sha512.K (X M 0) 0#usize
    _) _
  step with sixteen_rounds_spec (hv state) M v0 0 16 0#usize rfl rfl (by decide) h0
    as ⟨v1, x1, h1, hx1⟩
  subst hx1
  step with sixteen_rounds_spec (hv state) M v1 16 32 16#usize rfl rfl (by decide) h1
    as ⟨v2, x2, h2, hx2⟩
  subst hx2
  step with sixteen_rounds_spec (hv state) M v2 32 48 32#usize rfl rfl (by decide) h2
    as ⟨v3, x3, h3, hx3⟩
  subst hx3
  step with sixteen_rounds_spec (hv state) M v3 48 64 48#usize rfl rfl (by decide) h3
    as ⟨v4, x4, h4, hx4⟩
  subst hx4
  simp only [X0, X1, X2, X3, X4, X5, X6, X7, bind_ok]
  step with two_rounds_spec (hv state) M v4 64 66 64#usize rfl rfl (by decide) h4
    as ⟨v5, h5⟩
  step with two_rounds_spec (hv state) M v5 66 68 66#usize rfl rfl (by decide) h5
    as ⟨v6, h6⟩
  step with two_rounds_spec (hv state) M v6 68 70 68#usize rfl rfl (by decide) h6
    as ⟨v7, h7⟩
  step with two_rounds_spec (hv state) M v7 70 72 70#usize rfl rfl (by decide) h7
    as ⟨v8, h8⟩
  step with two_rounds_spec (hv state) M v8 72 74 72#usize rfl rfl (by decide) h8
    as ⟨v9, h9⟩
  step with two_rounds_spec (hv state) M v9 74 76 74#usize rfl rfl (by decide) h9
    as ⟨v10, h10⟩
  step with two_rounds_spec (hv state) M v10 76 78 76#usize rfl rfl (by decide) h10
    as ⟨v11, h11⟩
  step with two_rounds_spec (hv state) M v11 78 80 78#usize rfl rfl (by decide) h11
    as ⟨v12, h12⟩
  rw [sha512.Vars.add_to.host_eq]
  exact C512.vars_add_to_spec v12 state M h12.1 h12.2

/-- The loop over the blocks folds the compression over them. -/
theorem loop_spec (state : Array Std.U64 8#usize) (data : Slice Std.U8)
    (s2 : Slice (Array Std.U8 128#usize))
    (hs2 : s2.val = (List.finRange (data.val.length / 128)).map (chunkOf 128#usize data.val)) :
    hw.wasm32.sha512_compress_loop ⟨s2, 0⟩ state ⦃ r =>
      hv r = Hk (hv state) (data.val.map w8) s2.val.length ⦄ := by
  unfold hw.wasm32.sha512_compress_loop
  apply loop.spec_decr_nat (fun x => s2.val.length - x.1.i)
    (fun x => ∃ k, k ≤ s2.val.length ∧ x.1 = ⟨s2, k⟩ ∧
      hv x.2 = Hk (hv state) (data.val.map w8) k)
  · rintro ⟨it, st⟩ ⟨k, hkl, hit, hst⟩
    simp only at hit hst
    subst hit
    dsimp only
    unfold hw.wasm32.sha512_compress_loop.body
    by_cases hlt : k < s2.val.length
    · have hblk : blockOf (s2.val[k]).val = Model.block64 (data.val.map w8) k := by
        rw [← C512.blockOf_window]
        congr 1
        simp [hs2, chunkOf, Array.from_val, usize_val]
      rw [next_some s2 k hlt, bind_ok, uncurry_apply_pair]
      step with compress_block_spec st (s2.val[k]) as ⟨st', hst'⟩
      refine ⟨⟨k + 1, by omega, rfl, ?_⟩, Nat.sub_lt_sub_left hlt (Nat.lt_succ_self k)⟩
      rw [hst', hst, hblk, Hk, Hk, C512.fold_range_succ]
    · step with next_none_spec s2 k (by omega) as ⟨o, it', ho, hit'⟩
      subst ho hit'
      simp only [WP.spec_ok]
      have : k = s2.val.length := by omega
      subst this
      exact hst
  · exact ⟨0, Nat.zero_le _, rfl, by simp [Hk]⟩

/-- `sha512_compress` folds the specification's compression over the 128-byte blocks. -/
theorem sha512_compress_spec (state : Array Std.U64 8#usize) (data : Slice Std.U8)
    (hn : data.length % 128 = 0) :
    hw.wasm32.sha512_compress state data ⦃ r =>
      hv r = (Model.blocks64 (data.val.map w8)).foldl Sha512.compress (hv state) ⦄ := by
  unfold hw.wasm32.sha512_compress
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  step as ⟨b, hb⟩
  have : b = true := by simp [hb, hL, Slice.len, hn]
  subst this
  step
  simp only [core.slice.Slice.as_chunks,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  simp only [usize_val, show ¬ (128 = 0) by decide, ite_false, bind_ok, uncurry_apply_pair]
  refine WP.spec_mono (loop_spec state data
    (Slice.from ((List.finRange (data.val.length / 128)).map (chunkOf 128#usize data.val))
      (by simp; scalar_tac)) (by simp)) fun r hr => ?_
  refine Eq.trans hr ?_
  simp only [Hk, Model.blocks64, Slice.from_val, List.length_map, List.length_finRange]

end Sha2Hmac.Simd512
