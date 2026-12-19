import Sha2Hmac.Proofs.SimdLoad

/-!
# The SHA-256 schedule in `simd128` vectors

`hw.wasm32.sha256_compress` (`src/hw/wasm32.rs`) equals the specification's compression folded over
the 64-byte blocks of its input, with each intrinsic the model of `lean/wasm-simd128`. `Q a b c d`
is the vector with the words `a` to `d` in lanes 0 to 3, and `W4 M t` holds the schedule words `W_t`
to `W_{t+3}`. `next_words` is four steps of the schedule's recurrence, `four_rounds` adds the round
constants in lanes and runs the portable round on each lane's sum, and the rounds' other code is the
portable backend's.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec ArmA64 WasmSimd128
open sha2_hmac.simd128

namespace Sha2Hmac.Simd256

open C256 (sch hv blockOf vars BcOk)
open Hw256 (word_bits lift_eq usize_val kk kk_eq rounds_succ' index_ok w32_bv Hk next_some
  next_none_spec)
open SimdLoad (make_get bytes)

/-- The vector with the words `a`, `b`, `c`, `d` in lanes 0 to 3. -/
def Q (a b c d : UInt32) : V128 := WasmSimd128.u32x4 a.toBitVec b.toBitVec c.toBitVec d.toBitVec

/-- The schedule words `W_t` to `W_{t+3}` of block `M`. -/
def W4 (M : Block32) (t : Nat) : V128 := Q (sch M t) (sch M (t + 1)) (sch M (t + 2)) (sch M (t + 3))

theorem Q_lane0 (a b c d : UInt32) : (Q a b c d).lane32 0 = a.toBitVec := by
  rw [Q, WasmSimd128.u32x4, lane32_ofLanes32]

theorem Q_lane1 (a b c d : UInt32) : (Q a b c d).lane32 1 = b.toBitVec := by
  rw [Q, WasmSimd128.u32x4, lane32_ofLanes32]

theorem Q_lane2 (a b c d : UInt32) : (Q a b c d).lane32 2 = c.toBitVec := by
  rw [Q, WasmSimd128.u32x4, lane32_ofLanes32]

theorem Q_lane3 (a b c d : UInt32) : (Q a b c d).lane32 3 = d.toBitVec := by
  rw [Q, WasmSimd128.u32x4, lane32_ofLanes32]

/-! ## The intrinsics on words -/

theorem ofLanes32_Q (f : Fin 4 → BitVec 32) (a b c d : UInt32) (h0 : f 0 = a.toBitVec)
    (h1 : f 1 = b.toBitVec) (h2 : f 2 = c.toBitVec) (h3 : f 3 = d.toBitVec) :
    ofLanes32 f = Q a b c d := by
  unfold Q WasmSimd128.u32x4
  congr 1
  funext k
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

theorem add_Q (a b c d e f g h : UInt32) :
    core.core_arch.wasm32.simd128.i32x4_add (Q a b c d) (Q e f g h) =
      ok (Q (a + e) (b + f) (c + g) (d + h)) := by
  unfold core.core_arch.wasm32.simd128.i32x4_add WasmSimd128.i32x4_add
  rw [ofLanes32_Q _ (a + e) (b + f) (c + g) (d + h)] <;>
    simp only [Q_lane0, Q_lane1, Q_lane2, Q_lane3, UInt32.toBitVec_add]

theorem u32x4_Q (a b c d : Std.U32) :
    core.core_arch.wasm32.simd128.u32x4 a b c d = ok (Q (w32 a) (w32 b) (w32 c) (w32 d)) := rfl

theorem shuffle_1234 (a b c d e f g h : UInt32) :
    core.core_arch.wasm32.simd128.i32x4_shuffle 1#usize 2#usize 3#usize 4#usize (Q a b c d)
      (Q e f g h) = ok (Q b c d e) := by
  unfold core.core_arch.wasm32.simd128.i32x4_shuffle
  simp [WasmSimd128.i32x4_shuffle, usize_val, Q_lane0, Q_lane1, Q_lane2, Q_lane3]
  rfl

theorem shuffle_2233 (a b c d : UInt32) :
    core.core_arch.wasm32.simd128.i32x4_shuffle 2#usize 2#usize 3#usize 3#usize (Q a b c d)
      (Q a b c d) = ok (Q c c d d) := by
  unfold core.core_arch.wasm32.simd128.i32x4_shuffle
  simp [WasmSimd128.i32x4_shuffle, usize_val, Q_lane0, Q_lane1, Q_lane2, Q_lane3]
  rfl

theorem shuffle_0011 (a b c d : UInt32) :
    core.core_arch.wasm32.simd128.i32x4_shuffle 0#usize 0#usize 1#usize 1#usize (Q a b c d)
      (Q a b c d) = ok (Q a a b b) := by
  unfold core.core_arch.wasm32.simd128.i32x4_shuffle
  simp [WasmSimd128.i32x4_shuffle, usize_val, Q_lane0, Q_lane1, Q_lane2, Q_lane3]
  rfl

theorem shuffle_0244 (x : V128) (p q : UInt32) (h0 : x.lane32 0 = p.toBitVec)
    (h2 : x.lane32 2 = q.toBitVec) :
    core.core_arch.wasm32.simd128.i32x4_shuffle 0#usize 2#usize 4#usize 4#usize x (Q 0 0 0 0) =
      ok (Q p q 0 0) := by
  unfold core.core_arch.wasm32.simd128.i32x4_shuffle
  simp [WasmSimd128.i32x4_shuffle, usize_val, Q_lane0, Q_lane1, Q_lane2, Q_lane3, h0, h2]
  rfl

theorem shuffle_4402 (x : V128) (p q : UInt32) (h0 : x.lane32 0 = p.toBitVec)
    (h2 : x.lane32 2 = q.toBitVec) :
    core.core_arch.wasm32.simd128.i32x4_shuffle 4#usize 4#usize 0#usize 2#usize x (Q 0 0 0 0) =
      ok (Q 0 0 p q) := by
  unfold core.core_arch.wasm32.simd128.i32x4_shuffle
  simp [WasmSimd128.i32x4_shuffle, usize_val, Q_lane0, Q_lane1, Q_lane2, Q_lane3, h0, h2]
  rfl

theorem extract_lane (N : Std.Usize) (hN : N.val < 4) (a b c d : UInt32) :
    core.core_arch.wasm32.simd128.u32x4_extract_lane N (Q a b c d) ⦃ r =>
      w32 r = [a, b, c, d][N.val] ⦄ := by
  unfold core.core_arch.wasm32.simd128.u32x4_extract_lane
  rw [dite_eq_left hN, WP.spec_ok]
  apply UInt32.toBitVec_inj.mp
  show (Q a b c d).lane32 ⟨N.val, hN⟩ = _
  generalize N.val = k at hN ⊢
  match k, hN with
  | 0, _ => exact Q_lane0 ..
  | 1, _ => exact Q_lane1 ..
  | 2, _ => exact Q_lane2 ..
  | 3, _ => exact Q_lane3 ..

/-! ## The schedule -/

theorem sigma0_shifts (x : BitVec 32) :
    (x >>> 7 ^^^ x <<< 25) ^^^ (x >>> 18 ^^^ x <<< 14) ^^^ x >>> 3 = sigma0_32 x := by
  rw [sigma0_32, ROR_eq _ _ (by decide) (by decide), ROR_eq _ _ (by decide) (by decide),
    LSR_eq _ _ (by decide)]
  bits
  simp only [Bool.xor_false, Bool.false_xor, and_self]

/-- Two copies of a word side by side turn a 64-bit shift into a rotation. -/
theorem sigma1_doubled (x : BitVec 32) :
    (((x ++ x) >>> 17 ^^^ (x ++ x) >>> 19).extractLsb' 0 32) ^^^ x >>> 10 = sigma1_32 x := by
  rw [sigma1_32, ROR_eq _ _ (by decide) (by decide), ROR_eq _ _ (by decide) (by decide),
    LSR_eq _ _ (by decide)]
  bits

theorem small_sigma0_eq (a b c d : UInt32) :
    hw.wasm32.sha256.small_sigma0 (Q a b c d) =
      ok (Q (Sha256.sigma0 a) (Sha256.sigma0 b) (Sha256.sigma0 c) (Sha256.sigma0 d)) := by
  unfold hw.wasm32.sha256.small_sigma0
  simp only [core.core_arch.wasm32.simd128.u32x4_shr, core.core_arch.wasm32.simd128.i32x4_shl,
    core.core_arch.wasm32.simd128.v128_xor, bind_ok]
  have key : ∀ (v : V128) (k : Fin 4),
      (WasmSimd128.v128_xor (WasmSimd128.v128_xor
        (WasmSimd128.v128_xor (WasmSimd128.u32x4_shr v (7#u32).bv)
          (WasmSimd128.i32x4_shl v (25#u32).bv))
        (WasmSimd128.v128_xor (WasmSimd128.u32x4_shr v (18#u32).bv)
          (WasmSimd128.i32x4_shl v (14#u32).bv)))
        (WasmSimd128.u32x4_shr v (3#u32).bv)).lane32 k = sigma0_32 (v.lane32 k) := by
    intro v k
    simp only [lane32_xor, lane32_shr, lane32_shl]
    exact sigma0_shifts _
  congr 1
  exact ext32 _ _ (fun k => by
    rw [key]
    match k with
    | 0 => rw [Q_lane0, Q_lane0, Arm256.sigma0_eq]
    | 1 => rw [Q_lane1, Q_lane1, Arm256.sigma0_eq]
    | 2 => rw [Q_lane2, Q_lane2, Arm256.sigma0_eq]
    | 3 => rw [Q_lane3, Q_lane3, Arm256.sigma0_eq])

/-- σ1 of two words, each given twice: lanes 0 and 2 hold the results. -/
theorem small_sigma1_pair_eq (p q : UInt32) :
    ∃ r, hw.wasm32.sha256.small_sigma1_pair (Q p p q q) = ok r ∧
      r.lane32 0 = (Sha256.sigma1 p).toBitVec ∧ r.lane32 2 = (Sha256.sigma1 q).toBitVec := by
  unfold hw.wasm32.sha256.small_sigma1_pair
  simp only [core.core_arch.wasm32.simd128.u32x4_shr, core.core_arch.wasm32.simd128.u64x2_shr,
    core.core_arch.wasm32.simd128.v128_xor, bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [lane32_xor, lane32_shr, Q_lane0, ← Arm256.sigma1_eq, ← sigma1_doubled]
    rfl
  · rw [lane32_xor, lane32_shr, Q_lane2, ← Arm256.sigma1_eq, ← sigma1_doubled]
    rfl

theorem zero_eq : hw.wasm32.sha256.ZERO = ok (Q 0 0 0 0) := by
  rw [hw.wasm32.sha256.ZERO, u32x4_Q]
  rfl

theorem sch_next (M : Block32) (j : Nat) :
    sch M (j + 16) = sch M j + sch M (j + 9) + Sha256.sigma0 (sch M (j + 1)) +
      Sha256.sigma1 (sch M (j + 14)) := by
  rw [C256.sch_ge M (j + 16) (by omega), show j + 16 - 2 = j + 14 by omega,
    show j + 16 - 7 = j + 9 by omega, show j + 16 - 15 = j + 1 by omega,
    show j + 16 - 16 = j by omega]
  ac_rfl

/-- The sixteen schedule words from `W_t` give `W_{t+16}` to `W_{t+19}`. -/
theorem next_words_spec (M : Block32) (t a b c e : Nat) (ha : a = t + 4) (hb : b = t + 8)
    (hc : c = t + 12) (he : e = t + 16) :
    hw.wasm32.sha256.next_words (W4 M t) (W4 M a) (W4 M b) (W4 M c) = ok (W4 M e) := by
  subst ha hb hc he
  unfold hw.wasm32.sha256.next_words
  simp only [W4, shuffle_1234, shuffle_2233, shuffle_0011, small_sigma0_eq, add_Q, zero_eq, bind_ok]
  obtain ⟨low, el, l0, l2⟩ := small_sigma1_pair_eq (sch M (t + 12 + 2)) (sch M (t + 12 + 3))
  simp only [el, bind_ok, shuffle_0244 low _ _ l0 l2, add_Q, shuffle_0011, UInt32.add_zero]
  have e0 := sch_next M t
  have e1 := sch_next M (t + 1)
  have e2 := sch_next M (t + 2)
  have e3 := sch_next M (t + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e0 e1 e2 e3 ⊢
  rw [← e0, ← e1]
  obtain ⟨high, eh, h0, h2⟩ := small_sigma1_pair_eq (sch M (t + 16)) (sch M (t + 17))
  simp only [eh, bind_ok, shuffle_4402 high _ _ h0 h2, add_Q, UInt32.add_zero, e2, e3]

/-- Words `4 i` to `4 i + 3` of the block, big-endian, from its bytes `16 i` to `16 i + 15`. -/
theorem load_words_spec (s : Slice Std.U8) (hs : s.length = 64) (i : Std.Usize) (hi : i.val < 4) :
    hw.wasm32.sha256.load_words s i ⦃ r => r = W4 (blockOf s.val) (4 * i.val) ⦄ := by
  unfold hw.wasm32.sha256.load_words
  step with SimdLoad.load_bytes_spec s i (by omega) as ⟨v, hv⟩
  subst hv
  unfold core.core_arch.wasm32.simd128.i8x16_shuffle
  simp only
  rw [dite_eq_left (by decide), WP.spec_ok]
  have hl : 64 ≤ s.val.length := by scalar_tac
  simp only [W4, Q, word_bits s.val hl (4 * i.val) (by omega),
    word_bits s.val hl (4 * i.val + 1) (by omega), word_bits s.val hl (4 * i.val + 2) (by omega),
    word_bits s.val hl (4 * i.val + 3) (by omega), Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc,
    Nat.reduceMul, Nat.reduceAdd]
  exact SimdLoad.reverse32 (fun k => s.val.getD (16 * i.val + k) 0#u8) _ (by decide)

/-! ## The rounds -/

theorem round_spec (v : sha2_hmac.sha256.Vars) (kw : Std.U32) (Kt Wt : UInt32)
    (hkw : w32 kw = Wt + Kt) (hbc : BcOk v) :
    sha256.round v kw ⦃ v' => vars v' = Sha256.round (vars v) Kt Wt ∧ BcOk v' ⦄ := by
  rw [sha256.round.host_eq]
  exact C256.round_spec v kw Kt Wt (by rw [hkw, UInt32.add_comm]) hbc

theorem K_index (j : Std.Usize) (t : Nat) (ht : j.val = t) (h : t < 64) :
    Array.index_usize sha256.K j ⦃ k => w32 k = kk t ⦄ := by
  subst ht
  rw [sha256.K.host_eq, index_ok _ _ (by scalar_tac), WP.spec_ok, kk,
    getElem!_pos _ _ (by scalar_tac), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]

/-- The rounds and schedule words before round `t`. -/
def At (H : Sha256.HashValue) (M : Block32) (t : Nat) (v : sha2_hmac.sha256.Vars) : Prop :=
  vars v = Sha256.rounds t H M ∧ BcOk v

theorem four_rounds_spec (H : Sha256.HashValue) (M : Block32) (v : sha2_hmac.sha256.Vars)
    (t u : Nat) (tu : Std.Usize) (htu : tu.val = t) (hu : u = t + 4) (hle : u ≤ 64)
    (h : At H M t v) :
    hw.wasm32.sha256.four_rounds v sha256.K (W4 M t) tu ⦃ v' => At H M u v' ⦄ := by
  subst hu
  obtain ⟨hv, hbc⟩ := h
  unfold hw.wasm32.sha256.four_rounds
  step with K_index tu t htu (by omega) as ⟨k0, hk0⟩
  step as ⟨i1, hi1⟩
  step with K_index i1 (t + 1) (by rw [hi1, htu]) (by omega) as ⟨k1, hk1⟩
  step as ⟨i2, hi2⟩
  step with K_index i2 (t + 2) (by rw [hi2, htu]) (by omega) as ⟨k2, hk2⟩
  step as ⟨i3, hi3⟩
  step with K_index i3 (t + 3) (by rw [hi3, htu]) (by omega) as ⟨k3, hk3⟩
  simp only [u32x4_Q, W4, add_Q, bind_ok, hk0, hk1, hk2, hk3]
  step with extract_lane 0#usize (by decide) as ⟨w0, hw0⟩
  step with round_spec v w0 (kk t) (sch M t) hw0 hbc as ⟨v1, hv1, hb1⟩
  step with extract_lane 1#usize (by decide) as ⟨w1, hw1⟩
  step with round_spec v1 w1 (kk (t + 1)) (sch M (t + 1)) hw1 hb1 as ⟨v2, hv2, hb2⟩
  step with extract_lane 2#usize (by decide) as ⟨w2, hw2⟩
  step with round_spec v2 w2 (kk (t + 2)) (sch M (t + 2)) hw2 hb2 as ⟨v3, hv3, hb3⟩
  step with extract_lane 3#usize (by decide) as ⟨w3, hw3⟩
  step with round_spec v3 w3 (kk (t + 3)) (sch M (t + 3)) hw3 hb3 as ⟨v4, hv4, hb4⟩
  refine ⟨?_, hb4⟩
  rw [hv4, hv3, hv2, hv1, hv, show t + 4 = t + 3 + 1 from rfl, rounds_succ' H M (t + 3) (by omega),
    show t + 3 = t + 2 + 1 from rfl, rounds_succ' H M (t + 2) (by omega),
    show t + 2 = t + 1 + 1 from rfl, rounds_succ' H M (t + 1) (by omega),
    rounds_succ' H M t (by omega)]

/-- The sixteen schedule words from `W_t`, in four vectors. -/
def X (M : Block32) (t : Nat) : Std.Array V128 4#usize :=
  Array.make 4#usize [W4 M t, W4 M (t + 4), W4 M (t + 8), W4 M (t + 12)] (by simp)

theorem X0 (M : Block32) (t : Nat) : Array.index_usize (X M t) 0#usize = ok (W4 M t) :=
  make_get _ _ _ (by simp [usize_val])
theorem X1 (M : Block32) (t : Nat) : Array.index_usize (X M t) 1#usize = ok (W4 M (t + 4)) :=
  make_get _ _ _ (by simp [usize_val])
theorem X2 (M : Block32) (t : Nat) : Array.index_usize (X M t) 2#usize = ok (W4 M (t + 8)) :=
  make_get _ _ _ (by simp [usize_val])
theorem X3 (M : Block32) (t : Nat) : Array.index_usize (X M t) 3#usize = ok (W4 M (t + 12)) :=
  make_get _ _ _ (by simp [usize_val])

theorem sixteen_rounds_spec (H : Sha256.HashValue) (M : Block32) (v : sha2_hmac.sha256.Vars)
    (t u : Nat) (tu : Std.Usize) (htu : tu.val = t) (hu : u = t + 16) (hle : u ≤ 64)
    (h : At H M t v) :
    hw.wasm32.sha256.sixteen_rounds v sha256.K (X M t) tu ⦃ v' x' =>
      At H M u v' ∧ x' = X M u ⦄ := by
  subst hu
  unfold hw.wasm32.sha256.sixteen_rounds
  simp only [X0, X1, X2, X3, bind_ok]
  step with four_rounds_spec H M v t (t + 4) tu htu rfl (by omega) h as ⟨v1, h1⟩
  rw [next_words_spec M t (t + 4) (t + 8) (t + 12) (t + 16) rfl rfl rfl rfl, bind_ok]
  step as ⟨i, hi⟩
  step with four_rounds_spec H M v1 (t + 4) (t + 8) i (by rw [hi, htu]) rfl (by omega) h1
    as ⟨v2, h2⟩
  rw [next_words_spec M (t + 4) (t + 8) (t + 12) (t + 16) (t + 20) rfl rfl rfl rfl, bind_ok]
  step as ⟨j, hj⟩
  step with four_rounds_spec H M v2 (t + 8) (t + 12) j (by rw [hj, htu]) rfl (by omega) h2
    as ⟨v3, h3⟩
  rw [next_words_spec M (t + 8) (t + 12) (t + 16) (t + 20) (t + 24) rfl rfl rfl rfl, bind_ok]
  step as ⟨l, hl⟩
  step with four_rounds_spec H M v3 (t + 12) (t + 16) l (by rw [hl, htu]) rfl (by omega) h3
    as ⟨v4, h4⟩
  rw [next_words_spec M (t + 12) (t + 16) (t + 20) (t + 24) (t + 28) rfl rfl rfl rfl, bind_ok,
    WP.spec_ok]
  exact ⟨h4, rfl⟩

/-! ## Blocks -/

theorem words_eq (s : Slice Std.U8) (hs : s.length = 64) (i : Std.Usize) (hi : i.val < 4) :
    hw.wasm32.sha256.load_words s i = ok (W4 (blockOf s.val) (4 * i.val)) :=
  eq_ok (load_words_spec s hs i hi)

/-- `compress_vectors` compresses the block whose schedule's first sixteen words it is given. -/
theorem compress_vectors_spec (state : Array Std.U32 8#usize) (M : Block32) :
    hw.wasm32.sha256.compress_vectors state (X M 0) ⦃ r =>
      hv r = Sha256.compress (hv state) M ⦄ := by
  unfold hw.wasm32.sha256.compress_vectors
  simp only [core.hint.black_box, bind_ok]
  rw [sha256.Vars.new.host_eq]
  step with C256.vars_new_spec state as ⟨v0, hv0, hb0⟩
  have h0 : At (hv state) M 0 v0 := ⟨by rw [C256.rounds_zero, hv0], hb0⟩
  step with sixteen_rounds_spec (hv state) M v0 0 16 0#usize rfl rfl (by decide) h0 as ⟨v1, x1, h1, hx1⟩
  subst hx1
  step with sixteen_rounds_spec (hv state) M v1 16 32 16#usize rfl rfl (by decide) h1 as ⟨v2, x2, h2, hx2⟩
  subst hx2
  step with sixteen_rounds_spec (hv state) M v2 32 48 32#usize rfl rfl (by decide) h2 as ⟨v3, x3, h3, hx3⟩
  subst hx3
  simp only [X0, X1, X2, X3, bind_ok]
  step with four_rounds_spec (hv state) M v3 48 52 48#usize rfl rfl (by decide) h3 as ⟨v4, h4⟩
  step with four_rounds_spec (hv state) M v4 52 56 52#usize rfl rfl (by decide) h4 as ⟨v5, h5⟩
  step with four_rounds_spec (hv state) M v5 56 60 56#usize rfl rfl (by decide) h5 as ⟨v6, h6⟩
  step with four_rounds_spec (hv state) M v6 60 64 60#usize rfl rfl (by decide) h6 as ⟨v7, h7⟩
  rw [sha256.Vars.add_to.host_eq]
  exact C256.vars_add_to_spec v7 state M h7.1 h7.2

theorem compress_block_spec (state : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    hw.wasm32.sha256.compress_block state block ⦃ r =>
      hv r = Sha256.compress (hv state) (blockOf block.val) ⦄ := by
  have hl : (Array.to_slice block).length = 64 := by simp [Slice.length, Array.val_to_slice]
  unfold hw.wasm32.sha256.compress_block
  simp only [lift_eq, bind_ok, words_eq _ hl 0#usize (by decide), words_eq _ hl 1#usize (by decide),
    words_eq _ hl 2#usize (by decide), words_eq _ hl 3#usize (by decide), Array.val_to_slice]
  exact compress_vectors_spec state (blockOf block.val)

/-- `compress_words` compresses the block of its sixteen words. -/
theorem compress_words_spec (state : Array Std.U32 8#usize) (w : Array Std.U32 16#usize) :
    hw.wasm32.sha256.compress_words state w ⦃ r =>
      hv r = Sha256.compress (hv state) (C256.wb w) ⦄ := by
  have hlen : w.val.length = 16 := by scalar_tac
  unfold hw.wasm32.sha256.compress_words
  simp only [index_ok w _ (by decide : (0#usize).val < 16),
    index_ok w _ (by decide : (1#usize).val < 16), index_ok w _ (by decide : (2#usize).val < 16),
    index_ok w _ (by decide : (3#usize).val < 16), index_ok w _ (by decide : (4#usize).val < 16),
    index_ok w _ (by decide : (5#usize).val < 16), index_ok w _ (by decide : (6#usize).val < 16),
    index_ok w _ (by decide : (7#usize).val < 16), index_ok w _ (by decide : (8#usize).val < 16),
    index_ok w _ (by decide : (9#usize).val < 16), index_ok w _ (by decide : (10#usize).val < 16),
    index_ok w _ (by decide : (11#usize).val < 16), index_ok w _ (by decide : (12#usize).val < 16),
    index_ok w _ (by decide : (13#usize).val < 16), index_ok w _ (by decide : (14#usize).val < 16),
    index_ok w _ (by decide : (15#usize).val < 16), u32x4_Q, bind_ok]
  have hX : ∀ t, t < 16 → w32 (w.val[t]!) = sch (C256.wb w) t := by
    intro t ht
    rw [C256.sch_lt _ _ ht]
    simp only [C256.wb, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show t < w.val.length by omega), Option.getD_some,
      getElem!_pos w.val t (by omega)]
  have e : Array.make 4#usize [Q (w32 w.val[0]!) (w32 w.val[1]!) (w32 w.val[2]!) (w32 w.val[3]!),
      Q (w32 w.val[4]!) (w32 w.val[5]!) (w32 w.val[6]!) (w32 w.val[7]!),
      Q (w32 w.val[8]!) (w32 w.val[9]!) (w32 w.val[10]!) (w32 w.val[11]!),
      Q (w32 w.val[12]!) (w32 w.val[13]!) (w32 w.val[14]!) (w32 w.val[15]!)] (by simp) =
      X (C256.wb w) 0 := by
    simp only [X, W4, hX _ (by decide : 0 < 16), hX _ (by decide : 1 < 16),
      hX _ (by decide : 2 < 16), hX _ (by decide : 3 < 16), hX _ (by decide : 4 < 16),
      hX _ (by decide : 5 < 16), hX _ (by decide : 6 < 16), hX _ (by decide : 7 < 16),
      hX _ (by decide : 8 < 16), hX _ (by decide : 9 < 16), hX _ (by decide : 10 < 16),
      hX _ (by decide : 11 < 16), hX _ (by decide : 12 < 16), hX _ (by decide : 13 < 16),
      hX _ (by decide : 14 < 16), hX _ (by decide : 15 < 16), Nat.zero_add, Nat.reduceAdd]
  simp only [usize_val] at e ⊢
  rw [e]
  exact compress_vectors_spec state (C256.wb w)

/-- The loop over the blocks folds the compression over them. -/
theorem loop_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (s2 : Slice (Array Std.U8 64#usize))
    (hs2 : s2.val = (List.finRange (data.val.length / 64)).map (chunkOf 64#usize data.val)) :
    hw.wasm32.sha256_compress_loop ⟨s2, 0⟩ state ⦃ r =>
      hv r = Hk (hv state) (data.val.map w8) s2.val.length ⦄ := by
  unfold hw.wasm32.sha256_compress_loop
  apply loop.spec_decr_nat (fun x => s2.val.length - x.1.i)
    (fun x => ∃ k, k ≤ s2.val.length ∧ x.1 = ⟨s2, k⟩ ∧
      hv x.2 = Hk (hv state) (data.val.map w8) k)
  · rintro ⟨it, st⟩ ⟨k, hkl, hit, hst⟩
    simp only at hit hst
    subst hit
    dsimp only
    unfold hw.wasm32.sha256_compress_loop.body
    by_cases hlt : k < s2.val.length
    · have hblk : blockOf (s2.val[k]).val = Model.block32 (data.val.map w8) k := by
        rw [← C256.blockOf_window]
        congr 1
        simp [hs2, chunkOf, Array.from_val, usize_val]
      rw [next_some s2 k hlt, bind_ok, uncurry_apply_pair]
      step with compress_block_spec st (s2.val[k]) as ⟨st', hst'⟩
      refine ⟨⟨k + 1, by omega, rfl, ?_⟩, Nat.sub_lt_sub_left hlt (Nat.lt_succ_self k)⟩
      rw [hst', hst, hblk, Hk, Hk, C256.fold_range_succ]
    · step with next_none_spec s2 k (by omega) as ⟨o, it', ho, hit'⟩
      subst ho hit'
      simp only [WP.spec_ok]
      have : k = s2.val.length := by omega
      subst this
      exact hst
  · exact ⟨0, Nat.zero_le _, rfl, by simp [Hk]⟩

/-- `sha256_compress` folds the specification's compression over the 64-byte blocks. -/
theorem sha256_compress_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (hn : data.length % 64 = 0) :
    hw.wasm32.sha256_compress state data ⦃ r =>
      hv r = (Model.blocks32 (data.val.map w8)).foldl Sha256.compress (hv state) ⦄ := by
  unfold hw.wasm32.sha256_compress
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  step as ⟨b, hb⟩
  have : b = true := by simp [hb, hL, Slice.len, hn]
  subst this
  step
  simp only [core.slice.Slice.as_chunks,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  simp only [usize_val, show ¬ (64 = 0) by decide, ite_false, bind_ok, uncurry_apply_pair]
  refine WP.spec_mono (loop_spec state data
    (Slice.from ((List.finRange (data.val.length / 64)).map (chunkOf 64#usize data.val))
      (by simp; scalar_tac)) (by simp)) fun r hr => ?_
  refine Eq.trans hr ?_
  simp only [Hk, Model.blocks32, Slice.from_val, List.length_map, List.length_finRange]

end Sha2Hmac.Simd256
