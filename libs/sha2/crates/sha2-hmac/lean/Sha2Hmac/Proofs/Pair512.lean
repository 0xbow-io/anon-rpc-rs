import Sha2Hmac.Proofs.Hw512

/-!
# The paired SHA-512 instruction kernel

`hw.aarch64.sha512_compress_pair` (`src/hw/aarch64.rs`) compresses one block into each of two
states, each step of one chain followed by the same step of the other. Each chain's registers
follow `Hw512`'s single-block kernel: the same `rounds2` and `next_words` calls, interleaved, and
`add_store` adds the saved hash value back. So each returned state is the specification's
compression of its own state and block.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac ArmA64
open core.core_arch.arm_shared.neon

namespace Sha2Hmac.Hw512

open Arm512 (L)
open C512 (sch hv blockOf)
open Hw256 (usize_val update_ok getD_set_ne getD_set_eq)

theorem st_ab (s : Array Std.U64 8#usize) :
    lanes64 (s.val.getD 0 0#u64).bv (s.val.getD 1 0#u64).bv = HAB (hv s) := by
  simp only [HAB, L, hv, Vector.getElem_ofFn, w64_bv]

theorem st_cd (s : Array Std.U64 8#usize) :
    lanes64 (s.val.getD 2 0#u64).bv (s.val.getD 3 0#u64).bv = HCD (hv s) := by
  simp only [HCD, L, hv, Vector.getElem_ofFn, w64_bv]

theorem st_ef (s : Array Std.U64 8#usize) :
    lanes64 (s.val.getD 4 0#u64).bv (s.val.getD 5 0#u64).bv = HEF (hv s) := by
  simp only [HEF, L, hv, Vector.getElem_ofFn, w64_bv]

theorem st_gh (s : Array Std.U64 8#usize) :
    lanes64 (s.val.getD 6 0#u64).bv (s.val.getD 7 0#u64).bv = HGH (hv s) := by
  simp only [HGH, L, hv, Vector.getElem_ofFn, w64_bv]

/-- `add_store2` adds the pair `L a b` to words `i` and `i + 1` of `state`. -/
theorem add_store2_spec (state : Array Std.U64 8#usize) (i : Std.Usize) (hi : i.val + 1 < 8)
    (a b : UInt64) :
    hw.aarch64.sha512.add_store2 state i (L a b) ⦃ r =>
      r.val = (state.val.set i.val ⟨(a + w64 (state.val.getD i.val 0#u64)).toBitVec⟩).set
        (i.val + 1) ⟨(b + w64 (state.val.getD (i.val + 1) 0#u64)).toBitVec⟩ ⦄ := by
  unfold hw.aarch64.sha512.add_store2
  rw [idx_getD state i (by omega)]
  simp only [bind_ok]
  step as ⟨i2, hi2⟩
  rw [idx_getD state i2 (by scalar_tac)]
  have e : lanes64 (state.val.getD i.val 0#u64).bv (state.val.getD i2.val 0#u64).bv =
      L (w64 (state.val.getD i.val 0#u64)) (w64 (state.val.getD i2.val 0#u64)) := rfl
  simp only [bind_ok, u64x2_make, generated.vaddq_u64, e, Arm512.vadd_L, lane64_0, lane64_1]
  rw [update_ok state i _ (by scalar_tac)]
  simp only [bind_ok]
  rw [update_ok _ i2 _ (by scalar_tac), WP.spec_ok]
  simp only [Array.set_val_eq, hi2]

/-- `add_store` adds the registers after round 80 to the hash value they started from. -/
theorem add_store_spec (state : Array Std.U64 8#usize) (M : Block64) (a c e g : uint64x2_t)
    (ha : a = AB (Sha512.rounds 80 (hv state) M)) (hc : c = CD (Sha512.rounds 80 (hv state) M))
    (he : e = EF (Sha512.rounds 80 (hv state) M)) (hg : g = GH (Sha512.rounds 80 (hv state) M)) :
    hw.aarch64.sha512.add_store state (Array.make 4#usize [a, c, e, g]) ⦃ r =>
      hv r = Sha512.compress (hv state) M ⦄ := by
  subst ha hc he hg
  unfold hw.aarch64.sha512.add_store
  simp only [make4_0, make4_1, make4_2, make4_3, bind_ok, AB, CD, EF, GH]
  step with add_store2_spec state 0#usize (by decide) _ _ as ⟨s1, h1⟩
  step with add_store2_spec s1 2#usize (by decide) _ _ as ⟨s2, h2⟩
  step with add_store2_spec s2 4#usize (by decide) _ _ as ⟨s3, h3⟩
  step with add_store2_spec s3 6#usize (by decide) _ _ as ⟨s4, h4⟩
  have hlen : state.val.length = 8 := by scalar_tac
  apply Vector.ext
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hv, Vector.getElem_ofFn, h4, h3, h2, h1, usize_val, getD_set_ne, getD_set_eq,
      List.length_set, hlen, w64, UInt64.ofBitVec_toBitVec, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, Nat.reduceLT, Nat.reduceAdd, Sha512.compress] <;>
    rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
/-- `block_pair` compresses `block_a` into `state_a` and `block_b` into `state_b`. -/
theorem block_pair_spec (state_a : Array Std.U64 8#usize) (block_a : Slice Std.U8)
    (state_b : Array Std.U64 8#usize) (block_b : Slice Std.U8) (hla : block_a.length = 128)
    (hlb : block_b.length = 128) :
    hw.aarch64.sha512.block_pair state_a block_a state_b block_b ⦃ ra rb =>
      hv ra = Sha512.compress (hv state_a) (blockOf block_a.val) ∧
        hv rb = Sha512.compress (hv state_b) (blockOf block_b.val) ⦄ := by
  unfold hw.aarch64.sha512.block_pair
  simp (maxSteps := 4000000) only [core.hint.black_box, hw.aarch64.K512, bind_ok,
    idx_getD state_a 0#usize (by decide), idx_getD state_a 1#usize (by decide),
    idx_getD state_a 2#usize (by decide), idx_getD state_a 3#usize (by decide),
    idx_getD state_a 4#usize (by decide), idx_getD state_a 5#usize (by decide),
    idx_getD state_a 6#usize (by decide), idx_getD state_a 7#usize (by decide),
    idx_getD state_b 0#usize (by decide), idx_getD state_b 1#usize (by decide),
    idx_getD state_b 2#usize (by decide), idx_getD state_b 3#usize (by decide),
    idx_getD state_b 4#usize (by decide), idx_getD state_b 5#usize (by decide),
    idx_getD state_b 6#usize (by decide), idx_getD state_b 7#usize (by decide),
    u64x2_make, usize_val, st_ab, st_cd, st_ef, st_gh]
  step with words_spec _ hla 0#usize (by decide) as ⟨s0, h_s0⟩
  step with words_spec _ hla 1#usize (by decide) as ⟨s1, h_s1⟩
  step with words_spec _ hla 2#usize (by decide) as ⟨s2, h_s2⟩
  step with words_spec _ hla 3#usize (by decide) as ⟨s3, h_s3⟩
  step with words_spec _ hla 4#usize (by decide) as ⟨s4, h_s4⟩
  step with words_spec _ hla 5#usize (by decide) as ⟨s5, h_s5⟩
  step with words_spec _ hla 6#usize (by decide) as ⟨s6, h_s6⟩
  step with words_spec _ hla 7#usize (by decide) as ⟨s7, h_s7⟩
  step with words_spec _ hlb 0#usize (by decide) as ⟨r0, h_r0⟩
  step with words_spec _ hlb 1#usize (by decide) as ⟨r1, h_r1⟩
  step with words_spec _ hlb 2#usize (by decide) as ⟨r2, h_r2⟩
  step with words_spec _ hlb 3#usize (by decide) as ⟨r3, h_r3⟩
  step with words_spec _ hlb 4#usize (by decide) as ⟨r4, h_r4⟩
  step with words_spec _ hlb 5#usize (by decide) as ⟨r5, h_r5⟩
  step with words_spec _ hlb 6#usize (by decide) as ⟨r6, h_r6⟩
  step with words_spec _ hlb 7#usize (by decide) as ⟨r7, h_r7⟩
  simp only [usize_val, Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at h_s0 h_s1 h_s2 h_s3 h_s4 h_s5 h_s6 h_s7 h_r0 h_r1 h_r2 h_r3 h_r4 h_r5 h_r6 h_r7
  generalize blockOf block_a.val = MbA at h_s0 h_s1 h_s2 h_s3 h_s4 h_s5 h_s6 h_s7 ⊢
  generalize blockOf block_b.val = MbB at h_r0 h_r1 h_r2 h_r3 h_r4 h_r5 h_r6 h_r7 ⊢
  have hA0a : HAB (hv state_a) = AB (Sha512.rounds 0 (hv state_a) MbA) := by
    simp [HAB, AB, C512.rounds_zero, Sha512.Vars.ofHash]
  have hC0a : HCD (hv state_a) = CD (Sha512.rounds 0 (hv state_a) MbA) := by
    simp [HCD, CD, C512.rounds_zero, Sha512.Vars.ofHash]
  have hE0a : HEF (hv state_a) = EF (Sha512.rounds 0 (hv state_a) MbA) := by
    simp [HEF, EF, C512.rounds_zero, Sha512.Vars.ofHash]
  have hG0a : HGH (hv state_a) = GH (Sha512.rounds 0 (hv state_a) MbA) := by
    simp [HGH, GH, C512.rounds_zero, Sha512.Vars.ofHash]
  have hA0b : HAB (hv state_b) = AB (Sha512.rounds 0 (hv state_b) MbB) := by
    simp [HAB, AB, C512.rounds_zero, Sha512.Vars.ofHash]
  have hC0b : HCD (hv state_b) = CD (Sha512.rounds 0 (hv state_b) MbB) := by
    simp [HCD, CD, C512.rounds_zero, Sha512.Vars.ofHash]
  have hE0b : HEF (hv state_b) = EF (Sha512.rounds 0 (hv state_b) MbB) := by
    simp [HEF, EF, C512.rounds_zero, Sha512.Vars.ofHash]
  have hG0b : HGH (hv state_b) = GH (Sha512.rounds 0 (hv state_b) MbB) := by
    simp [HGH, GH, C512.rounds_zero, Sha512.Vars.ofHash]
  step with rounds2_spec (hv state_a) MbA 0 2 rfl (by omega) 0#usize rfl _ _ _ _ _
    hA0a hC0a hE0a hG0a h_s0
    as ⟨cd1, gh1, h_cd1, h_gh1⟩
  step with rounds2_spec (hv state_b) MbB 0 2 rfl (by omega) 0#usize rfl _ _ _ _ _
    hA0b hC0b hE0b hG0b h_r0
    as ⟨rs1, vw1, h_rs1, h_vw1⟩
  step as ⟨u_i16, h_u_i16⟩
  step with rounds2_spec (hv state_a) MbA 2 4 rfl (by omega) u_i16 (by scalar_tac) _ _ _ _ _
    h_gh1 (hA0a.trans (AB_CD (hv state_a) MbA 0 2 rfl (by omega))) h_cd1 (hE0a.trans (EF_GH (hv state_a) MbA 0 2 rfl (by omega))) h_s1
    as ⟨ab1, ef1, h_ab1, h_ef1⟩
  step with rounds2_spec (hv state_b) MbB 2 4 rfl (by omega) u_i16 (by scalar_tac) _ _ _ _ _
    h_vw1 (hA0b.trans (AB_CD (hv state_b) MbB 0 2 rfl (by omega))) h_rs1 (hE0b.trans (EF_GH (hv state_b) MbB 0 2 rfl (by omega))) h_r1
    as ⟨pq1, tu1, h_pq1, h_tu1⟩
  step as ⟨u_i17, h_u_i17⟩
  step with rounds2_spec (hv state_a) MbA 4 6 rfl (by omega) u_i17 (by scalar_tac) _ _ _ _ _
    h_ef1 (h_gh1.trans (AB_CD (hv state_a) MbA 2 4 rfl (by omega))) h_ab1 (h_cd1.trans (EF_GH (hv state_a) MbA 2 4 rfl (by omega))) h_s2
    as ⟨gh2, cd2, h_gh2, h_cd2⟩
  step with rounds2_spec (hv state_b) MbB 4 6 rfl (by omega) u_i17 (by scalar_tac) _ _ _ _ _
    h_tu1 (h_vw1.trans (AB_CD (hv state_b) MbB 2 4 rfl (by omega))) h_pq1 (h_rs1.trans (EF_GH (hv state_b) MbB 2 4 rfl (by omega))) h_r2
    as ⟨vw2, rs2, h_vw2, h_rs2⟩
  step as ⟨u_i18, h_u_i18⟩
  step with rounds2_spec (hv state_a) MbA 6 8 rfl (by omega) u_i18 (by scalar_tac) _ _ _ _ _
    h_cd2 (h_ef1.trans (AB_CD (hv state_a) MbA 4 6 rfl (by omega))) h_gh2 (h_ab1.trans (EF_GH (hv state_a) MbA 4 6 rfl (by omega))) h_s3
    as ⟨ef2, ab2, h_ef2, h_ab2⟩
  step with rounds2_spec (hv state_b) MbB 6 8 rfl (by omega) u_i18 (by scalar_tac) _ _ _ _ _
    h_rs2 (h_tu1.trans (AB_CD (hv state_b) MbB 4 6 rfl (by omega))) h_vw2 (h_pq1.trans (EF_GH (hv state_b) MbB 4 6 rfl (by omega))) h_r3
    as ⟨tu2, pq2, h_tu2, h_pq2⟩
  step as ⟨u_i19, h_u_i19⟩
  step with rounds2_spec (hv state_a) MbA 8 10 rfl (by omega) u_i19 (by scalar_tac) _ _ _ _ _
    h_ab2 (h_cd2.trans (AB_CD (hv state_a) MbA 6 8 rfl (by omega))) h_ef2 (h_gh2.trans (EF_GH (hv state_a) MbA 6 8 rfl (by omega))) h_s4
    as ⟨cd3, gh3, h_cd3, h_gh3⟩
  step with rounds2_spec (hv state_b) MbB 8 10 rfl (by omega) u_i19 (by scalar_tac) _ _ _ _ _
    h_pq2 (h_rs2.trans (AB_CD (hv state_b) MbB 6 8 rfl (by omega))) h_tu2 (h_vw2.trans (EF_GH (hv state_b) MbB 6 8 rfl (by omega))) h_r4
    as ⟨rs3, vw3, h_rs3, h_vw3⟩
  step as ⟨u_i20, h_u_i20⟩
  step with rounds2_spec (hv state_a) MbA 10 12 rfl (by omega) u_i20 (by scalar_tac) _ _ _ _ _
    h_gh3 (h_ab2.trans (AB_CD (hv state_a) MbA 8 10 rfl (by omega))) h_cd3 (h_ef2.trans (EF_GH (hv state_a) MbA 8 10 rfl (by omega))) h_s5
    as ⟨ab3, ef3, h_ab3, h_ef3⟩
  step with rounds2_spec (hv state_b) MbB 10 12 rfl (by omega) u_i20 (by scalar_tac) _ _ _ _ _
    h_vw3 (h_pq2.trans (AB_CD (hv state_b) MbB 8 10 rfl (by omega))) h_rs3 (h_tu2.trans (EF_GH (hv state_b) MbB 8 10 rfl (by omega))) h_r5
    as ⟨pq3, tu3, h_pq3, h_tu3⟩
  step as ⟨u_i21, h_u_i21⟩
  step with rounds2_spec (hv state_a) MbA 12 14 rfl (by omega) u_i21 (by scalar_tac) _ _ _ _ _
    h_ef3 (h_gh3.trans (AB_CD (hv state_a) MbA 10 12 rfl (by omega))) h_ab3 (h_cd3.trans (EF_GH (hv state_a) MbA 10 12 rfl (by omega))) h_s6
    as ⟨gh4, cd4, h_gh4, h_cd4⟩
  step with rounds2_spec (hv state_b) MbB 12 14 rfl (by omega) u_i21 (by scalar_tac) _ _ _ _ _
    h_tu3 (h_vw3.trans (AB_CD (hv state_b) MbB 10 12 rfl (by omega))) h_pq3 (h_rs3.trans (EF_GH (hv state_b) MbB 10 12 rfl (by omega))) h_r6
    as ⟨vw4, rs4, h_vw4, h_rs4⟩
  step as ⟨u_i22, h_u_i22⟩
  step with rounds2_spec (hv state_a) MbA 14 16 rfl (by omega) u_i22 (by scalar_tac) _ _ _ _ _
    h_cd4 (h_ef3.trans (AB_CD (hv state_a) MbA 12 14 rfl (by omega))) h_gh4 (h_ab3.trans (EF_GH (hv state_a) MbA 12 14 rfl (by omega))) h_s7
    as ⟨ef4, ab4, h_ef4, h_ab4⟩
  step with rounds2_spec (hv state_b) MbB 14 16 rfl (by omega) u_i22 (by scalar_tac) _ _ _ _ _
    h_rs4 (h_tu3.trans (AB_CD (hv state_b) MbB 12 14 rfl (by omega))) h_vw4 (h_pq3.trans (EF_GH (hv state_b) MbB 12 14 rfl (by omega))) h_r7
    as ⟨tu4, pq4, h_tu4, h_pq4⟩
  step with next_words_spec MbA 0 2 8 10 14 16 rfl rfl rfl rfl rfl _ _ _ _ _ h_s0 h_s1 h_s4 h_s5 h_s7 as ⟨s01, h_s01⟩
  step with next_words_spec MbA 2 4 10 12 16 18 rfl rfl rfl rfl rfl _ _ _ _ _ h_s1 h_s2 h_s5 h_s6 h_s01 as ⟨s11, h_s11⟩
  step with next_words_spec MbA 4 6 12 14 18 20 rfl rfl rfl rfl rfl _ _ _ _ _ h_s2 h_s3 h_s6 h_s7 h_s11 as ⟨s21, h_s21⟩
  step with next_words_spec MbA 6 8 14 16 20 22 rfl rfl rfl rfl rfl _ _ _ _ _ h_s3 h_s4 h_s7 h_s01 h_s21 as ⟨s31, h_s31⟩
  step with next_words_spec MbA 8 10 16 18 22 24 rfl rfl rfl rfl rfl _ _ _ _ _ h_s4 h_s5 h_s01 h_s11 h_s31 as ⟨s41, h_s41⟩
  step with next_words_spec MbA 10 12 18 20 24 26 rfl rfl rfl rfl rfl _ _ _ _ _ h_s5 h_s6 h_s11 h_s21 h_s41 as ⟨s51, h_s51⟩
  step with next_words_spec MbA 12 14 20 22 26 28 rfl rfl rfl rfl rfl _ _ _ _ _ h_s6 h_s7 h_s21 h_s31 h_s51 as ⟨s61, h_s61⟩
  step with next_words_spec MbA 14 16 22 24 28 30 rfl rfl rfl rfl rfl _ _ _ _ _ h_s7 h_s01 h_s31 h_s41 h_s61 as ⟨s71, h_s71⟩
  step with next_words_spec MbB 0 2 8 10 14 16 rfl rfl rfl rfl rfl _ _ _ _ _ h_r0 h_r1 h_r4 h_r5 h_r7 as ⟨r01, h_r01⟩
  step with next_words_spec MbB 2 4 10 12 16 18 rfl rfl rfl rfl rfl _ _ _ _ _ h_r1 h_r2 h_r5 h_r6 h_r01 as ⟨r11, h_r11⟩
  step with next_words_spec MbB 4 6 12 14 18 20 rfl rfl rfl rfl rfl _ _ _ _ _ h_r2 h_r3 h_r6 h_r7 h_r11 as ⟨r21, h_r21⟩
  step with next_words_spec MbB 6 8 14 16 20 22 rfl rfl rfl rfl rfl _ _ _ _ _ h_r3 h_r4 h_r7 h_r01 h_r21 as ⟨r31, h_r31⟩
  step with next_words_spec MbB 8 10 16 18 22 24 rfl rfl rfl rfl rfl _ _ _ _ _ h_r4 h_r5 h_r01 h_r11 h_r31 as ⟨r41, h_r41⟩
  step with next_words_spec MbB 10 12 18 20 24 26 rfl rfl rfl rfl rfl _ _ _ _ _ h_r5 h_r6 h_r11 h_r21 h_r41 as ⟨r51, h_r51⟩
  step with next_words_spec MbB 12 14 20 22 26 28 rfl rfl rfl rfl rfl _ _ _ _ _ h_r6 h_r7 h_r21 h_r31 h_r51 as ⟨r61, h_r61⟩
  step with next_words_spec MbB 14 16 22 24 28 30 rfl rfl rfl rfl rfl _ _ _ _ _ h_r7 h_r01 h_r31 h_r41 h_r61 as ⟨r71, h_r71⟩
  step with rounds2_spec (hv state_a) MbA 16 18 rfl (by omega) 16#usize rfl _ _ _ _ _
    h_ab4 (h_cd4.trans (AB_CD (hv state_a) MbA 14 16 rfl (by omega))) h_ef4 (h_gh4.trans (EF_GH (hv state_a) MbA 14 16 rfl (by omega))) h_s01
    as ⟨cd5, gh5, h_cd5, h_gh5⟩
  step with rounds2_spec (hv state_b) MbB 16 18 rfl (by omega) 16#usize rfl _ _ _ _ _
    h_pq4 (h_rs4.trans (AB_CD (hv state_b) MbB 14 16 rfl (by omega))) h_tu4 (h_vw4.trans (EF_GH (hv state_b) MbB 14 16 rfl (by omega))) h_r01
    as ⟨rs5, vw5, h_rs5, h_vw5⟩
  step as ⟨u_i23, h_u_i23⟩
  step with rounds2_spec (hv state_a) MbA 18 20 rfl (by omega) u_i23 (by scalar_tac) _ _ _ _ _
    h_gh5 (h_ab4.trans (AB_CD (hv state_a) MbA 16 18 rfl (by omega))) h_cd5 (h_ef4.trans (EF_GH (hv state_a) MbA 16 18 rfl (by omega))) h_s11
    as ⟨ab5, ef5, h_ab5, h_ef5⟩
  step with rounds2_spec (hv state_b) MbB 18 20 rfl (by omega) u_i23 (by scalar_tac) _ _ _ _ _
    h_vw5 (h_pq4.trans (AB_CD (hv state_b) MbB 16 18 rfl (by omega))) h_rs5 (h_tu4.trans (EF_GH (hv state_b) MbB 16 18 rfl (by omega))) h_r11
    as ⟨pq5, tu5, h_pq5, h_tu5⟩
  step as ⟨u_i24, h_u_i24⟩
  step with rounds2_spec (hv state_a) MbA 20 22 rfl (by omega) u_i24 (by scalar_tac) _ _ _ _ _
    h_ef5 (h_gh5.trans (AB_CD (hv state_a) MbA 18 20 rfl (by omega))) h_ab5 (h_cd5.trans (EF_GH (hv state_a) MbA 18 20 rfl (by omega))) h_s21
    as ⟨gh6, cd6, h_gh6, h_cd6⟩
  step with rounds2_spec (hv state_b) MbB 20 22 rfl (by omega) u_i24 (by scalar_tac) _ _ _ _ _
    h_tu5 (h_vw5.trans (AB_CD (hv state_b) MbB 18 20 rfl (by omega))) h_pq5 (h_rs5.trans (EF_GH (hv state_b) MbB 18 20 rfl (by omega))) h_r21
    as ⟨vw6, rs6, h_vw6, h_rs6⟩
  step as ⟨u_i25, h_u_i25⟩
  step with rounds2_spec (hv state_a) MbA 22 24 rfl (by omega) u_i25 (by scalar_tac) _ _ _ _ _
    h_cd6 (h_ef5.trans (AB_CD (hv state_a) MbA 20 22 rfl (by omega))) h_gh6 (h_ab5.trans (EF_GH (hv state_a) MbA 20 22 rfl (by omega))) h_s31
    as ⟨ef6, ab6, h_ef6, h_ab6⟩
  step with rounds2_spec (hv state_b) MbB 22 24 rfl (by omega) u_i25 (by scalar_tac) _ _ _ _ _
    h_rs6 (h_tu5.trans (AB_CD (hv state_b) MbB 20 22 rfl (by omega))) h_vw6 (h_pq5.trans (EF_GH (hv state_b) MbB 20 22 rfl (by omega))) h_r31
    as ⟨tu6, pq6, h_tu6, h_pq6⟩
  step as ⟨u_i26, h_u_i26⟩
  step with rounds2_spec (hv state_a) MbA 24 26 rfl (by omega) u_i26 (by scalar_tac) _ _ _ _ _
    h_ab6 (h_cd6.trans (AB_CD (hv state_a) MbA 22 24 rfl (by omega))) h_ef6 (h_gh6.trans (EF_GH (hv state_a) MbA 22 24 rfl (by omega))) h_s41
    as ⟨cd7, gh7, h_cd7, h_gh7⟩
  step with rounds2_spec (hv state_b) MbB 24 26 rfl (by omega) u_i26 (by scalar_tac) _ _ _ _ _
    h_pq6 (h_rs6.trans (AB_CD (hv state_b) MbB 22 24 rfl (by omega))) h_tu6 (h_vw6.trans (EF_GH (hv state_b) MbB 22 24 rfl (by omega))) h_r41
    as ⟨rs7, vw7, h_rs7, h_vw7⟩
  step as ⟨u_i27, h_u_i27⟩
  step with rounds2_spec (hv state_a) MbA 26 28 rfl (by omega) u_i27 (by scalar_tac) _ _ _ _ _
    h_gh7 (h_ab6.trans (AB_CD (hv state_a) MbA 24 26 rfl (by omega))) h_cd7 (h_ef6.trans (EF_GH (hv state_a) MbA 24 26 rfl (by omega))) h_s51
    as ⟨ab7, ef7, h_ab7, h_ef7⟩
  step with rounds2_spec (hv state_b) MbB 26 28 rfl (by omega) u_i27 (by scalar_tac) _ _ _ _ _
    h_vw7 (h_pq6.trans (AB_CD (hv state_b) MbB 24 26 rfl (by omega))) h_rs7 (h_tu6.trans (EF_GH (hv state_b) MbB 24 26 rfl (by omega))) h_r51
    as ⟨pq7, tu7, h_pq7, h_tu7⟩
  step as ⟨u_i28, h_u_i28⟩
  step with rounds2_spec (hv state_a) MbA 28 30 rfl (by omega) u_i28 (by scalar_tac) _ _ _ _ _
    h_ef7 (h_gh7.trans (AB_CD (hv state_a) MbA 26 28 rfl (by omega))) h_ab7 (h_cd7.trans (EF_GH (hv state_a) MbA 26 28 rfl (by omega))) h_s61
    as ⟨gh8, cd8, h_gh8, h_cd8⟩
  step with rounds2_spec (hv state_b) MbB 28 30 rfl (by omega) u_i28 (by scalar_tac) _ _ _ _ _
    h_tu7 (h_vw7.trans (AB_CD (hv state_b) MbB 26 28 rfl (by omega))) h_pq7 (h_rs7.trans (EF_GH (hv state_b) MbB 26 28 rfl (by omega))) h_r61
    as ⟨vw8, rs8, h_vw8, h_rs8⟩
  step as ⟨u_i29, h_u_i29⟩
  step with rounds2_spec (hv state_a) MbA 30 32 rfl (by omega) u_i29 (by scalar_tac) _ _ _ _ _
    h_cd8 (h_ef7.trans (AB_CD (hv state_a) MbA 28 30 rfl (by omega))) h_gh8 (h_ab7.trans (EF_GH (hv state_a) MbA 28 30 rfl (by omega))) h_s71
    as ⟨ef8, ab8, h_ef8, h_ab8⟩
  step with rounds2_spec (hv state_b) MbB 30 32 rfl (by omega) u_i29 (by scalar_tac) _ _ _ _ _
    h_rs8 (h_tu7.trans (AB_CD (hv state_b) MbB 28 30 rfl (by omega))) h_vw8 (h_pq7.trans (EF_GH (hv state_b) MbB 28 30 rfl (by omega))) h_r71
    as ⟨tu8, pq8, h_tu8, h_pq8⟩
  step with next_words_spec MbA 16 18 24 26 30 32 rfl rfl rfl rfl rfl _ _ _ _ _ h_s01 h_s11 h_s41 h_s51 h_s71 as ⟨s02, h_s02⟩
  step with next_words_spec MbA 18 20 26 28 32 34 rfl rfl rfl rfl rfl _ _ _ _ _ h_s11 h_s21 h_s51 h_s61 h_s02 as ⟨s12, h_s12⟩
  step with next_words_spec MbA 20 22 28 30 34 36 rfl rfl rfl rfl rfl _ _ _ _ _ h_s21 h_s31 h_s61 h_s71 h_s12 as ⟨s22, h_s22⟩
  step with next_words_spec MbA 22 24 30 32 36 38 rfl rfl rfl rfl rfl _ _ _ _ _ h_s31 h_s41 h_s71 h_s02 h_s22 as ⟨s32, h_s32⟩
  step with next_words_spec MbA 24 26 32 34 38 40 rfl rfl rfl rfl rfl _ _ _ _ _ h_s41 h_s51 h_s02 h_s12 h_s32 as ⟨s42, h_s42⟩
  step with next_words_spec MbA 26 28 34 36 40 42 rfl rfl rfl rfl rfl _ _ _ _ _ h_s51 h_s61 h_s12 h_s22 h_s42 as ⟨s52, h_s52⟩
  step with next_words_spec MbA 28 30 36 38 42 44 rfl rfl rfl rfl rfl _ _ _ _ _ h_s61 h_s71 h_s22 h_s32 h_s52 as ⟨s62, h_s62⟩
  step with next_words_spec MbA 30 32 38 40 44 46 rfl rfl rfl rfl rfl _ _ _ _ _ h_s71 h_s02 h_s32 h_s42 h_s62 as ⟨s72, h_s72⟩
  step with next_words_spec MbB 16 18 24 26 30 32 rfl rfl rfl rfl rfl _ _ _ _ _ h_r01 h_r11 h_r41 h_r51 h_r71 as ⟨r02, h_r02⟩
  step with next_words_spec MbB 18 20 26 28 32 34 rfl rfl rfl rfl rfl _ _ _ _ _ h_r11 h_r21 h_r51 h_r61 h_r02 as ⟨r12, h_r12⟩
  step with next_words_spec MbB 20 22 28 30 34 36 rfl rfl rfl rfl rfl _ _ _ _ _ h_r21 h_r31 h_r61 h_r71 h_r12 as ⟨r22, h_r22⟩
  step with next_words_spec MbB 22 24 30 32 36 38 rfl rfl rfl rfl rfl _ _ _ _ _ h_r31 h_r41 h_r71 h_r02 h_r22 as ⟨r32, h_r32⟩
  step with next_words_spec MbB 24 26 32 34 38 40 rfl rfl rfl rfl rfl _ _ _ _ _ h_r41 h_r51 h_r02 h_r12 h_r32 as ⟨r42, h_r42⟩
  step with next_words_spec MbB 26 28 34 36 40 42 rfl rfl rfl rfl rfl _ _ _ _ _ h_r51 h_r61 h_r12 h_r22 h_r42 as ⟨r52, h_r52⟩
  step with next_words_spec MbB 28 30 36 38 42 44 rfl rfl rfl rfl rfl _ _ _ _ _ h_r61 h_r71 h_r22 h_r32 h_r52 as ⟨r62, h_r62⟩
  step with next_words_spec MbB 30 32 38 40 44 46 rfl rfl rfl rfl rfl _ _ _ _ _ h_r71 h_r02 h_r32 h_r42 h_r62 as ⟨r72, h_r72⟩
  step with rounds2_spec (hv state_a) MbA 32 34 rfl (by omega) 32#usize rfl _ _ _ _ _
    h_ab8 (h_cd8.trans (AB_CD (hv state_a) MbA 30 32 rfl (by omega))) h_ef8 (h_gh8.trans (EF_GH (hv state_a) MbA 30 32 rfl (by omega))) h_s02
    as ⟨cd9, gh9, h_cd9, h_gh9⟩
  step with rounds2_spec (hv state_b) MbB 32 34 rfl (by omega) 32#usize rfl _ _ _ _ _
    h_pq8 (h_rs8.trans (AB_CD (hv state_b) MbB 30 32 rfl (by omega))) h_tu8 (h_vw8.trans (EF_GH (hv state_b) MbB 30 32 rfl (by omega))) h_r02
    as ⟨rs9, vw9, h_rs9, h_vw9⟩
  step as ⟨u_i30, h_u_i30⟩
  step with rounds2_spec (hv state_a) MbA 34 36 rfl (by omega) u_i30 (by scalar_tac) _ _ _ _ _
    h_gh9 (h_ab8.trans (AB_CD (hv state_a) MbA 32 34 rfl (by omega))) h_cd9 (h_ef8.trans (EF_GH (hv state_a) MbA 32 34 rfl (by omega))) h_s12
    as ⟨ab9, ef9, h_ab9, h_ef9⟩
  step with rounds2_spec (hv state_b) MbB 34 36 rfl (by omega) u_i30 (by scalar_tac) _ _ _ _ _
    h_vw9 (h_pq8.trans (AB_CD (hv state_b) MbB 32 34 rfl (by omega))) h_rs9 (h_tu8.trans (EF_GH (hv state_b) MbB 32 34 rfl (by omega))) h_r12
    as ⟨pq9, tu9, h_pq9, h_tu9⟩
  step as ⟨u_i31, h_u_i31⟩
  step with rounds2_spec (hv state_a) MbA 36 38 rfl (by omega) u_i31 (by scalar_tac) _ _ _ _ _
    h_ef9 (h_gh9.trans (AB_CD (hv state_a) MbA 34 36 rfl (by omega))) h_ab9 (h_cd9.trans (EF_GH (hv state_a) MbA 34 36 rfl (by omega))) h_s22
    as ⟨gh10, cd10, h_gh10, h_cd10⟩
  step with rounds2_spec (hv state_b) MbB 36 38 rfl (by omega) u_i31 (by scalar_tac) _ _ _ _ _
    h_tu9 (h_vw9.trans (AB_CD (hv state_b) MbB 34 36 rfl (by omega))) h_pq9 (h_rs9.trans (EF_GH (hv state_b) MbB 34 36 rfl (by omega))) h_r22
    as ⟨vw10, rs10, h_vw10, h_rs10⟩
  step as ⟨u_i32, h_u_i32⟩
  step with rounds2_spec (hv state_a) MbA 38 40 rfl (by omega) u_i32 (by scalar_tac) _ _ _ _ _
    h_cd10 (h_ef9.trans (AB_CD (hv state_a) MbA 36 38 rfl (by omega))) h_gh10 (h_ab9.trans (EF_GH (hv state_a) MbA 36 38 rfl (by omega))) h_s32
    as ⟨ef10, ab10, h_ef10, h_ab10⟩
  step with rounds2_spec (hv state_b) MbB 38 40 rfl (by omega) u_i32 (by scalar_tac) _ _ _ _ _
    h_rs10 (h_tu9.trans (AB_CD (hv state_b) MbB 36 38 rfl (by omega))) h_vw10 (h_pq9.trans (EF_GH (hv state_b) MbB 36 38 rfl (by omega))) h_r32
    as ⟨tu10, pq10, h_tu10, h_pq10⟩
  step as ⟨u_i33, h_u_i33⟩
  step with rounds2_spec (hv state_a) MbA 40 42 rfl (by omega) u_i33 (by scalar_tac) _ _ _ _ _
    h_ab10 (h_cd10.trans (AB_CD (hv state_a) MbA 38 40 rfl (by omega))) h_ef10 (h_gh10.trans (EF_GH (hv state_a) MbA 38 40 rfl (by omega))) h_s42
    as ⟨cd11, gh11, h_cd11, h_gh11⟩
  step with rounds2_spec (hv state_b) MbB 40 42 rfl (by omega) u_i33 (by scalar_tac) _ _ _ _ _
    h_pq10 (h_rs10.trans (AB_CD (hv state_b) MbB 38 40 rfl (by omega))) h_tu10 (h_vw10.trans (EF_GH (hv state_b) MbB 38 40 rfl (by omega))) h_r42
    as ⟨rs11, vw11, h_rs11, h_vw11⟩
  step as ⟨u_i34, h_u_i34⟩
  step with rounds2_spec (hv state_a) MbA 42 44 rfl (by omega) u_i34 (by scalar_tac) _ _ _ _ _
    h_gh11 (h_ab10.trans (AB_CD (hv state_a) MbA 40 42 rfl (by omega))) h_cd11 (h_ef10.trans (EF_GH (hv state_a) MbA 40 42 rfl (by omega))) h_s52
    as ⟨ab11, ef11, h_ab11, h_ef11⟩
  step with rounds2_spec (hv state_b) MbB 42 44 rfl (by omega) u_i34 (by scalar_tac) _ _ _ _ _
    h_vw11 (h_pq10.trans (AB_CD (hv state_b) MbB 40 42 rfl (by omega))) h_rs11 (h_tu10.trans (EF_GH (hv state_b) MbB 40 42 rfl (by omega))) h_r52
    as ⟨pq11, tu11, h_pq11, h_tu11⟩
  step as ⟨u_i35, h_u_i35⟩
  step with rounds2_spec (hv state_a) MbA 44 46 rfl (by omega) u_i35 (by scalar_tac) _ _ _ _ _
    h_ef11 (h_gh11.trans (AB_CD (hv state_a) MbA 42 44 rfl (by omega))) h_ab11 (h_cd11.trans (EF_GH (hv state_a) MbA 42 44 rfl (by omega))) h_s62
    as ⟨gh12, cd12, h_gh12, h_cd12⟩
  step with rounds2_spec (hv state_b) MbB 44 46 rfl (by omega) u_i35 (by scalar_tac) _ _ _ _ _
    h_tu11 (h_vw11.trans (AB_CD (hv state_b) MbB 42 44 rfl (by omega))) h_pq11 (h_rs11.trans (EF_GH (hv state_b) MbB 42 44 rfl (by omega))) h_r62
    as ⟨vw12, rs12, h_vw12, h_rs12⟩
  step as ⟨u_i36, h_u_i36⟩
  step with rounds2_spec (hv state_a) MbA 46 48 rfl (by omega) u_i36 (by scalar_tac) _ _ _ _ _
    h_cd12 (h_ef11.trans (AB_CD (hv state_a) MbA 44 46 rfl (by omega))) h_gh12 (h_ab11.trans (EF_GH (hv state_a) MbA 44 46 rfl (by omega))) h_s72
    as ⟨ef12, ab12, h_ef12, h_ab12⟩
  step with rounds2_spec (hv state_b) MbB 46 48 rfl (by omega) u_i36 (by scalar_tac) _ _ _ _ _
    h_rs12 (h_tu11.trans (AB_CD (hv state_b) MbB 44 46 rfl (by omega))) h_vw12 (h_pq11.trans (EF_GH (hv state_b) MbB 44 46 rfl (by omega))) h_r72
    as ⟨tu12, pq12, h_tu12, h_pq12⟩
  step with next_words_spec MbA 32 34 40 42 46 48 rfl rfl rfl rfl rfl _ _ _ _ _ h_s02 h_s12 h_s42 h_s52 h_s72 as ⟨s03, h_s03⟩
  step with next_words_spec MbA 34 36 42 44 48 50 rfl rfl rfl rfl rfl _ _ _ _ _ h_s12 h_s22 h_s52 h_s62 h_s03 as ⟨s13, h_s13⟩
  step with next_words_spec MbA 36 38 44 46 50 52 rfl rfl rfl rfl rfl _ _ _ _ _ h_s22 h_s32 h_s62 h_s72 h_s13 as ⟨s23, h_s23⟩
  step with next_words_spec MbA 38 40 46 48 52 54 rfl rfl rfl rfl rfl _ _ _ _ _ h_s32 h_s42 h_s72 h_s03 h_s23 as ⟨s33, h_s33⟩
  step with next_words_spec MbA 40 42 48 50 54 56 rfl rfl rfl rfl rfl _ _ _ _ _ h_s42 h_s52 h_s03 h_s13 h_s33 as ⟨s43, h_s43⟩
  step with next_words_spec MbA 42 44 50 52 56 58 rfl rfl rfl rfl rfl _ _ _ _ _ h_s52 h_s62 h_s13 h_s23 h_s43 as ⟨s53, h_s53⟩
  step with next_words_spec MbA 44 46 52 54 58 60 rfl rfl rfl rfl rfl _ _ _ _ _ h_s62 h_s72 h_s23 h_s33 h_s53 as ⟨s63, h_s63⟩
  step with next_words_spec MbA 46 48 54 56 60 62 rfl rfl rfl rfl rfl _ _ _ _ _ h_s72 h_s03 h_s33 h_s43 h_s63 as ⟨s73, h_s73⟩
  step with next_words_spec MbB 32 34 40 42 46 48 rfl rfl rfl rfl rfl _ _ _ _ _ h_r02 h_r12 h_r42 h_r52 h_r72 as ⟨r03, h_r03⟩
  step with next_words_spec MbB 34 36 42 44 48 50 rfl rfl rfl rfl rfl _ _ _ _ _ h_r12 h_r22 h_r52 h_r62 h_r03 as ⟨r13, h_r13⟩
  step with next_words_spec MbB 36 38 44 46 50 52 rfl rfl rfl rfl rfl _ _ _ _ _ h_r22 h_r32 h_r62 h_r72 h_r13 as ⟨r23, h_r23⟩
  step with next_words_spec MbB 38 40 46 48 52 54 rfl rfl rfl rfl rfl _ _ _ _ _ h_r32 h_r42 h_r72 h_r03 h_r23 as ⟨r33, h_r33⟩
  step with next_words_spec MbB 40 42 48 50 54 56 rfl rfl rfl rfl rfl _ _ _ _ _ h_r42 h_r52 h_r03 h_r13 h_r33 as ⟨r43, h_r43⟩
  step with next_words_spec MbB 42 44 50 52 56 58 rfl rfl rfl rfl rfl _ _ _ _ _ h_r52 h_r62 h_r13 h_r23 h_r43 as ⟨r53, h_r53⟩
  step with next_words_spec MbB 44 46 52 54 58 60 rfl rfl rfl rfl rfl _ _ _ _ _ h_r62 h_r72 h_r23 h_r33 h_r53 as ⟨r63, h_r63⟩
  step with next_words_spec MbB 46 48 54 56 60 62 rfl rfl rfl rfl rfl _ _ _ _ _ h_r72 h_r03 h_r33 h_r43 h_r63 as ⟨r73, h_r73⟩
  step with rounds2_spec (hv state_a) MbA 48 50 rfl (by omega) 48#usize rfl _ _ _ _ _
    h_ab12 (h_cd12.trans (AB_CD (hv state_a) MbA 46 48 rfl (by omega))) h_ef12 (h_gh12.trans (EF_GH (hv state_a) MbA 46 48 rfl (by omega))) h_s03
    as ⟨cd13, gh13, h_cd13, h_gh13⟩
  step with rounds2_spec (hv state_b) MbB 48 50 rfl (by omega) 48#usize rfl _ _ _ _ _
    h_pq12 (h_rs12.trans (AB_CD (hv state_b) MbB 46 48 rfl (by omega))) h_tu12 (h_vw12.trans (EF_GH (hv state_b) MbB 46 48 rfl (by omega))) h_r03
    as ⟨rs13, vw13, h_rs13, h_vw13⟩
  step as ⟨u_i37, h_u_i37⟩
  step with rounds2_spec (hv state_a) MbA 50 52 rfl (by omega) u_i37 (by scalar_tac) _ _ _ _ _
    h_gh13 (h_ab12.trans (AB_CD (hv state_a) MbA 48 50 rfl (by omega))) h_cd13 (h_ef12.trans (EF_GH (hv state_a) MbA 48 50 rfl (by omega))) h_s13
    as ⟨ab13, ef13, h_ab13, h_ef13⟩
  step with rounds2_spec (hv state_b) MbB 50 52 rfl (by omega) u_i37 (by scalar_tac) _ _ _ _ _
    h_vw13 (h_pq12.trans (AB_CD (hv state_b) MbB 48 50 rfl (by omega))) h_rs13 (h_tu12.trans (EF_GH (hv state_b) MbB 48 50 rfl (by omega))) h_r13
    as ⟨pq13, tu13, h_pq13, h_tu13⟩
  step as ⟨u_i38, h_u_i38⟩
  step with rounds2_spec (hv state_a) MbA 52 54 rfl (by omega) u_i38 (by scalar_tac) _ _ _ _ _
    h_ef13 (h_gh13.trans (AB_CD (hv state_a) MbA 50 52 rfl (by omega))) h_ab13 (h_cd13.trans (EF_GH (hv state_a) MbA 50 52 rfl (by omega))) h_s23
    as ⟨gh14, cd14, h_gh14, h_cd14⟩
  step with rounds2_spec (hv state_b) MbB 52 54 rfl (by omega) u_i38 (by scalar_tac) _ _ _ _ _
    h_tu13 (h_vw13.trans (AB_CD (hv state_b) MbB 50 52 rfl (by omega))) h_pq13 (h_rs13.trans (EF_GH (hv state_b) MbB 50 52 rfl (by omega))) h_r23
    as ⟨vw14, rs14, h_vw14, h_rs14⟩
  step as ⟨u_i39, h_u_i39⟩
  step with rounds2_spec (hv state_a) MbA 54 56 rfl (by omega) u_i39 (by scalar_tac) _ _ _ _ _
    h_cd14 (h_ef13.trans (AB_CD (hv state_a) MbA 52 54 rfl (by omega))) h_gh14 (h_ab13.trans (EF_GH (hv state_a) MbA 52 54 rfl (by omega))) h_s33
    as ⟨ef14, ab14, h_ef14, h_ab14⟩
  step with rounds2_spec (hv state_b) MbB 54 56 rfl (by omega) u_i39 (by scalar_tac) _ _ _ _ _
    h_rs14 (h_tu13.trans (AB_CD (hv state_b) MbB 52 54 rfl (by omega))) h_vw14 (h_pq13.trans (EF_GH (hv state_b) MbB 52 54 rfl (by omega))) h_r33
    as ⟨tu14, pq14, h_tu14, h_pq14⟩
  step as ⟨u_i40, h_u_i40⟩
  step with rounds2_spec (hv state_a) MbA 56 58 rfl (by omega) u_i40 (by scalar_tac) _ _ _ _ _
    h_ab14 (h_cd14.trans (AB_CD (hv state_a) MbA 54 56 rfl (by omega))) h_ef14 (h_gh14.trans (EF_GH (hv state_a) MbA 54 56 rfl (by omega))) h_s43
    as ⟨cd15, gh15, h_cd15, h_gh15⟩
  step with rounds2_spec (hv state_b) MbB 56 58 rfl (by omega) u_i40 (by scalar_tac) _ _ _ _ _
    h_pq14 (h_rs14.trans (AB_CD (hv state_b) MbB 54 56 rfl (by omega))) h_tu14 (h_vw14.trans (EF_GH (hv state_b) MbB 54 56 rfl (by omega))) h_r43
    as ⟨rs15, vw15, h_rs15, h_vw15⟩
  step as ⟨u_i41, h_u_i41⟩
  step with rounds2_spec (hv state_a) MbA 58 60 rfl (by omega) u_i41 (by scalar_tac) _ _ _ _ _
    h_gh15 (h_ab14.trans (AB_CD (hv state_a) MbA 56 58 rfl (by omega))) h_cd15 (h_ef14.trans (EF_GH (hv state_a) MbA 56 58 rfl (by omega))) h_s53
    as ⟨ab15, ef15, h_ab15, h_ef15⟩
  step with rounds2_spec (hv state_b) MbB 58 60 rfl (by omega) u_i41 (by scalar_tac) _ _ _ _ _
    h_vw15 (h_pq14.trans (AB_CD (hv state_b) MbB 56 58 rfl (by omega))) h_rs15 (h_tu14.trans (EF_GH (hv state_b) MbB 56 58 rfl (by omega))) h_r53
    as ⟨pq15, tu15, h_pq15, h_tu15⟩
  step as ⟨u_i42, h_u_i42⟩
  step with rounds2_spec (hv state_a) MbA 60 62 rfl (by omega) u_i42 (by scalar_tac) _ _ _ _ _
    h_ef15 (h_gh15.trans (AB_CD (hv state_a) MbA 58 60 rfl (by omega))) h_ab15 (h_cd15.trans (EF_GH (hv state_a) MbA 58 60 rfl (by omega))) h_s63
    as ⟨gh16, cd16, h_gh16, h_cd16⟩
  step with rounds2_spec (hv state_b) MbB 60 62 rfl (by omega) u_i42 (by scalar_tac) _ _ _ _ _
    h_tu15 (h_vw15.trans (AB_CD (hv state_b) MbB 58 60 rfl (by omega))) h_pq15 (h_rs15.trans (EF_GH (hv state_b) MbB 58 60 rfl (by omega))) h_r63
    as ⟨vw16, rs16, h_vw16, h_rs16⟩
  step as ⟨u_i43, h_u_i43⟩
  step with rounds2_spec (hv state_a) MbA 62 64 rfl (by omega) u_i43 (by scalar_tac) _ _ _ _ _
    h_cd16 (h_ef15.trans (AB_CD (hv state_a) MbA 60 62 rfl (by omega))) h_gh16 (h_ab15.trans (EF_GH (hv state_a) MbA 60 62 rfl (by omega))) h_s73
    as ⟨ef16, ab16, h_ef16, h_ab16⟩
  step with rounds2_spec (hv state_b) MbB 62 64 rfl (by omega) u_i43 (by scalar_tac) _ _ _ _ _
    h_rs16 (h_tu15.trans (AB_CD (hv state_b) MbB 60 62 rfl (by omega))) h_vw16 (h_pq15.trans (EF_GH (hv state_b) MbB 60 62 rfl (by omega))) h_r73
    as ⟨tu16, pq16, h_tu16, h_pq16⟩
  step with next_words_spec MbA 48 50 56 58 62 64 rfl rfl rfl rfl rfl _ _ _ _ _ h_s03 h_s13 h_s43 h_s53 h_s73 as ⟨s04, h_s04⟩
  step with next_words_spec MbA 50 52 58 60 64 66 rfl rfl rfl rfl rfl _ _ _ _ _ h_s13 h_s23 h_s53 h_s63 h_s04 as ⟨s14, h_s14⟩
  step with next_words_spec MbA 52 54 60 62 66 68 rfl rfl rfl rfl rfl _ _ _ _ _ h_s23 h_s33 h_s63 h_s73 h_s14 as ⟨s24, h_s24⟩
  step with next_words_spec MbA 54 56 62 64 68 70 rfl rfl rfl rfl rfl _ _ _ _ _ h_s33 h_s43 h_s73 h_s04 h_s24 as ⟨s34, h_s34⟩
  step with next_words_spec MbA 56 58 64 66 70 72 rfl rfl rfl rfl rfl _ _ _ _ _ h_s43 h_s53 h_s04 h_s14 h_s34 as ⟨s44, h_s44⟩
  step with next_words_spec MbA 58 60 66 68 72 74 rfl rfl rfl rfl rfl _ _ _ _ _ h_s53 h_s63 h_s14 h_s24 h_s44 as ⟨s54, h_s54⟩
  step with next_words_spec MbA 60 62 68 70 74 76 rfl rfl rfl rfl rfl _ _ _ _ _ h_s63 h_s73 h_s24 h_s34 h_s54 as ⟨s64, h_s64⟩
  step with next_words_spec MbA 62 64 70 72 76 78 rfl rfl rfl rfl rfl _ _ _ _ _ h_s73 h_s04 h_s34 h_s44 h_s64 as ⟨s74, h_s74⟩
  step with next_words_spec MbB 48 50 56 58 62 64 rfl rfl rfl rfl rfl _ _ _ _ _ h_r03 h_r13 h_r43 h_r53 h_r73 as ⟨r04, h_r04⟩
  step with next_words_spec MbB 50 52 58 60 64 66 rfl rfl rfl rfl rfl _ _ _ _ _ h_r13 h_r23 h_r53 h_r63 h_r04 as ⟨r14, h_r14⟩
  step with next_words_spec MbB 52 54 60 62 66 68 rfl rfl rfl rfl rfl _ _ _ _ _ h_r23 h_r33 h_r63 h_r73 h_r14 as ⟨r24, h_r24⟩
  step with next_words_spec MbB 54 56 62 64 68 70 rfl rfl rfl rfl rfl _ _ _ _ _ h_r33 h_r43 h_r73 h_r04 h_r24 as ⟨r34, h_r34⟩
  step with next_words_spec MbB 56 58 64 66 70 72 rfl rfl rfl rfl rfl _ _ _ _ _ h_r43 h_r53 h_r04 h_r14 h_r34 as ⟨r44, h_r44⟩
  step with next_words_spec MbB 58 60 66 68 72 74 rfl rfl rfl rfl rfl _ _ _ _ _ h_r53 h_r63 h_r14 h_r24 h_r44 as ⟨r54, h_r54⟩
  step with next_words_spec MbB 60 62 68 70 74 76 rfl rfl rfl rfl rfl _ _ _ _ _ h_r63 h_r73 h_r24 h_r34 h_r54 as ⟨r64, h_r64⟩
  step with next_words_spec MbB 62 64 70 72 76 78 rfl rfl rfl rfl rfl _ _ _ _ _ h_r73 h_r04 h_r34 h_r44 h_r64 as ⟨r74, h_r74⟩
  step with rounds2_spec (hv state_a) MbA 64 66 rfl (by omega) 64#usize rfl _ _ _ _ _
    h_ab16 (h_cd16.trans (AB_CD (hv state_a) MbA 62 64 rfl (by omega))) h_ef16 (h_gh16.trans (EF_GH (hv state_a) MbA 62 64 rfl (by omega))) h_s04
    as ⟨cd17, gh17, h_cd17, h_gh17⟩
  step with rounds2_spec (hv state_b) MbB 64 66 rfl (by omega) 64#usize rfl _ _ _ _ _
    h_pq16 (h_rs16.trans (AB_CD (hv state_b) MbB 62 64 rfl (by omega))) h_tu16 (h_vw16.trans (EF_GH (hv state_b) MbB 62 64 rfl (by omega))) h_r04
    as ⟨rs17, vw17, h_rs17, h_vw17⟩
  step as ⟨u_i44, h_u_i44⟩
  step with rounds2_spec (hv state_a) MbA 66 68 rfl (by omega) u_i44 (by scalar_tac) _ _ _ _ _
    h_gh17 (h_ab16.trans (AB_CD (hv state_a) MbA 64 66 rfl (by omega))) h_cd17 (h_ef16.trans (EF_GH (hv state_a) MbA 64 66 rfl (by omega))) h_s14
    as ⟨ab17, ef17, h_ab17, h_ef17⟩
  step with rounds2_spec (hv state_b) MbB 66 68 rfl (by omega) u_i44 (by scalar_tac) _ _ _ _ _
    h_vw17 (h_pq16.trans (AB_CD (hv state_b) MbB 64 66 rfl (by omega))) h_rs17 (h_tu16.trans (EF_GH (hv state_b) MbB 64 66 rfl (by omega))) h_r14
    as ⟨pq17, tu17, h_pq17, h_tu17⟩
  step as ⟨u_i45, h_u_i45⟩
  step with rounds2_spec (hv state_a) MbA 68 70 rfl (by omega) u_i45 (by scalar_tac) _ _ _ _ _
    h_ef17 (h_gh17.trans (AB_CD (hv state_a) MbA 66 68 rfl (by omega))) h_ab17 (h_cd17.trans (EF_GH (hv state_a) MbA 66 68 rfl (by omega))) h_s24
    as ⟨gh18, cd18, h_gh18, h_cd18⟩
  step with rounds2_spec (hv state_b) MbB 68 70 rfl (by omega) u_i45 (by scalar_tac) _ _ _ _ _
    h_tu17 (h_vw17.trans (AB_CD (hv state_b) MbB 66 68 rfl (by omega))) h_pq17 (h_rs17.trans (EF_GH (hv state_b) MbB 66 68 rfl (by omega))) h_r24
    as ⟨vw18, rs18, h_vw18, h_rs18⟩
  step as ⟨u_i46, h_u_i46⟩
  step with rounds2_spec (hv state_a) MbA 70 72 rfl (by omega) u_i46 (by scalar_tac) _ _ _ _ _
    h_cd18 (h_ef17.trans (AB_CD (hv state_a) MbA 68 70 rfl (by omega))) h_gh18 (h_ab17.trans (EF_GH (hv state_a) MbA 68 70 rfl (by omega))) h_s34
    as ⟨ef18, ab18, h_ef18, h_ab18⟩
  step with rounds2_spec (hv state_b) MbB 70 72 rfl (by omega) u_i46 (by scalar_tac) _ _ _ _ _
    h_rs18 (h_tu17.trans (AB_CD (hv state_b) MbB 68 70 rfl (by omega))) h_vw18 (h_pq17.trans (EF_GH (hv state_b) MbB 68 70 rfl (by omega))) h_r34
    as ⟨tu18, pq18, h_tu18, h_pq18⟩
  step as ⟨u_i47, h_u_i47⟩
  step with rounds2_spec (hv state_a) MbA 72 74 rfl (by omega) u_i47 (by scalar_tac) _ _ _ _ _
    h_ab18 (h_cd18.trans (AB_CD (hv state_a) MbA 70 72 rfl (by omega))) h_ef18 (h_gh18.trans (EF_GH (hv state_a) MbA 70 72 rfl (by omega))) h_s44
    as ⟨cd19, gh19, h_cd19, h_gh19⟩
  step with rounds2_spec (hv state_b) MbB 72 74 rfl (by omega) u_i47 (by scalar_tac) _ _ _ _ _
    h_pq18 (h_rs18.trans (AB_CD (hv state_b) MbB 70 72 rfl (by omega))) h_tu18 (h_vw18.trans (EF_GH (hv state_b) MbB 70 72 rfl (by omega))) h_r44
    as ⟨rs19, vw19, h_rs19, h_vw19⟩
  step as ⟨u_i48, h_u_i48⟩
  step with rounds2_spec (hv state_a) MbA 74 76 rfl (by omega) u_i48 (by scalar_tac) _ _ _ _ _
    h_gh19 (h_ab18.trans (AB_CD (hv state_a) MbA 72 74 rfl (by omega))) h_cd19 (h_ef18.trans (EF_GH (hv state_a) MbA 72 74 rfl (by omega))) h_s54
    as ⟨ab19, ef19, h_ab19, h_ef19⟩
  step with rounds2_spec (hv state_b) MbB 74 76 rfl (by omega) u_i48 (by scalar_tac) _ _ _ _ _
    h_vw19 (h_pq18.trans (AB_CD (hv state_b) MbB 72 74 rfl (by omega))) h_rs19 (h_tu18.trans (EF_GH (hv state_b) MbB 72 74 rfl (by omega))) h_r54
    as ⟨pq19, tu19, h_pq19, h_tu19⟩
  step as ⟨u_i49, h_u_i49⟩
  step with rounds2_spec (hv state_a) MbA 76 78 rfl (by omega) u_i49 (by scalar_tac) _ _ _ _ _
    h_ef19 (h_gh19.trans (AB_CD (hv state_a) MbA 74 76 rfl (by omega))) h_ab19 (h_cd19.trans (EF_GH (hv state_a) MbA 74 76 rfl (by omega))) h_s64
    as ⟨gh20, cd20, h_gh20, h_cd20⟩
  step with rounds2_spec (hv state_b) MbB 76 78 rfl (by omega) u_i49 (by scalar_tac) _ _ _ _ _
    h_tu19 (h_vw19.trans (AB_CD (hv state_b) MbB 74 76 rfl (by omega))) h_pq19 (h_rs19.trans (EF_GH (hv state_b) MbB 74 76 rfl (by omega))) h_r64
    as ⟨vw20, rs20, h_vw20, h_rs20⟩
  step as ⟨u_i50, h_u_i50⟩
  step with rounds2_spec (hv state_a) MbA 78 80 rfl (by omega) u_i50 (by scalar_tac) _ _ _ _ _
    h_cd20 (h_ef19.trans (AB_CD (hv state_a) MbA 76 78 rfl (by omega))) h_gh20 (h_ab19.trans (EF_GH (hv state_a) MbA 76 78 rfl (by omega))) h_s74
    as ⟨ef20, ab20, h_ef20, h_ab20⟩
  step with rounds2_spec (hv state_b) MbB 78 80 rfl (by omega) u_i50 (by scalar_tac) _ _ _ _ _
    h_rs20 (h_tu19.trans (AB_CD (hv state_b) MbB 76 78 rfl (by omega))) h_vw20 (h_pq19.trans (EF_GH (hv state_b) MbB 76 78 rfl (by omega))) h_r74
    as ⟨tu20, pq20, h_tu20, h_pq20⟩
  step with add_store_spec state_a MbA _ _ _ _ h_ab20 (h_cd20.trans (AB_CD (hv state_a) MbA 78 80 rfl (by omega))) h_ef20 (h_gh20.trans (EF_GH (hv state_a) MbA 78 80 rfl (by omega))) as ⟨ra, hra⟩
  step with add_store_spec state_b MbB _ _ _ _ h_pq20 (h_rs20.trans (AB_CD (hv state_b) MbB 78 80 rfl (by omega))) h_tu20 (h_vw20.trans (EF_GH (hv state_b) MbB 78 80 rfl (by omega))) as ⟨rb, hrb⟩
  exact ⟨hra, hrb⟩

/-- With `FEAT_SHA512`, `sha512_compress_pair` compresses each block into its own state. -/
theorem sha512_compress_pair_spec (state_a : Array Std.U64 8#usize) (block_a : Slice Std.U8)
    (state_b : Array Std.U64 8#usize) (block_b : Slice Std.U8) (hla : block_a.length = 128)
    (hlb : block_b.length = 128) (hc : cpuHasSha512 = true) :
    hw.aarch64.sha512_compress_pair state_a block_a state_b block_b ⦃ ra rb =>
      hv ra = Sha512.compress (hv state_a) (blockOf block_a.val) ∧
        hv rb = Sha512.compress (hv state_b) (blockOf block_b.val) ⦄ := by
  unfold hw.aarch64.sha512_compress_pair
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  simp only [hw.aarch64.sha512_available, hc, bind_ok]
  step
  step
  step
  exact block_pair_spec state_a block_a state_b block_b hla hlb

end Sha2Hmac.Hw512
