import Sha2Hmac.Proofs.Hw256

/-!
# The paired SHA-256 instruction kernel

`hw.aarch64.sha256_compress_pair` (`src/hw/aarch64.rs`) compresses one block into each of two
states with the two chains' instructions interleaved. Each chain's registers follow the same
rounds as `Hw256`'s single-block kernel: `rounds4_pair` is `Arm256.group4` on each chain, and the
schedule steps are `Hw256.next_words_eq`. So each returned state is the specification's
compression of its own state and block.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac ArmA64
open core.core_arch.arm_shared.neon

namespace Sha2Hmac.Hw256

open Arm256 (L)
open C256 (sch hv blockOf)

/-- SHA256H and SHA256H2 on the registers after round `t` give the registers after `t + 4`. -/
theorem group_eq (H : Sha256.HashValue) (M : Block32) (t t' : Nat) (ht' : t' = t + 4)
    (ht : t' ≤ 64) :
    ArmA64.vsha256hq_u32 (AB (Sha256.rounds t H M)) (EF (Sha256.rounds t H M))
        (ArmA64.vaddq_u32 (Wq M t) (Kq t)) = AB (Sha256.rounds t' H M) ∧
      ArmA64.vsha256h2q_u32 (EF (Sha256.rounds t H M)) (AB (Sha256.rounds t H M))
        (ArmA64.vaddq_u32 (Wq M t) (Kq t)) = EF (Sha256.rounds t' H M) := by
  have h := rounds4_eq H M t t' ht' ht
  unfold hw.aarch64.sha256.rounds4 at h
  simp only [generated.vsha256hq_u32, generated.vsha256h2q_u32, bind_ok, Result.ok.injEq,
    Prod.mk.injEq] at h
  exact h

/-- Four rounds of each chain. -/
theorem rounds4_pair_spec (H1 : Sha256.HashValue) (M1 : Block32) (H2 : Sha256.HashValue)
    (M2 : Block32) (t t' : Nat) (ht' : t' = t + 4) (ht : t' ≤ 64)
    (abcd efgh m pqrs tuvw n k : uint32x4_t)
    (ha : abcd = AB (Sha256.rounds t H1 M1)) (he : efgh = EF (Sha256.rounds t H1 M1))
    (hm : m = Wq M1 t) (hp : pqrs = AB (Sha256.rounds t H2 M2))
    (hq : tuvw = EF (Sha256.rounds t H2 M2)) (hn : n = Wq M2 t) (hk : k = Kq t) :
    hw.aarch64.sha256.rounds4_pair abcd efgh m pqrs tuvw n k ⦃ r =>
      r = (AB (Sha256.rounds t' H1 M1), EF (Sha256.rounds t' H1 M1),
        AB (Sha256.rounds t' H2 M2), EF (Sha256.rounds t' H2 M2)) ⦄ := by
  subst ha he hm hp hq hn hk
  obtain ⟨h1, h2⟩ := group_eq H1 M1 t t' ht' ht
  obtain ⟨h3, h4⟩ := group_eq H2 M2 t t' ht' ht
  unfold hw.aarch64.sha256.rounds4_pair
  simp only [generated.vaddq_u32, generated.vsha256hq_u32, generated.vsha256h2q_u32, bind_ok, h1,
    h2, h3, h4, WP.spec_ok]

/-- The paired loop over rounds 0 to 47, sixteen at a time for each chain. -/
theorem pair_loop_spec (H1 : Sha256.HashValue) (M1 : Block32) (H2 : Sha256.HashValue)
    (M2 : Block32) (n : Nat) (hn : n ≤ 3) (i : Std.Usize) (hi : i.val = 4 * n)
    (abcd efgh pqrs tuvw m0 m1 m2 m3 n0 n1 n2 n3 : uint32x4_t)
    (ha : abcd = AB (Sha256.rounds (16 * n) H1 M1)) (he : efgh = EF (Sha256.rounds (16 * n) H1 M1))
    (hp : pqrs = AB (Sha256.rounds (16 * n) H2 M2)) (hq : tuvw = EF (Sha256.rounds (16 * n) H2 M2))
    (h0 : m0 = Wq M1 (16 * n)) (h1 : m1 = Wq M1 (16 * n + 4)) (h2 : m2 = Wq M1 (16 * n + 8))
    (h3 : m3 = Wq M1 (16 * n + 12)) (g0 : n0 = Wq M2 (16 * n)) (g1 : n1 = Wq M2 (16 * n + 4))
    (g2 : n2 = Wq M2 (16 * n + 8)) (g3 : n3 = Wq M2 (16 * n + 12)) :
    hw.aarch64.sha256.block_pair_loop sha256.K abcd efgh pqrs tuvw m0 m1 m2 m3 n0 n1 n2 n3 i
      ⦃ r => r = (AB (Sha256.rounds 48 H1 M1), EF (Sha256.rounds 48 H1 M1),
        AB (Sha256.rounds 48 H2 M2), EF (Sha256.rounds 48 H2 M2), Wq M1 48, Wq M1 52, Wq M1 56,
        Wq M1 60, Wq M2 48, Wq M2 52, Wq M2 56, Wq M2 60) ⦄ := by
  subst ha he hp hq h0 h1 h2 h3 g0 g1 g2 g3
  unfold hw.aarch64.sha256.block_pair_loop
  apply loop.spec_decr_nat (fun x => 12 - x.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (fun x => ∃ n, n ≤ 3 ∧ x.2.2.2.2.2.2.2.2.2.2.2.2.val = 4 * n ∧
      x = (AB (Sha256.rounds (16 * n) H1 M1), EF (Sha256.rounds (16 * n) H1 M1),
        AB (Sha256.rounds (16 * n) H2 M2), EF (Sha256.rounds (16 * n) H2 M2), Wq M1 (16 * n),
        Wq M1 (16 * n + 4), Wq M1 (16 * n + 8), Wq M1 (16 * n + 12), Wq M2 (16 * n),
        Wq M2 (16 * n + 4), Wq M2 (16 * n + 8), Wq M2 (16 * n + 12), x.2.2.2.2.2.2.2.2.2.2.2.2))
  · rintro ⟨abcd, efgh, pqrs, tuvw, m0, m1, m2, m3, n0, n1, n2, n3, i⟩ ⟨n, hn, hi, hx⟩
    simp only [Prod.mk.injEq] at hi hx
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hx
    dsimp only
    unfold hw.aarch64.sha256.block_pair_loop.body
    split
    · rename_i hlt
      have hi12 : i.val < 12 := by scalar_tac
      have hn3 : n < 3 := by omega
      step with k4_spec i (by scalar_tac) as ⟨u0, hu0⟩
      have hu0' : u0 = Kq (16 * n) := by rw [hu0]; congr 1; omega
      step with rounds4_pair_spec H1 M1 H2 M2 (16 * n) (16 * n + 4) rfl (by omega) _ _ _ _ _ _ _
        rfl rfl rfl rfl rfl rfl hu0' as ⟨a1, e1, p1, q1, ha1, he1, hp1, hq1⟩
      subst ha1 he1 hp1 hq1
      rw [next_words_eq M1 (16 * n) (16 * n + 4) (16 * n + 8) (16 * n + 12) (16 * n + 16) rfl rfl
          rfl rfl,
        next_words_eq M2 (16 * n) (16 * n + 4) (16 * n + 8) (16 * n + 12) (16 * n + 16) rfl rfl
          rfl rfl]
      simp only [bind_ok]
      step as ⟨i1, hi1⟩
      step with k4_spec i1 (by scalar_tac) as ⟨u1, hu1⟩
      have hu1' : u1 = Kq (16 * n + 4) := by rw [hu1]; congr 1; scalar_tac
      step with rounds4_pair_spec H1 M1 H2 M2 (16 * n + 4) (16 * n + 8) (by omega) (by omega) _ _
        _ _ _ _ _ rfl rfl rfl rfl rfl rfl hu1' as ⟨a2, e2, p2, q2, ha2, he2, hp2, hq2⟩
      subst ha2 he2 hp2 hq2
      rw [next_words_eq M1 (16 * n + 4) (16 * n + 8) (16 * n + 12) (16 * n + 16) (16 * n + 20)
          (by omega) (by omega) (by omega) (by omega),
        next_words_eq M2 (16 * n + 4) (16 * n + 8) (16 * n + 12) (16 * n + 16) (16 * n + 20)
          (by omega) (by omega) (by omega) (by omega)]
      simp only [bind_ok]
      step as ⟨i2, hi2⟩
      step with k4_spec i2 (by scalar_tac) as ⟨u2, hu2⟩
      have hu2' : u2 = Kq (16 * n + 8) := by rw [hu2]; congr 1; scalar_tac
      step with rounds4_pair_spec H1 M1 H2 M2 (16 * n + 8) (16 * n + 12) (by omega) (by omega) _ _
        _ _ _ _ _ rfl rfl rfl rfl rfl rfl hu2' as ⟨a3, e3, p3, q3, ha3, he3, hp3, hq3⟩
      subst ha3 he3 hp3 hq3
      rw [next_words_eq M1 (16 * n + 8) (16 * n + 12) (16 * n + 16) (16 * n + 20) (16 * n + 24)
          (by omega) (by omega) (by omega) (by omega),
        next_words_eq M2 (16 * n + 8) (16 * n + 12) (16 * n + 16) (16 * n + 20) (16 * n + 24)
          (by omega) (by omega) (by omega) (by omega)]
      simp only [bind_ok]
      step as ⟨i3, hi3⟩
      step with k4_spec i3 (by scalar_tac) as ⟨u3, hu3⟩
      have hu3' : u3 = Kq (16 * n + 12) := by rw [hu3]; congr 1; scalar_tac
      step with rounds4_pair_spec H1 M1 H2 M2 (16 * n + 12) (16 * n + 16) (by omega) (by omega) _
        _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hu3' as ⟨a4, e4, p4, q4, ha4, he4, hp4, hq4⟩
      subst ha4 he4 hp4 hq4
      rw [next_words_eq M1 (16 * n + 12) (16 * n + 16) (16 * n + 20) (16 * n + 24) (16 * n + 28)
          (by omega) (by omega) (by omega) (by omega),
        next_words_eq M2 (16 * n + 12) (16 * n + 16) (16 * n + 20) (16 * n + 24) (16 * n + 28)
          (by omega) (by omega) (by omega) (by omega)]
      simp only [bind_ok]
      step as ⟨i4, hi4⟩
      refine ⟨⟨n + 1, by omega, by scalar_tac, ?_⟩, by scalar_tac⟩
      simp only [Prod.mk.injEq, show 16 * (n + 1) = 16 * n + 16 by omega, Nat.add_assoc,
        Nat.reduceAdd, and_self]
    · rename_i hge
      have hn3 : n = 3 := by scalar_tac
      subst hn3
      rw [WP.spec_ok]
  · exact ⟨n, hn, hi, rfl⟩

set_option maxHeartbeats 2000000 in
/-- `block_pair` compresses `block_a` into `state_a` and `block_b` into `state_b`. -/
theorem block_pair_spec (state_a : Array Std.U32 8#usize) (block_a : Slice Std.U8)
    (state_b : Array Std.U32 8#usize) (block_b : Slice Std.U8) (hla : block_a.length = 64)
    (hlb : block_b.length = 64) :
    hw.aarch64.sha256.block_pair state_a block_a state_b block_b ⦃ ra rb =>
      hv ra = Sha256.compress (hv state_a) (blockOf block_a.val) ∧
        hv rb = Sha256.compress (hv state_b) (blockOf block_b.val) ⦄ := by
  unfold hw.aarch64.sha256.block_pair
  simp only [core.hint.black_box, hw.aarch64.K256, bind_ok]
  have hlena : state_a.val.length = 8 := by scalar_tac
  have hlenb : state_b.val.length = 8 := by scalar_tac
  step as ⟨sa, hsa, hsal⟩
  have h1 : sa.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h1, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsa, Array.val_to_slice, bind_ok,
    state_lo]
  step as ⟨sb, hsb, hsbl⟩
  have h2 : sb.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h2, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsb, Array.val_to_slice, bind_ok,
    getD_drop, Nat.reduceAdd, state_hi]
  step as ⟨sc, hsc, hscl⟩
  have h3 : sc.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h3, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsc, Array.val_to_slice, bind_ok,
    state_lo]
  step as ⟨sd, hsd, hsdl⟩
  have h4 : sd.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h4, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsd, Array.val_to_slice, bind_ok,
    getD_drop, Nat.reduceAdd, state_hi]
  step with words_spec _ hla 0#usize (by decide) as ⟨m0, hm0⟩
  step with words_spec _ hla 1#usize (by decide) as ⟨m1, hm1⟩
  step with words_spec _ hla 2#usize (by decide) as ⟨m2, hm2⟩
  step with words_spec _ hla 3#usize (by decide) as ⟨m3, hm3⟩
  step with words_spec _ hlb 0#usize (by decide) as ⟨n0, hn0⟩
  step with words_spec _ hlb 1#usize (by decide) as ⟨n1, hn1⟩
  step with words_spec _ hlb 2#usize (by decide) as ⟨n2, hn2⟩
  step with words_spec _ hlb 3#usize (by decide) as ⟨n3, hn3⟩
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at hm0 hm1 hm2 hm3 hn0 hn1 hn2 hn3
  generalize hv state_a = Ga
  generalize hv state_b = Gb
  generalize blockOf block_a.val = MA at hm0 hm1 hm2 hm3 ⊢
  generalize blockOf block_b.val = MB at hn0 hn1 hn2 hn3 ⊢
  step with pair_loop_spec Ga MA Gb MB 0 (by omega) 0#usize (by simp [usize_val]) (HL Ga) (HR Ga)
    (HL Gb) (HR Gb) m0 m1 m2 m3 n0 n1 n2 n3 (by simp [HL, AB, C256.rounds_zero, Sha256.Vars.ofHash])
    (by simp [HR, EF, C256.rounds_zero, Sha256.Vars.ofHash])
    (by simp [HL, AB, C256.rounds_zero, Sha256.Vars.ofHash])
    (by simp [HR, EF, C256.rounds_zero, Sha256.Vars.ofHash])
    (by simpa using hm0) (by simpa using hm1) (by simpa using hm2) (by simpa using hm3)
    (by simpa using hn0) (by simpa using hn1) (by simpa using hn2) (by simpa using hn3)
    as ⟨a1, e1, p1, q1, x0, x1, x2, x3, y0, y1, y2, y3, ha1, he1, hp1, hq1, hx0, hx1, hx2, hx3,
      hy0, hy1, hy2, hy3⟩
  subst ha1 he1 hp1 hq1 hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
  step with k4_spec 12#usize (by decide) as ⟨u0, hu0⟩
  step with rounds4_pair_spec Ga MA Gb MB 48 52 rfl (by omega) _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
    rfl hu0 as ⟨a2, e2, p2, q2, ha2, he2, hp2, hq2⟩
  subst ha2 he2 hp2 hq2
  step with k4_spec 13#usize (by decide) as ⟨u1, hu1⟩
  step with rounds4_pair_spec Ga MA Gb MB 52 56 rfl (by omega) _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
    rfl hu1 as ⟨a3, e3, p3, q3, ha3, he3, hp3, hq3⟩
  subst ha3 he3 hp3 hq3
  step with k4_spec 14#usize (by decide) as ⟨u2, hu2⟩
  step with rounds4_pair_spec Ga MA Gb MB 56 60 rfl (by omega) _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
    rfl hu2 as ⟨a4, e4, p4, q4, ha4, he4, hp4, hq4⟩
  subst ha4 he4 hp4 hq4
  step with k4_spec 15#usize (by decide) as ⟨u3, hu3⟩
  step with rounds4_pair_spec Ga MA Gb MB 60 64 rfl (by omega) _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
    rfl hu3 as ⟨a5, e5, p5, q5, ha5, he5, hp5, hq5⟩
  subst ha5 he5 hp5 hq5
  simp only [generated.vaddq_u32, bind_ok, vadd_HL _ _ Ga rfl, vadd_HR _ _ Ga rfl,
    vadd_HL _ _ Gb rfl, vadd_HR _ _ Gb rfl]
  step with store_spec state_a (Sha256.compress Ga MA) as ⟨ra, hra⟩
  step with store_spec state_b (Sha256.compress Gb MB) as ⟨rb, hrb⟩
  exact ⟨hra, hrb⟩

/-- With `FEAT_SHA256`, `sha256_compress_pair` compresses each block into its own state. -/
theorem sha256_compress_pair_spec (state_a : Array Std.U32 8#usize) (block_a : Slice Std.U8)
    (state_b : Array Std.U32 8#usize) (block_b : Slice Std.U8) (hla : block_a.length = 64)
    (hlb : block_b.length = 64) (hc : cpuHasSha256 = true) :
    hw.aarch64.sha256_compress_pair state_a block_a state_b block_b ⦃ ra rb =>
      hv ra = Sha256.compress (hv state_a) (blockOf block_a.val) ∧
        hv rb = Sha256.compress (hv state_b) (blockOf block_b.val) ⦄ := by
  unfold hw.aarch64.sha256_compress_pair
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  simp only [hw.aarch64.sha256_available, hc, bind_ok]
  step
  step
  step
  exact block_pair_spec state_a block_a state_b block_b hla hlb

end Sha2Hmac.Hw256
