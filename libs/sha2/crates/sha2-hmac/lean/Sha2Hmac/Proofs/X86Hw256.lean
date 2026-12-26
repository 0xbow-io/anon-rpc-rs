import Sha2Hmac.Proofs.Exec
import Sha2Hmac.Proofs.Hw256
import Sha2Hmac.Proofs.X86Sha256
import Sha2Hmac.X86.Funs

/-!
# The x86_64 SHA-256 backend

`hw.x86.sha256_compress` (`src/hw/x86.rs`) equals the specification's compression folded over the
64-byte blocks of its input, with each intrinsic the instruction model of `lean/x86-64`. The
registers hold the specification's words as `X86Sha256.ABEF` and `X86Sha256.CDGH` lay them out,
and `Hw256.Wq` and `Hw256.Kq` hold four schedule words and four round constants. A schedule group
is in one of two forms: `Wq M t`, or `S1 M t`, what `SHA256MSG1` makes of it on the way to
`Wq M (t + 16)`. `compress_spec` covers both values of `cpuHasSha`: the instructions and the
portable code compute the same function.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec ArmA64
open sha2_hmac.x86

namespace Sha2Hmac.X86Hw256

open Arm256 (L)
open C256 (sch hv blockOf)
open Hw256 (Wq Kq kk L_words rounds_succ' toNat_append' getD_slice lift_eq usize_val index_ok w32_bv
  Hk next_some next_none_spec update8 final_eq)
open X86Sha256 (ABEF CDGH S1)

/-! ## Loads and constants -/

theorem le64_bv (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) :
    (core.num.I64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).bv =
      b7.bv ++ b6.bv ++ b5.bv ++ b4.bv ++ b3.bv ++ b2.bv ++ b1.bv ++ b0.bv := by
  apply BitVec.eq_of_toNat_eq
  have e : (core.num.I64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).bv.toNat
      = leNat [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv] := by
    rw [← fromLEBytes_toNat]
    rfl
  rw [e]
  simp only [toNat_append', leNat, Nat.reducePow]
  omega

theorem set_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    X86_64._mm_set_epi64x (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)
        (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
  have h : ∀ r : BitVec 128, lanes64 (elem r 0 64) (elem r 1 64) = r := fun r => by bits
  rw [← h (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15), elem_lanes8_64_0,
    elem_lanes8_64_1]
  rfl

theorem words_spec (s : Slice Std.U8) (hs : s.length = 64) (i : Std.Usize) (hi : i.val < 4) :
    hw.x86.shani.words s i ⦃ r => r = Wq (blockOf s.val) (4 * i.val) ⦄ := by
  unfold hw.x86.shani.words
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨b, hb, hbl⟩
  have hlen : b.val.length = 16 := by scalar_tac
  have hg : ∀ j : Std.Usize, j.val < 16 →
      Slice.index_usize b j = ok (s.val.getD (16 * i.val + j.val) 0#u8) := by
    intro j hj
    have hj' : j.val < b.val.length := by omega
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hj']
    congr 1
    have : b.val[j.val] = b.val.getD j.val 0#u8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    rw [this, hb, getD_slice _ _ _ _ _ ⟨by scalar_tac, by scalar_tac⟩]
    congr 1
    scalar_tac
  simp only [hg 0#usize (by decide), hg 1#usize (by decide), hg 2#usize (by decide),
    hg 3#usize (by decide), hg 4#usize (by decide), hg 5#usize (by decide), hg 6#usize (by decide),
    hg 7#usize (by decide), hg 8#usize (by decide), hg 9#usize (by decide),
    hg 10#usize (by decide), hg 11#usize (by decide), hg 12#usize (by decide),
    hg 13#usize (by decide), hg 14#usize (by decide), hg 15#usize (by decide), usize_val, bind_ok,
    lift_eq, core.core_arch.x86.sse2._mm_set_epi64x, core.core_arch.x86.ssse3._mm_shuffle_epi8,
    le64_bv, set_lanes8, WP.spec_ok]
  rw [← L_words s.val (by scalar_tac) i.val hi]
  exact X86_64.shuffle_epi8_swap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem K_eq : sha2_hmac.x86.sha256.K = sha2_hmac.sha256.K := by
  with_unfolding_all rfl

theorem u32x4_eq (w0 w1 w2 w3 : Std.U32) :
    hw.x86.shani.u32x4 w0 w1 w2 w3 = ok (L (w32 w0) (w32 w1) (w32 w2) (w32 w3)) := by
  simp only [hw.x86.shani.u32x4, core.num.U32.cast_signed, lift_eq, bind_ok,
    core.core_arch.x86.sse2._mm_set_epi32]
  rfl

theorem k_eq (i : Std.Usize) (hi : i.val < 16) : hw.x86.shani.k i = ok (Kq (4 * i.val)) := by
  apply eq_ok
  have hg : ∀ (j : Std.Usize) (q : Nat), j.val = 4 * i.val + q → q < 4 →
      Array.index_usize sha2_hmac.x86.sha256.K j =
        ok (sha2_hmac.sha256.K.val.getD (4 * i.val + q) 0#u32) := by
    intro j q hj hq
    have hl : sha2_hmac.sha256.K.val.length = 64 := by scalar_tac
    rw [K_eq, index_ok _ _ (by scalar_tac), getElem!_pos _ _ (by omega)]
    simp only [hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  unfold hw.x86.shani.k
  step as ⟨i1, hi1⟩
  rw [hg i1 0 (by omega) (by decide), bind_ok]
  step as ⟨i3, hi3⟩
  rw [hg i3 1 (by scalar_tac) (by decide), bind_ok]
  step as ⟨i5, hi5⟩
  rw [hg i5 2 (by scalar_tac) (by decide), bind_ok]
  step as ⟨i7, hi7⟩
  rw [hg i7 3 (by scalar_tac) (by decide), bind_ok, u32x4_eq, WP.spec_ok]
  simp only [Kq, kk, Nat.add_zero]

/-! ## Four rounds and one schedule group -/

section
variable (H : Sha256.HashValue) (M : Block32)

/-- Two `SHA256RNDS2` run four of the specification's rounds. -/
theorem rounds4 (t u : Nat) (hu : u = t + 4) (ht : u ≤ 64) :
    X86_64._mm_sha256rnds2_epu32 (CDGH (Sha256.rounds t H M)) (ABEF (Sha256.rounds t H M))
        (X86_64._mm_add_epi32 (Wq M t) (Kq t)) = CDGH (Sha256.rounds u H M) ∧
      X86_64._mm_sha256rnds2_epu32 (ABEF (Sha256.rounds t H M)) (CDGH (Sha256.rounds u H M))
        (X86_64._mm_shuffle_epi32 14 (X86_64._mm_add_epi32 (Wq M t) (Kq t))) =
        ABEF (Sha256.rounds u H M) := by
  subst hu
  have hr : Arm256.round4 (Sha256.rounds t H M) (kk t) (kk (t + 1)) (kk (t + 2)) (kk (t + 3))
      (sch M t) (sch M (t + 1)) (sch M (t + 2)) (sch M (t + 3)) =
      Sha256.rounds (t + 4) H M := by
    have h1 := rounds_succ' H M t (by omega)
    have h2 := rounds_succ' H M (t + 1) (by omega)
    have h3 := rounds_succ' H M (t + 2) (by omega)
    have h4 := rounds_succ' H M (t + 3) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4
    rw [h4, h3, h2, h1]
    rfl
  have g := X86Sha256.group4 (Sha256.rounds t H M) (kk t) (kk (t + 1)) (kk (t + 2)) (kk (t + 3))
    (sch M t) (sch M (t + 1)) (sch M (t + 2)) (sch M (t + 3))
  simp only [hr] at g
  refine ⟨g.1, ?_⟩
  have g2 := g.2
  rw [g.1] at g2
  exact g2

theorem msg1 (t u : Nat) (hu : u = t + 4) :
    X86_64._mm_sha256msg1_epu32 (Wq M t) (Wq M u) = S1 M t := by
  subst hu
  simp only [Wq, Nat.add_assoc, Nat.reduceAdd]
  exact X86Sha256.msg1_eq M t

theorem msg2 (t a b c : Nat) (ha : a = t + 8) (hb : b = t + 12) (hc : c = t + 16) :
    X86_64._mm_sha256msg2_epu32 (X86_64._mm_add_epi32 (S1 M t)
        (X86_64._mm_alignr_epi8 4 (Wq M b) (Wq M a))) (Wq M b) = Wq M c := by
  subst ha hb hc
  simp only [Wq, Nat.add_assoc, Nat.reduceAdd]
  exact X86Sha256.schedule4 M t

/-! ## The rounds of a block -/

theorem add_lit (a b c : Std.Usize) (h : c.val = a.val + b.val) : a + b = ok c := by
  have hs := Std.Usize.add_spec (x := a) (y := b) (by scalar_tac)
  obtain ⟨v, e, hv⟩ := ok_of_spec hs
  rw [e]
  congr 1
  scalar_tac

theorem alignr4 (a b : BitVec 128) :
    core.core_arch.x86.ssse3._mm_alignr_epi8 4#i32 a b = ok (X86_64._mm_alignr_epi8 4 a b) := by
  unfold core.core_arch.x86.ssse3._mm_alignr_epi8
  rw [ite_eq_left (by decide)]
  rfl

theorem shuffle_0e (a : BitVec 128) :
    core.core_arch.x86.sse2._mm_shuffle_epi32 14#i32 a = ok (X86_64._mm_shuffle_epi32 14 a) := by
  unfold core.core_arch.x86.sse2._mm_shuffle_epi32
  rw [ite_eq_left (by decide)]
  rfl

/-- Rounds 16 to 31. -/
theorem group1 : hw.x86.shani.blocks_loop0_loop0.body (ABEF (Sha256.rounds 16 H M))
    (CDGH (Sha256.rounds 16 H M)) (Wq M 16) (S1 M 4) (S1 M 8) (Wq M 12) 4#usize =
    ok (.cont (ABEF (Sha256.rounds 32 H M), CDGH (Sha256.rounds 32 H M), Wq M 32,
      S1 M 20, S1 M 24, Wq M 28, 8#usize)) := by
  unfold hw.x86.shani.blocks_loop0_loop0.body
  rw [ite_eq_left (by decide)]
  simp only [k_eq 4#usize (by decide), k_eq 5#usize (by decide), k_eq 6#usize (by decide),
    k_eq 7#usize (by decide), add_lit 4#usize 1#usize 5#usize (by simp [usize_val]),
    add_lit 4#usize 2#usize 6#usize (by simp [usize_val]),
    add_lit 4#usize 3#usize 7#usize (by simp [usize_val]),
    add_lit 4#usize 4#usize 8#usize (by simp [usize_val]), usize_val, Nat.reduceMul, alignr4,
    shuffle_0e, core.core_arch.x86.sse2._mm_add_epi32,
    core.core_arch.x86.sha._mm_sha256rnds2_epu32, core.core_arch.x86.sha._mm_sha256msg1_epu32,
    core.core_arch.x86.sha._mm_sha256msg2_epu32, bind_ok, (rounds4 H M 16 20 rfl (by decide)).1,
    (rounds4 H M 16 20 rfl (by decide)).2, (rounds4 H M 20 24 rfl (by decide)).1,
    (rounds4 H M 20 24 rfl (by decide)).2, (rounds4 H M 24 28 rfl (by decide)).1,
    (rounds4 H M 24 28 rfl (by decide)).2, (rounds4 H M 28 32 rfl (by decide)).1,
    (rounds4 H M 28 32 rfl (by decide)).2, msg1 M 12 16 rfl, msg1 M 16 20 rfl, msg1 M 20 24 rfl,
    msg1 M 24 28 rfl, msg2 M 4 12 16 20 rfl rfl rfl, msg2 M 8 16 20 24 rfl rfl rfl,
    msg2 M 12 20 24 28 rfl rfl rfl, msg2 M 16 24 28 32 rfl rfl rfl]

/-- Rounds 32 to 47. -/
theorem group2 : hw.x86.shani.blocks_loop0_loop0.body (ABEF (Sha256.rounds 32 H M))
    (CDGH (Sha256.rounds 32 H M)) (Wq M 32) (S1 M 20) (S1 M 24) (Wq M 28) 8#usize =
    ok (.cont (ABEF (Sha256.rounds 48 H M), CDGH (Sha256.rounds 48 H M), Wq M 48,
      S1 M 36, S1 M 40, Wq M 44, 12#usize)) := by
  unfold hw.x86.shani.blocks_loop0_loop0.body
  rw [ite_eq_left (by decide)]
  simp only [k_eq 8#usize (by decide), k_eq 9#usize (by decide), k_eq 10#usize (by decide),
    k_eq 11#usize (by decide), add_lit 8#usize 1#usize 9#usize (by simp [usize_val]),
    add_lit 8#usize 2#usize 10#usize (by simp [usize_val]),
    add_lit 8#usize 3#usize 11#usize (by simp [usize_val]),
    add_lit 8#usize 4#usize 12#usize (by simp [usize_val]), usize_val, Nat.reduceMul, alignr4,
    shuffle_0e, core.core_arch.x86.sse2._mm_add_epi32,
    core.core_arch.x86.sha._mm_sha256rnds2_epu32, core.core_arch.x86.sha._mm_sha256msg1_epu32,
    core.core_arch.x86.sha._mm_sha256msg2_epu32, bind_ok, (rounds4 H M 32 36 rfl (by decide)).1,
    (rounds4 H M 32 36 rfl (by decide)).2, (rounds4 H M 36 40 rfl (by decide)).1,
    (rounds4 H M 36 40 rfl (by decide)).2, (rounds4 H M 40 44 rfl (by decide)).1,
    (rounds4 H M 40 44 rfl (by decide)).2, (rounds4 H M 44 48 rfl (by decide)).1,
    (rounds4 H M 44 48 rfl (by decide)).2, msg1 M 28 32 rfl, msg1 M 32 36 rfl, msg1 M 36 40 rfl,
    msg1 M 40 44 rfl, msg2 M 20 28 32 36 rfl rfl rfl, msg2 M 24 32 36 40 rfl rfl rfl,
    msg2 M 28 36 40 44 rfl rfl rfl, msg2 M 32 40 44 48 rfl rfl rfl]

/-- Rounds 16 to 47. -/
theorem inner : hw.x86.shani.blocks_loop0_loop0 (ABEF (Sha256.rounds 16 H M))
    (CDGH (Sha256.rounds 16 H M)) (Wq M 16) (S1 M 4) (S1 M 8) (Wq M 12) 4#usize =
    ok (ABEF (Sha256.rounds 48 H M), CDGH (Sha256.rounds 48 H M), Wq M 48, S1 M 36, S1 M 40,
      Wq M 44) := by
  have h3 : hw.x86.shani.blocks_loop0_loop0.body (ABEF (Sha256.rounds 48 H M))
      (CDGH (Sha256.rounds 48 H M)) (Wq M 48) (S1 M 36) (S1 M 40) (Wq M 44) 12#usize =
      ok (.done (ABEF (Sha256.rounds 48 H M), CDGH (Sha256.rounds 48 H M), Wq M 48, S1 M 36,
        S1 M 40, Wq M 44)) := by
    unfold hw.x86.shani.blocks_loop0_loop0.body
    rw [ite_eq_right (by decide)]
  unfold hw.x86.shani.blocks_loop0_loop0
  rw [loop]
  simp only [group1 H M, bind_ok]
  rw [loop]
  simp only [group2 H M, bind_ok]
  rw [loop]
  simp only [h3, bind_ok]

/-! ## Whole blocks -/

/-- The hash value as the kernel keeps it: `A`, `B`, `E`, `F`. -/
def HF (G : Sha256.HashValue) : BitVec 128 := L G[5] G[4] G[1] G[0]

/-- The hash value as the kernel keeps it: `C`, `D`, `G`, `H`. -/
def HG (G : Sha256.HashValue) : BitVec 128 := L G[7] G[6] G[3] G[2]

theorem rounds_zero_abef : ABEF (Sha256.rounds 0 H M) = HF H := by
  simp [HF, ABEF, C256.rounds_zero, Sha256.Vars.ofHash]

theorem rounds_zero_cdgh : CDGH (Sha256.rounds 0 H M) = HG H := by
  simp [HG, CDGH, C256.rounds_zero, Sha256.Vars.ofHash]

theorem add_HF : X86_64._mm_add_epi32 (ABEF (Sha256.rounds 64 H M)) (HF H) =
    HF (Sha256.compress H M) := by
  simp only [ABEF, HF, X86Sha256.add_L, Sha256.compress]
  rfl

theorem add_HG : X86_64._mm_add_epi32 (CDGH (Sha256.rounds 64 H M)) (HG H) =
    HG (Sha256.compress H M) := by
  simp only [CDGH, HG, X86Sha256.add_L, Sha256.compress]
  rfl

end

theorem words_eq (s : Slice Std.U8) (hs : s.length = 64) (i : Std.Usize) (hi : i.val < 4) :
    hw.x86.shani.words s i = ok (Wq (blockOf s.val) (4 * i.val)) :=
  eq_ok (words_spec s hs i hi)

/-- One block: its words loaded, the 64 rounds, and the hash value it started from added. -/
theorem body_some (G : Sha256.HashValue) (s2 : Slice (Array Std.U8 64#usize)) (k : Nat)
    (hlt : k < s2.val.length) :
    hw.x86.shani.blocks_loop0.body ⟨s2, k⟩ (HF G) (HG G) =
      ok (.cont (⟨s2, k + 1⟩, HF (Sha256.compress G (blockOf (s2.val[k]).val)),
        HG (Sha256.compress G (blockOf (s2.val[k]).val)))) := by
  unfold hw.x86.shani.blocks_loop0.body
  rw [next_some s2 k hlt, bind_ok]
  rw [uncurry_apply_pair]
  generalize s2.val[k] = block
  have hl : (Array.to_slice block).length = 64 := by simp [Slice.length, Array.val_to_slice]
  simp only [lift_eq, bind_ok, words_eq _ hl 0#usize (by decide), words_eq _ hl 1#usize (by decide),
    words_eq _ hl 2#usize (by decide), words_eq _ hl 3#usize (by decide), Array.val_to_slice]
  generalize blockOf block.val = M
  rw [← rounds_zero_abef G M, ← rounds_zero_cdgh G M]
  simp only [k_eq 0#usize (by decide), k_eq 1#usize (by decide), k_eq 2#usize (by decide),
    k_eq 3#usize (by decide), k_eq 12#usize (by decide), k_eq 13#usize (by decide),
    k_eq 14#usize (by decide), k_eq 15#usize (by decide), usize_val, Nat.reduceMul, Nat.mul_zero,
    Nat.mul_one, alignr4, shuffle_0e, core.core_arch.x86.sse2._mm_add_epi32,
    core.core_arch.x86.sha._mm_sha256rnds2_epu32, core.core_arch.x86.sha._mm_sha256msg1_epu32,
    core.core_arch.x86.sha._mm_sha256msg2_epu32, bind_ok, (rounds4 G M 0 4 rfl (by decide)).1,
    (rounds4 G M 0 4 rfl (by decide)).2, (rounds4 G M 4 8 rfl (by decide)).1,
    (rounds4 G M 4 8 rfl (by decide)).2, (rounds4 G M 8 12 rfl (by decide)).1,
    (rounds4 G M 8 12 rfl (by decide)).2, (rounds4 G M 12 16 rfl (by decide)).1,
    (rounds4 G M 12 16 rfl (by decide)).2, (rounds4 G M 48 52 rfl (by decide)).1,
    (rounds4 G M 48 52 rfl (by decide)).2, (rounds4 G M 52 56 rfl (by decide)).1,
    (rounds4 G M 52 56 rfl (by decide)).2, (rounds4 G M 56 60 rfl (by decide)).1,
    (rounds4 G M 56 60 rfl (by decide)).2, (rounds4 G M 60 64 rfl (by decide)).1,
    (rounds4 G M 60 64 rfl (by decide)).2, msg1 M 0 4 rfl, msg1 M 4 8 rfl, msg1 M 8 12 rfl,
    msg1 M 44 48 rfl, msg2 M 0 8 12 16 rfl rfl rfl, msg2 M 36 44 48 52 rfl rfl rfl,
    msg2 M 40 48 52 56 rfl rfl rfl, msg2 M 44 52 56 60 rfl rfl rfl, inner G M,
    uncurry_apply_pair]
  rw [rounds_zero_abef G M, rounds_zero_cdgh G M, add_HF, add_HG]

/-- The loop over the blocks folds the compression over them. -/
theorem outer_spec (H : Sha256.HashValue) (data : Slice Std.U8) (s2 : Slice (Array Std.U8 64#usize))
    (hs2 : s2.val = (List.finRange (data.val.length / 64)).map (chunkOf 64#usize data.val)) :
    hw.x86.shani.blocks_loop0 ⟨s2, 0⟩ (HF H) (HG H) ⦃ a e =>
      a = HF (Hk H (data.val.map w8) s2.val.length) ∧
        e = HG (Hk H (data.val.map w8) s2.val.length) ⦄ := by
  unfold hw.x86.shani.blocks_loop0
  apply loop.spec_decr_nat (fun x => s2.val.length - x.1.i)
    (fun x => ∃ k, k ≤ s2.val.length ∧ x.1 = ⟨s2, k⟩ ∧ x.2.1 = HF (Hk H (data.val.map w8) k) ∧
      x.2.2 = HG (Hk H (data.val.map w8) k))
  · rintro ⟨it, abef, cdgh⟩ ⟨k, hkl, hit, ha, hc⟩
    simp only at hit ha hc
    subst hit ha hc
    dsimp only
    by_cases hlt : k < s2.val.length
    · have hblk : blockOf (s2.val[k]).val = Model.block32 (data.val.map w8) k := by
        rw [← C256.blockOf_window]
        congr 1
        simp [hs2, chunkOf, Array.from_val, usize_val]
      rw [body_some _ s2 k hlt, WP.spec_ok]
      refine ⟨⟨k + 1, by omega, rfl, ?_, ?_⟩, Nat.sub_lt_sub_left hlt (Nat.lt_succ_self k)⟩ <;>
        simp only [Hk, C256.fold_range_succ, hblk]
    · unfold hw.x86.shani.blocks_loop0.body
      step with next_none_spec s2 k (by omega) as ⟨o, it', ho, hit'⟩
      subst ho hit'
      simp only [WP.spec_ok]
      have : k = s2.val.length := by omega
      subst this
      exact ⟨rfl, rfl⟩
  · exact ⟨0, Nat.zero_le _, rfl, by simp [Hk], by simp [Hk]⟩

/-! ## The state between its two layouts -/

theorem shuffle_b1 (a b c d : UInt32) :
    core.core_arch.x86.sse2._mm_shuffle_epi32 177#i32 (L a b c d) = ok (L b a d c) := by
  unfold core.core_arch.x86.sse2._mm_shuffle_epi32
  rw [ite_eq_left (by decide)]
  exact congrArg ok (X86_64.shuffle_epi32_b1 _ _ _ _)

theorem shuffle_1b (a b c d : UInt32) :
    core.core_arch.x86.sse2._mm_shuffle_epi32 27#i32 (L a b c d) = ok (L d c b a) := by
  unfold core.core_arch.x86.sse2._mm_shuffle_epi32
  rw [ite_eq_left (by decide)]
  exact congrArg ok (X86_64.shuffle_epi32_1b _ _ _ _)

theorem alignr8 (a b c d e f g h : UInt32) :
    core.core_arch.x86.ssse3._mm_alignr_epi8 8#i32 (L e f g h) (L a b c d) = ok (L c d e f) := by
  unfold core.core_arch.x86.ssse3._mm_alignr_epi8
  rw [ite_eq_left (by decide)]
  exact congrArg ok (X86_64.alignr_epi8_8 _ _ _ _ _ _ _ _)

theorem blend_f0 (a b c d e f g h : UInt32) :
    core.core_arch.x86.sse41._mm_blend_epi16 240#i32 (L a b c d) (L e f g h) = ok (L a b g h) := by
  unfold core.core_arch.x86.sse41._mm_blend_epi16
  rw [ite_eq_left (by decide)]
  exact congrArg ok (X86_64.blend_epi16_f0 _ _ _ _ _ _ _ _)

theorem extract_0 (a b c d : UInt32) :
    core.core_arch.x86.sse41._mm_extract_epi32 0#i32 (L a b c d) = ok ⟨a.toBitVec⟩ := by
  unfold core.core_arch.x86.sse41._mm_extract_epi32
  rw [ite_eq_left (by decide)]
  exact congrArg (fun x : BitVec 32 => ok (IScalar.mk (ty := .I32) x)) (X86_64.extract_epi32_0 _ _ _ _)

theorem extract_1 (a b c d : UInt32) :
    core.core_arch.x86.sse41._mm_extract_epi32 1#i32 (L a b c d) = ok ⟨b.toBitVec⟩ := by
  unfold core.core_arch.x86.sse41._mm_extract_epi32
  rw [ite_eq_left (by decide)]
  exact congrArg (fun x : BitVec 32 => ok (IScalar.mk (ty := .I32) x)) (X86_64.extract_epi32_1 _ _ _ _)

theorem extract_2 (a b c d : UInt32) :
    core.core_arch.x86.sse41._mm_extract_epi32 2#i32 (L a b c d) = ok ⟨c.toBitVec⟩ := by
  unfold core.core_arch.x86.sse41._mm_extract_epi32
  rw [ite_eq_left (by decide)]
  exact congrArg (fun x : BitVec 32 => ok (IScalar.mk (ty := .I32) x)) (X86_64.extract_epi32_2 _ _ _ _)

theorem extract_3 (a b c d : UInt32) :
    core.core_arch.x86.sse41._mm_extract_epi32 3#i32 (L a b c d) = ok ⟨d.toBitVec⟩ := by
  unfold core.core_arch.x86.sse41._mm_extract_epi32
  rw [ite_eq_left (by decide)]
  exact congrArg (fun x : BitVec 32 => ok (IScalar.mk (ty := .I32) x)) (X86_64.extract_epi32_3 _ _ _ _)

/-- `blocks` folds the compression over the input's whole 64-byte blocks. -/
theorem blocks_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8) :
    hw.x86.shani.blocks state data ⦃ r =>
      hv r = (Model.blocks32 (data.val.map w8)).foldl Sha256.compress (hv state) ⦄ := by
  unfold hw.x86.shani.blocks
  have hlen : state.val.length = 8 := by scalar_tac
  have hg : ∀ j : Std.Usize, (hj : j.val < 8) →
      Array.index_usize state j = ok ⟨((hv state)[j.val]'hj).toBitVec⟩ := by
    intro j hj
    rw [index_ok _ _ (by scalar_tac), getElem!_pos _ _ (by omega)]
    simp only [hv, Vector.getElem_ofFn, w32_bv, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j.val < state.val.length by omega), Option.getD_some]
  have hw (x : UInt32) : w32 ⟨x.toBitVec⟩ = x := rfl
  simp only [hg 0#usize (by decide), hg 1#usize (by decide), hg 2#usize (by decide),
    hg 3#usize (by decide), hg 4#usize (by decide), hg 5#usize (by decide),
    hg 6#usize (by decide), hg 7#usize (by decide), usize_val, bind_ok, u32x4_eq, hw, shuffle_b1,
    shuffle_1b, alignr8, blend_f0, core.slice.Slice.as_chunks,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  simp only [show ¬ (64 = 0) by decide, ite_false, bind_ok]
  rw [show L (hv state)[5] (hv state)[4] (hv state)[1] (hv state)[0] = HF (hv state) from rfl,
    show L (hv state)[7] (hv state)[6] (hv state)[3] (hv state)[2] = HG (hv state) from rfl]
  step with outer_spec (hv state) data
    (Slice.from ((List.finRange (data.val.length / 64)).map (chunkOf 64#usize data.val))
      (by simp; scalar_tac)) (by simp) as ⟨a1, e1, ha1, he1⟩
  subst ha1 he1
  simp only [HF, HG, shuffle_b1, shuffle_1b, alignr8, blend_f0, extract_0, extract_1, extract_2,
    extract_3, core.num.I32.cast_unsigned, bind_ok, update8, usize_val, Nat.reduceLT]
  rw [WP.spec_ok]
  refine (final_eq state _).trans ?_
  simp only [Hk, Model.blocks32, Slice.from_val, List.length_map, List.length_finRange]

/-- With the SHA extensions, `sha256_compress` folds the compression over the 64-byte blocks. -/
theorem sha256_compress_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (hn : data.length % 64 = 0) (hc : cpuHasSha = true) :
    hw.x86.sha256_compress state data ⦃ r =>
      hv r = (Model.blocks32 (data.val.map w8)).foldl Sha256.compress (hv state) ⦄ := by
  unfold hw.x86.sha256_compress
  have hL : sha2_hmac.x86.sha256.SHA256_BLOCK_LEN.val = 64 := by
    simp [sha2_hmac.x86.sha256.SHA256_BLOCK_LEN]
  simp only [hw.x86.sha256_available, hc, bind_ok]
  step
  step as ⟨b, hb⟩
  have : b = true := by simp [hb, hL, Slice.len, hn]
  subst this
  step
  exact blocks_spec state data

end Sha2Hmac.X86Hw256
