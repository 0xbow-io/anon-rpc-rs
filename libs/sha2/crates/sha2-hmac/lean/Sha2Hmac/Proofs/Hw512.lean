import Sha2Hmac.Proofs.Arm512
import Sha2Hmac.Proofs.Hw256
import Sha2Hmac.Proofs.Portable512

/-!
# The SHA-512 instruction backend

`hw.aarch64.sha512_compress` (`src/hw/aarch64.rs`) equals the specification's compression folded
over the 128-byte blocks of its input, with each intrinsic the instruction model of `lean/arm-a64`.
The four registers hold the working variables in pairs, `AB`, `CD`, `EF` and `GH`, as `Arm512.L`
lays them out. A block's 80 rounds are forty calls of `rounds2`, each `Arm512.rounds2`
(`rounds2_spec`), with the registers taking each other's roles in turn (`AB_CD`, `EF_GH`), and
each schedule step is `Arm512.schedule2` (`next_words_spec`). `compress_spec` covers both values
of `cpuHasSha512`: the instructions and the portable code compute the same function.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac ArmA64
open core.core_arch.arm_shared.neon

namespace Sha2Hmac.Hw512

open Arm512 (L)
open C512 (sch hv blockOf)
open Hw256 (getD_slice index_ok lift_eq usize_val next_some next_none_spec update8 getD_set_ne
  getD_set_eq)

/-! ## Bytes and words -/

/-- Eight bytes in REV64's order are the big-endian word section 5.2.2 parses. -/
theorem be64_eq (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) :
    be64 b0.bv b1.bv b2.bv b3.bv b4.bv b5.bv b6.bv b7.bv =
      (UInt64.ofNat
        (Model.beNat [w8 b0, w8 b1, w8 b2, w8 b3, w8 b4, w8 b5, w8 b6, w8 b7])).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h0 := b0.bv.isLt
  have h1 := b1.bv.isLt
  have h2 := b2.bv.isLt
  have h3 := b3.bv.isLt
  have h4 := b4.bv.isLt
  have h5 := b5.bv.isLt
  have h6 := b6.bv.isLt
  have h7 := b7.bv.isLt
  simp only [U8.bv_toNat, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [be64, Hw256.toNat_append', UInt64.toNat_toBitVec, UInt64.toNat_ofNat', Model.beNat,
    List.foldl_cons, List.foldl_nil, w8_toNat, U8.bv_toNat, Nat.reducePow]
  omega

theorem w64_bv (x : Std.U64) : (w64 x).toBitVec = x.bv := rfl

/-- Word `j` of a block is bytes `8 j` to `8 j + 7` big-endian. -/
theorem word_bits (l : List Std.U8) (hl : 128 ≤ l.length) (j : Nat) (hj : j < 16) :
    (sch (blockOf l) j).toBitVec =
      be64 (l.getD (8 * j) 0#u8).bv (l.getD (8 * j + 1) 0#u8).bv (l.getD (8 * j + 2) 0#u8).bv
        (l.getD (8 * j + 3) 0#u8).bv (l.getD (8 * j + 4) 0#u8).bv (l.getD (8 * j + 5) 0#u8).bv
        (l.getD (8 * j + 6) 0#u8).bv (l.getD (8 * j + 7) 0#u8).bv := by
  have h0 : 8 * j < l.length := by omega
  have h1 : 8 * j + 1 < l.length := by omega
  have h2 : 8 * j + 2 < l.length := by omega
  have h3 : 8 * j + 3 < l.length := by omega
  have h4 : 8 * j + 4 < l.length := by omega
  have h5 : 8 * j + 5 < l.length := by omega
  have h6 : 8 * j + 6 < l.length := by omega
  have h7 : 8 * j + 7 < l.length := by omega
  rw [C512.sch_lt _ _ hj, be64_eq]
  simp only [blockOf, Model.block64, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add,
    Model.word64, C512.take8 (l.map w8) (8 * j) (by simp; omega), List.getElem_map,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4,
    List.getElem?_eq_getElem h5, List.getElem?_eq_getElem h6, List.getElem?_eq_getElem h7,
    Option.getD_some]

/-! ## The registers -/

def AB (v : Sha512.Vars) : BitVec 128 := L v.a v.b
def CD (v : Sha512.Vars) : BitVec 128 := L v.c v.d
def EF (v : Sha512.Vars) : BitVec 128 := L v.e v.f
def GH (v : Sha512.Vars) : BitVec 128 := L v.g v.h

/-- The schedule words `W_t` and `W_{t+1}` of block `M`. -/
def Wp (M : Block64) (t : Nat) : BitVec 128 := L (sch M t) (sch M (t + 1))

/-- Round constant `t` as the extraction's table holds it. -/
def kk (t : Nat) : UInt64 := w64 (sha512.K.val.getD t 0#u64)

def Kp (t : Nat) : BitVec 128 := L (kk t) (kk (t + 1))

theorem kk_eq (t : Nat) (ht : t < 80) : kk t = Sha512.K[t] := by
  have hl : t < sha512.K.val.length := by scalar_tac
  rw [kk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    C512.K_get t hl]

/-- Two rounds from `rounds t` reach `rounds (t + 2)`. -/
theorem rounds_two (H : Sha512.HashValue) (M : Block64) (t : Nat) (ht : t + 2 ≤ 80) :
    Sha512.rounds (t + 2) H M =
      Arm512.round2 (Sha512.rounds t H M) (kk t) (kk (t + 1)) (sch M t) (sch M (t + 1)) := by
  rw [C512.rounds_succ H M (t + 1) (by omega), C512.rounds_succ H M t (by omega),
    kk_eq t (by omega), kk_eq (t + 1) (by omega)]
  rfl

/-- After two rounds the old `(a, b)` are `(c, d)`. -/
theorem AB_CD (H : Sha512.HashValue) (M : Block64) (s t : Nat) (ht : t = s + 2) (h : t ≤ 80) :
    AB (Sha512.rounds s H M) = CD (Sha512.rounds t H M) := by
  subst ht
  rw [rounds_two H M s h]
  rfl

/-- After two rounds the old `(e, f)` are `(g, h)`. -/
theorem EF_GH (H : Sha512.HashValue) (M : Block64) (s t : Nat) (ht : t = s + 2) (h : t ≤ 80) :
    EF (Sha512.rounds s H M) = GH (Sha512.rounds t H M) := by
  subst ht
  rw [rounds_two H M s h]
  rfl

theorem L_words (l : List Std.U8) (hl : 128 ≤ l.length) (i : Nat) (hi : i < 8) :
    lanes64
        (be64 (l.getD (16 * i) 0#u8).bv (l.getD (16 * i + 1) 0#u8).bv
          (l.getD (16 * i + 2) 0#u8).bv (l.getD (16 * i + 3) 0#u8).bv
          (l.getD (16 * i + 4) 0#u8).bv (l.getD (16 * i + 5) 0#u8).bv
          (l.getD (16 * i + 6) 0#u8).bv (l.getD (16 * i + 7) 0#u8).bv)
        (be64 (l.getD (16 * i + 8) 0#u8).bv (l.getD (16 * i + 9) 0#u8).bv
          (l.getD (16 * i + 10) 0#u8).bv (l.getD (16 * i + 11) 0#u8).bv
          (l.getD (16 * i + 12) 0#u8).bv (l.getD (16 * i + 13) 0#u8).bv
          (l.getD (16 * i + 14) 0#u8).bv (l.getD (16 * i + 15) 0#u8).bv) =
      Wp (blockOf l) (2 * i) := by
  simp only [Wp, L, word_bits l hl (2 * i) (by omega), word_bits l hl (2 * i + 1) (by omega)]
  simp only [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.reduceMul, Nat.reduceAdd]

/-! ## The kernel's functions -/

theorem vext_ok (a b : uint64x2_t) :
    generated.vextq_u64 1#i32 a b = ok (ArmA64.vextq_u64 1 a b) := by
  unfold generated.vextq_u64
  rw [if_pos (by decide)]
  simp only [show (1#i32).val.toNat = 1 by decide]

theorem words_spec (s : Slice Std.U8) (hs : s.length = 128) (i : Std.Usize) (hi : i.val < 8) :
    hw.aarch64.sha512.words s i ⦃ r => r = Wp (blockOf s.val) (2 * i.val) ⦄ := by
  unfold hw.aarch64.sha512.words hw.aarch64.load16
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s1, hs1, hs1l⟩
  have h : s1.len = 16#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect, hw.aarch64.load_u8x16, generated.vrev64q_u8,
    generated.vreinterpretq_u64_u8, bind_ok, WP.spec_ok, Array.from_val]
  have hg : ∀ e, e < 16 → s1.val.getD e 0#u8 = s.val.getD (16 * i.val + e) 0#u8 := by
    intro e he
    rw [hs1, getD_slice _ _ _ _ _ ⟨by scalar_tac, by scalar_tac⟩]
    congr 1
    scalar_tac
  rw [← L_words s.val (by scalar_tac) i.val hi]
  simp only [vrev64q_u8, vld1q_u8, LD1_8, REV64_lanes8, hg 0 (by decide), hg 1 (by decide),
    hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide), hg 6 (by decide),
    hg 7 (by decide), hg 8 (by decide), hg 9 (by decide), hg 10 (by decide), hg 11 (by decide),
    hg 12 (by decide), hg 13 (by decide), hg 14 (by decide), hg 15 (by decide), Nat.add_zero]

theorem k2_spec (t : Nat) (tu : Std.Usize) (htu : tu.val = t) (ht : t + 2 ≤ 80) :
    hw.aarch64.sha512.k2 sha512.K tu ⦃ r => r = Kp t ⦄ := by
  subst htu
  unfold hw.aarch64.sha512.k2
  step as ⟨i1, hi1⟩
  step as ⟨s, hs, hsl⟩
  have h : s.len = 2#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect, hw.aarch64.u64x2, bind_ok, WP.spec_ok, Array.from_val]
  have hg : ∀ e, e < 2 → s.val.getD e 0#u64 = sha512.K.val.getD (tu.val + e) 0#u64 := by
    intro e he
    rw [hs, Array.val_to_slice, getD_slice _ _ _ _ _ ⟨by scalar_tac, by scalar_tac⟩]
  simp only [vld1q_u64, LD1_64, hg 0 (by decide), hg 1 (by decide), Kp, L, kk, w64_bv,
    Nat.add_zero]

/-- Two rounds on the registers: from round `t` to round `t + 2`. The returned pair is the new
`EF` then the new `AB`; the old `AB` and `EF` are the new `CD` and `GH`. -/
theorem rounds2_spec (H : Sha512.HashValue) (M : Block64) (t t' : Nat) (ht' : t' = t + 2)
    (ht : t' ≤ 80) (tu : Std.Usize) (htu : tu.val = t) (ab cd ef gh w : uint64x2_t)
    (hab : ab = AB (Sha512.rounds t H M)) (hcd : cd = CD (Sha512.rounds t H M))
    (hef : ef = EF (Sha512.rounds t H M)) (hgh : gh = GH (Sha512.rounds t H M))
    (hwp : w = Wp M t) :
    hw.aarch64.sha512.rounds2 ab cd ef gh sha512.K w tu ⦃ c g =>
      c = EF (Sha512.rounds t' H M) ∧ g = AB (Sha512.rounds t' H M) ⦄ := by
  subst ht' hab hcd hef hgh hwp
  unfold hw.aarch64.sha512.rounds2
  step with k2_spec t tu htu (by omega) as ⟨kv, hkv⟩
  subst hkv
  have g := Arm512.rounds2 (Sha512.rounds t H M) (kk t) (kk (t + 1)) (sch M t) (sch M (t + 1))
  simp only [← rounds_two H M t ht] at g
  simp only [generated.vaddq_u64, vext_ok, core.core_arch.aarch64.neon.generated.vsha512hq_u64,
    core.core_arch.aarch64.neon.generated.vsha512h2q_u64, bind_ok, WP.spec_ok, AB, CD, EF, GH,
    Wp, Kp]
  exact ⟨g.2.1, g.1⟩

/-- SHA512SU0 then SHA512SU1: the schedule pairs at `t`, `t + 2`, `t + 8`, `t + 10` and `t + 14`
give the pair at `t + 16`. -/
theorem next_words_spec (M : Block64) (t a b c d e : Nat) (ha : a = t + 2) (hb : b = t + 8)
    (hc : c = t + 10) (hd : d = t + 14) (he : e = t + 16) (x0 x1 x4 x5 x7 : uint64x2_t)
    (h0 : x0 = Wp M t) (h1 : x1 = Wp M a) (h4 : x4 = Wp M b) (h5 : x5 = Wp M c)
    (h7 : x7 = Wp M d) :
    hw.aarch64.sha512.next_words x0 x1 x4 x5 x7 ⦃ r => r = Wp M e ⦄ := by
  subst ha hb hc hd he h0 h1 h4 h5 h7
  have g := Arm512.schedule2 M t
  simp only at g
  unfold hw.aarch64.sha512.next_words
  simp only [core.core_arch.aarch64.neon.generated.vsha512su0q_u64, vext_ok,
    core.core_arch.aarch64.neon.generated.vsha512su1q_u64, bind_ok, WP.spec_ok, Wp,
    Nat.add_assoc, Nat.reduceAdd, g]

/-! ## Whole blocks -/

/-- The hash value after the first `k` blocks of `l`. -/
def Hk (H : Sha512.HashValue) (l : List UInt8) (k : Nat) : Sha512.HashValue :=
  ((List.range k).map (Model.block64 l)).foldl Sha512.compress H

def HAB (G : Sha512.HashValue) : BitVec 128 := L G[0] G[1]
def HCD (G : Sha512.HashValue) : BitVec 128 := L G[2] G[3]
def HEF (G : Sha512.HashValue) : BitVec 128 := L G[4] G[5]
def HGH (G : Sha512.HashValue) : BitVec 128 := L G[6] G[7]

theorem vadd_HAB (M : Block64) (G : Sha512.HashValue) :
    ArmA64.vaddq_u64 (AB (Sha512.rounds 80 G M)) (HAB G) = HAB (Sha512.compress G M) := by
  simp only [AB, HAB, Arm512.vadd_L, Sha512.compress]
  rfl

theorem vadd_HCD (M : Block64) (G : Sha512.HashValue) :
    ArmA64.vaddq_u64 (CD (Sha512.rounds 80 G M)) (HCD G) = HCD (Sha512.compress G M) := by
  simp only [CD, HCD, Arm512.vadd_L, Sha512.compress]
  rfl

theorem vadd_HEF (M : Block64) (G : Sha512.HashValue) :
    ArmA64.vaddq_u64 (EF (Sha512.rounds 80 G M)) (HEF G) = HEF (Sha512.compress G M) := by
  simp only [EF, HEF, Arm512.vadd_L, Sha512.compress]
  rfl

theorem vadd_HGH (M : Block64) (G : Sha512.HashValue) :
    ArmA64.vaddq_u64 (GH (Sha512.rounds 80 G M)) (HGH G) = HGH (Sha512.compress G M) := by
  simp only [GH, HGH, Arm512.vadd_L, Sha512.compress]
  rfl

theorem make4_0 {α : Type} [Inhabited α] (a b c d : α) (h) :
    Array.index_usize (Array.make 4#usize [a, b, c, d] h) 0#usize = ok a := by
  rw [index_ok _ _ (by decide)]
  rfl

theorem make4_1 {α : Type} [Inhabited α] (a b c d : α) (h) :
    Array.index_usize (Array.make 4#usize [a, b, c, d] h) 1#usize = ok b := by
  rw [index_ok _ _ (by decide)]
  rfl

theorem make4_2 {α : Type} [Inhabited α] (a b c d : α) (h) :
    Array.index_usize (Array.make 4#usize [a, b, c, d] h) 2#usize = ok c := by
  rw [index_ok _ _ (by decide)]
  rfl

theorem make4_3 {α : Type} [Inhabited α] (a b c d : α) (h) :
    Array.index_usize (Array.make 4#usize [a, b, c, d] h) 3#usize = ok d := by
  rw [index_ok _ _ (by decide)]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
/-- The loop over the blocks: each iteration loads a block's words, runs the 80 rounds and adds
the hash value it started from, as section 6.4.2 does. -/
theorem outer_spec (H : Sha512.HashValue) (data : Slice Std.U8)
    (s2 : Slice (Array Std.U8 128#usize))
    (hs2 : s2.val = (List.finRange (data.val.length / 128)).map (chunkOf 128#usize data.val)) :
    hw.aarch64.sha512.blocks_loop ⟨s2, 0⟩ (HAB H) (HCD H) (HEF H) (HGH H) ⦃ r =>
      r = (HAB (Hk H (data.val.map w8) s2.val.length), HCD (Hk H (data.val.map w8) s2.val.length),
        HEF (Hk H (data.val.map w8) s2.val.length),
        HGH (Hk H (data.val.map w8) s2.val.length)) ⦄ := by
  unfold hw.aarch64.sha512.blocks_loop
  apply loop.spec_decr_nat (fun x => s2.val.length - x.1.i)
    (fun x => ∃ k, k ≤ s2.val.length ∧ x.1 = ⟨s2, k⟩ ∧
      x.2 = (HAB (Hk H (data.val.map w8) k), HCD (Hk H (data.val.map w8) k),
        HEF (Hk H (data.val.map w8) k), HGH (Hk H (data.val.map w8) k)))
  · rintro ⟨it, ab, cd, ef, gh⟩ ⟨k, hkl, hit, hregs⟩
    simp only [Prod.mk.injEq] at hit hregs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hregs
    subst hit
    dsimp only
    unfold hw.aarch64.sha512.blocks_loop.body
    by_cases hlt : k < s2.val.length
    · rw [next_some s2 k hlt]
      simp only [bind_ok]
      have hblk : blockOf (s2.val[k]).val = Model.block64 (data.val.map w8) k := by
        rw [← C512.blockOf_window]
        congr 1
        simp [hs2, chunkOf, Array.from_val, usize_val]
      generalize s2.val[k] = block at hblk ⊢
      generalize hG : Hk H (data.val.map w8) k = G
      have hl : (Array.to_slice block).length = 128 := by
        simp [Slice.length, Array.val_to_slice]
      have hv : (Array.to_slice block).val = block.val := Array.val_to_slice block
      simp only [core.hint.black_box, hw.aarch64.K512, lift_eq, bind_ok]
      step with words_spec _ hl 0#usize (by decide) as ⟨s0, h_s0⟩
      step with words_spec _ hl 1#usize (by decide) as ⟨s11, h_s11⟩
      step with words_spec _ hl 2#usize (by decide) as ⟨s21, h_s21⟩
      step with words_spec _ hl 3#usize (by decide) as ⟨s31, h_s31⟩
      step with words_spec _ hl 4#usize (by decide) as ⟨s41, h_s41⟩
      step with words_spec _ hl 5#usize (by decide) as ⟨s51, h_s51⟩
      step with words_spec _ hl 6#usize (by decide) as ⟨s61, h_s61⟩
      step with words_spec _ hl 7#usize (by decide) as ⟨s71, h_s71⟩
      simp only [hv, usize_val, Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at h_s0 h_s11 h_s21 h_s31 h_s41 h_s51 h_s61 h_s71
      generalize hMb : blockOf block.val = Mb at h_s0 h_s11 h_s21 h_s31 h_s41 h_s51 h_s61 h_s71
      have hA0 : HAB G = AB (Sha512.rounds 0 G Mb) := by simp [HAB, AB, C512.rounds_zero, Sha512.Vars.ofHash]
      have hC0 : HCD G = CD (Sha512.rounds 0 G Mb) := by simp [HCD, CD, C512.rounds_zero, Sha512.Vars.ofHash]
      have hE0 : HEF G = EF (Sha512.rounds 0 G Mb) := by simp [HEF, EF, C512.rounds_zero, Sha512.Vars.ofHash]
      have hG0 : HGH G = GH (Sha512.rounds 0 G Mb) := by simp [HGH, GH, C512.rounds_zero, Sha512.Vars.ofHash]
      step with rounds2_spec G Mb 0 2 rfl (by omega) 0#usize rfl _ _ _ _ _
        hA0 hC0 hE0 hG0 h_s0
        as ⟨cd1, gh1, h_cd1, h_gh1⟩
      step as ⟨u_i, h_u_i⟩
      step with rounds2_spec G Mb 2 4 rfl (by omega) u_i (by scalar_tac) _ _ _ _ _
        h_gh1 (hA0.trans (AB_CD G Mb 0 2 rfl (by omega))) h_cd1 (hE0.trans (EF_GH G Mb 0 2 rfl (by omega))) h_s11
        as ⟨ab1, ef1, h_ab1, h_ef1⟩
      step as ⟨u_i1, h_u_i1⟩
      step with rounds2_spec G Mb 4 6 rfl (by omega) u_i1 (by scalar_tac) _ _ _ _ _
        h_ef1 (h_gh1.trans (AB_CD G Mb 2 4 rfl (by omega))) h_ab1 (h_cd1.trans (EF_GH G Mb 2 4 rfl (by omega))) h_s21
        as ⟨gh2, cd2, h_gh2, h_cd2⟩
      step as ⟨u_i2, h_u_i2⟩
      step with rounds2_spec G Mb 6 8 rfl (by omega) u_i2 (by scalar_tac) _ _ _ _ _
        h_cd2 (h_ef1.trans (AB_CD G Mb 4 6 rfl (by omega))) h_gh2 (h_ab1.trans (EF_GH G Mb 4 6 rfl (by omega))) h_s31
        as ⟨ef2, ab2, h_ef2, h_ab2⟩
      step as ⟨u_i3, h_u_i3⟩
      step with rounds2_spec G Mb 8 10 rfl (by omega) u_i3 (by scalar_tac) _ _ _ _ _
        h_ab2 (h_cd2.trans (AB_CD G Mb 6 8 rfl (by omega))) h_ef2 (h_gh2.trans (EF_GH G Mb 6 8 rfl (by omega))) h_s41
        as ⟨cd3, gh3, h_cd3, h_gh3⟩
      step as ⟨u_i4, h_u_i4⟩
      step with rounds2_spec G Mb 10 12 rfl (by omega) u_i4 (by scalar_tac) _ _ _ _ _
        h_gh3 (h_ab2.trans (AB_CD G Mb 8 10 rfl (by omega))) h_cd3 (h_ef2.trans (EF_GH G Mb 8 10 rfl (by omega))) h_s51
        as ⟨ab3, ef3, h_ab3, h_ef3⟩
      step as ⟨u_i5, h_u_i5⟩
      step with rounds2_spec G Mb 12 14 rfl (by omega) u_i5 (by scalar_tac) _ _ _ _ _
        h_ef3 (h_gh3.trans (AB_CD G Mb 10 12 rfl (by omega))) h_ab3 (h_cd3.trans (EF_GH G Mb 10 12 rfl (by omega))) h_s61
        as ⟨gh4, cd4, h_gh4, h_cd4⟩
      step as ⟨u_i6, h_u_i6⟩
      step with rounds2_spec G Mb 14 16 rfl (by omega) u_i6 (by scalar_tac) _ _ _ _ _
        h_cd4 (h_ef3.trans (AB_CD G Mb 12 14 rfl (by omega))) h_gh4 (h_ab3.trans (EF_GH G Mb 12 14 rfl (by omega))) h_s71
        as ⟨ef4, ab4, h_ef4, h_ab4⟩
      step with next_words_spec Mb 0 2 8 10 14 16 rfl rfl rfl rfl rfl _ _ _ _ _ h_s0 h_s11 h_s41 h_s51 h_s71 as ⟨s01, h_s01⟩
      step with next_words_spec Mb 2 4 10 12 16 18 rfl rfl rfl rfl rfl _ _ _ _ _ h_s11 h_s21 h_s51 h_s61 h_s01 as ⟨s12, h_s12⟩
      step with next_words_spec Mb 4 6 12 14 18 20 rfl rfl rfl rfl rfl _ _ _ _ _ h_s21 h_s31 h_s61 h_s71 h_s12 as ⟨s22, h_s22⟩
      step with next_words_spec Mb 6 8 14 16 20 22 rfl rfl rfl rfl rfl _ _ _ _ _ h_s31 h_s41 h_s71 h_s01 h_s22 as ⟨s32, h_s32⟩
      step with next_words_spec Mb 8 10 16 18 22 24 rfl rfl rfl rfl rfl _ _ _ _ _ h_s41 h_s51 h_s01 h_s12 h_s32 as ⟨s42, h_s42⟩
      step with next_words_spec Mb 10 12 18 20 24 26 rfl rfl rfl rfl rfl _ _ _ _ _ h_s51 h_s61 h_s12 h_s22 h_s42 as ⟨s52, h_s52⟩
      step with next_words_spec Mb 12 14 20 22 26 28 rfl rfl rfl rfl rfl _ _ _ _ _ h_s61 h_s71 h_s22 h_s32 h_s52 as ⟨s62, h_s62⟩
      step with next_words_spec Mb 14 16 22 24 28 30 rfl rfl rfl rfl rfl _ _ _ _ _ h_s71 h_s01 h_s32 h_s42 h_s62 as ⟨s72, h_s72⟩
      step with rounds2_spec G Mb 16 18 rfl (by omega) 16#usize rfl _ _ _ _ _
        h_ab4 (h_cd4.trans (AB_CD G Mb 14 16 rfl (by omega))) h_ef4 (h_gh4.trans (EF_GH G Mb 14 16 rfl (by omega))) h_s01
        as ⟨cd5, gh5, h_cd5, h_gh5⟩
      step as ⟨u_i7, h_u_i7⟩
      step with rounds2_spec G Mb 18 20 rfl (by omega) u_i7 (by scalar_tac) _ _ _ _ _
        h_gh5 (h_ab4.trans (AB_CD G Mb 16 18 rfl (by omega))) h_cd5 (h_ef4.trans (EF_GH G Mb 16 18 rfl (by omega))) h_s12
        as ⟨ab5, ef5, h_ab5, h_ef5⟩
      step as ⟨u_i8, h_u_i8⟩
      step with rounds2_spec G Mb 20 22 rfl (by omega) u_i8 (by scalar_tac) _ _ _ _ _
        h_ef5 (h_gh5.trans (AB_CD G Mb 18 20 rfl (by omega))) h_ab5 (h_cd5.trans (EF_GH G Mb 18 20 rfl (by omega))) h_s22
        as ⟨gh6, cd6, h_gh6, h_cd6⟩
      step as ⟨u_i9, h_u_i9⟩
      step with rounds2_spec G Mb 22 24 rfl (by omega) u_i9 (by scalar_tac) _ _ _ _ _
        h_cd6 (h_ef5.trans (AB_CD G Mb 20 22 rfl (by omega))) h_gh6 (h_ab5.trans (EF_GH G Mb 20 22 rfl (by omega))) h_s32
        as ⟨ef6, ab6, h_ef6, h_ab6⟩
      step as ⟨u_i10, h_u_i10⟩
      step with rounds2_spec G Mb 24 26 rfl (by omega) u_i10 (by scalar_tac) _ _ _ _ _
        h_ab6 (h_cd6.trans (AB_CD G Mb 22 24 rfl (by omega))) h_ef6 (h_gh6.trans (EF_GH G Mb 22 24 rfl (by omega))) h_s42
        as ⟨cd7, gh7, h_cd7, h_gh7⟩
      step as ⟨u_i11, h_u_i11⟩
      step with rounds2_spec G Mb 26 28 rfl (by omega) u_i11 (by scalar_tac) _ _ _ _ _
        h_gh7 (h_ab6.trans (AB_CD G Mb 24 26 rfl (by omega))) h_cd7 (h_ef6.trans (EF_GH G Mb 24 26 rfl (by omega))) h_s52
        as ⟨ab7, ef7, h_ab7, h_ef7⟩
      step as ⟨u_i12, h_u_i12⟩
      step with rounds2_spec G Mb 28 30 rfl (by omega) u_i12 (by scalar_tac) _ _ _ _ _
        h_ef7 (h_gh7.trans (AB_CD G Mb 26 28 rfl (by omega))) h_ab7 (h_cd7.trans (EF_GH G Mb 26 28 rfl (by omega))) h_s62
        as ⟨gh8, cd8, h_gh8, h_cd8⟩
      step as ⟨u_i13, h_u_i13⟩
      step with rounds2_spec G Mb 30 32 rfl (by omega) u_i13 (by scalar_tac) _ _ _ _ _
        h_cd8 (h_ef7.trans (AB_CD G Mb 28 30 rfl (by omega))) h_gh8 (h_ab7.trans (EF_GH G Mb 28 30 rfl (by omega))) h_s72
        as ⟨ef8, ab8, h_ef8, h_ab8⟩
      step with next_words_spec Mb 16 18 24 26 30 32 rfl rfl rfl rfl rfl _ _ _ _ _ h_s01 h_s12 h_s42 h_s52 h_s72 as ⟨s02, h_s02⟩
      step with next_words_spec Mb 18 20 26 28 32 34 rfl rfl rfl rfl rfl _ _ _ _ _ h_s12 h_s22 h_s52 h_s62 h_s02 as ⟨s13, h_s13⟩
      step with next_words_spec Mb 20 22 28 30 34 36 rfl rfl rfl rfl rfl _ _ _ _ _ h_s22 h_s32 h_s62 h_s72 h_s13 as ⟨s23, h_s23⟩
      step with next_words_spec Mb 22 24 30 32 36 38 rfl rfl rfl rfl rfl _ _ _ _ _ h_s32 h_s42 h_s72 h_s02 h_s23 as ⟨s33, h_s33⟩
      step with next_words_spec Mb 24 26 32 34 38 40 rfl rfl rfl rfl rfl _ _ _ _ _ h_s42 h_s52 h_s02 h_s13 h_s33 as ⟨s43, h_s43⟩
      step with next_words_spec Mb 26 28 34 36 40 42 rfl rfl rfl rfl rfl _ _ _ _ _ h_s52 h_s62 h_s13 h_s23 h_s43 as ⟨s53, h_s53⟩
      step with next_words_spec Mb 28 30 36 38 42 44 rfl rfl rfl rfl rfl _ _ _ _ _ h_s62 h_s72 h_s23 h_s33 h_s53 as ⟨s63, h_s63⟩
      step with next_words_spec Mb 30 32 38 40 44 46 rfl rfl rfl rfl rfl _ _ _ _ _ h_s72 h_s02 h_s33 h_s43 h_s63 as ⟨s73, h_s73⟩
      step with rounds2_spec G Mb 32 34 rfl (by omega) 32#usize rfl _ _ _ _ _
        h_ab8 (h_cd8.trans (AB_CD G Mb 30 32 rfl (by omega))) h_ef8 (h_gh8.trans (EF_GH G Mb 30 32 rfl (by omega))) h_s02
        as ⟨cd9, gh9, h_cd9, h_gh9⟩
      step as ⟨u_i14, h_u_i14⟩
      step with rounds2_spec G Mb 34 36 rfl (by omega) u_i14 (by scalar_tac) _ _ _ _ _
        h_gh9 (h_ab8.trans (AB_CD G Mb 32 34 rfl (by omega))) h_cd9 (h_ef8.trans (EF_GH G Mb 32 34 rfl (by omega))) h_s13
        as ⟨ab9, ef9, h_ab9, h_ef9⟩
      step as ⟨u_i15, h_u_i15⟩
      step with rounds2_spec G Mb 36 38 rfl (by omega) u_i15 (by scalar_tac) _ _ _ _ _
        h_ef9 (h_gh9.trans (AB_CD G Mb 34 36 rfl (by omega))) h_ab9 (h_cd9.trans (EF_GH G Mb 34 36 rfl (by omega))) h_s23
        as ⟨gh10, cd10, h_gh10, h_cd10⟩
      step as ⟨u_i16, h_u_i16⟩
      step with rounds2_spec G Mb 38 40 rfl (by omega) u_i16 (by scalar_tac) _ _ _ _ _
        h_cd10 (h_ef9.trans (AB_CD G Mb 36 38 rfl (by omega))) h_gh10 (h_ab9.trans (EF_GH G Mb 36 38 rfl (by omega))) h_s33
        as ⟨ef10, ab10, h_ef10, h_ab10⟩
      step as ⟨u_i17, h_u_i17⟩
      step with rounds2_spec G Mb 40 42 rfl (by omega) u_i17 (by scalar_tac) _ _ _ _ _
        h_ab10 (h_cd10.trans (AB_CD G Mb 38 40 rfl (by omega))) h_ef10 (h_gh10.trans (EF_GH G Mb 38 40 rfl (by omega))) h_s43
        as ⟨cd11, gh11, h_cd11, h_gh11⟩
      step as ⟨u_i18, h_u_i18⟩
      step with rounds2_spec G Mb 42 44 rfl (by omega) u_i18 (by scalar_tac) _ _ _ _ _
        h_gh11 (h_ab10.trans (AB_CD G Mb 40 42 rfl (by omega))) h_cd11 (h_ef10.trans (EF_GH G Mb 40 42 rfl (by omega))) h_s53
        as ⟨ab11, ef11, h_ab11, h_ef11⟩
      step as ⟨u_i19, h_u_i19⟩
      step with rounds2_spec G Mb 44 46 rfl (by omega) u_i19 (by scalar_tac) _ _ _ _ _
        h_ef11 (h_gh11.trans (AB_CD G Mb 42 44 rfl (by omega))) h_ab11 (h_cd11.trans (EF_GH G Mb 42 44 rfl (by omega))) h_s63
        as ⟨gh12, cd12, h_gh12, h_cd12⟩
      step as ⟨u_i20, h_u_i20⟩
      step with rounds2_spec G Mb 46 48 rfl (by omega) u_i20 (by scalar_tac) _ _ _ _ _
        h_cd12 (h_ef11.trans (AB_CD G Mb 44 46 rfl (by omega))) h_gh12 (h_ab11.trans (EF_GH G Mb 44 46 rfl (by omega))) h_s73
        as ⟨ef12, ab12, h_ef12, h_ab12⟩
      step with next_words_spec Mb 32 34 40 42 46 48 rfl rfl rfl rfl rfl _ _ _ _ _ h_s02 h_s13 h_s43 h_s53 h_s73 as ⟨s03, h_s03⟩
      step with next_words_spec Mb 34 36 42 44 48 50 rfl rfl rfl rfl rfl _ _ _ _ _ h_s13 h_s23 h_s53 h_s63 h_s03 as ⟨s14, h_s14⟩
      step with next_words_spec Mb 36 38 44 46 50 52 rfl rfl rfl rfl rfl _ _ _ _ _ h_s23 h_s33 h_s63 h_s73 h_s14 as ⟨s24, h_s24⟩
      step with next_words_spec Mb 38 40 46 48 52 54 rfl rfl rfl rfl rfl _ _ _ _ _ h_s33 h_s43 h_s73 h_s03 h_s24 as ⟨s34, h_s34⟩
      step with next_words_spec Mb 40 42 48 50 54 56 rfl rfl rfl rfl rfl _ _ _ _ _ h_s43 h_s53 h_s03 h_s14 h_s34 as ⟨s44, h_s44⟩
      step with next_words_spec Mb 42 44 50 52 56 58 rfl rfl rfl rfl rfl _ _ _ _ _ h_s53 h_s63 h_s14 h_s24 h_s44 as ⟨s54, h_s54⟩
      step with next_words_spec Mb 44 46 52 54 58 60 rfl rfl rfl rfl rfl _ _ _ _ _ h_s63 h_s73 h_s24 h_s34 h_s54 as ⟨s64, h_s64⟩
      step with next_words_spec Mb 46 48 54 56 60 62 rfl rfl rfl rfl rfl _ _ _ _ _ h_s73 h_s03 h_s34 h_s44 h_s64 as ⟨s74, h_s74⟩
      step with rounds2_spec G Mb 48 50 rfl (by omega) 48#usize rfl _ _ _ _ _
        h_ab12 (h_cd12.trans (AB_CD G Mb 46 48 rfl (by omega))) h_ef12 (h_gh12.trans (EF_GH G Mb 46 48 rfl (by omega))) h_s03
        as ⟨cd13, gh13, h_cd13, h_gh13⟩
      step as ⟨u_i21, h_u_i21⟩
      step with rounds2_spec G Mb 50 52 rfl (by omega) u_i21 (by scalar_tac) _ _ _ _ _
        h_gh13 (h_ab12.trans (AB_CD G Mb 48 50 rfl (by omega))) h_cd13 (h_ef12.trans (EF_GH G Mb 48 50 rfl (by omega))) h_s14
        as ⟨ab13, ef13, h_ab13, h_ef13⟩
      step as ⟨u_i22, h_u_i22⟩
      step with rounds2_spec G Mb 52 54 rfl (by omega) u_i22 (by scalar_tac) _ _ _ _ _
        h_ef13 (h_gh13.trans (AB_CD G Mb 50 52 rfl (by omega))) h_ab13 (h_cd13.trans (EF_GH G Mb 50 52 rfl (by omega))) h_s24
        as ⟨gh14, cd14, h_gh14, h_cd14⟩
      step as ⟨u_i23, h_u_i23⟩
      step with rounds2_spec G Mb 54 56 rfl (by omega) u_i23 (by scalar_tac) _ _ _ _ _
        h_cd14 (h_ef13.trans (AB_CD G Mb 52 54 rfl (by omega))) h_gh14 (h_ab13.trans (EF_GH G Mb 52 54 rfl (by omega))) h_s34
        as ⟨ef14, ab14, h_ef14, h_ab14⟩
      step as ⟨u_i24, h_u_i24⟩
      step with rounds2_spec G Mb 56 58 rfl (by omega) u_i24 (by scalar_tac) _ _ _ _ _
        h_ab14 (h_cd14.trans (AB_CD G Mb 54 56 rfl (by omega))) h_ef14 (h_gh14.trans (EF_GH G Mb 54 56 rfl (by omega))) h_s44
        as ⟨cd15, gh15, h_cd15, h_gh15⟩
      step as ⟨u_i25, h_u_i25⟩
      step with rounds2_spec G Mb 58 60 rfl (by omega) u_i25 (by scalar_tac) _ _ _ _ _
        h_gh15 (h_ab14.trans (AB_CD G Mb 56 58 rfl (by omega))) h_cd15 (h_ef14.trans (EF_GH G Mb 56 58 rfl (by omega))) h_s54
        as ⟨ab15, ef15, h_ab15, h_ef15⟩
      step as ⟨u_i26, h_u_i26⟩
      step with rounds2_spec G Mb 60 62 rfl (by omega) u_i26 (by scalar_tac) _ _ _ _ _
        h_ef15 (h_gh15.trans (AB_CD G Mb 58 60 rfl (by omega))) h_ab15 (h_cd15.trans (EF_GH G Mb 58 60 rfl (by omega))) h_s64
        as ⟨gh16, cd16, h_gh16, h_cd16⟩
      step as ⟨u_i27, h_u_i27⟩
      step with rounds2_spec G Mb 62 64 rfl (by omega) u_i27 (by scalar_tac) _ _ _ _ _
        h_cd16 (h_ef15.trans (AB_CD G Mb 60 62 rfl (by omega))) h_gh16 (h_ab15.trans (EF_GH G Mb 60 62 rfl (by omega))) h_s74
        as ⟨ef16, ab16, h_ef16, h_ab16⟩
      step with next_words_spec Mb 48 50 56 58 62 64 rfl rfl rfl rfl rfl _ _ _ _ _ h_s03 h_s14 h_s44 h_s54 h_s74 as ⟨s04, h_s04⟩
      step with next_words_spec Mb 50 52 58 60 64 66 rfl rfl rfl rfl rfl _ _ _ _ _ h_s14 h_s24 h_s54 h_s64 h_s04 as ⟨s15, h_s15⟩
      step with next_words_spec Mb 52 54 60 62 66 68 rfl rfl rfl rfl rfl _ _ _ _ _ h_s24 h_s34 h_s64 h_s74 h_s15 as ⟨s25, h_s25⟩
      step with next_words_spec Mb 54 56 62 64 68 70 rfl rfl rfl rfl rfl _ _ _ _ _ h_s34 h_s44 h_s74 h_s04 h_s25 as ⟨s35, h_s35⟩
      step with next_words_spec Mb 56 58 64 66 70 72 rfl rfl rfl rfl rfl _ _ _ _ _ h_s44 h_s54 h_s04 h_s15 h_s35 as ⟨s45, h_s45⟩
      step with next_words_spec Mb 58 60 66 68 72 74 rfl rfl rfl rfl rfl _ _ _ _ _ h_s54 h_s64 h_s15 h_s25 h_s45 as ⟨s55, h_s55⟩
      step with next_words_spec Mb 60 62 68 70 74 76 rfl rfl rfl rfl rfl _ _ _ _ _ h_s64 h_s74 h_s25 h_s35 h_s55 as ⟨s65, h_s65⟩
      step with next_words_spec Mb 62 64 70 72 76 78 rfl rfl rfl rfl rfl _ _ _ _ _ h_s74 h_s04 h_s35 h_s45 h_s65 as ⟨s75, h_s75⟩
      step with rounds2_spec G Mb 64 66 rfl (by omega) 64#usize rfl _ _ _ _ _
        h_ab16 (h_cd16.trans (AB_CD G Mb 62 64 rfl (by omega))) h_ef16 (h_gh16.trans (EF_GH G Mb 62 64 rfl (by omega))) h_s04
        as ⟨cd17, gh17, h_cd17, h_gh17⟩
      step as ⟨u_i28, h_u_i28⟩
      step with rounds2_spec G Mb 66 68 rfl (by omega) u_i28 (by scalar_tac) _ _ _ _ _
        h_gh17 (h_ab16.trans (AB_CD G Mb 64 66 rfl (by omega))) h_cd17 (h_ef16.trans (EF_GH G Mb 64 66 rfl (by omega))) h_s15
        as ⟨ab17, ef17, h_ab17, h_ef17⟩
      step as ⟨u_i29, h_u_i29⟩
      step with rounds2_spec G Mb 68 70 rfl (by omega) u_i29 (by scalar_tac) _ _ _ _ _
        h_ef17 (h_gh17.trans (AB_CD G Mb 66 68 rfl (by omega))) h_ab17 (h_cd17.trans (EF_GH G Mb 66 68 rfl (by omega))) h_s25
        as ⟨gh18, cd18, h_gh18, h_cd18⟩
      step as ⟨u_i30, h_u_i30⟩
      step with rounds2_spec G Mb 70 72 rfl (by omega) u_i30 (by scalar_tac) _ _ _ _ _
        h_cd18 (h_ef17.trans (AB_CD G Mb 68 70 rfl (by omega))) h_gh18 (h_ab17.trans (EF_GH G Mb 68 70 rfl (by omega))) h_s35
        as ⟨ef18, ab18, h_ef18, h_ab18⟩
      step as ⟨u_i31, h_u_i31⟩
      step with rounds2_spec G Mb 72 74 rfl (by omega) u_i31 (by scalar_tac) _ _ _ _ _
        h_ab18 (h_cd18.trans (AB_CD G Mb 70 72 rfl (by omega))) h_ef18 (h_gh18.trans (EF_GH G Mb 70 72 rfl (by omega))) h_s45
        as ⟨cd19, gh19, h_cd19, h_gh19⟩
      step as ⟨u_i32, h_u_i32⟩
      step with rounds2_spec G Mb 74 76 rfl (by omega) u_i32 (by scalar_tac) _ _ _ _ _
        h_gh19 (h_ab18.trans (AB_CD G Mb 72 74 rfl (by omega))) h_cd19 (h_ef18.trans (EF_GH G Mb 72 74 rfl (by omega))) h_s55
        as ⟨ab19, ef19, h_ab19, h_ef19⟩
      step as ⟨u_i33, h_u_i33⟩
      step with rounds2_spec G Mb 76 78 rfl (by omega) u_i33 (by scalar_tac) _ _ _ _ _
        h_ef19 (h_gh19.trans (AB_CD G Mb 74 76 rfl (by omega))) h_ab19 (h_cd19.trans (EF_GH G Mb 74 76 rfl (by omega))) h_s65
        as ⟨gh20, cd20, h_gh20, h_cd20⟩
      step as ⟨u_i34, h_u_i34⟩
      step with rounds2_spec G Mb 78 80 rfl (by omega) u_i34 (by scalar_tac) _ _ _ _ _
        h_cd20 (h_ef19.trans (AB_CD G Mb 76 78 rfl (by omega))) h_gh20 (h_ab19.trans (EF_GH G Mb 76 78 rfl (by omega))) h_s75
        as ⟨ef20, ab20, h_ef20, h_ab20⟩
      simp only [make4_0, make4_1, make4_2, make4_3, generated.vaddq_u64, bind_ok, h_ab20, (h_cd20.trans (AB_CD G Mb 78 80 rfl (by omega))), h_ef20, (h_gh20.trans (EF_GH G Mb 78 80 rfl (by omega))),
        vadd_HAB, vadd_HCD, vadd_HEF, vadd_HGH, WP.spec_ok]
      refine ⟨⟨k + 1, by omega, rfl, ?_⟩, by omega⟩
      simp only [Prod.mk.injEq, Hk, C512.fold_range_succ, ← hG, ← hMb, hblk, and_self]
    · step with next_none_spec s2 k (by omega) as ⟨o, it', ho, hit'⟩
      subst ho hit'
      simp only [WP.spec_ok]
      have : k = s2.val.length := by omega
      subst this
      rfl
  · exact ⟨0, Nat.zero_le _, rfl, by simp [Hk]⟩

theorem lane64_0 (a b : UInt64) :
    generated.vgetq_lane_u64 0#i32 (L a b) = ok ⟨a.toBitVec⟩ := by
  unfold generated.vgetq_lane_u64
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u64, L, show (0#i32).val.toNat = 0 by decide, UMOV64_lanes_0]

theorem lane64_1 (a b : UInt64) :
    generated.vgetq_lane_u64 1#i32 (L a b) = ok ⟨b.toBitVec⟩ := by
  unfold generated.vgetq_lane_u64
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u64, L, show (1#i32).val.toNat = 1 by decide, UMOV64_lanes_1]

theorem idx_getD (a : Array Std.U64 8#usize) (j : Std.Usize) (h : j.val < 8) :
    Array.index_usize a j = ok (a.val.getD j.val 0#u64) := by
  have hi : j.val < a.val.length := by scalar_tac
  rw [index_ok a j h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    getElem!_pos a.val j.val hi]

theorem u64x2_make (x y : Std.U64) (h) :
    hw.aarch64.u64x2 (Array.make 2#usize [x, y] h) = ok (lanes64 x.bv y.bv) := by
  simp only [hw.aarch64.u64x2, vld1q_u64, LD1_64]
  rfl

theorem final_eq (state : Array Std.U64 8#usize) (G : Sha512.HashValue) :
    hv ((((((((state.set 0#usize ⟨G[0].toBitVec⟩).set 1#usize ⟨G[1].toBitVec⟩).set 2#usize
      ⟨G[2].toBitVec⟩).set 3#usize ⟨G[3].toBitVec⟩).set 4#usize ⟨G[4].toBitVec⟩).set 5#usize
      ⟨G[5].toBitVec⟩).set 6#usize ⟨G[6].toBitVec⟩).set 7#usize ⟨G[7].toBitVec⟩) = G := by
  have hlen : state.val.length = 8 := by scalar_tac
  apply Vector.ext
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hv, Vector.getElem_ofFn, Array.set_val_eq, usize_val, getD_set_ne, getD_set_eq,
      List.length_set, hlen, w64, UInt64.ofBitVec_toBitVec, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, Nat.reduceLT]

/-- `blocks` folds the compression over the input's whole 128-byte blocks. -/
theorem blocks_spec (state : Array Std.U64 8#usize) (data : Slice Std.U8) :
    hw.aarch64.sha512.blocks state data ⦃ r =>
      hv r = (Model.blocks64 (data.val.map w8)).foldl Sha512.compress (hv state) ⦄ := by
  unfold hw.aarch64.sha512.blocks
  have e : ∀ j, j < 8 → (w64 (state.val.getD j 0#u64)).toBitVec = (state.val.getD j 0#u64).bv :=
    fun _ _ => rfl
  have hab : lanes64 (state.val.getD 0 0#u64).bv (state.val.getD 1 0#u64).bv = HAB (hv state) := by
    simp only [HAB, L, hv, Vector.getElem_ofFn, w64_bv]
  have hcd : lanes64 (state.val.getD 2 0#u64).bv (state.val.getD 3 0#u64).bv = HCD (hv state) := by
    simp only [HCD, L, hv, Vector.getElem_ofFn, w64_bv]
  have hef : lanes64 (state.val.getD 4 0#u64).bv (state.val.getD 5 0#u64).bv = HEF (hv state) := by
    simp only [HEF, L, hv, Vector.getElem_ofFn, w64_bv]
  have hgh : lanes64 (state.val.getD 6 0#u64).bv (state.val.getD 7 0#u64).bv = HGH (hv state) := by
    simp only [HGH, L, hv, Vector.getElem_ofFn, w64_bv]
  simp only [idx_getD state 0#usize (by decide), idx_getD state 1#usize (by decide),
    idx_getD state 2#usize (by decide), idx_getD state 3#usize (by decide),
    idx_getD state 4#usize (by decide), idx_getD state 5#usize (by decide),
    idx_getD state 6#usize (by decide), idx_getD state 7#usize (by decide), bind_ok, u64x2_make,
    usize_val, hab, hcd, hef, hgh]
  simp only [core.slice.Slice.as_chunks, usize_val,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  simp only [show ¬ (128 = 0) by decide, ite_false, bind_ok]
  step with outer_spec (hv state) data
    (Slice.from ((List.finRange (data.val.length / 128)).map (chunkOf 128#usize data.val))
      (by simp; scalar_tac)) (by simp) as ⟨a1, c1, e1, g1, ha1, hc1, he1, hg1⟩
  subst ha1 hc1 he1 hg1
  simp only [HAB, HCD, HEF, HGH, lane64_0, lane64_1, bind_ok, update8, usize_val, Nat.reduceLT]
  rw [WP.spec_ok, final_eq]
  simp only [Hk, Model.blocks64, Slice.from_val, List.length_map, List.length_finRange]

/-- With `FEAT_SHA512`, `sha512_compress` folds the compression over the 128-byte blocks. -/
theorem sha512_compress_spec (state : Array Std.U64 8#usize) (data : Slice Std.U8)
    (hn : data.length % 128 = 0) (hc : cpuHasSha512 = true) :
    hw.aarch64.sha512_compress state data ⦃ r =>
      hv r = (Model.blocks64 (data.val.map w8)).foldl Sha512.compress (hv state) ⦄ := by
  unfold hw.aarch64.sha512_compress
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  simp only [hw.aarch64.sha512_available, hc, bind_ok]
  step
  step as ⟨b, hb⟩
  have : b = true := by simp [hb, hL, Slice.len, hn]
  subst this
  step
  exact blocks_spec state data

end Sha2Hmac.Hw512

namespace Sha2Hmac.C512

/-- `compress` takes the instructions when the CPU has `FEAT_SHA512` and the portable code
otherwise; both fold the specification's compression over the 128-byte blocks. -/
theorem compress_spec (state : Array Std.U64 8#usize) (data : Slice Std.U8)
    (hn : data.length % 128 = 0) :
    sha512.compress state data ⦃ r =>
      hv r = (Model.blocks64 (data.val.map w8)).foldl Sha512.compress (hv state) ⦄ := by
  unfold sha512.compress
  simp only [hw.aarch64.sha512_available, bind_ok, bind_wipe_frames]
  cases hc : cpuHasSha512
  · simp only [Bool.false_eq_true, ite_false]
    exact compress_portable_spec state data hn
  · simp only [ite_true]
    exact Hw512.sha512_compress_spec state data hn hc

end Sha2Hmac.C512
