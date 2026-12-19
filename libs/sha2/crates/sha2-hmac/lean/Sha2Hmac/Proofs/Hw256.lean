import Sha2Hmac.Proofs.Arm256

/-!
# The SHA-256 instruction backend

`hw.aarch64.sha256_compress` (`src/hw/aarch64.rs`) equals the specification's compression folded
over the 64-byte blocks of its input, with each intrinsic the instruction model of `lean/arm-a64`.
The registers hold the specification's words as `Arm256.L` lays them out: `AB` and `EF` the
working variables after a number of rounds, `Wq M t` the schedule words `W_t` to `W_{t+3}`, and
`Kq t` the round constants `K_t` to `K_{t+3}`. A block's message words load as LD1 then REV32
(`words_spec`), each group of four rounds is `Arm256.group4` (`rounds4_eq`) and each schedule
step is `Arm256.schedule4` (`next_words_eq`). `compress_spec` covers both values of
`cpuHasSha256`: the instructions and the portable code compute the same function.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac ArmA64
open core.core_arch.arm_shared.neon

namespace Sha2Hmac.Hw256

open Arm256 (L)
open C256 (sch hv blockOf)

/-! ## Bytes and words -/

/-- `x ++ y` as a number: `x` above `y`'s `m` bits. -/
theorem toNat_append' {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- Four bytes in REV32's order are the big-endian word section 5.2.1 parses. -/
theorem be32_eq (b0 b1 b2 b3 : Std.U8) :
    be32 b0.bv b1.bv b2.bv b3.bv =
      (UInt32.ofNat (Model.beNat [w8 b0, w8 b1, w8 b2, w8 b3])).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h0 := b0.bv.isLt
  have h1 := b1.bv.isLt
  have h2 := b2.bv.isLt
  have h3 := b3.bv.isLt
  simp only [U8.bv_toNat, Nat.reducePow] at h0 h1 h2 h3
  simp only [be32, toNat_append', UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Model.beNat,
    List.foldl_cons, List.foldl_nil, w8_toNat, U8.bv_toNat, Nat.reducePow]
  omega

theorem getD_slice {α : Type _} (l : List α) (a b k : Nat) (d : α)
    (h : b ≤ l.length ∧ a + k < b) : (l.slice a b).getD k d = l.getD (a + k) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_slice a b k l h, ← List.getD_eq_getElem?_getD]

theorem w32_bv (x : Std.U32) : (w32 x).toBitVec = x.bv := rfl

/-- Word `j` of a block is bytes `4 j` to `4 j + 3` big-endian. -/
theorem word_bits (l : List Std.U8) (hl : 64 ≤ l.length) (j : Nat) (hj : j < 16) :
    (sch (blockOf l) j).toBitVec =
      be32 (l.getD (4 * j) 0#u8).bv (l.getD (4 * j + 1) 0#u8).bv (l.getD (4 * j + 2) 0#u8).bv
        (l.getD (4 * j + 3) 0#u8).bv := by
  have h0 : 4 * j < l.length := by omega
  have h1 : 4 * j + 1 < l.length := by omega
  have h2 : 4 * j + 2 < l.length := by omega
  have h3 : 4 * j + 3 < l.length := by omega
  rw [C256.sch_lt _ _ hj, be32_eq]
  simp only [blockOf, Model.block32, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add,
    Model.word32, C256.take4 (l.map w8) (4 * j) (by simp; omega), List.getElem_map,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some]

/-! ## The registers -/

def AB (v : Sha256.Vars) : BitVec 128 := L v.a v.b v.c v.d
def EF (v : Sha256.Vars) : BitVec 128 := L v.e v.f v.g v.h

/-- The schedule words `W_t` to `W_{t+3}` of block `M`. -/
def Wq (M : Block32) (t : Nat) : BitVec 128 :=
  L (sch M t) (sch M (t + 1)) (sch M (t + 2)) (sch M (t + 3))

/-- Round constant `t` as the extraction's table holds it. -/
def kk (t : Nat) : UInt32 := w32 (sha256.K.val.getD t 0#u32)

def Kq (t : Nat) : BitVec 128 := L (kk t) (kk (t + 1)) (kk (t + 2)) (kk (t + 3))

theorem kk_eq (t : Nat) (ht : t < 64) : kk t = Sha256.K[t] := by
  have hl : t < sha256.K.val.length := by scalar_tac
  rw [kk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    C256.K_get t hl]

theorem rounds_succ' (H : Sha256.HashValue) (M : Block32) (n : Nat) (hn : n < 64) :
    Sha256.rounds (n + 1) H M = Sha256.round (Sha256.rounds n H M) (kk n) (sch M n) := by
  rw [C256.rounds_succ H M n hn, kk_eq n hn]

theorem L_words (l : List Std.U8) (hl : 64 ≤ l.length) (i : Nat) (hi : i < 4) :
    lanes32
        (be32 (l.getD (16 * i) 0#u8).bv (l.getD (16 * i + 1) 0#u8).bv
          (l.getD (16 * i + 2) 0#u8).bv (l.getD (16 * i + 3) 0#u8).bv)
        (be32 (l.getD (16 * i + 4) 0#u8).bv (l.getD (16 * i + 5) 0#u8).bv
          (l.getD (16 * i + 6) 0#u8).bv (l.getD (16 * i + 7) 0#u8).bv)
        (be32 (l.getD (16 * i + 8) 0#u8).bv (l.getD (16 * i + 9) 0#u8).bv
          (l.getD (16 * i + 10) 0#u8).bv (l.getD (16 * i + 11) 0#u8).bv)
        (be32 (l.getD (16 * i + 12) 0#u8).bv (l.getD (16 * i + 13) 0#u8).bv
          (l.getD (16 * i + 14) 0#u8).bv (l.getD (16 * i + 15) 0#u8).bv) =
      Wq (blockOf l) (4 * i) := by
  simp only [Wq, L, word_bits l hl (4 * i) (by omega), word_bits l hl (4 * i + 1) (by omega),
    word_bits l hl (4 * i + 2) (by omega), word_bits l hl (4 * i + 3) (by omega)]
  simp only [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.reduceMul, Nat.reduceAdd]

/-! ## The kernel's functions -/

theorem index_ok {α : Type} {n : Usize} [Inhabited α] (a : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize a i = ok (a.val[i.val]!) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  rw [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi,
    getElem!_pos a.val i.val hi]

theorem lift_eq {α : Type} (x : α) : lift x = ok x := rfl

theorem usize_val (a : Nat) {ha} : (UScalar.ofNat (ty := .Usize) a ha).val = a := rfl

theorem words_spec (s : Slice Std.U8) (hs : s.length = 64) (i : Std.Usize) (hi : i.val < 4) :
    hw.aarch64.sha256.words s i ⦃ r => r = Wq (blockOf s.val) (4 * i.val) ⦄ := by
  unfold hw.aarch64.sha256.words hw.aarch64.load16
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s1, hs1, hs1l⟩
  have h : s1.len = 16#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect, hw.aarch64.load_u8x16, generated.vrev32q_u8,
    generated.vreinterpretq_u32_u8, bind_ok, WP.spec_ok, Array.from_val]
  have hg : ∀ e, e < 16 → s1.val.getD e 0#u8 = s.val.getD (16 * i.val + e) 0#u8 := by
    intro e he
    rw [hs1, getD_slice _ _ _ _ _ ⟨by scalar_tac, by scalar_tac⟩]
    congr 1
    scalar_tac
  rw [← L_words s.val (by scalar_tac) i.val hi]
  simp only [vrev32q_u8, vld1q_u8, LD1_8, REV32_lanes8, hg 0 (by decide), hg 1 (by decide),
    hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide), hg 6 (by decide),
    hg 7 (by decide), hg 8 (by decide), hg 9 (by decide), hg 10 (by decide), hg 11 (by decide),
    hg 12 (by decide), hg 13 (by decide), hg 14 (by decide), hg 15 (by decide), Nat.add_zero]

theorem k4_spec (i : Std.Usize) (hi : i.val < 16) :
    hw.aarch64.sha256.k4 sha256.K i ⦃ r => r = Kq (4 * i.val) ⦄ := by
  unfold hw.aarch64.sha256.k4
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s, hs, hsl⟩
  have h : s.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect, hw.aarch64.load_u32x4, bind_ok, WP.spec_ok, Array.from_val]
  have hg : ∀ e, e < 4 → s.val.getD e 0#u32 = sha256.K.val.getD (4 * i.val + e) 0#u32 := by
    intro e he
    rw [hs, Array.val_to_slice, getD_slice _ _ _ _ _ ⟨by scalar_tac, by scalar_tac⟩]
    congr 1
    scalar_tac
  simp only [vld1q_u32, LD1_32, hg 0 (by decide), hg 1 (by decide), hg 2 (by decide),
    hg 3 (by decide), Kq, L, kk, w32_bv, Nat.add_zero]

/-- Four rounds on the registers: from round `t` to round `t + 4`. -/
theorem rounds4_eq (H : Sha256.HashValue) (M : Block32) (t t' : Nat) (ht' : t' = t + 4)
    (ht : t' ≤ 64) :
    hw.aarch64.sha256.rounds4 (AB (Sha256.rounds t H M)) (EF (Sha256.rounds t H M))
        (ArmA64.vaddq_u32 (Wq M t) (Kq t)) =
      ok (AB (Sha256.rounds t' H M), EF (Sha256.rounds t' H M)) := by
  subst ht'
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
  have g := Arm256.group4 (Sha256.rounds t H M) (kk t) (kk (t + 1)) (kk (t + 2)) (kk (t + 3))
    (sch M t) (sch M (t + 1)) (sch M (t + 2)) (sch M (t + 3))
  simp only [hr] at g
  unfold hw.aarch64.sha256.rounds4
  simp only [generated.vsha256hq_u32, generated.vsha256h2q_u32, bind_ok, AB, EF, Wq, Kq, g.1,
    g.2]

theorem rounds4_spec (H : Sha256.HashValue) (M : Block32) (t t' : Nat) (ht' : t' = t + 4)
    (ht : t' ≤ 64) (abcd efgh wk : uint32x4_t) (hab : abcd = AB (Sha256.rounds t H M))
    (hef : efgh = EF (Sha256.rounds t H M)) (hwk : wk = ArmA64.vaddq_u32 (Wq M t) (Kq t)) :
    hw.aarch64.sha256.rounds4 abcd efgh wk ⦃ a e =>
      a = AB (Sha256.rounds t' H M) ∧ e = EF (Sha256.rounds t' H M) ⦄ := by
  subst hab hef hwk
  rw [rounds4_eq H M t t' ht' ht, WP.spec_ok]
  exact ⟨rfl, rfl⟩

/-- SHA256SU0 then SHA256SU1: the schedule words from `t` to `t + 15` give `t + 16` to `t + 19`. -/
theorem next_words_eq (M : Block32) (t a b c e : Nat) (ha : a = t + 4) (hb : b = t + 8)
    (hc : c = t + 12) (he : e = t + 16) :
    hw.aarch64.sha256.next_words (Wq M t) (Wq M a) (Wq M b) (Wq M c) = ok (Wq M e) := by
  subst ha hb hc he
  have g := Arm256.schedule4 M t
  simp only at g
  unfold hw.aarch64.sha256.next_words
  simp only [generated.vsha256su0q_u32, generated.vsha256su1q_u32, bind_ok, Wq, Nat.add_assoc,
    Nat.reduceAdd, g]

/-! ## The rounds of one block -/

/-- The loop over rounds 0 to 47, sixteen at a time: from round `16 n` with the schedule words
`16 n` to `16 n + 15` to round 48 with words 48 to 63. -/
theorem inner_spec (H : Sha256.HashValue) (M : Block32) (kv : Array uint32x4_t 16#usize)
    (hk : ∀ j, j < 16 → kv.val[j]! = Kq (4 * j)) (n : Nat) (hn : n ≤ 3) (i : Std.Usize)
    (hi : i.val = 4 * n) (abcd efgh m0 m1 m2 m3 : uint32x4_t)
    (hab : abcd = AB (Sha256.rounds (16 * n) H M)) (hef : efgh = EF (Sha256.rounds (16 * n) H M))
    (h0 : m0 = Wq M (16 * n)) (h1 : m1 = Wq M (16 * n + 4)) (h2 : m2 = Wq M (16 * n + 8))
    (h3 : m3 = Wq M (16 * n + 12)) :
    hw.aarch64.sha256.compress_regs_loop kv abcd efgh m0 m1 m2 m3 i ⦃ r =>
      r = (AB (Sha256.rounds 48 H M), EF (Sha256.rounds 48 H M), Wq M 48, Wq M 52, Wq M 56,
        Wq M 60) ⦄ := by
  subst hab hef h0 h1 h2 h3
  unfold hw.aarch64.sha256.compress_regs_loop
  apply loop.spec_decr_nat (fun x => 12 - x.2.2.2.2.2.2.val)
    (fun x => ∃ n, n ≤ 3 ∧ x.2.2.2.2.2.2.val = 4 * n ∧
      x = (AB (Sha256.rounds (16 * n) H M), EF (Sha256.rounds (16 * n) H M), Wq M (16 * n),
        Wq M (16 * n + 4), Wq M (16 * n + 8), Wq M (16 * n + 12), x.2.2.2.2.2.2))
  · rintro ⟨abcd, efgh, m0, m1, m2, m3, i⟩ ⟨n, hn, hi, hx⟩
    simp only [Prod.mk.injEq] at hi hx
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hx
    dsimp only
    unfold hw.aarch64.sha256.compress_regs_loop.body
    have hix : ∀ (j : Std.Usize) (q : Nat), j.val = i.val + q → q < 4 → i.val < 12 →
        Array.index_usize kv j = ok (Kq (16 * n + 4 * q)) := by
      intro j q hj hq hi12
      rw [index_ok _ _ (by scalar_tac), hk _ (by scalar_tac)]
      congr 2
      omega
    split
    · rename_i hlt
      have hi12 : i.val < 12 := by scalar_tac
      have hn3 : n < 3 := by omega
      rw [hix i 0 (by simp) (by decide) hi12]
      simp only [generated.vaddq_u32, bind_ok, Nat.mul_zero, Nat.add_zero]
      rw [rounds4_eq H M (16 * n) (16 * n + 4) rfl (by omega),
        next_words_eq M (16 * n) (16 * n + 4) (16 * n + 8) (16 * n + 12) (16 * n + 16) rfl rfl rfl
          rfl]
      simp only [bind_ok]
      step as ⟨i1, hi1⟩
      rw [hix i1 1 (by scalar_tac) (by decide) hi12]
      simp only [generated.vaddq_u32, bind_ok, Nat.mul_one]
      rw [rounds4_eq H M (16 * n + 4) (16 * n + 8) (by omega) (by omega),
        next_words_eq M (16 * n + 4) (16 * n + 8) (16 * n + 12) (16 * n + 16) (16 * n + 20)
          (by omega) (by omega) (by omega) (by omega)]
      simp only [bind_ok]
      step as ⟨i2, hi2⟩
      rw [hix i2 2 (by scalar_tac) (by decide) hi12]
      simp only [generated.vaddq_u32, bind_ok, Nat.reduceMul]
      rw [rounds4_eq H M (16 * n + 8) (16 * n + 12) (by omega) (by omega),
        next_words_eq M (16 * n + 8) (16 * n + 12) (16 * n + 16) (16 * n + 20) (16 * n + 24)
          (by omega) (by omega) (by omega) (by omega)]
      simp only [bind_ok]
      step as ⟨i3, hi3⟩
      rw [hix i3 3 (by scalar_tac) (by decide) hi12]
      simp only [generated.vaddq_u32, bind_ok, Nat.reduceMul]
      rw [rounds4_eq H M (16 * n + 12) (16 * n + 16) (by omega) (by omega),
        next_words_eq M (16 * n + 12) (16 * n + 16) (16 * n + 20) (16 * n + 24) (16 * n + 28)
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

/-! ## Whole blocks -/

/-- The hash value after the first `k` blocks of `l`. -/
def Hk (H : Sha256.HashValue) (l : List UInt8) (k : Nat) : Sha256.HashValue :=
  ((List.range k).map (Model.block32 l)).foldl Sha256.compress H

def HL (G : Sha256.HashValue) : BitVec 128 := L G[0] G[1] G[2] G[3]
def HR (G : Sha256.HashValue) : BitVec 128 := L G[4] G[5] G[6] G[7]

theorem vadd_HL (M : Block32) (v : Sha256.Vars) (G : Sha256.HashValue) (hv : v = Sha256.rounds 64 G M) :
    ArmA64.vaddq_u32 (AB v) (HL G) = HL (Sha256.compress G M) := by
  subst hv
  simp only [AB, HL, Arm256.vadd_L, Sha256.compress]
  rfl

theorem vadd_HR (M : Block32) (v : Sha256.Vars) (G : Sha256.HashValue) (hv : v = Sha256.rounds 64 G M) :
    ArmA64.vaddq_u32 (EF v) (HR G) = HR (Sha256.compress G M) := by
  subst hv
  simp only [EF, HR, Arm256.vadd_L, Sha256.compress]
  rfl

/-- `compress_regs` is the compression of one block on the registers: from the hash value `G`
in `HL G` and `HR G` and block `M`'s words in four registers to the hash value after `M`. -/
theorem compress_regs_spec (G : Sha256.HashValue) (M : Block32) (kv : Array uint32x4_t 16#usize)
    (hk : ∀ j, j < 16 → kv.val[j]! = Kq (4 * j)) :
    hw.aarch64.sha256.compress_regs (HL G, HR G) (Wq M 0, Wq M 4, Wq M 8, Wq M 12) kv ⦃ r =>
      r = (HL (Sha256.compress G M), HR (Sha256.compress G M)) ⦄ := by
  unfold hw.aarch64.sha256.compress_regs
  step with inner_spec G M kv hk 0 (by omega) 0#usize (by simp [usize_val])
    (HL G) (HR G) _ _ _ _ (by simp [HL, AB, C256.rounds_zero, Sha256.Vars.ofHash])
    (by simp [HR, EF, C256.rounds_zero, Sha256.Vars.ofHash]) rfl rfl rfl rfl
    as ⟨a1, e1, n0, n1, n2, n3, ha1, he1, hn0, hn1, hn2, hn3⟩
  subst ha1 he1 hn0 hn1 hn2 hn3
  have hix : ∀ j : Std.Usize, j.val < 16 → Array.index_usize kv j = ok (Kq (4 * j.val)) := by
    intro j hj
    rw [index_ok _ _ (by scalar_tac), hk _ hj]
  simp only [hix 12#usize (by decide), hix 13#usize (by decide), hix 14#usize (by decide),
    hix 15#usize (by decide), usize_val, Nat.reduceMul, generated.vaddq_u32, bind_ok]
  step with rounds4_spec G M 48 52 rfl (by omega) _ _ _ rfl rfl rfl as ⟨a2, e2, ha2, he2⟩
  subst ha2 he2
  step with rounds4_spec G M 52 56 rfl (by omega) _ _ _ rfl rfl rfl as ⟨a3, e3, ha3, he3⟩
  subst ha3 he3
  step with rounds4_spec G M 56 60 rfl (by omega) _ _ _ rfl rfl rfl as ⟨a4, e4, ha4, he4⟩
  subst ha4 he4
  step with rounds4_spec G M 60 64 rfl (by omega) _ _ _ rfl rfl rfl as ⟨a5, e5, ha5, he5⟩
  subst ha5 he5
  simp only [bind_ok, vadd_HL _ _ G rfl, vadd_HR _ _ G rfl, WP.spec_ok]
  exact ⟨trivial, trivial⟩

theorem next_some {T : Type} (s : Slice T) (k : Nat) (h : k < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, k⟩ = ok (some (s.val[k]), ⟨s, k + 1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_pos (by scalar_tac)]
  rfl

theorem next_none {T : Type} (s : Slice T) (k : Nat) (h : s.val.length ≤ k) :
    core.slice.iter.IteratorSliceIter.next ⟨s, k⟩ = ok (none, ⟨s, k⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_neg (by scalar_tac)]

theorem next_none_spec {T : Type} (s : Slice T) (k : Nat) (h : s.val.length ≤ k) :
    core.slice.iter.IteratorSliceIter.next ⟨s, k⟩ ⦃ o it' => o = none ∧ it' = ⟨s, k⟩ ⦄ := by
  rw [next_none s k h, WP.spec_ok]
  exact ⟨rfl, rfl⟩

/-- The loop over the blocks: each iteration loads a block's words, runs the 64 rounds and adds
the hash value it started from, as section 6.2.2 does. -/
theorem outer_spec (H : Sha256.HashValue) (data : Slice Std.U8) (kv : Array uint32x4_t 16#usize)
    (hk : ∀ j, j < 16 → kv.val[j]! = Kq (4 * j)) (s2 : Slice (Array Std.U8 64#usize))
    (hs2 : s2.val = (List.finRange (data.val.length / 64)).map (chunkOf 64#usize data.val)) :
    hw.aarch64.sha256.blocks_loop ⟨s2, 0⟩ kv (HL H) (HR H) ⦃ a e =>
      a = HL (Hk H (data.val.map w8) s2.val.length) ∧
        e = HR (Hk H (data.val.map w8) s2.val.length) ⦄ := by
  unfold hw.aarch64.sha256.blocks_loop
  apply loop.spec_decr_nat (fun x => s2.val.length - x.1.i)
    (fun x => ∃ k, k ≤ s2.val.length ∧ x.1 = ⟨s2, k⟩ ∧ x.2.1 = HL (Hk H (data.val.map w8) k) ∧
      x.2.2 = HR (Hk H (data.val.map w8) k))
  · rintro ⟨it, abcd, efgh⟩ ⟨k, hkl, hit, habcd, hefgh⟩
    simp only at hit habcd hefgh
    subst hit habcd hefgh
    dsimp only
    unfold hw.aarch64.sha256.blocks_loop.body
    by_cases hlt : k < s2.val.length
    · rw [next_some s2 k hlt]
      simp only [bind_ok]
      have hblk : blockOf (s2.val[k]).val = Model.block32 (data.val.map w8) k := by
        rw [← C256.blockOf_window]
        congr 1
        simp [hs2, chunkOf, Array.from_val, usize_val]
      generalize s2.val[k] = block at hblk ⊢
      generalize hG : Hk H (data.val.map w8) k = G
      have hl : (Array.to_slice block).length = 64 := by simp [Slice.length, Array.val_to_slice]
      have hv : (Array.to_slice block).val = block.val := Array.val_to_slice block
      simp only [lift_eq, bind_ok]
      step with words_spec _ hl 0#usize (by decide) as ⟨m0, hm0⟩
      step with words_spec _ hl 1#usize (by decide) as ⟨m1, hm1⟩
      step with words_spec _ hl 2#usize (by decide) as ⟨m2, hm2⟩
      step with words_spec _ hl 3#usize (by decide) as ⟨m3, hm3⟩
      simp only [hv, usize_val, Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at hm0 hm1 hm2 hm3
      subst hm0 hm1 hm2 hm3
      step with compress_regs_spec G (blockOf block.val) kv hk as ⟨a1, e1, ha1, he1⟩
      subst ha1 he1
      refine ⟨⟨k + 1, by omega, rfl, ?_, ?_⟩, by omega⟩ <;>
        simp only [Hk, C256.fold_range_succ, ← hG, hblk] at *
    · step with next_none_spec s2 k (by omega) as ⟨o, it', ho, hit'⟩
      subst ho hit'
      simp only [WP.spec_ok]
      have : k = s2.val.length := by omega
      subst this
      exact ⟨rfl, rfl⟩
  · exact ⟨0, Nat.zero_le _, rfl, by simp [Hk], by simp [Hk]⟩

theorem lane_0 (a b c d : UInt32) :
    generated.vgetq_lane_u32 0#i32 (L a b c d) = ok ⟨a.toBitVec⟩ := by
  unfold generated.vgetq_lane_u32
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u32, L, show (0#i32).val.toNat = 0 by decide, UMOV32_lanes_0]

theorem lane_1 (a b c d : UInt32) :
    generated.vgetq_lane_u32 1#i32 (L a b c d) = ok ⟨b.toBitVec⟩ := by
  unfold generated.vgetq_lane_u32
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u32, L, show (1#i32).val.toNat = 1 by decide, UMOV32_lanes_1]

theorem lane_2 (a b c d : UInt32) :
    generated.vgetq_lane_u32 2#i32 (L a b c d) = ok ⟨c.toBitVec⟩ := by
  unfold generated.vgetq_lane_u32
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u32, L, show (2#i32).val.toNat = 2 by decide, UMOV32_lanes_2]

theorem lane_3 (a b c d : UInt32) :
    generated.vgetq_lane_u32 3#i32 (L a b c d) = ok ⟨d.toBitVec⟩ := by
  unfold generated.vgetq_lane_u32
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u32, L, show (3#i32).val.toNat = 3 by decide, UMOV32_lanes_3]

theorem update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : Array.update a i x = ok (a.set i x) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  rw [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  rfl

theorem update8 {α : Type} (a : Array α 8#usize) (i : Usize) (x : α) (h : i.val < 8) :
    Array.update a i x = ok (a.set i x) := update_ok a i x h

theorem getD_drop {α : Type _} (l : List α) (n k : Nat) (d : α) :
    (l.drop n).getD k d = l.getD (n + k) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem getD_slice0 {α : Type _} (l : List α) (k : Nat) (d : α) (hk : k < 4)
    (hl : 4 ≤ l.length) : (l.slice 0 4).getD k d = l.getD k d := by
  rw [getD_slice l 0 4 k d ⟨hl, by omega⟩, Nat.zero_add]

theorem load_u32x4_eq (a : Array Std.U32 4#usize) :
    hw.aarch64.load_u32x4 a = ok (lanes32 (a.val.getD 0 0#u32).bv (a.val.getD 1 0#u32).bv
      (a.val.getD 2 0#u32).bv (a.val.getD 3 0#u32).bv) := by
  simp only [hw.aarch64.load_u32x4, vld1q_u32, LD1_32]

theorem state_lo (state : Array Std.U32 8#usize) :
    lanes32 ((state.val.slice 0 4).getD 0 0#u32).bv ((state.val.slice 0 4).getD 1 0#u32).bv
      ((state.val.slice 0 4).getD 2 0#u32).bv ((state.val.slice 0 4).getD 3 0#u32).bv =
      HL (hv state) := by
  have hl : 4 ≤ state.val.length := by scalar_tac
  rw [getD_slice0 _ 0 _ (by omega) hl, getD_slice0 _ 1 _ (by omega) hl,
    getD_slice0 _ 2 _ (by omega) hl, getD_slice0 _ 3 _ (by omega) hl]
  simp only [HL, L, hv, Vector.getElem_ofFn, w32_bv]

theorem state_hi (state : Array Std.U32 8#usize) :
    lanes32 (state.val.getD 4 0#u32).bv (state.val.getD 5 0#u32).bv (state.val.getD 6 0#u32).bv
      (state.val.getD 7 0#u32).bv = HR (hv state) := by
  simp only [HR, L, hv, Vector.getElem_ofFn, w32_bv]

theorem getD_set_ne {α : Type _} (l : List α) (i j : Nat) (a d : α) (h : i ≠ j) :
    (l.set i a).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]

theorem getD_set_eq {α : Type _} (l : List α) (i : Nat) (a d : α) (h : i < l.length) :
    (l.set i a).getD i d = a := by
  simp [List.getD_eq_getElem?_getD, h]

theorem final_eq (state : Array Std.U32 8#usize) (G : Sha256.HashValue) :
    hv ((((((((state.set 0#usize ⟨G[0].toBitVec⟩).set 1#usize ⟨G[1].toBitVec⟩).set 2#usize
      ⟨G[2].toBitVec⟩).set 3#usize ⟨G[3].toBitVec⟩).set 4#usize ⟨G[4].toBitVec⟩).set 5#usize
      ⟨G[5].toBitVec⟩).set 6#usize ⟨G[6].toBitVec⟩).set 7#usize ⟨G[7].toBitVec⟩) = G := by
  have hlen : state.val.length = 8 := by scalar_tac
  apply Vector.ext
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hv, Vector.getElem_ofFn, Array.set_val_eq, usize_val, getD_set_ne, getD_set_eq,
      List.length_set, hlen, w32, UInt32.ofBitVec_toBitVec, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, Nat.reduceLT]

/-- `store` writes the registers `HL G` and `HR G` back as the hash value `G`. -/
theorem store_spec (state : Array Std.U32 8#usize) (G : Sha256.HashValue) :
    hw.aarch64.sha256.store state (HL G) (HR G) ⦃ r => hv r = G ⦄ := by
  unfold hw.aarch64.sha256.store
  simp only [HL, HR, lane_0, lane_1, lane_2, lane_3, bind_ok, update8, usize_val, Nat.reduceLT]
  rw [WP.spec_ok, final_eq]

/-- The sixteen registers of round constants. -/
theorem round_constants_spec :
    hw.aarch64.sha256.round_constants ⦃ kv => ∀ j, j < 16 → kv.val[j]! = Kq (4 * j) ⦄ := by
  unfold hw.aarch64.sha256.round_constants
  simp only [core.hint.black_box, hw.aarch64.K256, bind_ok]
  step with k4_spec 0#usize (by decide) as ⟨u0, hu0⟩
  step with k4_spec 1#usize (by decide) as ⟨u1, hu1⟩
  step with k4_spec 2#usize (by decide) as ⟨u2, hu2⟩
  step with k4_spec 3#usize (by decide) as ⟨u3, hu3⟩
  step with k4_spec 4#usize (by decide) as ⟨u4, hu4⟩
  step with k4_spec 5#usize (by decide) as ⟨u5, hu5⟩
  step with k4_spec 6#usize (by decide) as ⟨u6, hu6⟩
  step with k4_spec 7#usize (by decide) as ⟨u7, hu7⟩
  step with k4_spec 8#usize (by decide) as ⟨u8, hu8⟩
  step with k4_spec 9#usize (by decide) as ⟨u9, hu9⟩
  step with k4_spec 10#usize (by decide) as ⟨u10, hu10⟩
  step with k4_spec 11#usize (by decide) as ⟨u11, hu11⟩
  step with k4_spec 12#usize (by decide) as ⟨u12, hu12⟩
  step with k4_spec 13#usize (by decide) as ⟨u13, hu13⟩
  step with k4_spec 14#usize (by decide) as ⟨u14, hu14⟩
  step with k4_spec 15#usize (by decide) as ⟨u15, hu15⟩
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
    j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    simp [Array.make_val, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12,
      hu13, hu14, hu15]

/-- `blocks` folds the compression over the input's whole 64-byte blocks. -/
theorem blocks_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8) :
    hw.aarch64.sha256.blocks state data ⦃ r =>
      hv r = (Model.blocks32 (data.val.map w8)).foldl Sha256.compress (hv state) ⦄ := by
  unfold hw.aarch64.sha256.blocks
  step with round_constants_spec as ⟨kv, hk⟩
  have hlen : state.val.length = 8 := by scalar_tac
  step as ⟨sa, hsa, hsal⟩
  have h1 : sa.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h1, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsa, Array.val_to_slice, bind_ok]
  step as ⟨sb, hsb, hsbl⟩
  have h2 : sb.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h2, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsb, Array.val_to_slice, bind_ok,
    getD_slice0, getD_drop, hlen, Nat.reduceAdd, state_lo, state_hi]
  simp only [core.slice.Slice.as_chunks, usize_val,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  simp only [show ¬ (64 = 0) by decide, ite_false, bind_ok]
  step with outer_spec (hv state) data _ hk
    (Slice.from ((List.finRange (data.val.length / 64)).map (chunkOf 64#usize data.val))
      (by simp; scalar_tac)) (by simp) as ⟨a1, e1, ha1, he1⟩
  subst ha1 he1
  apply WP.spec_mono (store_spec state _)
  intro r hr
  rw [hr]
  simp only [Hk, Model.blocks32, Slice.from_val, List.length_map, List.length_finRange]

/-- With `FEAT_SHA256`, `sha256_compress` folds the compression over the 64-byte blocks. -/
theorem sha256_compress_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (hn : data.length % 64 = 0) (hc : cpuHasSha256 = true) :
    hw.aarch64.sha256_compress state data ⦃ r =>
      hv r = (Model.blocks32 (data.val.map w8)).foldl Sha256.compress (hv state) ⦄ := by
  unfold hw.aarch64.sha256_compress
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  simp only [hw.aarch64.sha256_available, hc, bind_ok]
  step
  step as ⟨b, hb⟩
  have : b = true := by simp [hb, hL, Slice.len, hn]
  subst this
  step
  exact blocks_spec state data

end Sha2Hmac.Hw256

namespace Sha2Hmac.C256

/-- `compress` takes the instructions when the CPU has `FEAT_SHA256` and the portable code
otherwise; both fold the specification's compression over the 64-byte blocks. -/
theorem compress_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (hn : data.length % 64 = 0) :
    sha256.compress state data ⦃ r =>
      hv r = (Model.blocks32 (data.val.map w8)).foldl Sha256.compress (hv state) ⦄ := by
  unfold sha256.compress
  simp only [hw.aarch64.sha256_available, bind_ok]
  cases hc : cpuHasSha256
  · simp only [Bool.false_eq_true, ite_false]
    exact compress_portable_spec state data hn
  · simp only [ite_true]
    exact Hw256.sha256_compress_spec state data hn hc

end Sha2Hmac.C256
