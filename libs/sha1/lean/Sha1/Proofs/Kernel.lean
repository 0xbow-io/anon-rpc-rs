import Sha1.Proofs.Arm

/-!
# The FEAT_SHA1 kernel

`aarch64.kernel` (`src/aarch64.rs`) equals the specification's compression folded over its blocks,
with each intrinsic the instruction model of `lean/arm-a64`. The registers hold the
specification's words as `Arm.L` lays them out: `abcd` the working variables `a` to `d` after a
number of rounds (`Arm.AB`), `e` the fifth, and `m` the four registers of schedule words
`Arm.Wq M g` to `Arm.Wq M (g + 3)`. A block's message words load as one little-endian `u128` then
REV32 (`big_endian_words_eq`), each group of four rounds is `Arm.group` and each schedule step
`Arm.schedule`. `compress_spec` covers both values of `sha1.cpuHasSha1`: the kernel and the portable
code compute the same function, so `compress` is section 6.1.2 over its blocks on every CPU.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec ArmA64 sha1

namespace Sha1.Kernel

open Arm (L AB Wq)

theorem lift_eq {α : Type} (x : α) : lift x = ok x := rfl

theorem w32_bv (x : Std.U32) : (w32 x).toBitVec = x.bv := rfl

/-! ## Bytes and words -/

/-- `x ++ y` as a number: `x` above `y`'s `m` bits. -/
theorem toNat_append' {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- Four bytes in REV32's order are the big-endian word section 5.2.1 parses. -/
theorem be32_eq (b0 b1 b2 b3 : Std.U8) :
    be32 b0.bv b1.bv b2.bv b3.bv =
      (UInt32.ofNat (Sha2Hmac.Model.beNat [w8 b0, w8 b1, w8 b2, w8 b3])).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h0 := b0.bv.isLt
  have h1 := b1.bv.isLt
  have h2 := b2.bv.isLt
  have h3 := b3.bv.isLt
  simp only [U8.bv_toNat, Nat.reducePow] at h0 h1 h2 h3
  simp only [be32, toNat_append', UInt32.toNat_toBitVec, UInt32.toNat_ofNat',
    Sha2Hmac.Model.beNat, List.foldl_cons, List.foldl_nil, w8_toNat, U8.bv_toNat, Nat.reducePow]
  omega

/-- Word `j` of a block is bytes `4 j` to `4 j + 3` big-endian. -/
theorem word_bits (l : List Std.U8) (hl : 64 ≤ l.length) (j : Nat) (hj : j < 16) :
    (sch (blockOf l) j).toBitVec =
      be32 (l.getD (4 * j) 0#u8).bv (l.getD (4 * j + 1) 0#u8).bv (l.getD (4 * j + 2) 0#u8).bv
        (l.getD (4 * j + 3) 0#u8).bv := by
  have h0 : 4 * j < l.length := by omega
  have h1 : 4 * j + 1 < l.length := by omega
  have h2 : 4 * j + 2 < l.length := by omega
  have h3 : 4 * j + 3 < l.length := by omega
  rw [sch_lt _ _ hj, be32_eq]
  simp only [blockOf, Sha2Hmac.Model.block32, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add,
    Sha2Hmac.Model.word32, take4 (l.map w8) (4 * j) (by simp; omega), List.getElem_map,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some]

/-- Sixteen bytes read as a little-endian `u128` are the register with byte `i` in lane `i`. -/
theorem fromLE_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    (BitVec.fromLEBytes [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]).toNat =
      (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15).toNat := by
  rw [fromLEBytes_toNat]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; have := b4.isLt
  have := b5.isLt; have := b6.isLt; have := b7.isLt; have := b8.isLt; have := b9.isLt
  have := b10.isLt; have := b11.isLt; have := b12.isLt; have := b13.isLt; have := b14.isLt
  have := b15.isLt
  simp only [leNat, lanes8, toNat_append', Nat.reducePow] at *
  omega

theorem chunk_lanes8 (l : List Std.U8) (h : l.length = 16) :
    (BitVec.fromLEBytes (l.map U8.bv)).toNat =
      (lanes8 (l.getD 0 0#u8).bv (l.getD 1 0#u8).bv (l.getD 2 0#u8).bv
        (l.getD 3 0#u8).bv (l.getD 4 0#u8).bv (l.getD 5 0#u8).bv
        (l.getD 6 0#u8).bv (l.getD 7 0#u8).bv (l.getD 8 0#u8).bv
        (l.getD 9 0#u8).bv (l.getD 10 0#u8).bv (l.getD 11 0#u8).bv
        (l.getD 12 0#u8).bv (l.getD 13 0#u8).bv (l.getD 14 0#u8).bv
        (l.getD 15 0#u8).bv).toNat := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    exact fromLE_lanes8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `big_endian_words` of a 16-byte quarter is the register of its four big-endian words. -/
theorem big_endian_words_eq (q : Array Std.U8 16#usize) :
    aarch64.big_endian_words q =
      ok (lanes32
        (be32 (q.val.getD 0 0#u8).bv (q.val.getD 1 0#u8).bv (q.val.getD 2 0#u8).bv
          (q.val.getD 3 0#u8).bv)
        (be32 (q.val.getD 4 0#u8).bv (q.val.getD 5 0#u8).bv (q.val.getD 6 0#u8).bv
          (q.val.getD 7 0#u8).bv)
        (be32 (q.val.getD 8 0#u8).bv (q.val.getD 9 0#u8).bv (q.val.getD 10 0#u8).bv
          (q.val.getD 11 0#u8).bv)
        (be32 (q.val.getD 12 0#u8).bv (q.val.getD 13 0#u8).bv (q.val.getD 14 0#u8).bv
          (q.val.getD 15 0#u8).bv)) := by
  unfold aarch64.big_endian_words
  simp only [lift_eq, bind_ok, core.num.U128.from_le_bytes,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_p128,
    core.core_arch.arm_shared.neon.generated.vrev32q_u8,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8, vreinterpretq_p128,
    vreinterpretq, vrev32q_u8]
  rw [← REV32_lanes8]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, chunk_lanes8 q.val (by simp)]

/-- Quarter `i` of a block's bytes, as `as_chunks` cuts it, is the schedule words `4 i` to
`4 i + 3`. -/
theorem quarter_words (l : List Std.U8) (hl : l.length = 64) (i : Nat) (hi : i < 4)
    (q : Array Std.U8 16#usize) (hq : ∀ k, k < 16 → q.val.getD k 0#u8 = l.getD (16 * i + k) 0#u8) :
    aarch64.big_endian_words q = ok (Wq (blockOf l) i) := by
  rw [big_endian_words_eq]
  simp only [hq 0 (by decide), hq 1 (by decide), hq 2 (by decide), hq 3 (by decide),
    hq 4 (by decide), hq 5 (by decide), hq 6 (by decide), hq 7 (by decide), hq 8 (by decide),
    hq 9 (by decide), hq 10 (by decide), hq 11 (by decide), hq 12 (by decide),
    hq 13 (by decide), hq 14 (by decide), hq 15 (by decide), Wq, L,
    word_bits l (by omega) (4 * i) (by omega), word_bits l (by omega) (4 * i + 1) (by omega),
    word_bits l (by omega) (4 * i + 2) (by omega), word_bits l (by omega) (4 * i + 3) (by omega)]
  simp only [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.reduceMul, Nat.reduceAdd,
    Nat.add_zero]

/-- The four 32-bit words packed into one `u128`, first word lowest, as `words` builds it. -/
theorem pack_eq (a b c d : BitVec 32) :
    (a.setWidth 128 ||| b.setWidth 128 <<< 32 ||| c.setWidth 128 <<< 64 |||
      d.setWidth 128 <<< 96 : BitVec 128) = lanes32 a b c d := by
  bits

theorem words_spec (a b c d : Std.U32) :
    aarch64.words a b c d ⦃ r => r = L (w32 a) (w32 b) (w32 c) (w32 d) ⦄ := by
  unfold aarch64.words
  simp only [lift_eq, bind_ok]
  step as ⟨i2, _, hi2⟩
  step as ⟨i5, _, hi5⟩
  step as ⟨i8, _, hi8⟩
  have t32 : (32#i32).toNat = 32 := by decide
  have t64 : (64#i32).toNat = 64 := by decide
  have t96 : (96#i32).toNat = 96 := by decide
  simp only [core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_p128, vreinterpretq_p128,
    WP.spec_ok, UScalar.bv_or, hi2, hi5, hi8, core.convert.num.FromU128U32.from_bv_eq, L, w32_bv]
  exact pack_eq a.bv b.bv c.bv d.bv

/-! ## The intrinsics on lanes -/

theorem lane_0 (a b c d : UInt32) :
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u32 0#i32 (L a b c d) = ok ⟨a.toBitVec⟩ := by
  unfold core.core_arch.arm_shared.neon.generated.vgetq_lane_u32
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u32, L, show (0#i32).val.toNat = 0 by decide, UMOV32_lanes_0]

theorem lane_1 (a b c d : UInt32) :
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u32 1#i32 (L a b c d) = ok ⟨b.toBitVec⟩ := by
  unfold core.core_arch.arm_shared.neon.generated.vgetq_lane_u32
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u32, L, show (1#i32).val.toNat = 1 by decide, UMOV32_lanes_1]

theorem lane_2 (a b c d : UInt32) :
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u32 2#i32 (L a b c d) = ok ⟨c.toBitVec⟩ := by
  unfold core.core_arch.arm_shared.neon.generated.vgetq_lane_u32
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u32, L, show (2#i32).val.toNat = 2 by decide, UMOV32_lanes_2]

theorem lane_3 (a b c d : UInt32) :
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u32 3#i32 (L a b c d) = ok ⟨d.toBitVec⟩ := by
  unfold core.core_arch.arm_shared.neon.generated.vgetq_lane_u32
  rw [if_pos (by decide)]
  simp only [ArmA64.vgetq_lane_u32, L, show (3#i32).val.toNat = 3 by decide, UMOV32_lanes_3]

/-! ## Four rounds and one schedule step -/

/-- Round constant `t` depends only on the group of 20 rounds `t` is in. -/
theorem K_part (t : Nat) : Spec.K t = Spec.K (20 * (t / 20)) := by
  unfold Spec.K
  split_ifs <;> first | rfl | omega

theorem K_arr (p : Nat) (hp : p < 4) : w32 (sha1.K.val[p]!) = Spec.K (20 * p) := by
  rw [getElem!_pos sha1.K.val p (by simp; omega), K_get p hp]
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- The `match PART` of `quarter`: `SHA1C` for part 0, `SHA1M` for part 2 and `SHA1P` for the
others, which is `Arm.fOf` of the part's rounds. -/
theorem pick_eq (p : Std.Usize) (hp : p.val < 4) (abcd wk : BitVec 128) (e : Std.U32) :
    (match p.val with
      | 0 => core.core_arch.arm_shared.neon.generated.vsha1cq_u32 abcd e wk
      | 2 => core.core_arch.arm_shared.neon.generated.vsha1mq_u32 abcd e wk
      | _ => core.core_arch.arm_shared.neon.generated.vsha1pq_u32 abcd e wk) =
      ok (SHA1hash (Arm.fOf (20 * p.val)) abcd e.bv wk) := by
  rcases (show p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 by omega) with h | h | h | h <;>
    simp [h, Arm.fOf, core.core_arch.arm_shared.neon.generated.vsha1cq_u32,
      core.core_arch.arm_shared.neon.generated.vsha1mq_u32,
      core.core_arch.arm_shared.neon.generated.vsha1pq_u32, vsha1cq_u32, vsha1mq_u32,
      vsha1pq_u32, SHA1C, SHA1M, SHA1P]

theorem fOf_part (t : Nat) : Arm.fOf t = Arm.fOf (20 * (t / 20)) := by
  unfold Arm.fOf
  rw [show 20 * (t / 20) / 20 = t / 20 by omega]

/-- The registers after group `g` of a block's rounds, with `m` holding the schedule words of the
groups still to run. -/
def Regs (H : Spec.HashValue) (M : Block32) (g : Nat) (abcd : BitVec 128) (e : Std.U32)
    (m : Array (BitVec 128) 4#usize) : Prop :=
  abcd = AB (Spec.rounds (4 * g) H M) ∧ w32 e = (Spec.rounds (4 * g) H M).e ∧
    ∀ i, i < 4 → g + i < 20 → m.val[i]! = Wq M (g + i)

theorem index4 (m : Array (BitVec 128) 4#usize) (i : Std.Usize) (h : i.val < 4) :
    Array.index_usize m i = ok (m.val[i.val]!) := by
  have hi : i.val < m.val.length := by rw [m.property]; exact h
  rw [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi,
    getElem!_pos m.val i.val hi]

theorem usize_val (a : Nat) {ha} : (UScalar.ofNat (ty := .Usize) a ha).val = a := rfl

theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem range_next (iter : core.ops.range.Range Std.Usize) :
    ∃ o iter1, core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter1) ∧
      iter1.end = iter.end ∧
      (if iter.start.val < iter.end.val then o = some iter.start ∧ iter1.start.val = iter.start.val + 1
        else o = none ∧ iter1.start = iter.start) := by
  obtain ⟨⟨o, iter1⟩, h, hp⟩ := ok_of_spec (core.iter.range.IteratorRange.next_UScalar_spec
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) iter)
  exact ⟨o, iter1, h, hp.2, hp.1⟩

theorem fOf_0 (g : Nat) (h : 4 * g / 20 = 0) : Arm.fOf (4 * g) = SHAchoose := by
  simp [Arm.fOf, h]
theorem fOf_2 (g : Nat) (h : 4 * g / 20 = 2) : Arm.fOf (4 * g) = SHAmajority := by
  simp [Arm.fOf, h]
theorem fOf_p (g : Nat) (h0 : 4 * g / 20 ≠ 0) (h2 : 4 * g / 20 ≠ 2) :
    Arm.fOf (4 * g) = SHAparity := by
  simp [Arm.fOf, h0, h2]

/-- `quarter`'s loop from group `5 p + j` of part `p` to the part's end. -/
theorem quarter_loop_spec (H : Spec.HashValue) (M : Block32) (p : Std.Usize) (hp : p.val < 4)
    (k : Std.U32) (hk : w32 k = Spec.K (20 * p.val)) (iter : core.ops.range.Range Std.Usize)
    (hs : iter.start.val ≤ 5) (he : iter.end.val = 5) (abcd : BitVec 128) (e : Std.U32)
    (m : Array (BitVec 128) 4#usize) (hr : Regs H M (5 * p.val + iter.start.val) abcd e m) :
    aarch64.quarter_loop p iter abcd e m k ⦃ r =>
      Regs H M (5 * p.val + 5) r.1 r.2.1 r.2.2 ⦄ := by
  unfold aarch64.quarter_loop
  apply loop.spec_decr_nat (fun (x : core.ops.range.Range Std.Usize × BitVec 128 × Std.U32 ×
      Array (BitVec 128) 4#usize) => 5 - x.1.start.val)
    (fun x => x.1.start.val ≤ 5 ∧ x.1.end = iter.end ∧
      Regs H M (5 * p.val + x.1.start.val) x.2.1 x.2.2.1 x.2.2.2)
  · rintro ⟨it, abcd, e, m⟩ ⟨hs, hend, hab, he', hm⟩
    simp only at hs hend hab he' hm ⊢
    unfold aarch64.quarter_loop.body
    step with core.iter.range.IteratorRange.next_UScalar_spec
      (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
      (by intro x; rfl) (by intro a b; rfl) it as ⟨o, it1, ho, he1⟩
    split
    · have hlt : ¬ it.start.val < it.end.val := by
        intro hlt; rw [if_pos hlt] at ho; exact absurd ho.1 (by simp)
      rw [WP.spec_ok]
      have : it.start.val = 5 := by rw [hend, he] at hlt; omega
      rw [this] at hab he' hm
      exact ⟨hab, he', hm⟩
    · rename_i group
      have hlt : it.start.val < it.end.val := by
        by_contra hlt; rw [if_neg hlt] at ho; exact absurd ho.1 (by simp)
      rw [if_pos hlt] at ho
      obtain ⟨hgrp, hs1⟩ := ho
      cases hgrp
      have hj : it.start.val < 5 := by rw [hend, he] at hlt; exact hlt
      generalize hg : 5 * p.val + it.start.val = g at hab he' hm
      have hg20 : g < 20 := by omega
      have hgp : 4 * g / 20 = p.val := by omega
      have m0 := hm 0 (by decide) (by omega)
      simp only [Nat.add_zero] at m0
      have hK : Spec.K (20 * p.val) = Spec.K (4 * g) := by
        rw [K_part (4 * g), hgp]
      have grp := Arm.group H M g hg20
      simp only [AB] at grp hab
      have he2 : e.bv = (Spec.rounds (4 * g) H M).e.toBitVec := by rw [← w32_bv, he']
      have hdup : ArmA64.vdupq_n_u32 k.bv = L (Spec.K (4 * g)) (Spec.K (4 * g)) (Spec.K (4 * g))
          (Spec.K (4 * g)) := by
        rw [← w32_bv, hk, hK, Arm.dup_L]
      subst hab
      simp only [index4 m 0#usize (by decide), index4 m 1#usize (by decide),
        index4 m 2#usize (by decide), index4 m 3#usize (by decide), bind_ok, usize_val,
        core.core_arch.arm_shared.neon.generated.vdupq_n_u32,
        core.core_arch.arm_shared.neon.generated.vaddq_u32, lane_0,
        core.core_arch.arm_shared.neon.generated.vsha1h_u32, hdup, m0,
        aarch64.GROUPS_PER_QUARTER, aarch64.SCHEDULED_GROUPS]
      have hA : L (Spec.rounds (4 * g + 4) H M).a (Spec.rounds (4 * g + 4) H M).b
          (Spec.rounds (4 * g + 4) H M).c (Spec.rounds (4 * g + 4) H M).d =
          AB (Spec.rounds (4 * (g + 1)) H M) := by
        rw [show 4 * (g + 1) = 4 * g + 4 by omega]; rfl
      have hE : w32 ⟨ArmA64.vsha1h_u32 (Spec.rounds (4 * g) H M).a.toBitVec⟩ =
          (Spec.rounds (4 * (g + 1)) H M).e := by
        apply UInt32.toBitVec_inj.mp
        rw [w32_bv, show 4 * (g + 1) = 4 * g + 4 by omega]
        exact grp.2
      split
      case' h_1 =>
        simp only [core.core_arch.arm_shared.neon.generated.vsha1cq_u32, vsha1cq_u32, SHA1C,
          bind_ok]
        rw [← fOf_0 g (by omega)]
      case' h_2 =>
        simp only [core.core_arch.arm_shared.neon.generated.vsha1mq_u32, vsha1mq_u32, SHA1M,
          bind_ok]
        rw [← fOf_2 g (by omega)]
      case' h_3 =>
        have hne : 4 * g / 20 ≠ 0 ∧ 4 * g / 20 ≠ 2 := by
          constructor <;> intro h <;> rename_i x h1 h2 h3 <;>
            first | exact h1 (by omega) | exact h2 (by omega) | exact h3 (by omega)
        simp only [core.core_arch.arm_shared.neon.generated.vsha1pq_u32, vsha1pq_u32, SHA1P,
          bind_ok]
        rw [← fOf_p g hne.1 hne.2]
      all_goals
        rw [he2, grp.1, hA]
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        have hi2g : i2.val = g := by omega
        have hstart : 5 * p.val + it1.start.val = g + 1 := by omega
        have m1 := hm 1 (by decide)
        have m2 := hm 2 (by decide)
        have m3 := hm 3 (by decide)
        split
        · rename_i hlt16
          have hg16 : g < 16 := by scalar_tac
          simp only [core.core_arch.arm_shared.neon.generated.vsha1su0q_u32,
            core.core_arch.arm_shared.neon.generated.vsha1su1q_u32, bind_ok, WP.spec_ok]
          refine ⟨by omega, by rw [he1, hend], ?_, by omega⟩
          rw [hstart]
          refine ⟨rfl, hE, ?_⟩
          intro i hi hgi
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
          · simpa [Array.make] using m1 (by omega)
          · simpa [Array.make, Nat.add_assoc] using m2 (by omega)
          · simpa [Array.make, Nat.add_assoc] using m3 (by omega)
          · simp only [Array.make, m1 (by omega), m2 (by omega), m3 (by omega)]
            rw [show g + 1 + 3 = g + 4 by omega, ← Arm.schedule M g]
            simp
        · rename_i hge16
          have hg16 : 16 ≤ g := by scalar_tac
          simp only [WP.spec_ok]
          refine ⟨by omega, by rw [he1, hend], ?_, by omega⟩
          rw [hstart]
          refine ⟨rfl, hE, ?_⟩
          intro i hi hgi
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
          · simpa [Array.make] using m1 (by omega)
          · simpa [Array.make, Nat.add_assoc] using m2 (by omega)
          · simpa [Array.make, Nat.add_assoc] using m3 (by omega)
          · omega
  · exact ⟨hs, rfl, hr⟩

/-- `quarter::<p>`: groups `5 p` to `5 p + 4` of a block's rounds. -/
theorem quarter_spec (H : Spec.HashValue) (M : Block32) (p : Std.Usize) (hp : p.val < 4)
    (k : Std.U32) (hk : w32 k = Spec.K (20 * p.val)) (abcd : BitVec 128) (e : Std.U32)
    (m : Array (BitVec 128) 4#usize) (hr : Regs H M (5 * p.val) abcd e m) :
    aarch64.quarter p abcd e m k ⦃ r => Regs H M (5 * p.val + 5) r.1.1 r.1.2 r.2 ⦄ := by
  unfold aarch64.quarter
  step with quarter_loop_spec H M p hp k hk { start := 0#usize, «end» := aarch64.GROUPS_PER_QUARTER }
    (by simp) (by simp [aarch64.GROUPS_PER_QUARTER]) abcd e m (by simpa using hr) as ⟨abcd1, e1, m1, hr'⟩
  simpa using hr'

theorem index_ok {α : Type} {n : Usize} [Inhabited α] (a : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize a i = ok (a.val[i.val]!) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  rw [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi,
    getElem!_pos a.val i.val hi]

/-- `as_chunks::<16>` of a block: its four quarters, in order. -/
theorem chunks_spec (block : Array Std.U8 64#usize) :
    sha1.core.slice.Slice.as_chunks 16#usize (Array.to_slice block) ⦃ q _r =>
      ∃ h : q.val.length = 4, ∀ i (hi : i < 4), ∀ k, k < 16 →
        (q.val[i]'(by omega)).val.getD k 0#u8 = block.val.getD (16 * i + k) 0#u8 ⦄ := by
  have hv : (Array.to_slice block).val = block.val := Array.val_to_slice block
  have hl : block.val.length = 64 := by simp
  unfold sha1.core.slice.Slice.as_chunks
  rw [if_neg (by decide), WP.spec_ok]
  refine ⟨by simp [Slice.from_val, hv, hl], ?_⟩
  intro i hi k hk
  simp only [Slice.from_val, List.getElem_map, List.getElem_finRange, sha1.chunkOf, Array.from_val, hv,
    List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp [hk, Nat.add_comm]

/-- The hash value `G` in the kernel's registers: `a` to `d` in `abcd`, `e` in `e`. -/
def KS (G : Spec.HashValue) (abcd : BitVec 128) (e : Std.U32) : Prop :=
  abcd = L G[0] G[1] G[2] G[3] ∧ w32 e = G[4]

theorem K_index (p : Std.Usize) (hp : p.val < 4) :
    Array.index_usize sha1.K p = ok (sha1.K.val[p.val]!) := index_ok sha1.K p hp

/-- The kernel's loop over the blocks from the iterator's position on. -/
theorem kernel_loop_spec (G0 : Spec.HashValue) (iter : core.slice.iter.Iter (Array Std.U8 64#usize))
    (hi : iter.i ≤ iter.slice.length) (abcd : BitVec 128) (e : Std.U32) (hk : KS G0 abcd e) :
    aarch64.kernel_loop iter e abcd ⦃ r =>
      KS ((blocksOf (iter.slice.val.drop iter.i)).foldl Spec.compress G0) r.2 r.1 ⦄ := by
  unfold aarch64.kernel_loop
  apply loop.spec_decr_nat
    (fun (x : core.slice.iter.Iter (Array Std.U8 64#usize) × Std.U32 × BitVec 128) =>
      x.1.slice.length - x.1.i)
    (fun x => x.1.slice = iter.slice ∧ x.1.i ≤ iter.slice.length ∧ ∃ G, KS G x.2.2 x.2.1 ∧
      (blocksOf (x.1.slice.val.drop x.1.i)).foldl Spec.compress G =
        (blocksOf (iter.slice.val.drop iter.i)).foldl Spec.compress G0)
  · rintro ⟨it, e, abcd⟩ ⟨hs, hi, G, ⟨hab, he⟩, h⟩
    simp only at hs hi hab he h ⊢
    unfold aarch64.kernel_loop.body core.slice.iter.IteratorSliceIter.next
    split
    · rename_i hlt
      have hlt' : it.i < it.slice.val.length := by rw [Slice.len_val] at hlt; exact hlt
      simp only [bind_ok]
      generalize hb : it.slice.val[it.i] = block
      generalize hM : blockOf block.val = M
      simp only [lift_eq, bind_ok]
      step with chunks_spec block as ⟨q, r, hql, hq⟩
      have hl : block.val.length = 64 := by simp
      have qw : ∀ (i : Std.Usize) (hi : i.val < 4),
          Slice.index_usize q i = ok (q.val[i.val]'(by omega)) := by
        intro i hi
        rw [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      rw [qw 0#usize (by decide), bind_ok,
        quarter_words block.val hl 0 (by decide) _ (by simpa using hq 0 (by decide)), bind_ok,
        qw 1#usize (by decide), bind_ok,
        quarter_words block.val hl 1 (by decide) _ (by simpa using hq 1 (by decide)), bind_ok,
        qw 2#usize (by decide), bind_ok,
        quarter_words block.val hl 2 (by decide) _ (by simpa using hq 2 (by decide)), bind_ok,
        qw 3#usize (by decide), bind_ok,
        quarter_words block.val hl 3 (by decide) _ (by simpa using hq 3 (by decide)), bind_ok]
      rw [K_index 0#usize (by decide), bind_ok, K_index 1#usize (by decide), bind_ok,
        K_index 2#usize (by decide), bind_ok, K_index 3#usize (by decide), bind_ok]
      rw [hM]
      have r0 : Regs G M (5 * (0#usize).val) abcd e
          (Array.make 4#usize [Wq M 0, Wq M 1, Wq M 2, Wq M 3]) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hab]; rfl
        · rw [he]; rfl
        · intro i hi _
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [Array.make]
      step with quarter_spec G M 0#usize (by decide) (sha1.K.val[(0#usize).val]!)
        (K_arr (0#usize).val (by decide))
        _ _ _ r0 as ⟨abcd1, e1, m1, h1⟩
      step with quarter_spec G M 1#usize (by decide) (sha1.K.val[(1#usize).val]!)
        (K_arr (1#usize).val (by decide))
        _ _ _ (by simpa using h1) as ⟨abcd2, e2, m2, h2⟩
      step with quarter_spec G M 2#usize (by decide) (sha1.K.val[(2#usize).val]!)
        (K_arr (2#usize).val (by decide))
        _ _ _ (by simpa using h2) as ⟨abcd3, e3, m3, h3⟩
      step with quarter_spec G M 3#usize (by decide) (sha1.K.val[(3#usize).val]!)
        (K_arr (3#usize).val (by decide))
        _ _ _ (by simpa using h3) as ⟨abcd4, e4, m4, h4⟩
      obtain ⟨ha4, he4, -⟩ := h4
      rw [show 4 * (5 * 3 + 5) = 80 from rfl] at ha4 he4
      simp only [core.core_arch.arm_shared.neon.generated.vaddq_u32, bind_ok, WP.spec_ok]
      have hlen : it.slice.length = it.slice.val.length := rfl
      refine ⟨hs, ?_, ⟨Spec.compress G M, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · first | omega | (rw [← hs]; omega)
      · rw [ha4, hab]
        simp only [AB, Arm.vadd_L]
        rfl
      · rw [w32_wrapping_add, he4, he]
        rfl
      · rw [← h, List.drop_eq_getElem_cons hlt']
        simp only [blocksOf, List.map_cons, List.foldl_cons, hb, hM]
      · omega
    · rename_i hge
      have hge' : it.slice.val.length ≤ it.i := by
        have : it.slice.length = it.slice.val.length := rfl
        rw [Slice.len_val] at hge; omega
      simp only [bind_ok]
      rw [← h, List.drop_eq_nil_of_le hge']
      simp [KS, hab, he, blocksOf]
  · exact ⟨rfl, hi, G0, hk, rfl⟩

end Sha1.Kernel

namespace Sha1

open Kernel

/-- `aarch64::kernel`: section 6.1.2 over every block, in order, with the FEAT_SHA1
instructions. -/
theorem kernel_spec (state : Array Std.U32 5#usize) (blocks : Slice (Array Std.U8 64#usize)) :
    sha1.aarch64.kernel state blocks ⦃ r =>
      hv r = (blocksOf blocks.val).foldl Spec.compress (hv state) ⦄ := by
  unfold sha1.aarch64.kernel
  rw [index_ok state 0#usize (by decide), bind_ok, index_ok state 1#usize (by decide), bind_ok,
    index_ok state 2#usize (by decide), bind_ok, index_ok state 3#usize (by decide), bind_ok,
    index_ok state 4#usize (by decide), bind_ok]
  step with words_spec as ⟨abcd, habcd⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  step with kernel_loop_spec (hv state) ⟨blocks, 0⟩ (by simp) abcd (state.val[(4#usize).val]!) (by
      refine ⟨?_, ?_⟩
      · rw [habcd]
        simp only [hv_get state 0 (by decide), hv_get state 1 (by decide),
          hv_get state 2 (by decide), hv_get state 3 (by decide)]
      · rw [hv_get state 4 (by decide)]; rfl) as ⟨e1, abcd1, h1⟩
  obtain ⟨ha1, he1⟩ := h1
  simp only [List.drop_zero] at ha1 he1
  subst ha1
  simp only [lane_0, lane_1, lane_2, lane_3, bind_ok, WP.spec_ok]
  apply Vector.ext; intro j hj
  rw [hv_get _ j hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simpa [Array.make] using he1

/-- `aarch64::compress` on a CPU with `FEAT_SHA1`: section 6.1.2 over every block, in order. -/
theorem aarch64_compress_spec (h : sha1.cpuHasSha1 = true) (state : Array Std.U32 5#usize)
    (blocks : Slice (Array Std.U8 64#usize)) :
    sha1.aarch64.compress state blocks ⦃ r =>
      hv r = (blocksOf blocks.val).foldl Spec.compress (hv state) ⦄ := by
  unfold sha1.aarch64.compress
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i hz
    rw [WP.spec_ok]
    have : blocks.val = [] := by
      have : blocks.val.length = 0 := by simpa [Slice.length] using hz
      exact List.eq_nil_of_length_eq_zero this
    simp [this, blocksOf]
  · simp only [sha1.aarch64.available, h, massert, ite_true, bind_ok]
    exact kernel_spec state blocks

/-- The kernel computes what the specification does: `aarch64::compress`, which runs it, is
section 6.1.2 over its blocks on every CPU with `FEAT_SHA1`, the only CPUs that reach it. -/
def KernelOk : Prop :=
  sha1.cpuHasSha1 = true → ∀ (state : Array Std.U32 5#usize) (blocks : Slice (Array Std.U8 64#usize)),
    sha1.aarch64.compress state blocks ⦃ r =>
      hv r = (blocksOf blocks.val).foldl Spec.compress (hv state) ⦄

theorem kernel_ok : KernelOk := fun h => aarch64_compress_spec h

/-- `compress`: section 6.1.2 over every block, in order, by the kernel or the portable code. -/
theorem compress_spec (state : Array Std.U32 5#usize) (blocks : Slice (Array Std.U8 64#usize))
    (kernel : Bool) :
    sha1.compress state blocks kernel ⦃ r =>
      hv r = (blocksOf blocks.val).foldl Spec.compress (hv state) ⦄ := by
  cases kernel
  · exact compress_portable_spec state blocks
  · unfold sha1.compress
    simp only [ite_true, sha1.aarch64.available, bind_ok]
    split
    · rename_i hc
      exact aarch64_compress_spec hc state blocks
    · step as ⟨iter, hiter, hi0⟩
      apply WP.spec_mono (blocks_spec state iter (by simp [hi0]))
      intro r hr
      simpa [hiter, hi0] using hr

end Sha1
