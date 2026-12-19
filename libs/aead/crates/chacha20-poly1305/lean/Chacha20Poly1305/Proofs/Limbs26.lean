import Chacha20Poly1305.Proofs.Poly1305

/-!
# Poly1305 in five 26-bit limbs

`Limbs26` (`src/poly1305/limbs26.rs`) is the accumulator targets without a 128-bit product use.
`new` sets up the clamped `r`, `s` and a zero accumulator (`new_spec`). `block` returns a number
congruent to section 2.5.1's `(acc + n) · r` modulo `p` and keeps every limb within 26 bits but
the second, which it keeps below `2^26 + 64` (`block_spec`), so no 32-bit or 64-bit operation
wraps on any later call. `tag` returns `(a + s) mod 2^128` in little-endian order (`tag_spec`).
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305

namespace Chacha20Poly1305.Limbs26
open Chacha20Poly1305.Limbs64 (P leNum leNat leNat_append leNat_lt)
open Chacha20Poly1305.Poly1305 (keyVec bytesOf leBytes_slice)

/-! ## Little-endian words -/

theorem leNat_drop (l : List Byte) (n : Nat) : leNat (l.drop n) = leNat l / 256 ^ n := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp [leNat]
    | cons x l =>
      have hx : x.toNat < 256 := x.isLt
      rw [List.drop_succ_cons, ih, pow_succ', ← Nat.div_div_eq_div_mul, leNat,
        show (x.toNat + 256 * leNat l) / 256 = leNat l by omega]

theorem leNat_take (l : List Byte) (n : Nat) : leNat (l.take n) = leNat l % 256 ^ n := by
  induction n generalizing l with
  | zero => simp [leNat, Nat.mod_one]
  | succ n ih =>
    cases l with
    | nil => simp [leNat]
    | cons x l =>
      have hx : x.toNat < 256 := x.isLt
      rw [List.take_succ_cons, leNat, ih, leNat, pow_succ', Nat.mod_mul,
        show (x.toNat + 256 * leNat l) % 256 = x.toNat by omega,
        show (x.toNat + 256 * leNat l) / 256 = leNat l by omega]

/-- The octets from `i` to `j` as a number. -/
theorem leNum_slice (l : List Std.U8) (i j : Nat) :
    leNum (l.slice i j) = leNum l / 256 ^ i % 256 ^ (j - i) := by
  simp only [leNum, List.slice, List.map_take, List.map_drop, leNat_take, leNat_drop]

theorem leNum_lt (l : List Std.U8) : leNum l < 256 ^ l.length := by
  have := leNat_lt (l.map U8.bv)
  rw [List.length_map, Nat.pow_mul] at this
  exact this

theorem u32_from_le_bytes_val (a : Array Std.U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = leNum a.val := by
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast]
  exact Limbs64.fromLEBytes_toNat _

@[step] theorem le32_spec (bytes : Slice Std.U8) (at_ : Std.Usize)
    (h : at_.val + 4 ≤ bytes.length) :
    poly1305.limbs26.le32 bytes at_
      ⦃ w => w.val = leNum bytes.val / 256 ^ at_.val % 2 ^ 32 ⦄ := by
  unfold poly1305.limbs26.le32
  step*
  have hl : s2.val.length = 4 := by rw [s2_post, s1_post]; simp [List.slice]; scalar_tac
  rw [to_slice_mut_back_post, u32_from_le_bytes_val, Array.from_slice_val _ _ hl, s2_post, s1_post,
    i_post, leNum_slice, show at_.val + 4 - at_.val = 4 by omega]
  rfl

@[step] theorem mask26_spec : poly1305.limbs26.MASK26 ⦃ m => m.val = 2 ^ 26 - 1 ⦄ := by
  unfold poly1305.limbs26.MASK26
  step*

@[step] theorem low32_spec (x : Std.U64) :
    poly1305.limbs26.low32 x ⦃ r => r.val = x.val % 2 ^ 32 ⦄ := by
  unfold poly1305.limbs26.low32
  simp [WP.spec_ok, UScalar.cast_val_eq]

theorem u32_lt (x : Std.U32) : x.val < 2 ^ 32 := x.hBounds

@[step] theorem lift_from_u64_u32 (a : Std.U32) :
    lift (core.convert.num.FromU64U32.from a) ⦃ r => r.val = a.val ⦄ := by
  simp only [lift, core.convert.num.FromU64U32.from, WP.spec_ok, UScalar.val,
    BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.bv.isLt (by decide))

@[step] theorem narrow_spec (a b : Std.U32) :
    poly1305.limbs26.narrow a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold poly1305.limbs26.narrow
  have : a.val * b.val < 2 ^ 64 := by
    calc a.val * b.val < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (u32_lt a) (u32_lt b)
      _ = 2 ^ 64 := by norm_num
  step*

/-! ## The arithmetic of one block -/

/-- Five limbs as a number. -/
def num (a0 a1 a2 a3 a4 : Nat) : Nat :=
  a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4

/-- The product with each part at or past `2^130` folded back by 5 is `h · r` modulo `p`. -/
theorem product (h0 h1 h2 h3 h4 r0 r1 r2 r3 r4 : Nat) :
    num h0 h1 h2 h3 h4 * num r0 r1 r2 r3 r4 =
      num (h0 * r0 + h1 * (r4 * 5) + h2 * (r3 * 5) + h3 * (r2 * 5) + h4 * (r1 * 5))
        (h0 * r1 + h1 * r0 + h2 * (r4 * 5) + h3 * (r3 * 5) + h4 * (r2 * 5))
        (h0 * r2 + h1 * r1 + h2 * r0 + h3 * (r4 * 5) + h4 * (r3 * 5))
        (h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * (r4 * 5))
        (h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0) +
      P * ((h1 * r4 + h2 * r3 + h3 * r2 + h4 * r1) + 2 ^ 26 * (h2 * r4 + h3 * r3 + h4 * r2) +
        2 ^ 52 * (h3 * r4 + h4 * r3) + 2 ^ 78 * (h4 * r4)) := by
  have hP : P = 1361129467683753853853498429727072845819 := by unfold P; norm_num
  rw [hP]; unfold num; ring

/-- The carries `block` runs over the five sums. -/
theorem carries (d0 d1 d2 d3 d4 e1 e2 e3 e4 f0 : Nat) (h1 : e1 = d1 + d0 / 2 ^ 26)
    (h2 : e2 = d2 + e1 / 2 ^ 26) (h3 : e3 = d3 + e2 / 2 ^ 26) (h4 : e4 = d4 + e3 / 2 ^ 26)
    (h5 : f0 = d0 % 2 ^ 26 + e4 / 2 ^ 26 * 5) :
    num d0 d1 d2 d3 d4 = num (f0 % 2 ^ 26) (e1 % 2 ^ 26 + f0 / 2 ^ 26) (e2 % 2 ^ 26)
      (e3 % 2 ^ 26) (e4 % 2 ^ 26) + P * (e4 / 2 ^ 26) := by
  unfold num P; omega

/-- A number's 26-bit limbs. -/
theorem split26 (n : Nat) :
    n = num (n % 2 ^ 26) (n / 2 ^ 26 % 2 ^ 26) (n / 2 ^ 52 % 2 ^ 26) (n / 2 ^ 78 % 2 ^ 26)
      (n / 2 ^ 104) := by
  unfold num; omega

/-! ## The state -/

/-- The accumulator. -/
def hval (a : Array Std.U32 5#usize) : Nat :=
  num a.val[0]!.val a.val[1]!.val a.val[2]!.val a.val[3]!.val a.val[4]!.val

/-- The clamped `r`. -/
def rval (st : poly1305.limbs26.Limbs26) : Nat := hval st.r

/-- The key's `s`. -/
def sval (st : poly1305.limbs26.Limbs26) : Nat :=
  st.s.val[0]!.val + 2 ^ 32 * st.s.val[1]!.val + 2 ^ 64 * st.s.val[2]!.val +
    2 ^ 96 * st.s.val[3]!.val

/-- The accumulator's limbs after `new` and every `block`. -/
structure Small (a : Array Std.U32 5#usize) : Prop where
  h0 : a.val[0]!.val < 2 ^ 26
  h1 : a.val[1]!.val < 2 ^ 26 + 64
  h2 : a.val[2]!.val < 2 ^ 26
  h3 : a.val[3]!.val < 2 ^ 26
  h4 : a.val[4]!.val < 2 ^ 26

/-- What `new` sets up and every `block` keeps. -/
structure Inv (st : poly1305.limbs26.Limbs26) : Prop where
  r0 : st.r.val[0]!.val < 2 ^ 26
  r1 : st.r.val[1]!.val < 2 ^ 26
  r2 : st.r.val[2]!.val < 2 ^ 26
  r3 : st.r.val[3]!.val < 2 ^ 26
  r4 : st.r.val[4]!.val < 2 ^ 26
  h : Small st.h

theorem and_mask (x : Nat) : x &&& (2 ^ 26 - 1) = x % 2 ^ 26 := Nat.and_two_pow_sub_one_eq_mod _ _

theorem mul_le {a b A B : Nat} (ha : a < A) (hb : b < B) : a * b ≤ A * B :=
  Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)

@[step] theorem lift_from_u32_bool (b : Bool) :
    lift (core.convert.num.FromU32Bool.from b) ⦃ r => r.val = if b then 1 else 0 ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromU32Bool.from, WP.spec_ok]

/-- A product of a summed limb and a multiplier below `B`, with the bound its sum needs. -/
theorem narrow_le (a b : Std.U32) (B : Nat) (ha : a.val < 2 ^ 27 + 64) (hb : b.val < B) :
    poly1305.limbs26.narrow a b
      ⦃ r => r.val = a.val * b.val ∧ r.val ≤ (2 ^ 27 + 64) * B ⦄ := by
  step as ⟨r, hr⟩
  exact ⟨hr, by rw [hr]; exact mul_le ha hb⟩

theorem or_add (x y k : Nat) (h : x < 2 ^ k) : (x ||| y <<< k) = x + 2 ^ k * y := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]; ring

theorem limb_low (x : Std.U64) (y m : Std.U32) (z : Std.U32) (hy : y.val = x.val % 2 ^ 32)
    (hm : m.val = 2 ^ 26 - 1) (hz : z.val = (y &&& m).val) : z.val = x.val % 2 ^ 26 := by
  rw [hz, UScalar.val_and, hm, and_mask, hy]; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- `block(data, at, full)` from a state that meets `Inv`: it returns normally, keeps `r` and
`s`, meets `Inv` again, and its accumulator is `(h + n + full · 2^128) · r` modulo `p`, `n` the 16
octets from `at`. -/
theorem block_spec (st : poly1305.limbs26.Limbs26) (inv : Inv st) (data : Slice Std.U8)
    (at_ : Std.Usize) (full : Bool) (hat : at_.val + 16 ≤ data.length) :
    poly1305.limbs26.Limbs26.block st data at_ full ⦃ st' =>
      Inv st' ∧ st'.r = st.r ∧ st'.s = st.s ∧
      hval st'.h % P =
        (hval st.h + leNum (data.val.slice at_.val (at_.val + 16)) + (if full then 2 ^ 128 else 0))
          * rval st % P ⦄ := by
  unfold poly1305.limbs26.Limbs26.block
  have hB : poly1305.BLOCK_BYTES = 16#usize := by simp [poly1305.BLOCK_BYTES]
  simp only [hB]
  have hrl : st.r.val.length = 5 := by simp
  have hhl : st.h.val.length = 5 := by simp
  obtain ⟨br0, br1, br2, br3, br4, ⟨bh0, bh1, bh2, bh3, bh4⟩⟩ := inv
  step as ⟨i, hi⟩
  step as ⟨blk, hblk, hblk1⟩
  have hblkl : blk.length = 16 := by scalar_tac
  step as ⟨r0, hr0⟩
  rw [getElem!_pos st.r.val 0 (by omega), ← hr0] at br0
  step as ⟨r1, hr1⟩
  rw [getElem!_pos st.r.val 1 (by omega), ← hr1] at br1
  step as ⟨r2, hr2⟩
  rw [getElem!_pos st.r.val 2 (by omega), ← hr2] at br2
  step as ⟨r3, hr3⟩
  rw [getElem!_pos st.r.val 3 (by omega), ← hr3] at br3
  step as ⟨r4, hr4⟩
  rw [getElem!_pos st.r.val 4 (by omega), ← hr4] at br4
  step as ⟨s1, hs1⟩
  have bs1 : s1.val < 5 * 2 ^ 26 := by rw [hs1]; omega
  step as ⟨s2, hs2⟩
  have bs2 : s2.val < 5 * 2 ^ 26 := by rw [hs2]; omega
  step as ⟨s3, hs3⟩
  have bs3 : s3.val < 5 * 2 ^ 26 := by rw [hs3]; omega
  step as ⟨s4, hs4⟩
  have bs4 : s4.val < 5 * 2 ^ 26 := by rw [hs4]; omega
  step as ⟨i1, hi1⟩
  have hi1le : i1.val ≤ 1 := by rw [hi1]; cases full <;> simp
  step as ⟨hibit, hhib⟩
  -- The message block's limbs.
  obtain ⟨n, hn⟩ : ∃ n, n = leNum blk.val := ⟨_, rfl⟩
  have hnlt : n < 2 ^ 128 := by
    have := leNum_lt blk.val
    rw [show blk.val.length = 16 from hblkl] at this
    rw [hn]; exact this
  step as ⟨a0, ha0⟩
  rw [getElem!_pos st.h.val 0 (by omega), ← ha0] at bh0
  step as ⟨w0, hw0⟩
  step as ⟨mask, hmask⟩
  step as ⟨m0, hm0, _⟩
  have em0 : m0.val = n / 2 ^ 0 % 2 ^ 26 := by
    rw [hm0, UScalar.val_and, hmask, and_mask, hw0, ← hn]
    norm_num
  step as ⟨h0, hh0⟩
  have bb0 : h0.val < 2 ^ 27 + 64 := by rw [hh0, em0]; omega
  step as ⟨a1, ha1⟩
  rw [getElem!_pos st.h.val 1 (by omega), ← ha1] at bh1
  step as ⟨w1, hw1⟩
  step as ⟨x1, hx1, _⟩
  step as ⟨m1, hm1, _⟩
  have em1 : m1.val = n / 2 ^ 26 % 2 ^ 26 := by
    rw [hm1, UScalar.val_and, hmask, and_mask, hx1, Nat.shiftRight_eq_div_pow, hw1, ← hn]
    norm_num; omega
  step as ⟨h1, hh1⟩
  have bb1 : h1.val < 2 ^ 27 + 64 := by rw [hh1, em1]; omega
  step as ⟨a2, ha2⟩
  rw [getElem!_pos st.h.val 2 (by omega), ← ha2] at bh2
  step as ⟨w2, hw2⟩
  step as ⟨x2, hx2, _⟩
  step as ⟨m2, hm2, _⟩
  have em2 : m2.val = n / 2 ^ 52 % 2 ^ 26 := by
    rw [hm2, UScalar.val_and, hmask, and_mask, hx2, Nat.shiftRight_eq_div_pow, hw2, ← hn]
    norm_num; omega
  step as ⟨h2, hh2⟩
  have bb2 : h2.val < 2 ^ 27 + 64 := by rw [hh2, em2]; omega
  step as ⟨a3, ha3⟩
  rw [getElem!_pos st.h.val 3 (by omega), ← ha3] at bh3
  step as ⟨w3, hw3⟩
  step as ⟨x3, hx3, _⟩
  step as ⟨m3, hm3, _⟩
  have em3 : m3.val = n / 2 ^ 78 % 2 ^ 26 := by
    rw [hm3, UScalar.val_and, hmask, and_mask, hx3, Nat.shiftRight_eq_div_pow, hw3, ← hn]
    norm_num; omega
  step as ⟨h3, hh3⟩
  have bb3 : h3.val < 2 ^ 27 + 64 := by rw [hh3, em3]; omega
  step as ⟨a4, ha4⟩
  rw [getElem!_pos st.h.val 4 (by omega), ← ha4] at bh4
  step as ⟨w4, hw4⟩
  step as ⟨x4, hx4, _⟩
  step as ⟨m4, hm4, _⟩
  have em4 : m4.val = n / 2 ^ 104 + 2 ^ 24 * i1.val := by
    have hx : x4.val = n / 2 ^ 104 := by
      rw [hx4, Nat.shiftRight_eq_div_pow, hw4, ← hn]; norm_num; omega
    have hh : hibit.val = i1.val <<< 24 := by
      rw [hhib, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]; omega
    rw [hm4, UScalar.val_or, hh, or_add _ _ _ (by omega), hx]
  step as ⟨h4, hh4⟩
  have bb4 : h4.val < 2 ^ 27 + 64 := by rw [hh4, em4]; omega
  -- The five sums of products.
  step with narrow_le h0 r0 (2 ^ 26) bb0 br0 as ⟨p00, hp00, bp00⟩
  step with narrow_le h1 s4 (5 * 2 ^ 26) bb1 bs4 as ⟨p01, hp01, bp01⟩
  step as ⟨q01, hq01⟩
  step with narrow_le h2 s3 (5 * 2 ^ 26) bb2 bs3 as ⟨p02, hp02, bp02⟩
  step as ⟨q02, hq02⟩
  step with narrow_le h3 s2 (5 * 2 ^ 26) bb3 bs2 as ⟨p03, hp03, bp03⟩
  step as ⟨q03, hq03⟩
  step with narrow_le h4 s1 (5 * 2 ^ 26) bb4 bs1 as ⟨p04, hp04, bp04⟩
  step as ⟨d0, hd0⟩
  have ed0 : d0.val = h0.val * r0.val + h1.val * s4.val + h2.val * s3.val + h3.val * s2.val + h4.val * s1.val := by
    rw [hd0, hq03, hq02, hq01, hp00, hp01, hp02, hp03, hp04]
  step with narrow_le h0 r1 (2 ^ 26) bb0 br1 as ⟨p10, hp10, bp10⟩
  step with narrow_le h1 r0 (2 ^ 26) bb1 br0 as ⟨p11, hp11, bp11⟩
  step as ⟨q11, hq11⟩
  step with narrow_le h2 s4 (5 * 2 ^ 26) bb2 bs4 as ⟨p12, hp12, bp12⟩
  step as ⟨q12, hq12⟩
  step with narrow_le h3 s3 (5 * 2 ^ 26) bb3 bs3 as ⟨p13, hp13, bp13⟩
  step as ⟨q13, hq13⟩
  step with narrow_le h4 s2 (5 * 2 ^ 26) bb4 bs2 as ⟨p14, hp14, bp14⟩
  step as ⟨d1, hd1⟩
  have ed1 : d1.val = h0.val * r1.val + h1.val * r0.val + h2.val * s4.val + h3.val * s3.val + h4.val * s2.val := by
    rw [hd1, hq13, hq12, hq11, hp10, hp11, hp12, hp13, hp14]
  step with narrow_le h0 r2 (2 ^ 26) bb0 br2 as ⟨p20, hp20, bp20⟩
  step with narrow_le h1 r1 (2 ^ 26) bb1 br1 as ⟨p21, hp21, bp21⟩
  step as ⟨q21, hq21⟩
  step with narrow_le h2 r0 (2 ^ 26) bb2 br0 as ⟨p22, hp22, bp22⟩
  step as ⟨q22, hq22⟩
  step with narrow_le h3 s4 (5 * 2 ^ 26) bb3 bs4 as ⟨p23, hp23, bp23⟩
  step as ⟨q23, hq23⟩
  step with narrow_le h4 s3 (5 * 2 ^ 26) bb4 bs3 as ⟨p24, hp24, bp24⟩
  step as ⟨d2, hd2⟩
  have ed2 : d2.val = h0.val * r2.val + h1.val * r1.val + h2.val * r0.val + h3.val * s4.val + h4.val * s3.val := by
    rw [hd2, hq23, hq22, hq21, hp20, hp21, hp22, hp23, hp24]
  step with narrow_le h0 r3 (2 ^ 26) bb0 br3 as ⟨p30, hp30, bp30⟩
  step with narrow_le h1 r2 (2 ^ 26) bb1 br2 as ⟨p31, hp31, bp31⟩
  step as ⟨q31, hq31⟩
  step with narrow_le h2 r1 (2 ^ 26) bb2 br1 as ⟨p32, hp32, bp32⟩
  step as ⟨q32, hq32⟩
  step with narrow_le h3 r0 (2 ^ 26) bb3 br0 as ⟨p33, hp33, bp33⟩
  step as ⟨q33, hq33⟩
  step with narrow_le h4 s4 (5 * 2 ^ 26) bb4 bs4 as ⟨p34, hp34, bp34⟩
  step as ⟨d3, hd3⟩
  have ed3 : d3.val = h0.val * r3.val + h1.val * r2.val + h2.val * r1.val + h3.val * r0.val + h4.val * s4.val := by
    rw [hd3, hq33, hq32, hq31, hp30, hp31, hp32, hp33, hp34]
  step with narrow_le h0 r4 (2 ^ 26) bb0 br4 as ⟨p40, hp40, bp40⟩
  step with narrow_le h1 r3 (2 ^ 26) bb1 br3 as ⟨p41, hp41, bp41⟩
  step as ⟨q41, hq41⟩
  step with narrow_le h2 r2 (2 ^ 26) bb2 br2 as ⟨p42, hp42, bp42⟩
  step as ⟨q42, hq42⟩
  step with narrow_le h3 r1 (2 ^ 26) bb3 br1 as ⟨p43, hp43, bp43⟩
  step as ⟨q43, hq43⟩
  step with narrow_le h4 r0 (2 ^ 26) bb4 br0 as ⟨p44, hp44, bp44⟩
  step as ⟨d4, hd4⟩
  have ed4 : d4.val = h0.val * r4.val + h1.val * r3.val + h2.val * r2.val + h3.val * r1.val + h4.val * r0.val := by
    rw [hd4, hq43, hq42, hq41, hp40, hp41, hp42, hp43, hp44]
  -- The carries.
  step as ⟨l0, hl0⟩
  step as ⟨g0, hg0, _⟩
  step as ⟨c0, hc0, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc0
  step as ⟨e1, he1⟩
  step as ⟨l1, hl1⟩
  step as ⟨g1, hg1, _⟩
  step as ⟨c1, hc1, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc1
  step as ⟨e2, he2⟩
  step as ⟨l2, hl2⟩
  step as ⟨g2, hg2, _⟩
  step as ⟨c2, hc2, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc2
  step as ⟨e3, he3⟩
  step as ⟨l3, hl3⟩
  step as ⟨g3, hg3, _⟩
  step as ⟨c3, hc3, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc3
  step as ⟨e4, he4⟩
  step as ⟨l4, hl4⟩
  step as ⟨g4, hg4, _⟩
  step as ⟨c4, hc4, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc4
  step as ⟨c5, hc5⟩
  have ec5 : c5.val = e4.val / 2 ^ 26 := by rw [hc5, hc4]; omega
  step as ⟨t, ht⟩
  have eg0 := limb_low d0 l0 mask g0 hl0 hmask hg0
  have eg1 := limb_low e1 l1 mask g1 hl1 hmask hg1
  have eg2 := limb_low e2 l2 mask g2 hl2 hmask hg2
  have eg3 := limb_low e3 l3 mask g3 hl3 hmask hg3
  have eg4 := limb_low e4 l4 mask g4 hl4 hmask hg4
  step as ⟨f0, hf0⟩
  step as ⟨c6, hc6, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc6
  step as ⟨f1, hf1⟩
  step as ⟨o0, ho0, _⟩
  have eo0 : o0.val = f0.val % 2 ^ 26 := by rw [ho0, UScalar.val_and, hmask, and_mask]
  -- The result.
  have hv : ∀ (a b c d e : Std.U32) h, hval (Array.make 5#usize [a, b, c, d, e] h) =
      num a.val b.val c.val d.val e.val := by intros; simp [hval, Array.make]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · rw [getElem!_pos st.r.val 0 (by omega), ← hr0]; exact br0
  · rw [getElem!_pos st.r.val 1 (by omega), ← hr1]; exact br1
  · rw [getElem!_pos st.r.val 2 (by omega), ← hr2]; exact br2
  · rw [getElem!_pos st.r.val 3 (by omega), ← hr3]; exact br3
  · rw [getElem!_pos st.r.val 4 (by omega), ← hr4]; exact br4
  · simp [Array.make]; omega
  · have : f0.val < 2 ^ 32 := u32_lt f0
    simp [Array.make]; omega
  · simp [Array.make]; omega
  · simp [Array.make]; omega
  · simp [Array.make]; omega
  have hcar := carries d0.val d1.val d2.val d3.val d4.val e1.val e2.val e3.val e4.val f0.val
    (by rw [he1, hc0]) (by rw [he2, hc1]) (by rw [he3, hc2]) (by rw [he4, hc3])
    (by rw [hf0, eg0, ht, ec5])
  have hprod := product h0.val h1.val h2.val h3.val h4.val r0.val r1.val r2.val r3.val r4.val
  rw [← hs1, ← hs2, ← hs3, ← hs4, ← ed0, ← ed1, ← ed2, ← ed3, ← ed4, hcar] at hprod
  have hr : rval st = num r0.val r1.val r2.val r3.val r4.val := by
    unfold rval hval
    rw [getElem!_pos st.r.val 0 (by omega), getElem!_pos st.r.val 1 (by omega),
      getElem!_pos st.r.val 2 (by omega), getElem!_pos st.r.val 3 (by omega),
      getElem!_pos st.r.val 4 (by omega), ← hr0, ← hr1, ← hr2, ← hr3, ← hr4]
  have hh : hval st.h = num a0.val a1.val a2.val a3.val a4.val := by
    unfold hval
    rw [getElem!_pos st.h.val 0 (by omega), getElem!_pos st.h.val 1 (by omega),
      getElem!_pos st.h.val 2 (by omega), getElem!_pos st.h.val 3 (by omega),
      getElem!_pos st.h.val 4 (by omega), ← ha0, ← ha1, ← ha2, ← ha3, ← ha4]
  have hmsg : leNum (data.val.slice at_.val (at_.val + 16)) = n := by rw [hn, hblk, hi]
  have hsum : num a0.val a1.val a2.val a3.val a4.val + n + (if full then 2 ^ 128 else 0) =
      num h0.val h1.val h2.val h3.val h4.val := by
    rw [hh0, hh1, hh2, hh3, hh4, em0, em1, em2, em3, em4, hi1]
    unfold num
    cases full <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [hv, hh, hmsg, hsum, hr, hprod, eo0, hf1, eg1, hc6, eg2, eg3, eg4, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left]

end Chacha20Poly1305.Limbs26
