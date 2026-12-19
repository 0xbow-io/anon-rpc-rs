/-
`src/mlkem/poly.rs`'s scalar arithmetic and constant tables on the extracted code: the Montgomery
reduction and multiplication, the Barrett reduction, the map to `[0, q)`, `bitrev7`, and the twiddle
tables `ZETAS` and `INV_ZETAS` with the inverse NTT's constants.

Each scalar spec states the input range the Rust documents, the output range callers rely on, and
the residue the result stands for (`coeff`, `zq`), since callers reason in ℤ_q. The Montgomery
results keep the integer divisibility form too, which bounds proofs that chain reductions use.

`barrett_reduce` holds for every `i16`: for `|a| ≥ 31626` the quotient estimate is `±10` and
`t * Q = ±33290` leaves `i16`, which the Rust's wrapping multiplication and subtraction absorb,
since the true difference `a - t q` lies in `[-(q - 1) / 2, (q - 1) / 2]`.

The tables are proven by loop invariants against closed forms (`zetaInt`), so nothing is evaluated
in the kernel.
-/
import MlKemCrate.Proofs.Common

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate

theorem zq_eq_iff (x y : Int) : zq x = zq y ↔ (x - y) % 3329 = 0 := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [zq] at this
    omega
  · intro h
    apply Fin.ext
    simp only [zq]
    omega

theorem zq_mul (x y : Int) : zq (x * y) = zq x * zq y := by
  apply Fin.ext
  simp only [zq, Fin.val_mul, q]
  have h1 := Int.emod_nonneg x (by decide : (3329 : Int) ≠ 0)
  have h2 := Int.emod_nonneg y (by decide : (3329 : Int) ≠ 0)
  have : ((x * y) % 3329) = ((x % 3329) * (y % 3329)) % 3329 := Int.mul_emod _ _ _
  rw [this]
  have hmul : ((x % 3329).toNat * (y % 3329).toNat : Nat) = ((x % 3329) * (y % 3329)).toNat := by
    rw [Int.toNat_mul h1 h2]
  rw [hmul]
  have h3 : 0 ≤ x % 3329 * (y % 3329) := Int.mul_nonneg h1 h2
  generalize x % 3329 * (y % 3329) = m at *
  omega

theorem zq_add (x y : Int) : zq (x + y) = zq x + zq y := by
  apply Fin.ext
  simp only [zq, Fin.val_add, q]
  omega

theorem zq_sub (x y : Int) : zq (x - y) = zq x - zq y := by
  apply Fin.ext
  simp only [zq, Fin.sub_def, q]
  omega

theorem montInv_of (x y : Int) (h : (x * 65536 - y) % 3329 = 0) : zq x = zq y * montInv := by
  have : montInv = zq 169 := by decide
  rw [this, ← zq_mul, zq_eq_iff]
  omega

theorem bmod16_emod (x : Int) : x.bmod 65536 % 65536 = x % 65536 := by
  rw [Int.bmod_def]; split <;> omega

theorem bmod16_bounds (x : Int) : -32768 ≤ x.bmod 65536 ∧ x.bmod 65536 < 32768 := by
  rw [Int.bmod_def]; split <;> omega

theorem i32_cast_i16_val (x : Std.I32) : (IScalar.cast IScalarTy.I16 x).val = x.val.bmod 65536 := by
  rw [IScalar.cast_val_eq]; rfl

theorem i32_cast_i16_val_of (x : Std.I32) (h1 : -32768 ≤ x.val) (h2 : x.val < 32768) :
    (IScalar.cast IScalarTy.I16 x).val = x.val := by
  rw [i32_cast_i16_val, Int.bmod_def]; split <;> omega

theorem i16_cast_i32_val (x : Std.I16) : (IScalar.cast IScalarTy.I32 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits _ _ (by decide)

/-- Montgomery reduction on integers: `t ≡ a q^-1 (mod 2^16)`, so `a - t q` is a multiple of
`2^16` whose quotient lies in `(-q, q)`; `-3327 · 3329 ≡ 1 (mod 2^16)`. -/
theorem mont_core (a i t : Int) (h1 : -(3329 * 2^15) ≤ a) (h2 : a < 3329 * 2^15)
    (hi : i % 65536 = a % 65536) (ht : t % 65536 = (i * (-3327)) % 65536)
    (ht1 : -32768 ≤ t) (ht2 : t < 32768) :
    (a - t * 3329) % 65536 = 0 ∧ -3329 < (a - t * 3329) / 65536 ∧ (a - t * 3329) / 65536 < 3329 := by
  omega

/-- Montgomery reduction: for `a ∈ [-q 2^15, q 2^15)`, the result lies in `(-q, q)` and is
`a · 2^-16` modulo `q`. -/
@[step]
theorem mont_reduce_spec (a : Std.I32) (h1 : -(3329 * 2^15) ≤ a.val) (h2 : a.val < 3329 * 2^15) :
    mlkem.poly.mont_reduce a ⦃ r => -3329 < r.val ∧ r.val < 3329 ∧
      (r.val * 2^16 - a.val) % 3329 = 0 ∧ coeff r = zq a.val * montInv ⦄ := by
  unfold mlkem.poly.mont_reduce
  have hQ : mlkem.poly.Q32.val = 3329 := by simp [mlkem.poly.Q32]
  have hQI : mlkem.poly.QINV.val = -3327 := by simp [mlkem.poly.QINV]
  have hi : (IScalar.cast IScalarTy.I16 a).val % 65536 = a.val % 65536 := by
    rw [i32_cast_i16_val, bmod16_emod]
  have ht : (core.num.I16.wrapping_mul (IScalar.cast IScalarTy.I16 a) mlkem.poly.QINV).val % 65536 =
      ((IScalar.cast IScalarTy.I16 a).val * (-3327)) % 65536 := by
    rw [core.num.I16.wrapping_mul_val_eq, hQI]; exact bmod16_emod _
  have htb := (core.num.I16.wrapping_mul (IScalar.cast IScalarTy.I16 a) mlkem.poly.QINV).hBounds
  simp only [IScalarTy.I16_numBits_eq] at htb
  obtain ⟨hd, hl, hu⟩ := mont_core a.val _ _ h1 h2 hi ht (by omega) (by omega)
  step*
  subst i_post t_post i1_post
  rw [i16_cast_i32_val, hQ] at i2_post
  rw [Int.shiftRight_eq_div_pow] at i4_post
  have hr : (IScalar.cast IScalarTy.I16 i4).val = i4.val :=
    i32_cast_i16_val_of i4 (by omega) (by omega)
  have hd' : (i4.val * 2^16 - a.val) % 3329 = 0 := by omega
  refine ⟨by omega, by omega, by rw [hr]; exact hd', ?_⟩
  unfold coeff
  rw [hr]
  exact montInv_of _ _ (by omega)

/-- Montgomery multiplication: `a · b · 2^-16 mod q` in `(-q, q)`, for `a · b ∈ [-q 2^15, q 2^15)`. -/
@[step]
theorem fqmul_spec (a b : Std.I16) (h1 : -(3329 * 2^15) ≤ a.val * b.val)
    (h2 : a.val * b.val < 3329 * 2^15) :
    mlkem.poly.fqmul a b ⦃ r => -3329 < r.val ∧ r.val < 3329 ∧
      (r.val * 2^16 - a.val * b.val) % 3329 = 0 ∧ coeff r = coeff a * coeff b * montInv ⦄ := by
  unfold mlkem.poly.fqmul
  step*
  rw [i2_post, i_post, i1_post, i16_cast_i32_val, i16_cast_i32_val] at r_post2 r_post3
  refine ⟨r_post, r_post1, r_post2, ?_⟩
  rw [r_post3, zq_mul]
  rfl

/-- `V = round(2^26 / q)`. -/
@[step]
theorem barrett_V : mlkem.poly.barrett_reduce.V ⦃ v => v.val = 20159 ⦄ := by
  unfold mlkem.poly.barrett_reduce.V
  have hQ : mlkem.poly.Q32.val = 3329 := by simp [mlkem.poly.Q32]
  step*
  rw [v_post, i2_post, i_post, i1_post, hQ]
  norm_num [Int.shiftLeft_eq, I32.size, I32.numBits, Int.bmod_def]

theorem shl_25 : (1#i32 <<< 25#i32) = ok 33554432#i32 := by rfl

/-- The Barrett quotient `t = ⌊(V a + 2^25) / 2^26⌋` is within one half of `a / q` for every
`i16`, and `|t| ≤ 10`. -/
theorem barrett_core (a t : Int) (h1 : -32768 ≤ a) (h2 : a ≤ 32767)
    (ht : t = (20159 * a + 33554432) / 67108864) :
    -1664 ≤ a - t * 3329 ∧ a - t * 3329 ≤ 1664 ∧ -10 ≤ t ∧ t ≤ 10 := by
  omega

/-- The Barrett reduction: the representative of `a mod q` in `[-(q - 1) / 2, (q - 1) / 2]`, for
every `i16`. -/
@[step]
theorem barrett_reduce_spec (a : Std.I16) :
    mlkem.poly.barrett_reduce a ⦃ r => -1664 ≤ r.val ∧ r.val ≤ 1664 ∧ coeff r = coeff a ⦄ := by
  unfold mlkem.poly.barrett_reduce
  rw [shl_25]
  have hQ : mlkem.poly.Q.val = 3329 := by simp [mlkem.poly.Q]
  have hb := a.hBounds
  simp only [IScalarTy.I16_numBits_eq] at hb
  obtain ⟨c1, c2, c3, c4⟩ := barrett_core a.val _ (by omega) (by omega) rfl
  simp only [lift, bind_ok]
  step as ⟨v, hv⟩
  step as ⟨i2, hi2⟩
  rw [i16_cast_i32_val, hv] at hi2
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5, _⟩
  rw [Int.shiftRight_eq_div_pow] at hi5
  have ht : (IScalar.cast IScalarTy.I16 i5).val = i5.val :=
    i32_cast_i16_val_of _ (by omega) (by omega)
  have hr : (core.num.I16.wrapping_sub a
      (core.num.I16.wrapping_mul (IScalar.cast IScalarTy.I16 i5) mlkem.poly.Q)).val =
      a.val - i5.val * 3329 := by
    rw [core.num.I16.wrapping_sub_val_eq, core.num.I16.wrapping_mul_val_eq, ht, hQ]
    rw [Int.bmod_def (i5.val * 3329), Int.bmod_def]
    split <;> split <;> omega
  rw [hr]
  refine ⟨by omega, by omega, ?_⟩
  unfold coeff
  rw [hr, zq_eq_iff]
  omega

/-- A spec holds only of a call that returns. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  revert h
  cases m using Result.cases with
  | ret r => intro h; exact ⟨r, rfl, (WP.spec_ok r).1 h⟩
  | vis i k => intro h; exact absurd h (by simp [WP.spec_vis])
  | div => intro h; exact absurd h (by simp [WP.spec_div])

/-- The map of `(-q, q)` to `[0, q)`: the representative in `[0, q)`, the same residue. -/
@[step]
theorem to_unsigned_spec (a : Std.I16) (h1 : -3329 < a.val) (h2 : a.val < 3329) :
    mlkem.poly.to_unsigned a ⦃ r => r.val < 3329 ∧ r.val = (a.val % 3329).toNat ∧
      toZq r.val = coeff a ⦄ := by
  unfold mlkem.poly.to_unsigned
  have hQ : mlkem.poly.Q.val = 3329 := by simp [mlkem.poly.Q]
  step as ⟨i, hi, _⟩
  rw [Int.shiftRight_eq_div_pow] at hi
  rcases Int.lt_or_le a.val 0 with hn | hp
  · have hi' : i = (-1)#i16 := by
      apply IScalar.val_eq_imp; rw [hi]; simp; omega
    have ha : ((-1)#i16 &&& mlkem.poly.Q) = mlkem.poly.Q := by unfold mlkem.poly.Q; rfl
    subst hi'
    simp only [lift, ha, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    have hv : r.val = s.bv.toNat := by rw [← hr]; rfl
    have hs' := BitVec.toInt_eq_toNat_cond s.bv
    have : s.val = s.bv.toInt := rfl
    have hb : s.bv.toNat < 2^16 := s.bv.isLt
    have hr : r.val = (a.val % 3329).toNat := by split at hs' <;> omega
    refine ⟨by omega, hr, ?_⟩
    apply Fin.ext; simp only [toZq, coeff, zq, q]; omega
  · have hi' : i = 0#i16 := by
      apply IScalar.val_eq_imp; rw [hi]; simp; omega
    have ha : (0#i16 &&& mlkem.poly.Q) = 0#i16 := by unfold mlkem.poly.Q; rfl
    subst hi'
    simp only [lift, ha, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    have hv : r.val = s.bv.toNat := by rw [← hr]; rfl
    have hs' := BitVec.toInt_eq_toNat_cond s.bv
    have : s.val = s.bv.toInt := rfl
    have hb : s.bv.toNat < 2^16 := s.bv.isLt
    have hr : r.val = (a.val % 3329).toNat := by split at hs' <;> omega
    refine ⟨by omega, hr, ?_⟩
    apply Fin.ext; simp only [toZq, coeff, zq, q]; omega

/-- The first `b` steps of `BitRev7`'s fold. -/
def brPartial (i b : Nat) : Nat := (List.range b).foldl (fun acc j => 2 * acc + (i / 2 ^ j) % 2) 0

theorem brPartial_succ (i b : Nat) : brPartial i (b + 1) = 2 * brPartial i b + (i / 2 ^ b) % 2 := by
  simp [brPartial, List.range_succ, List.foldl_append]

theorem brPartial_seven (i : Nat) : brPartial i 7 = BitRev7 i := rfl

theorem or_bit (F bit k : Nat) (hb : bit < 2) :
    2 ^ (k + 1) * F ||| bit * 2 ^ k = 2 ^ k * (2 * F + bit) := by
  rw [← Nat.two_pow_add_eq_or_of_lt (i := k + 1) (by
    have : bit * 2 ^ k < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)
    rw [Nat.pow_succ]; omega)]
  rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm (2 ^ k) bit]
  ring

/-- `bitrev7`'s loop: after bit `b`, `r` holds the first `b` steps of `BitRev7`'s fold, shifted to
the top of the 7 bits, so each new bit lands below the set ones and `|||` adds it. -/
theorem bitrev7_loop_spec (i r : Std.Usize) (b : Std.I32) (h0 : 0 ≤ b.val) (h7 : b.val ≤ 7)
    (hr : r.val = 2 ^ (7 - b.val.toNat) * brPartial i.val b.val.toNat) :
    mlkem.poly.bitrev7_loop i r b ⦃ res => res.val = BitRev7 i.val ⦄ := by
  unfold mlkem.poly.bitrev7_loop
  apply loop.spec_decr_nat (fun (p : Std.Usize × Std.I32) => (7 - p.2.val).toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ 7 ∧
      p.1.val = 2 ^ (7 - p.2.val.toNat) * brPartial i.val p.2.val.toNat)
  · rintro ⟨r, b⟩ ⟨h0, h7, hr⟩
    simp only at h0 h7 hr ⊢
    unfold mlkem.poly.bitrev7_loop.body
    split
    · rename_i hlt
      have hlt' : b.val < 7 := by scalar_tac
      obtain ⟨k, hk⟩ : ∃ k : Nat, b.val = k := ⟨b.val.toNat, by omega⟩
      have hkt : b.val.toNat = k := by omega
      rw [hkt] at hr
      have hnb : (32 : Int) ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      step as ⟨i1, hi1, _⟩
      step with UScalar.and_spec as ⟨i2, hi2, _⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4, _⟩
      step as ⟨r1, hr1, _⟩
      step as ⟨b1, hb1⟩
      have hi3t : i3.val.toNat = 6 - k := by omega
      rw [hkt] at hi1
      rw [hi3t] at hi4
      have h1u : (1#usize : Std.Usize).val = 1 := by simp
      simp only [UScalar.val_and, UScalar.val_or] at hi2 hr1
      rw [h1u, Nat.and_one_is_mod] at hi2
      have hbit : i2.val < 2 := by omega
      have hsz : 128 ≤ Usize.size := by
        rw [Usize.size_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      have h4 : i4.val = i2.val * 2 ^ (6 - k) := by
        rw [hi4, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
        have : 2 ^ (6 - k) ≤ 64 := by
          calc 2 ^ (6 - k) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 64 := by decide
        have : i2.val * 2 ^ (6 - k) ≤ 64 := by
          calc i2.val * 2 ^ (6 - k) ≤ 1 * 64 := Nat.mul_le_mul (by omega) this
            _ = 64 := by decide
        omega
      refine ⟨by omega, by omega, ?_, by omega⟩
      have hb1t : b1.val.toNat = k + 1 := by omega
      rw [hb1t, hr1, hr, h4, brPartial_succ, hi2, hi1, Nat.shiftRight_eq_div_pow]
      have e1 : 7 - k = (6 - k) + 1 := by omega
      have e2 : 7 - (k + 1) = 6 - k := by omega
      rw [e1, e2, or_bit _ _ _ (by omega)]
    · rename_i hge
      have : b.val = 7 := by scalar_tac
      simp only [WP.spec_ok]
      rw [hr, this]
      show 2 ^ (7 - 7) * brPartial i.val 7 = _
      rw [brPartial_seven]; simp
  · exact ⟨h0, h7, hr⟩

/-- `bitrev7` is FIPS 203 §2.3 `BitRev7`, for every input (only its low 7 bits count). -/
@[step]
theorem bitrev7_spec (i : Std.Usize) : mlkem.poly.bitrev7 i ⦃ r => r.val = BitRev7 i.val ⦄ := by
  unfold mlkem.poly.bitrev7
  apply bitrev7_loop_spec <;> simp [brPartial]

/-- The inner loop of `ZETAS`: `17^e mod q` by repeated multiplication, each product below `17 q`. -/
theorem zetas_pow_loop_spec (e k : Std.Usize) (v : Std.I32) (hk : k.val ≤ e.val)
    (hv : v.val = ((17 ^ k.val % 3329 : Nat) : Int)) :
    mlkem.poly.ZETAS_loop0_loop0 e v k ⦃ r => r.val = ((17 ^ e.val % 3329 : Nat) : Int) ⦄ := by
  unfold mlkem.poly.ZETAS_loop0_loop0
  apply loop.spec_decr_nat (fun (p : Std.I32 × Std.Usize) => e.val - p.2.val)
    (fun p => p.2.val ≤ e.val ∧ p.1.val = ((17 ^ p.2.val % 3329 : Nat) : Int))
  · rintro ⟨v, k⟩ ⟨hk, hv⟩
    simp only at hk hv ⊢
    unfold mlkem.poly.ZETAS_loop0_loop0.body
    have hQ : mlkem.poly.Q32.val = 3329 := by simp [mlkem.poly.Q32]
    have hn : 17 ^ k.val % 3329 < 3329 := Nat.mod_lt _ (by decide)
    split
    · rename_i hlt
      have hlt' : k.val < e.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨v1, hv1⟩
      step as ⟨k1, hk1⟩
      rw [hQ, Int.tmod_eq_emod_of_nonneg (by omega)] at hv1
      refine ⟨by omega, ?_, by omega⟩
      rw [hv1, hi, hv, hk1, Nat.pow_succ, Nat.mul_mod]
      omega
    · rename_i hge
      have : k.val = e.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hv, this]
  · exact ⟨hk, hv⟩

/-- `17^BitRev7(i) · 2^16 mod q`, the value `ZETAS[i]` stands for, in `[0, q)`. -/
def zetaNat (i : Nat) : Nat := 17 ^ BitRev7 i % 3329 * 2285 % 3329

/-- `ZETAS[i]`: `zetaNat i` centered in `[-(q - 1) / 2, (q - 1) / 2]`. -/
def zetaInt (i : Nat) : Int := if 1664 < zetaNat i then (zetaNat i : Int) - 3329 else zetaNat i

theorem zetaInt_bounds (i : Nat) : -1664 ≤ zetaInt i ∧ zetaInt i ≤ 1664 := by
  have : zetaNat i < 3329 := Nat.mod_lt _ (by decide)
  unfold zetaInt; split <;> omega

theorem zq_zetaInt (i : Nat) : zq (zetaInt i) = zetaPow (BitRev7 i) * toZq 65536 := by
  apply Fin.ext
  have : zetaNat i < 3329 := Nat.mod_lt _ (by decide)
  simp only [zq, zetaPow, toZq, Fin.val_mul, ζ, q]
  unfold zetaInt zetaNat at *
  generalize 17 ^ BitRev7 i = x at *
  split <;> omega

theorem zetas_loop_spec (z : Array Std.I16 128#usize) (i : Std.Usize) (hi : i.val ≤ 128)
    (hz : ∀ j < i.val, (z.val[j]!).val = zetaInt j) :
    mlkem.poly.ZETAS_loop0 z i ⦃ r => ∀ j < 128, (r.val[j]!).val = zetaInt j ⦄ := by
  unfold mlkem.poly.ZETAS_loop0
  apply loop.spec_decr_nat (fun (p : Array Std.I16 128#usize × Std.Usize) => 128 - p.2.val)
    (fun p => p.2.val ≤ 128 ∧ ∀ j < p.2.val, (p.1.val[j]!).val = zetaInt j)
  · rintro ⟨z, i⟩ ⟨hi, hz⟩
    simp only at hi hz ⊢
    unfold mlkem.poly.ZETAS_loop0.body
    have hQ : mlkem.poly.Q32.val = 3329 := by simp [mlkem.poly.Q32]
    have hM : mlkem.poly.MONT.val = 2285 := by simp [mlkem.poly.MONT]
    split
    · rename_i hlt
      have hlt' : i.val < 128 := by scalar_tac
      step as ⟨e, he⟩
      have h1 : (1#i32 : Std.I32).val = ((17 ^ (0#usize : Std.Usize).val % 3329 : Nat) : Int) := by
        simp
      step with zetas_pow_loop_spec as ⟨v, hv⟩
      step as ⟨i1, hi1⟩
      step as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      rw [hM] at hi1
      rw [hQ, Int.tmod_eq_emod_of_nonneg (by omega)] at hv1
      rw [hQ] at hi2
      have hi2' : i2.val = 1664 := by rw [hi2]; decide
      have hvz : v1.val = zetaNat i.val := by
        rw [hv1, hi1, hv, he]; unfold zetaNat; omega
      have hzb : zetaNat i.val < 3329 := Nat.mod_lt _ (by decide)
      split
      · rename_i hgt
        have hgt' : 1664 < zetaNat i.val := by scalar_tac
        step as ⟨v2, hv2⟩
        rw [hQ] at hv2
        simp only [lift, bind_ok]
        have hc : (IScalar.cast IScalarTy.I16 v2).val = zetaInt i.val := by
          rw [i32_cast_i16_val_of _ (by omega) (by omega)]
          unfold zetaInt; simp only [hgt', ↓reduceIte]; omega
        step as ⟨a, ha⟩
        step as ⟨i4, hi4⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        rw [ha, Array.set_val_eq]
        by_cases hji : j = i.val
        · subst hji; simp_lists; exact hc
        · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]; exact hz j (by omega)
      · rename_i hgt
        have hgt' : ¬ 1664 < zetaNat i.val := by scalar_tac
        simp only [lift, bind_ok]
        have hc : (IScalar.cast IScalarTy.I16 v1).val = zetaInt i.val := by
          rw [i32_cast_i16_val_of _ (by omega) (by omega)]
          unfold zetaInt; simp only [hgt', ↓reduceIte]; omega
        step as ⟨a, ha⟩
        step as ⟨i4, hi4⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        rw [ha, Array.set_val_eq]
        by_cases hji : j = i.val
        · subst hji; simp_lists; exact hc
        · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]; exact hz j (by omega)
    · rename_i hge
      have : i.val = 128 := by scalar_tac
      simp only [WP.spec_ok]
      intro j hj
      exact hz j (by omega)
  · exact ⟨hi, hz⟩

/-- `ZETAS[i]` is `17^BitRev7(i) · 2^16 mod q`, centered. -/
@[step]
theorem ZETAS_spec : mlkem.poly.ZETAS ⦃ z => ∀ i < 128, (z.val[i]!).val = zetaInt i ⦄ := by
  unfold mlkem.poly.ZETAS
  apply zetas_loop_spec
  · simp
  · intro j hj; simp at hj

/-- The table as the brief of `ZETAS` states it: each entry stands for `ζ^BitRev7(i) · 2^16` and
lies in `[-(q - 1) / 2, (q - 1) / 2]`. -/
theorem ZETAS_ok : ∃ z, mlkem.poly.ZETAS = ok z ∧ ∀ i < 128,
    coeff (z.val[i]!) = zetaPow (BitRev7 i) * toZq 65536 ∧
    -1664 ≤ (z.val[i]!).val ∧ (z.val[i]!).val ≤ 1664 := by
  obtain ⟨z, hz, h⟩ := eq_ok_of_spec ZETAS_spec
  refine ⟨z, hz, fun i hi => ?_⟩
  unfold coeff
  rw [h i hi]
  exact ⟨zq_zetaInt i, (zetaInt_bounds i).1, (zetaInt_bounds i).2⟩

theorem getElem_eq_getElem! {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l[i] = l[i]! := (getElem!_pos l i h).symm

theorem inv_zetas_loop_spec (z : Array Std.I16 127#usize) (i : Std.Usize) (hi : i.val ≤ 127)
    (hz : ∀ j < i.val, (z.val[j]!).val = zetaInt (127 - j)) :
    mlkem.poly.INV_ZETAS_loop z i ⦃ r => ∀ j < 127, (r.val[j]!).val = zetaInt (127 - j) ⦄ := by
  unfold mlkem.poly.INV_ZETAS_loop
  apply loop.spec_decr_nat (fun (p : Array Std.I16 127#usize × Std.Usize) => 127 - p.2.val)
    (fun p => p.2.val ≤ 127 ∧ ∀ j < p.2.val, (p.1.val[j]!).val = zetaInt (127 - j))
  · rintro ⟨z, i⟩ ⟨hi, hz⟩
    simp only at hi hz ⊢
    unfold mlkem.poly.INV_ZETAS_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < 127 := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨a1, ha1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      rw [ha1, Array.set_val_eq]
      by_cases hji : j = i.val
      · have hlen : a.val.length = 128 := a.property
        subst hji; simp_lists
        rw [hi2, getElem_eq_getElem! _ _ (by omega), ha _ (by omega), hi1]
      · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]; exact hz j (by omega)
    · rename_i hge
      have : i.val = 127 := by scalar_tac
      simp only [WP.spec_ok]
      intro j hj
      exact hz j (by omega)
  · exact ⟨hi, hz⟩

/-- `INV_ZETAS[i] = ZETAS[127 - i]`. -/
@[step]
theorem INV_ZETAS_spec :
    mlkem.poly.INV_ZETAS ⦃ z => ∀ i < 127, (z.val[i]!).val = zetaInt (127 - i) ⦄ := by
  unfold mlkem.poly.INV_ZETAS
  apply inv_zetas_loop_spec
  · simp
  · intro j hj; simp at hj

theorem INV_ZETAS_ok : ∃ z, mlkem.poly.INV_ZETAS = ok z ∧ ∀ i < 127,
    coeff (z.val[i]!) = zetaPow (BitRev7 (127 - i)) * toZq 65536 ∧
    -1664 ≤ (z.val[i]!).val ∧ (z.val[i]!).val ≤ 1664 := by
  obtain ⟨z, hz, h⟩ := eq_ok_of_spec INV_ZETAS_spec
  refine ⟨z, hz, fun i hi => ?_⟩
  unfold coeff
  rw [h i hi]
  exact ⟨zq_zetaInt _, (zetaInt_bounds _).1, (zetaInt_bounds _).2⟩

/-- `to_mont`'s factor is `2^32 mod q`: one `2^16` cancels `fqmul`'s `2^-16`. -/
theorem to_mont_F_val : mlkem.poly.to_mont.F.val = 1353 := by simp [mlkem.poly.to_mont.F]

theorem to_mont_F_coeff : coeff mlkem.poly.to_mont.F = toZq 65536 * toZq 65536 := by
  unfold coeff; rw [to_mont_F_val]; decide

/-- `invntt_tomont`'s factor is `128^-1 · 2^32 mod q`: FIPS 203 Algorithm 10's final `3303 = 128^-1`
times one `2^16` for `fqmul` and one for `basemul_acc`'s reduction. -/
theorem invntt_F_val : mlkem.poly.invntt_tomont.F.val = 1441 := by
  simp [mlkem.poly.invntt_tomont.F]

theorem invntt_F_coeff :
    coeff mlkem.poly.invntt_tomont.F = toZq 3303 * toZq 65536 * toZq 65536 := by
  unfold coeff; rw [invntt_F_val]; decide

/-- `ZETA_F = fqmul(INV_ZETAS[126], F)`: `ζ^BitRev7(1) · F` (the `2^16` of the table cancels
`fqmul`'s `2^-16`), in `(-q, q)`. -/
@[step]
theorem ZETA_F_spec : mlkem.poly.invntt_tomont.ZETA_F ⦃ r => -3329 < r.val ∧ r.val < 3329 ∧
    coeff r = zetaPow (BitRev7 1) * coeff mlkem.poly.invntt_tomont.F ⦄ := by
  unfold mlkem.poly.invntt_tomont.ZETA_F
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  have hlen : a.val.length = 127 := a.property
  have hx' : x.val = zetaInt 1 := by
    rw [hx, getElem_eq_getElem! _ _ (by omega)]; exact ha 126 (by decide)
  have hb := zetaInt_bounds 1
  have hF := invntt_F_val
  step with fqmul_spec as ⟨r, h1, h2, _, h4⟩
  refine ⟨h1, h2, ?_⟩
  rw [h4]
  have hc : coeff x = zetaPow (BitRev7 1) * toZq 65536 := by unfold coeff; rw [hx']; exact zq_zetaInt 1
  rw [hc]
  have hm : toZq 65536 * montInv = 1 := by decide
  generalize zetaPow (BitRev7 1) = z
  generalize coeff mlkem.poly.invntt_tomont.F = f
  rw [Fin.mul_assoc z, Fin.mul_comm (toZq 65536) f, ← Fin.mul_assoc z f, Fin.mul_assoc (z * f), hm]
  exact Fin.mul_one _

end MlKemCrate
