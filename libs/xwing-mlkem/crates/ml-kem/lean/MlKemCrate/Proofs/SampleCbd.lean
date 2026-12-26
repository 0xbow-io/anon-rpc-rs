/-
`cbd2` (`src/mlkem/sample.rs`) is FIPS 203 Algorithm 8 `SamplePolyCBD_2` on the first 128 bytes it
reads, with every coefficient in `[-2, 2]`.

The Rust reads four bytes at a time as a little-endian `u32` and adds its bit pairs in parallel:
`sums = (bits & 0x55555555) + ((bits >> 1) & 0x55555555)` holds in its 2-bit field `m` the sum of
bits `2m` and `2m + 1`, which never carries into the next field. Coefficient `8·group + k` is field
`2k` minus field `2k + 1`, the specification's `x - y` over bits `4i` to `4i + 3`. The proof splits
the `u32` into its bytes (`sums_bytes`), so that each field is a function of one byte that a
kernel `decide` over the 256 bytes checks (`pairSums_byte`).

The statement is over `polyOf`, the residues the coefficients stand for, because the specification
works in `ℤ_q` and the Rust keeps the signed value.
-/
import MlKemCrate.Proofs.Keccak

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate.Sample

/-- One byte's four 2-bit sums: bits `2m` and `2m + 1` of `b` added, in the 2-bit field `m`. -/
def pairSums (b : Nat) : Nat := (b &&& 0x55) + (b &&& 0xAA) / 2

set_option maxRecDepth 100000 in
theorem pairSums_byte : ∀ b < 256, pairSums b < 256 ∧ (b &&& 0xAA) % 2 = 0 ∧
    pairSums b % 4 = (b.testBit 0).toNat + (b.testBit 1).toNat ∧
    pairSums b / 4 % 4 = (b.testBit 2).toNat + (b.testBit 3).toNat ∧
    pairSums b / 16 % 4 = (b.testBit 4).toNat + (b.testBit 5).toNat ∧
    pairSums b / 64 % 4 = (b.testBit 6).toNat + (b.testBit 7).toNat := by
  unfold pairSums; decide

theorem and_split (a b c d : Nat) (ha : a < 256) (hc : c < 256) :
    (256 * b + a) &&& (256 * d + c) = 256 * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  rw [h256] at ha hc ⊢
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hc)]
  split <;> simp [Nat.testBit_and]

theorem shift_and (w : Nat) : (w >>> 1) &&& 0x55555555 = (w &&& 0xAAAAAAAA) >>> 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have : (0xAAAAAAAA : Nat) = 0x55555555 <<< 1 := rfl
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, this,
    Nat.testBit_shiftLeft]
  simp only [Nat.add_sub_cancel_left, ge_iff_le, Nat.le_add_right, decide_true, Bool.true_and]

theorem sums_bytes (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) :
    let w := b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
    (w &&& 0x55555555) + ((w >>> 1) &&& 0x55555555) =
      pairSums b0 + 256 * (pairSums b1 + 256 * (pairSums b2 + 256 * pairSums b3)) := by
  intro w
  have e1 : w &&& 0x55555555 = (b0 &&& 0x55) + 256 * ((b1 &&& 0x55) + 256 * ((b2 &&& 0x55) +
      256 * (b3 &&& 0x55))) := by
    have m : (0x55555555 : Nat) = 256 * (256 * (256 * 0x55 + 0x55) + 0x55) + 0x55 := rfl
    simp only [w, m]
    rw [Nat.add_comm b0, and_split _ _ _ _ h0 (by decide), Nat.add_comm b1,
      and_split _ _ _ _ h1 (by decide), Nat.add_comm b2, and_split _ _ _ _ h2 (by decide)]
    omega
  have e2 : w &&& 0xAAAAAAAA = (b0 &&& 0xAA) + 256 * ((b1 &&& 0xAA) + 256 * ((b2 &&& 0xAA) +
      256 * (b3 &&& 0xAA))) := by
    have m : (0xAAAAAAAA : Nat) = 256 * (256 * (256 * 0xAA + 0xAA) + 0xAA) + 0xAA := rfl
    simp only [w, m]
    rw [Nat.add_comm b0, and_split _ _ _ _ h0 (by decide), Nat.add_comm b1,
      and_split _ _ _ _ h1 (by decide), Nat.add_comm b2, and_split _ _ _ _ h2 (by decide)]
    omega
  rw [shift_and, e1, e2, Nat.shiftRight_eq_div_pow]
  obtain ⟨-, p0, -⟩ := pairSums_byte b0 h0
  obtain ⟨-, p1, -⟩ := pairSums_byte b1 h1
  obtain ⟨-, p2, -⟩ := pairSums_byte b2 h2
  obtain ⟨-, p3, -⟩ := pairSums_byte b3 h3
  unfold pairSums
  omega

@[step]
theorem i16_from_u8 (x : Std.U8) :
    I16.Insts.CoreConvertFromU8.from x ⦃ y => y.val = (x.val : Int) ⦄ := by
  simp only [I16.Insts.CoreConvertFromU8.from, WP.spec_ok]
  have h : x.val < 256 := by have := x.hBounds; simpa using this
  show (BitVec.zeroExtend 16 x.bv).toInt = (x.bv.toNat : Int)
  rw [BitVec.toInt_eq_toNat_of_lt]
  · simp [BitVec.toNat_setWidth]; omega
  · simp [BitVec.toNat_setWidth]; omega

theorem u32_le_byte0 (x : Std.U32) (h) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[0]'h).val = x.val % 256 := by
  unfold BitVec.toLEBytes
  simp only [show (32 : Nat) > 0 by decide, ite_true, List.map_cons, List.getElem_cons_zero]
  show (BitVec.setWidth 8 x.bv).toNat = x.bv.toNat % 256
  simp [BitVec.toNat_setWidth]


theorem ite_pos' {α} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_neg' {α} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

/-- The coefficient `cbd2` writes from the 2-bit fields `2k` and `2k + 1` of `sums`. -/
def fieldCoef (S k : Nat) : Int :=
  (((S >>> (4 * k)) &&& 3 : Nat) : Int) - (((S >>> (4 * k + 2)) &&& 3 : Nat) : Int)

@[step]
theorem cbd2_inner_spec (out : ml_kem.mlkem.poly.Poly) (group : Std.Usize) (sums : Std.U32)
    (hg : group.val < 32) :
    ml_kem.mlkem.sample.cbd2_loop0_loop0 out group sums 0#usize ⦃ out' =>
      ∀ i < 256, (out'.val[i]!).val =
        if 8 * group.val ≤ i ∧ i < 8 * group.val + 8 then fieldCoef sums.val (i - 8 * group.val)
        else (out.val[i]!).val ⦄ := by
  unfold ml_kem.mlkem.sample.cbd2_loop0_loop0
  apply loop.spec_decr_nat (fun (x : ml_kem.mlkem.poly.Poly × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ ∀ i < 256, (x.1.val[i]!).val =
        if 8 * group.val ≤ i ∧ i < 8 * group.val + x.2.val then
          fieldCoef sums.val (i - 8 * group.val) else (out.val[i]!).val)
  · rintro ⟨o, k⟩ ⟨hk, ho⟩
    simp only at hk ho ⊢
    unfold ml_kem.mlkem.sample.cbd2_loop0_loop0.body
    split
    · step*
      have hx : x.val = (sums.val >>> (4 * k.val)) &&& 3 := by
        rw [x_post, UScalar.val_and, i1_post, i_post]; rfl
      have hy : y.val = (sums.val >>> (4 * k.val + 2)) &&& 3 := by
        rw [y_post, UScalar.val_and, i3_post, i2_post, i_post]; rfl
      have hx4 : x.val < 4 := by rw [hx]; exact Nat.lt_succ_of_le (Nat.and_le_right)
      have hy4 : y.val < 4 := by rw [hy]; exact Nat.lt_succ_of_le (Nat.and_le_right)
      have hv : i8.val = fieldCoef sums.val k.val := by
        have e4 : i4.val = x.val := by
          simp only [i4_post, a_post]; rw [u32_le_byte0]; omega
        have e6 : i6.val = y.val := by
          simp only [i6_post, a1_post]; rw [u32_le_byte0]; omega
        rw [i8_post, i5_post, i7_post, e4, e6, hx, hy, fieldCoef]
      refine ⟨by scalar_tac, fun i hi => ?_, by scalar_tac⟩
      rw [a2_post]
      by_cases hik : i = 8 * group.val + k.val
      · subst hik
        simp_lists
        rw [hv, ite_pos' (by scalar_tac)]
      · have : i10.val ≠ i := by scalar_tac
        have hoi := ho i hi
        simp_lists
        simp_lists at hoi
        rw [hoi]
        by_cases hr : 8 * group.val ≤ i ∧ i < 8 * group.val + k.val
        · rw [ite_pos' hr, ite_pos' (by scalar_tac)]
        · rw [ite_neg' hr, ite_neg' (by scalar_tac)]
    · have : k.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using ho
  · refine ⟨by simp, fun i hi => ?_⟩
    rw [ite_neg' (by simp)]


/-- A little-endian byte string's value. -/
def leVal : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leVal l

theorem pow_succ8 (n : Nat) : (2 : Nat) ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  rw [Nat.mul_succ, Nat.pow_add]

theorem leVal_lt : ∀ l : List (BitVec 8), leVal l < 2 ^ (8 * l.length)
  | [] => by simp [leVal]
  | b :: l => by
    have := leVal_lt l
    have hb : b.toNat < 256 := b.isLt
    rw [leVal, List.length_cons, pow_succ8]
    omega

theorem fromLEBytes_toNat : ∀ l : List (BitVec 8), (BitVec.fromLEBytes l).toNat = leVal l
  | [] => by simp [BitVec.fromLEBytes, leVal]
  | b :: l => by
    have ih := fromLEBytes_toNat l
    have hl := leVal_lt l
    have hb : b.toNat < 256 := b.isLt
    unfold BitVec.fromLEBytes
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ih,
      List.length_cons, pow_succ8]
    have h1 : b.toNat % (2 ^ (8 * l.length) * 256) = b.toNat := Nat.mod_eq_of_lt (by omega)
    have h2 : leVal l % (2 ^ (8 * l.length) * 256) = leVal l := Nat.mod_eq_of_lt (by omega)
    have h3 : (leVal l <<< 8) % (2 ^ (8 * l.length) * 256) = leVal l <<< 8 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by
        have : (2 : Nat) ^ 8 = 256 := rfl
        rw [this]; omega)
    rw [h1, h2, h3, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by exact hb), leVal,
      Nat.shiftLeft_eq]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]; omega

theorem u32_from_le_bytes (a b c d : Std.U8) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])).val =
      a.val + 256 * (b.val + 256 * (c.val + 256 * d.val)) := by
  show (BitVec.fromLEBytes _).toNat = _
  rw [fromLEBytes_toNat]
  simp [leVal, Array.make]


/-- Bit `n` of a byte string, least significant bit of each byte first (FIPS 203 Algorithm 4). -/
def cbdBit (B : List Std.U8) (n : Nat) : Nat := ((B[n / 8]!).val.testBit (n % 8)).toNat

/-- `x - y` of Algorithm 8 for coefficient `i` and `η = 2`, from bits `4i` to `4i + 3`. -/
def cbdCoef (B : List Std.U8) (i : Nat) : Int :=
  ((cbdBit B (4 * i) + cbdBit B (4 * i + 1) : Nat) : Int) -
    ((cbdBit B (4 * i + 2) + cbdBit B (4 * i + 3) : Nat) : Int)

theorem fields (P0 P1 P2 P3 : Nat) (h0 : P0 < 256) (h1 : P1 < 256) (h2 : P2 < 256) :
    let S := P0 + 256 * (P1 + 256 * (P2 + 256 * P3))
    S / 1 % 4 = P0 % 4 ∧ S / 4 % 4 = P0 / 4 % 4 ∧ S / 16 % 4 = P0 / 16 % 4 ∧
    S / 64 % 4 = P0 / 64 % 4 ∧ S / 256 % 4 = P1 % 4 ∧ S / 1024 % 4 = P1 / 4 % 4 ∧
    S / 4096 % 4 = P1 / 16 % 4 ∧ S / 16384 % 4 = P1 / 64 % 4 ∧ S / 65536 % 4 = P2 % 4 ∧
    S / 262144 % 4 = P2 / 4 % 4 ∧ S / 1048576 % 4 = P2 / 16 % 4 ∧
    S / 4194304 % 4 = P2 / 64 % 4 ∧ S / 16777216 % 4 = P3 % 4 ∧
    S / 67108864 % 4 = P3 / 4 % 4 ∧ S / 268435456 % 4 = P3 / 16 % 4 ∧
    S / 1073741824 % 4 = P3 / 64 % 4 := by
  intro S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem fieldCoef_eq (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) (k : Nat) (hk : k < 8) :
    fieldCoef (pairSums b0 + 256 * (pairSums b1 + 256 * (pairSums b2 + 256 * pairSums b3))) k =
      let b := [b0, b1, b2, b3][k / 2]!
      (((b.testBit (4 * (k % 2))).toNat + (b.testBit (4 * (k % 2) + 1)).toNat : Nat) : Int) -
        (((b.testBit (4 * (k % 2) + 2)).toNat + (b.testBit (4 * (k % 2) + 3)).toNat : Nat) :
          Int) := by
  have m3 : ∀ x : Nat, x &&& 3 = x % 4 := fun x => Nat.and_two_pow_sub_one_eq_mod x 2
  obtain ⟨l0, -, a0, c0, d0, e0⟩ := pairSums_byte b0 h0
  obtain ⟨l1, -, a1, c1, d1, e1⟩ := pairSums_byte b1 h1
  obtain ⟨l2, -, a2, c2, d2, e2⟩ := pairSums_byte b2 h2
  obtain ⟨l3, -, a3, c3, d3, e3⟩ := pairSums_byte b3 h3
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ :=
    fields _ _ _ (pairSums b3) l0 l1 l2
  unfold fieldCoef
  simp only [m3, Nat.shiftRight_eq_div_pow]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
    with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reducePow] <;>
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, a0, c0, d0, e0,
    a1, c1, d1, e1, a2, c2, d2, e2, a3, c3, d3, e3]

theorem cbdBit_group (B : List Std.U8) (g k e : Nat) (he : e < 4) :
    cbdBit B (4 * (8 * g + k) + e) = ((B[4 * g + k / 2]!).val.testBit (4 * (k % 2) + e)).toNat := by
  unfold cbdBit
  rw [show (4 * (8 * g + k) + e) / 8 = 4 * g + k / 2 by omega,
    show (4 * (8 * g + k) + e) % 8 = 4 * (k % 2) + e by omega]


theorem cbd2_group_coef (B : List Std.U8) (g k : Nat) (hk : k < 8) :
    fieldCoef (pairSums (B[4 * g]!).val + 256 * (pairSums (B[4 * g + 1]!).val +
      256 * (pairSums (B[4 * g + 2]!).val + 256 * pairSums (B[4 * g + 3]!).val))) k =
      cbdCoef B (8 * g + k) := by
  rw [fieldCoef_eq _ _ _ _ (B[4 * g]!).hBounds (B[4 * g + 1]!).hBounds (B[4 * g + 2]!).hBounds
    (B[4 * g + 3]!).hBounds k hk]
  unfold cbdCoef
  rw [show 4 * (8 * g + k) = 4 * (8 * g + k) + 0 by rfl, cbdBit_group B g k 0 (by omega),
    cbdBit_group B g k 1 (by omega), cbdBit_group B g k 2 (by omega),
    cbdBit_group B g k 3 (by omega)]
  have : [(B[4 * g]!).val, (B[4 * g + 1]!).val, (B[4 * g + 2]!).val, (B[4 * g + 3]!).val][k / 2]! =
      (B[4 * g + k / 2]!).val := by
    rcases (by omega : k / 2 = 0 ∨ k / 2 = 1 ∨ k / 2 = 2 ∨ k / 2 = 3) with h | h | h | h <;>
      simp [h]
  simp only [this, Nat.add_zero]


@[step]
theorem cbd2_outer_spec {L : Std.Usize} (bytes : Std.Array Std.U8 L) (hL : 128 ≤ L.val)
    (out : ml_kem.mlkem.poly.Poly) :
    ml_kem.mlkem.sample.cbd2_loop0 bytes out 0#usize ⦃ out' =>
      ∀ i < 256, (out'.val[i]!).val = cbdCoef bytes.val i ⦄ := by
  unfold ml_kem.mlkem.sample.cbd2_loop0
  apply loop.spec_decr_nat (fun (x : ml_kem.mlkem.poly.Poly × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ ∀ i < 8 * x.2.val, (x.1.val[i]!).val = cbdCoef bytes.val i)
  · rintro ⟨o, g⟩ ⟨hg, ho⟩
    simp only at hg ho ⊢
    unfold ml_kem.mlkem.sample.cbd2_loop0.body
    have hN : ml_kem.mlkem.poly.N.val = 256 := by simp [ml_kem.mlkem.poly.N]
    step as ⟨i, hi⟩
    split
    · step*
      · have a1 : i9.val ≤ 0x55555555 := by rw [i9_post, UScalar.val_and]; exact Nat.and_le_right
        have a2 : i11.val ≤ 0x55555555 := by
          rw [i11_post, UScalar.val_and]; exact Nat.and_le_right
        scalar_tac
      · have hb : bits.val = i2.val + 256 * (i4.val + 256 * (i6.val + 256 * i8.val)) := by
          show bits.bv.toNat = _
          rw [bits_post, BitVec.toNat_cast, fromLEBytes_toNat]
          simp [leVal, Array.make]
        have hs : sums.val = pairSums (bytes.val[4 * g.val]!).val + 256 * (pairSums
            (bytes.val[4 * g.val + 1]!).val + 256 * (pairSums (bytes.val[4 * g.val + 2]!).val +
            256 * pairSums (bytes.val[4 * g.val + 3]!).val)) := by
          have e := sums_bytes i2.val i4.val i6.val i8.val i2.hBounds i4.hBounds i6.hBounds
            i8.hBounds
          simp only at e
          rw [sums_post, i9_post, i11_post, UScalar.val_and, UScalar.val_and, i10_post, hb]
          rw [show (1431655765#u32).val = 0x55555555 from rfl, e]
          simp only [i2_post, i4_post, i6_post, i8_post, i1_post, i3_post, i5_post, i7_post]
          simp_lists
        refine ⟨by scalar_tac, fun i hi => ?_, by scalar_tac⟩
        rw [out1_post i (by scalar_tac)]
        by_cases hr : 8 * g.val ≤ i ∧ i < 8 * g.val + 8
        · rw [ite_pos' hr, hs, cbd2_group_coef _ _ _ (by omega)]
          congr 1; omega
        · rw [ite_neg' hr, ho i (by scalar_tac)]
    · have : g.val = 32 := by scalar_tac
      rw [WP.spec_ok]
      intro i hi
      exact ho i (by omega)
  · exact ⟨by simp, fun i hi => by simp at hi⟩

theorem getElem!_sib_self {α} [Inhabited α] (xs : _root_.Array α) (i : Nat) (x : α)
    (h : i < xs.size) : (xs.setIfInBounds i x)[i]! = x := by
  simp [h]

theorem getElem!_sib_ne {α} [Inhabited α] (xs : _root_.Array α) (i j : Nat) (x : α)
    (h : i ≠ j) : (xs.setIfInBounds i x)[j]! = xs[j]! := by
  simp [getElem!_def, h]

/-- Algorithm 4's inner loop for byte `a`. -/
def b2bInner (a : Nat) (st : _root_.Array Nat × _root_.Array Bool) (j : Nat) :
    _root_.Array Nat × _root_.Array Bool :=
  (st.1.setIfInBounds a (st.1[a]! / 2), st.2.setIfInBounds (8 * a + j) (st.1[a]! % 2 == 1))

theorem testBit_div (v n : Nat) : (v / 2 ^ n % 2 == 1) = v.testBit n := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases h : v / 2 ^ n % 2 == 1 <;> simp_all

theorem b2bInner_fold (B : Bytes) (a : Nat) (ha : a < B.length) :
    ∀ (n : Nat) (st : _root_.Array Nat × _root_.Array Bool), n ≤ 8 →
      st.1.size = B.length → st.2.size = 8 * B.length →
      let st' := (List.range' 0 n).foldl (b2bInner a) st
      st'.1.size = B.length ∧ st'.2.size = 8 * B.length ∧
      st'.1[a]! = st.1[a]! / 2 ^ n ∧ (∀ a' < B.length, a' ≠ a → st'.1[a']! = st.1[a']!) ∧
      (∀ k < 8 * B.length, st'.2[k]! =
        if 8 * a ≤ k ∧ k < 8 * a + n then st.1[a]!.testBit (k - 8 * a) else st.2[k]!)
  | 0, st, _, h1, h2 => by
    simp only [List.range'_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one]
    refine ⟨h1, h2, trivial, fun _ _ _ => trivial, fun k hk => ?_⟩
    rw [ite_eq_right (by omega)]
  | n + 1, st, hn, h1, h2 => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := b2bInner_fold B a ha n st (by omega) h1 h2
    simp only [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range' 0 n).foldl (b2bInner a) st = s at g1 g2 g3 g4 g5
    simp only [b2bInner, Array.size_setIfInBounds, Nat.zero_add, Nat.one_mul]
    refine ⟨g1, g2, ?_, ?_, ?_⟩
    · rw [getElem!_sib_self _ _ _ (by omega), g3, Nat.div_div_eq_div_mul, Nat.pow_succ]
    · intro a' ha' hne
      rw [getElem!_sib_ne _ _ _ _ (Ne.symm hne), g4 a' ha' hne]
    · intro k hk
      by_cases hk' : k = 8 * a + n
      · subst hk'
        rw [getElem!_sib_self _ _ _ (by omega), g3, testBit_div, ite_pos' (by omega)]
        congr 1; omega
      · rw [getElem!_sib_ne _ _ _ _ (Ne.symm hk'), g5 k hk]
        by_cases hr : 8 * a ≤ k ∧ k < 8 * a + n
        · rw [ite_pos' hr, ite_pos' (by omega)]
        · rw [ite_neg' hr, ite_neg' (by omega)]


theorem b2bOuter_fold (B : Bytes) :
    ∀ n ≤ B.length,
      let st := (List.range' 0 n).foldl (fun st a => (List.range' 0 8).foldl (b2bInner a) st)
        ((B.map UInt8.toNat).toArray, _root_.Array.replicate (8 * B.length) false)
      st.1.size = B.length ∧ st.2.size = 8 * B.length ∧
      (∀ a, n ≤ a → a < B.length → st.1[a]! = (B[a]!).toNat) ∧
      (∀ k < 8 * n, st.2[k]! = (B[k / 8]!).toNat.testBit (k % 8))
  | 0, _ => by
    simp only [List.range'_zero, List.foldl_nil]
    refine ⟨by simp, by simp, fun a _ ha => ?_, fun k hk => by omega⟩
    simp [ha]
  | n + 1, hn => by
    obtain ⟨g1, g2, g3, g4⟩ := b2bOuter_fold B n (by omega)
    rw [show List.range' 0 (n + 1) = List.range' 0 n ++ [n] by simp [List.range'_concat],
      List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize (List.range' 0 n).foldl _ _ = s at g1 g2 g3 g4
    obtain ⟨h1, h2, h3, h4, h5⟩ := b2bInner_fold B n (by omega) 8 s (le_refl _) g1 g2
    refine ⟨h1, h2, fun a ha1 ha2 => ?_, fun k hk => ?_⟩
    · rw [h4 a ha2 (by omega), g3 a (by omega) ha2]
    · rw [h5 k (by omega)]
      by_cases hr : 8 * n ≤ k ∧ k < 8 * n + 8
      · rw [ite_pos' hr, g3 n (le_refl _) (by omega), show k / 8 = n by omega,
          show k % 8 = k - 8 * n by omega]
      · rw [ite_neg' hr, g4 k (by omega)]

/-- FIPS 203 Algorithm 4: bit `k` of `BytesToBits(B)` is bit `k mod 8` of byte `⌊k/8⌋`. -/
theorem bytesToBits_getElem! (B : Bytes) (k : Nat) (hk : k < 8 * B.length) :
    (BytesToBits B)[k]! = (B[k / 8]!).toNat.testBit (k % 8) := by
  have := (b2bOuter_fold B B.length (le_refl _)).2.2.2 k hk
  unfold BytesToBits
  simp [Id.run, Std.Legacy.Range.size]
  simp at this
  exact this


theorem zq_sub :
    ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 → zq ((x : Int) - (y : Int)) = toZq x - toZq y := by
  decide

theorem cbdCoef_bounds (B : List Std.U8) (i : Nat) : -2 ≤ cbdCoef B i ∧ cbdCoef B i ≤ 2 := by
  unfold cbdCoef cbdBit
  have t (b : Bool) : b.toNat ≤ 1 := Bool.toNat_le b
  have := t ((B[4 * i / 8]!).val.testBit (4 * i % 8))
  have := t ((B[(4 * i + 1) / 8]!).val.testBit ((4 * i + 1) % 8))
  have := t ((B[(4 * i + 2) / 8]!).val.testBit ((4 * i + 2) % 8))
  have := t ((B[(4 * i + 3) / 8]!).val.testBit ((4 * i + 3) % 8))
  omega

theorem samplePolyCBD2_getElem (bytes : List Std.U8) (hL : 128 ≤ bytes.length) (i : Nat)
    (hi : i < 256) :
    (SamplePolyCBD 2 (specBytes (bytes.take 128)))[i] = zq (cbdCoef bytes i) := by
  have hb (e : Nat) (he : e < 4) :
      ((BytesToBits (specBytes (bytes.take 128)))[4 * i + e]!).toNat =
        cbdBit bytes (4 * i + e) := by
    rw [bytesToBits_getElem! _ _ (by simp [specBytes]; omega)]
    unfold cbdBit
    have h8 : (4 * i + e) / 8 < 128 := by omega
    simp [specBytes, h8]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  unfold SamplePolyCBD
  simp only [Vector.getElem_ofFn, List.range_succ, List.range_zero, List.foldl_nil, List.foldl_cons,
    List.foldl_append, List.nil_append, Nat.zero_add,
    show 2 * i * 2 = 4 * i + 0 by omega]
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), cbdCoef, Nat.add_zero]
  have t (n : Nat) : cbdBit bytes n ≤ 1 := Bool.toNat_le _
  rw [zq_sub _ (by have := t (4 * i); have := t (4 * i + 1); omega) _
    (by have := t (4 * i + 2); have := t (4 * i + 3); omega)]

theorem polyOf_cbd (out : ml_kem.mlkem.poly.Poly) (bytes : List Std.U8)
    (hL : 128 ≤ bytes.length) (h : ∀ i < 256, (out.val[i]!).val = cbdCoef bytes i) :
    polyOf out = SamplePolyCBD 2 (specBytes (bytes.take 128)) := by
  apply Vector.ext
  intro i hi
  rw [samplePolyCBD2_getElem _ hL i hi, ← h i hi]
  simp only [polyOf, coeff, Vector.getElem_ofFn]

end MlKemCrate.Sample

namespace MlKemCrate
open Sample

/-- FIPS 203 Algorithm 8 with `η = 2` on the first 128 bytes of `bytes`. -/
@[step]
theorem cbd2_spec {L : Std.Usize} (bytes : Std.Array Std.U8 L) (hL : 128 ≤ L.val)
    (out : ml_kem.mlkem.poly.Poly) :
    ml_kem.mlkem.sample.cbd2 bytes out ⦃ out' =>
      polyOf out' = SamplePolyCBD 2 (specBytes (bytes.val.take 128)) ∧
      ∀ i < 256, -2 ≤ (out'.val[i]!).val ∧ (out'.val[i]!).val ≤ 2 ⦄ := by
  unfold ml_kem.mlkem.sample.cbd2
  step*
  · exact ⟨polyOf_cbd _ _ (by scalar_tac) out'_post, fun i hi => by
      rw [out'_post i hi]; exact cbdCoef_bounds _ _⟩

end MlKemCrate
