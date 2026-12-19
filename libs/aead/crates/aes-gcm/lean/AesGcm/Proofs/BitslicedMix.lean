import AesGcm.Proofs.BitslicedPack

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Bitsliced

open Aead.Spec

/-- Bit `b` of `{02} • u` (section 4.2's `XTIMES`): bit `b - 1` of `u`, and bit 7 folded into bits
0, 1, 3 and 4. -/
def x2bit (u : BitVec 8) (b : Nat) : Bool :=
  (decide (1 ≤ b) && u.getLsbD (b - 1)) ^^ (decide (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4) && u.getLsbD 7)

theorem mul2_fin : ∀ n : Fin 256, ∀ b : Fin 8,
    (Gf256.mul 0x02 (UInt8.ofBitVec (BitVec.ofFin n))).toBitVec.getLsbD b =
      x2bit (BitVec.ofFin n) b := by
  decide +kernel

theorem mul3_fin : ∀ n : Fin 256,
    Gf256.mul 0x03 (UInt8.ofBitVec (BitVec.ofFin n)) =
      Gf256.mul 0x02 (UInt8.ofBitVec (BitVec.ofFin n)) ^^^ UInt8.ofBitVec (BitVec.ofFin n) := by
  decide +kernel

theorem mul1_fin : ∀ n : Fin 256,
    Gf256.mul 0x01 (UInt8.ofBitVec (BitVec.ofFin n)) = UInt8.ofBitVec (BitVec.ofFin n) := by
  decide +kernel

theorem mul2_bit (u : UInt8) (b : Nat) (hb : b < 8) :
    (Gf256.mul 0x02 u).toBitVec.getLsbD b = x2bit u.toBitVec b :=
  mul2_fin u.toBitVec.toFin ⟨b, hb⟩

theorem mul3_eq (u : UInt8) : Gf256.mul 0x03 u = Gf256.mul 0x02 u ^^^ u :=
  mul3_fin u.toBitVec.toFin

theorem mul1_eq (u : UInt8) : Gf256.mul 0x01 u = u :=
  mul1_fin u.toBitVec.toFin


/-- Bit `b` of row `r` of a column after `MIXCOLUMNS()`, from bit `j` of row `r + d` before,
`g d j`: `{02} • (a_r + a_{r+1}) + a_{r+1} + a_{r+2} + a_{r+3}`. -/
def mixbit (g : Nat → BitVec 8) (b : Nat) : Bool :=
  x2bit (g 0 ^^^ g 1) b ^^ (g 1).getLsbD b ^^ (g 2).getLsbD b ^^ (g 3).getLsbD b

/-- State octet `i` moved `d` rows down its column. -/
def rowshift (i d : Nat) : Nat := (i % 4 + d) % 4 + 4 * (i / 4)

theorem x2bit_xor (u v : BitVec 8) (b : Nat) :
    x2bit (u ^^^ v) b = (x2bit u b ^^ x2bit v b) := by
  simp only [x2bit, BitVec.getLsbD_xor]
  generalize decide (1 ≤ b) = p
  generalize decide (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4) = q
  generalize u.getLsbD (b - 1) = a; generalize v.getLsbD (b - 1) = a'
  generalize u.getLsbD 7 = c; generalize v.getLsbD 7 = c'
  revert p q a a' c c'; decide

/-- `MIXCOLUMNS()` written out for octet `i`: row `i % 4` of column `i / 4`. -/
theorem mixColumns_get (s : Aes.State) (i : Nat) (hi : i < 16) :
    (Aes.mixColumns s)[i] =
      (((0 ^^^ Gf256.mul (#v[2, 1, 1, 3] : Aes.Word)[(i % 4 + 4 - 0) % 4] s[0 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[2, 1, 1, 3] : Aes.Word)[(i % 4 + 4 - 1) % 4] s[1 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[2, 1, 1, 3] : Aes.Word)[(i % 4 + 4 - 2) % 4] s[2 + 4 * (i / 4)])
        ^^^ Gf256.mul (#v[2, 1, 1, 3] : Aes.Word)[(i % 4 + 4 - 3) % 4] s[3 + 4 * (i / 4)] := by
  have hf : List.finRange 4 = [0, 1, 2, 3] := rfl
  simp only [Aes.mixColumns, Aes.ofColumns, Aes.matMul, Aes.column, Vector.getElem_ofFn, hf,
    List.foldl_cons, List.foldl_nil, Gf256.add]
  rfl

local instance : Std.Associative (α := Bool) (· ^^ ·) := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative (α := Bool) (· ^^ ·) := ⟨Bool.xor_comm⟩

theorem vget! {α : Type} [Inhabited α] {n : Nat} (s : Vector α n) (j : Nat) (h : j < n) :
    s[j]! = s[j] := getElem!_pos s j h

theorem mixColumns_bit (s : Aes.State) (i : Nat) (hi : i < 16) (b : Nat) (hb : b < 8) :
    ((Aes.mixColumns s)[i]!).toBitVec.getLsbD b =
      mixbit (fun d => (s[rowshift i d]!).toBitVec) b := by
  rw [getElem!_pos _ i hi, mixColumns_get s i hi]
  obtain ⟨r, c, rfl, hr, hc⟩ : ∃ r c, i = r + 4 * c ∧ r < 4 ∧ c < 4 := ⟨i % 4, i / 4, by omega, by omega, by omega⟩
  have e1 : (r + 4 * c) % 4 = r := by omega
  have e2 : (r + 4 * c) / 4 = c := by omega
  simp only [rowshift, e1, e2, mixbit, x2bit_xor]
  interval_cases r <;>
    simp (config := {decide := true}) only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod,
      Nat.zero_add, Nat.add_zero, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
      List.getElem_cons_zero, mul1_eq, mul3_eq, UInt8.toBitVec_xor, BitVec.getLsbD_xor,
      mul2_bit _ _ hb, UInt8.toBitVec_zero, BitVec.getLsbD_zero, Bool.false_xor] <;>
    simp (disch := omega) only [vget!] <;> ac_rfl


/-- `mixbit` on bits: `g d j` is bit `j` of row `+d`. -/
def x2F (u : Nat → Bool) (b : Nat) : Bool :=
  (decide (1 ≤ b) && u (b - 1)) ^^ (decide (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4) && u 7)

def mixF (g : Nat → Nat → Bool) (b : Nat) : Bool :=
  x2F (fun j => g 0 j ^^ g 1 j) b ^^ g 1 b ^^ g 2 b ^^ g 3 b

theorem mixbit_eq (g : Nat → BitVec 8) (b : Nat) :
    mixbit g b = mixF (fun d j => (g d).getLsbD j) b := by
  simp only [mixbit, mixF, x2bit, x2F, BitVec.getLsbD_xor]

theorem rotR_bit (x : BitVec 64) (k : Nat) (hk : k < 64) (n : Nat) :
    (x.rotateRight k).getLsbD (n % 64) = x.getLsbD ((n + k) % 64) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [Nat.mod_eq_of_lt hk]
  have h64 := Nat.mod_lt n (show 64 > 0 by decide)
  split
  · rename_i h
    rw [show k + n % 64 = (n + k) % 64 by omega]
  · rename_i h
    rw [decide_eq_true h64, Bool.true_and, show n % 64 - (64 - k) = (n + k) % 64 by omega]

theorem rot_bv (x : Std.U64) (s : Std.U32) :
    (core.num.U64.rotate_right x s).bv = x.bv.rotateRight s.val := rfl

theorem ubit (x : Std.U64) (i : Nat) :
    @BitVec.getLsbD (UScalarTy.U64.numBits) (UScalar.bv x) i = (Std.U64.bv x).getLsbD i := rfl

theorem mix_columns_spec (q : Array Std.U64 8#usize) :
    aes.bitsliced.mix_columns q ⦃ r => ∀ b < 8, ∀ p < 64, (word r b).getLsbD p =
      mixF (fun d j => (word q j).getLsbD ((p + 16 * d) % 64)) b ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := arr8 q
  unfold aes.bitsliced.mix_columns
  step*
  intro b hb p hp
  simp only [Array.make_val] at *
  simp only [l8_0, l8_1, l8_2, l8_3, l8_4, l8_5, l8_6, l8_7] at *
  subst q0_post q1_post q2_post q3_post q4_post q5_post q6_post q7_post
  subst i8_post i10_post i12_post i14_post i16_post i18_post i20_post i22_post
  subst i_post i1_post i2_post i3_post i4_post i5_post i6_post i7_post
  have h16 : (16#u32 : Std.U32).val = 16 := rfl
  have h32 : (32#u32 : Std.U32).val = 32 := rfl
  rw [show p = p % 64 from (Nat.mod_eq_of_lt hp).symm]
  simp only [word_make]
  interval_cases b <;>
    simp only [l8!_0, l8!_1, l8!_2, l8!_3, l8!_4, l8!_5, l8!_6, l8!_7, *, rot_bv,
      BitVec.getLsbD_xor, h16, h32, rotR_bit _ 16 (by decide), rotR_bit _ 32 (by decide)] <;>
    simp (config := {decide := true}) only [mixF, x2F, l8!_0, l8!_1, l8!_2, l8!_3, l8!_4, l8!_5,
      l8!_6, l8!_7, Nat.mod_add_mod, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
      Nat.mul_zero, Nat.add_zero, Nat.mod_mod, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.xor_false, Bool.false_xor, ubit] <;> ac_rfl


theorem mixF_congr (g g' : Nat → Nat → Bool) (b : Nat) (hb : b < 8)
    (h : ∀ d < 4, ∀ j < 8, g d j = g' d j) : mixF g b = mixF g' b := by
  simp only [mixF, x2F, h 0 (by omega) _ hb, h 1 (by omega) _ hb, h 2 (by omega) _ hb,
    h 3 (by omega) _ hb, h 0 (by omega) (b - 1) (by omega), h 1 (by omega) (b - 1) (by omega),
    h 0 (by omega) 7 (by omega), h 1 (by omega) 7 (by omega)]

theorem holds_mixColumns (q r : Array Std.U64 8#usize) (B : Nat → Aes.State) (hq : Holds q B)
    (hr : ∀ b < 8, ∀ p < 64, (word r b).getLsbD p =
      mixF (fun d j => (word q j).getLsbD ((p + 16 * d) % 64)) b) :
    Holds r (fun k => Aes.mixColumns (B k)) := by
  intro k hk i hi b hb
  rw [hr b hb _ (by simp only [pos]; omega), mixColumns_bit _ i hi b hb, mixbit_eq]
  apply mixF_congr _ _ b hb
  intro d hd j hj
  have e : (pos k i + 16 * d) % 64 = pos k (rowshift i d) := by
    simp only [pos, rowshift]; interval_cases i <;> interval_cases d <;> omega
  rw [e, hq k hk _ (by simp only [rowshift]; omega) j hj]

end AesGcm.Bitsliced
