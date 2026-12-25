/-
The portable CRC-32 (src/crc32.rs), proved on the extracted code: from any register, `portable`
returns RFC 1952's register after the bytes, without a panic, for every input and every split of it
into calls; and the shipped `crc32` returns RFC 1952's CRC-32 under the kernel's premises.

The proof is linear algebra over GF(2), with no evaluation of the tables. `zb` is one zero bit
through the register, RFC 1952's inner step, and `zs n` is `n` of them; both are xor-linear. The
slicing tables hold each byte after `8 (t + 1)` zero bits, `multiply` multiplies in GF(2)[x] mod the
polynomial, so `power n` is `x^n` and the skip tables move a register past a lane of zero bytes, and
a lane's register is the start moved past the lane plus the lane's own register from zero.
-/
import Inflate.Proofs.Kernels
open Aeneas Aeneas.Std Result ControlFlow

namespace inflate_decoder

/-- RFC 1952's reflected polynomial. -/
def poly : BitVec 32 := 0xedb88320#32

/-- One zero bit through the register: RFC 1952's inner step. -/
def zb (r : BitVec 32) : BitVec 32 := (r >>> 1) ^^^ (if r.getLsbD 0 then poly else 0)

/-- `n` zero bits through the register. -/
def zs (n : Nat) (r : BitVec 32) : BitVec 32 := zb^[n] r

theorem zb_xor (a b : BitVec 32) : zb (a ^^^ b) = zb a ^^^ zb b := by
  unfold zb
  rw [BitVec.ushiftRight_xor_distrib, BitVec.getLsbD_xor]
  generalize a >>> 1 = x
  generalize b >>> 1 = y
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> ext i hi <;>
    simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, ite_true, ite_false,
      BitVec.getElem_xor, Bool.false_eq_true] <;>
    generalize x[i] = p <;> generalize y[i] = q <;> generalize poly[i] = t <;>
    simp <;> cases p <;> cases q <;> cases t <;> simp

theorem zb_zero : zb 0 = 0 := by simp [zb]

theorem zs_xor (n : Nat) (a b : BitVec 32) : zs n (a ^^^ b) = zs n a ^^^ zs n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [zs, Function.iterate_succ_apply] at *; rw [zb_xor, ih]

theorem zs_zero (n : Nat) : zs n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zs, Function.iterate_succ_apply] at *; rw [zb_zero, ih]

theorem zs_add (m n : Nat) (r : BitVec 32) : zs (m + n) r = zs m (zs n r) := by
  simp only [zs, Function.iterate_add_apply]

theorem zs_comm (m n : Nat) (r : BitVec 32) : zs m (zs n r) = zs n (zs m r) := by
  rw [← zs_add, ← zs_add, Nat.add_comm]

theorem zs_succ (n : Nat) (r : BitVec 32) : zs (n + 1) r = zs n (zb r) := by
  simp only [zs, Function.iterate_succ_apply]

theorem zs_succ' (n : Nat) (r : BitVec 32) : zs (n + 1) r = zb (zs n r) := by
  simp only [zs, Function.iterate_succ_apply']

/-- Zero bits shift a register whose low bits are clear. -/
theorem zs_low (k : Nat) (r : BitVec 32) (h : ∀ i < k, r.getLsbD i = false) :
    zs k r = r >>> k := by
  induction k generalizing r with
  | zero => simp [zs]
  | succ k ih =>
    rw [zs_succ]
    have h0 : zb r = r >>> 1 := by
      have := h 0 (by omega)
      simp only [zb, this, Bool.false_eq_true, ite_false]; simp
    rw [h0, ih]
    · rw [← BitVec.shiftRight_add, Nat.add_comm]
    · intro i hi
      simp only [BitVec.getLsbD_ushiftRight]
      exact h (1 + i) (by omega)


/-- A byte as the low byte of a register. -/
abbrev wb (v : BitVec 8) : BitVec 32 := v.setWidth 32

/-- RFC 1952's register after one byte. -/
def cb (c : BitVec 32) (b : BitVec 8) : BitVec 32 := zs 8 (c ^^^ wb b)

/-- RFC 1952's register after a list of bytes. -/
def crcL (c : BitVec 32) (l : List (BitVec 8)) : BitVec 32 := l.foldl cb c

theorem crcL_nil (c : BitVec 32) : crcL c [] = c := rfl

theorem crcL_cons (c : BitVec 32) (b : BitVec 8) (l : List (BitVec 8)) :
    crcL c (b :: l) = crcL (cb c b) l := rfl

theorem crcL_append (c : BitVec 32) (l1 l2 : List (BitVec 8)) :
    crcL c (l1 ++ l2) = crcL (crcL c l1) l2 := List.foldl_append

/-- The register after some bytes is the start moved past them, plus the bytes' own register
from zero. -/
theorem crcL_split (l : List (BitVec 8)) (c : BitVec 32) :
    crcL c l = zs (8 * l.length) c ^^^ crcL 0 l := by
  induction l generalizing c with
  | nil => simp [crcL, zs]
  | cons b l ih =>
    rw [crcL_cons, crcL_cons, ih, ih (cb 0 b)]
    simp only [cb, zs_xor, List.length_cons, Nat.mul_succ, zs_add, zs_zero, BitVec.xor_assoc]
    simp

theorem crcL_zero_cons (b : BitVec 8) (l : List (BitVec 8)) :
    crcL 0 (b :: l) = zs (8 * l.length + 8) (wb b) ^^^ crcL 0 l := by
  rw [crcL_cons, crcL_split, zs_add]
  simp [cb]

/-- Eight bytes, each moved past the bytes after it. -/
theorem crcL_eight (c : BitVec 32) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    crcL c [b0, b1, b2, b3, b4, b5, b6, b7] =
      zs 64 c ^^^ zs 64 (wb b0) ^^^ zs 56 (wb b1) ^^^ zs 48 (wb b2) ^^^ zs 40 (wb b3) ^^^
        zs 32 (wb b4) ^^^ zs 24 (wb b5) ^^^ zs 16 (wb b6) ^^^ zs 8 (wb b7) := by
  rw [crcL_split]
  simp only [crcL_zero_cons, crcL_nil, List.length_cons, List.length_nil]
  simp [BitVec.xor_assoc]

/-- A byte shifted up by `k ≤ 24` comes back down after `k` zero bits. -/
theorem zs_shifted (v : BitVec 8) (k : Nat) (hk : k ≤ 24) : zs k (wb v <<< k) = wb v := by
  rw [zs_low]
  · ext i hi
    simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getLsbD_setWidth]
    rcases Nat.lt_or_ge i 8 with h | h
    · have : k + i < 32 := by omega
      simp [this, h, hi]
    · have : v.getLsbD i = false := BitVec.getLsbD_of_ge v i h
      simp [this]
  · intro i hi
    simp only [BitVec.getLsbD_shiftLeft]
    simp [hi]

/-- Four bytes as a little-endian register. -/
def join4 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  wb b0 ^^^ (wb b1 <<< 8) ^^^ (wb b2 <<< 16) ^^^ (wb b3 <<< 24)

theorem zs_join4 (b0 b1 b2 b3 : BitVec 8) :
    zs 64 (join4 b0 b1 b2 b3) = zs 64 (wb b0) ^^^ zs 56 (wb b1) ^^^ zs 48 (wb b2) ^^^ zs 40 (wb b3) := by
  simp only [join4, zs_xor]
  have h1 : zs 64 (wb b1 <<< 8) = zs 56 (wb b1) := by
    rw [show 64 = 56 + 8 from rfl, zs_add, zs_shifted _ _ (by omega)]
  have h2 : zs 64 (wb b2 <<< 16) = zs 48 (wb b2) := by
    rw [show 64 = 48 + 16 from rfl, zs_add, zs_shifted _ _ (by omega)]
  have h3 : zs 64 (wb b3 <<< 24) = zs 40 (wb b3) := by
    rw [show 64 = 40 + 24 from rfl, zs_add, zs_shifted _ _ (by omega)]
  rw [h1, h2, h3]

/-- A register is its four bytes. -/
theorem join4_bytes (x : BitVec 32) :
    x = join4 (x.setWidth 8) ((x >>> 8).setWidth 8) ((x >>> 16).setWidth 8) ((x >>> 24).setWidth 8) := by
  ext i hi
  simp only [join4, BitVec.getElem_xor, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_eq_getElem hi]
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · simp [h, show i < 16 by omega, show i < 24 by omega]
  · have e : 8 + (i - 8) = i := by omega
    simp [e, h2, show ¬ i < 8 by omega, show i < 24 by omega, show i - 8 < 8 by omega,
      BitVec.getLsbD_eq_getElem hi]
  · have e : 16 + (i - 16) = i := by omega
    simp [e, h2, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show i - 16 < 8 by omega,
      show ¬ i - 8 < 8 by omega,
      BitVec.getLsbD_eq_getElem hi]
  · have e : 24 + (i - 24) = i := by omega
    simp [e, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega,
      show i - 24 < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, BitVec.getLsbD_eq_getElem hi]

theorem and255 (r : BitVec 32) : r &&& 255#32 = wb (r.setWidth 8) := by
  ext i hi
  have h255 : (255#32)[i] = decide (i < 8) := by
    rw [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_ofNat,
      show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth, h255]
  rcases Nat.lt_or_ge i 8 with h | h
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, BitVec.getLsbD_of_ge _ i h]

/-- Eight zero bits move the high bytes down and fold the low byte through a table. -/
theorem zs8_split (r : BitVec 32) : zs 8 r = (r >>> 8) ^^^ zs 8 (r &&& 255#32) := by
  have hr : r = (r &&& 255#32) ^^^ ((r >>> 8) <<< 8) := by
    rw [and255]
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getElem_ushiftRight]
    rcases Nat.lt_or_ge i 8 with h | h
    · simp [h, BitVec.getLsbD_eq_getElem hi]
    · have e : 8 + (i - 8) = i := by omega
      simp [show ¬ i < 8 by omega, e, BitVec.getLsbD_eq_getElem hi]
  conv => lhs; rw [hr]
  rw [zs_xor, BitVec.xor_comm]
  congr 1
  rw [zs_low]
  · ext i hi
    simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have e : 8 + i - 8 = i := by omega
    by_cases h : 8 + i < 32
    · simp [h, e]
    · simp [h]
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  · intro i hi
    simp [BitVec.getLsbD_shiftLeft, hi]

/-- The product of `a` and `b` over the first `n` bits of `a`, bit `31 - k` standing for `x^k`. -/
def mulTo (a b : BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => mulTo a b k ^^^ (if a.getLsbD (31 - k) then zs k b else 0)

theorem mulTo_zs (a b : BitVec 32) (j n : Nat) : mulTo a (zs j b) n = zs j (mulTo a b n) := by
  induction n with
  | zero => show (0 : BitVec 32) = zs j 0; rw [zs_zero]
  | succ n ih =>
    simp only [mulTo, ih, zs_xor]
    split
    · rw [zs_comm]
    · rw [zs_zero]

/-- The unit: `x^0`, the top bit. -/
abbrev e1 : BitVec 32 := BitVec.twoPow 32 31

theorem zs_e1 (k : Nat) (hk : k ≤ 31) : zs k e1 = BitVec.twoPow 32 (31 - k) := by
  rw [zs_low]
  · ext i hi
    simp only [BitVec.getElem_ushiftRight, BitVec.getElem_twoPow, BitVec.getLsbD_twoPow]
    by_cases h : i = 31 - k
    · simp [h]; omega
    · simp [h]; omega
  · intro i hi
    rw [BitVec.getLsbD_twoPow]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega

theorem mulTo_e1_bits (a : BitVec 32) (n : Nat) (hn : n ≤ 32) (i : Nat) (hi : i < 32) :
    (mulTo a e1 n)[i] = (a[i] && decide (32 - n ≤ i)) := by
  induction n with
  | zero => simp [mulTo]; omega
  | succ n ih =>
    simp only [mulTo, BitVec.getElem_xor, ih (by omega), zs_e1 n (by omega)]
    by_cases h : i = 31 - n
    · subst h
      have e1' : decide (32 - n ≤ 31 - n) = false := by simp; omega
      have e2 : decide (32 - (n + 1) ≤ 31 - n) = true := by simp
      rw [e1', e2, ← BitVec.getLsbD_eq_getElem hi]
      by_cases ha : a.getLsbD (31 - n) = true
      · simp only [ha, ite_true, BitVec.getElem_twoPow]; simp
      · simp only [ha]; simp
    · have e : decide (32 - n ≤ i) = decide (32 - (n + 1) ≤ i) := by
        rw [decide_eq_decide]; omega
      rw [e]
      split
      · simp only [BitVec.getElem_twoPow, h, decide_false, Bool.xor_false]
      · simp

theorem mulTo_e1 (a : BitVec 32) : mulTo a e1 32 = a := by
  ext i hi
  rw [mulTo_e1_bits a 32 (by omega) i hi]
  simp

/-- `multiply` is multiplication: by `x^n` it is `n` zero bits. -/
theorem mulTo_power (a : BitVec 32) (n : Nat) : mulTo a (zs n e1) 32 = zs n a := by
  rw [mulTo_zs, mulTo_e1]

/-- RFC 1952's inner step is one zero bit. -/
theorem spec_step (r : UInt32) :
    (if r &&& 1 = 1 then (r >>> 1) ^^^ 3988292384 else r >>> 1).toBitVec = zb r.toBitVec := by
  have hiff : (r &&& 1 = 1) ↔ r.toBitVec.getLsbD 0 = true := by
    rw [← UInt32.toBitVec_inj]
    constructor
    · intro h
      have := congrArg (·.getLsbD 0) h
      simpa using this
    · intro h
      ext i hi
      simp only [UInt32.toBitVec_and]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp [h]
      · simp [BitVec.getElem_and]
        intro; omega
  split
  · rename_i hc
    have h := hiff.mp hc
    simp [zb, h, poly]
  · rename_i hc
    have h' : r.toBitVec[0] = false := by
      rw [← BitVec.getLsbD_eq_getElem]; simpa using (fun h => hc (hiff.mpr h))
    simp [zb, h']

theorem spec_steps (l : List Nat) (u : UInt32) :
    (l.foldl (fun (b : UInt32) (_ : Nat) => if b &&& 1 = 1 then b >>> 1 ^^^ 3988292384 else b >>> 1) u).toBitVec =
      zs l.length u.toBitVec := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, spec_step, List.length_cons, zs_succ]

theorem spec_crcByte (r : UInt32) (b : UInt8) :
    (Inflate.Spec.crcByte r b).toBitVec = zs 8 (r.toBitVec ^^^ wb b.toBitVec) := by
  unfold Inflate.Spec.crcByte
  simp only [Id.run]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp
  change (List.foldl (fun (b : UInt32) (_ : Nat) =>
    if b &&& 1 = 1 then b >>> 1 ^^^ 3988292384 else b >>> 1) (r ^^^ b.toUInt32)
      (List.range' 0 8)).toBitVec = _
  rw [spec_steps]
  simp

/-- Four little-endian bytes are their register. -/
theorem fromLE4 (x0 x1 x2 x3 : BitVec 8) (h : 8 * [x0, x1, x2, x3].length = 32) :
    (BitVec.fromLEBytes [x0, x1, x2, x3]).cast h = join4 x0 x1 x2 x3 := by
  ext j hj
  rw [BitVec.getElem_cast, BitVec.fromLEBytes_getElem _ _ (by simp; omega)]
  simp only [join4, Byte.testBit, ← BitVec.getLsbD_eq_getElem]
  rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ 24 ≤ j) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · have e : j / 8 = 0 := by omega
    have e' : j % 8 = j := by omega
    simp [e, e', h, hj, show j < 16 by omega, show j < 24 by omega, BitVec.testBit_toNat]
  · have e : j / 8 = 1 := by omega
    have e' : j % 8 = j - 8 := by omega
    simp [e, e', h2, hj, show ¬ j < 8 by omega, show j < 24 by omega, show j - 8 < 8 by omega,
      BitVec.getLsbD_of_ge x0 j (by omega), BitVec.testBit_toNat]
  · have e : j / 8 = 2 := by omega
    have e' : j % 8 = j - 16 := by omega
    simp [e, e', h2, show ¬ j < 8 by omega, show ¬ j < 16 by omega, show j - 16 < 8 by omega,
      hj, BitVec.getLsbD_of_ge x0 j (by omega), BitVec.getLsbD_of_ge x1 (j - 8) (by omega),
      BitVec.testBit_toNat]
  · have e : j / 8 = 3 := by omega
    have e' : j % 8 = j - 24 := by omega
    simp [e, e', show ¬ j < 8 by omega, show ¬ j < 16 by omega, show ¬ j < 24 by omega,
      show j - 24 < 8 by omega, hj, BitVec.getLsbD_of_ge x0 j (by omega), BitVec.getLsbD_of_ge x1 (j - 8) (by omega),
      BitVec.getLsbD_of_ge x2 (j - 16) (by omega), BitVec.testBit_toNat]

theorem fromLE4' (x0 x1 x2 x3 : BitVec 8) (l : List (BitVec 8)) (hl : l = [x0, x1, x2, x3])
    (h : 8 * l.length = 32) : (BitVec.fromLEBytes l).cast h = join4 x0 x1 x2 x3 := by
  subst hl; exact fromLE4 x0 x1 x2 x3 h

/-- A register's little-endian bytes. -/
theorem toLE4 (x : BitVec 32) :
    x.toLEBytes = [x.setWidth 8, (x >>> 8).setWidth 8, (x >>> 16).setWidth 8, (x >>> 24).setWidth 8] := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [BitVec.toLEBytes_length] at h1
  ext j hj
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hj (by omega)]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with h | h | h | h <;> subst h <;>
    simp [BitVec.getElem_setWidth] <;> exact (BitVec.getLsbD_eq_getElem (by omega)).symm

/-- The table step on the low byte is one byte of RFC 1952's register. -/
theorem byte_step (c : BitVec 32) (b : BitVec 8) :
    zs 8 (wb (c.setWidth 8 ^^^ b)) ^^^ c >>> 8 = cb c b := by
  have h1 : (c ^^^ wb b) >>> 8 = c >>> 8 := by
    ext i hi
    simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
    simp
  have h2 : (c ^^^ wb b).setWidth 8 = c.setWidth 8 ^^^ b := by
    ext i hi
    simp [BitVec.getElem_setWidth, show i < 32 by omega]
  rw [cb]
  conv => rhs; rw [zs8_split, h1, and255, h2]
  rw [BitVec.xor_comm]


theorem poly_bv : crc32.POLYNOMIAL.bv = poly := by
  unfold crc32.POLYNOMIAL; rfl

theorem shr_ok (v : Std.U32) (n : Std.I32) (h0 : 0 ≤ n.val) (h : n.val < 32) :
    v >>> n = ok ⟨v.bv >>> n.toNat⟩ := by
  have := Std.U32.ShiftRight_IScalar_spec v n h0 (by simpa using h)
  obtain ⟨r, hr, hv⟩ := ok_of_spec this
  rw [hr]; congr 1; exact Std.U32.bv_eq_imp_eq _ _ hv.2

theorem shl_ok (v : Std.U32) (n : Std.I32) (h0 : 0 ≤ n.val) (h : n.val < 32) :
    v <<< n = ok ⟨v.bv <<< n.toNat⟩ := by
  have := Std.U32.ShiftLeft_IScalar_spec v n h0 (by simpa using h)
  obtain ⟨r, hr, hv⟩ := ok_of_spec this
  rw [hr]; congr 1; exact Std.U32.bv_eq_imp_eq _ _ hv.2

theorem and1_eq (v : Std.U32) : (v &&& 1#u32 = 0#u32) ↔ v.bv.getLsbD 0 = false := by
  rw [Std.U32.eq_equiv_bv_eq, UScalar.bv_and]
  constructor
  · intro h
    have := congrArg (·.getLsbD 0) h
    simpa using this
  · intro h
    ext i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp [BitVec.getLsbD_eq_getElem] at h ⊢; simp [h]
    · simp; intro; omega

/-- The extraction's zero-bit step is `zb`. -/
theorem zstep (value : Std.U32) :
    (if value &&& 1#u32 = 0#u32 then value >>> 1#i32
      else do let i1 ← value >>> 1#i32; ok (i1 ^^^ crc32.POLYNOMIAL)) = ok ⟨zb value.bv⟩ := by
  rw [shr_ok value 1#i32 (by simp) (by simp)]
  split
  · rename_i h
    rw [and1_eq] at h
    have h' : value.bv[0] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact h
    simp [zb, h']
  · rename_i h
    rw [and1_eq] at h
    simp only [Bool.not_eq_false] at h
    simp only [bind_ok]
    congr 1
    apply Std.U32.bv_eq_imp_eq
    simp [zb, h, poly_bv]

abbrev BitState := Std.U32 × Std.I32

/-- The table's bit loop runs the remaining zero bits. -/
theorem tables_bits (value : Std.U32) (bit : Std.I32) (h0 : 0 ≤ bit.val) (h8 : bit.val ≤ 8) :
    crc32.TABLES_loop0_loop0 value bit ⦃ r => r.bv = zs (8 - bit.val).toNat value.bv ⦄ := by
  unfold crc32.TABLES_loop0_loop0
  refine loop_run _ (fun x : BitState => (8 - x.2.val).toNat)
    (fun x : BitState => 0 ≤ x.2.val ∧ x.2.val ≤ 8)
    (fun (x : BitState) (r : Std.U32) => r.bv = zs (8 - x.2.val).toNat x.1.bv) ?_ (value, bit) ⟨h0, h8⟩
  rintro ⟨v, b⟩ ⟨hb0, hb8⟩
  dsimp only at hb0 hb8 ⊢
  unfold crc32.TABLES_loop0_loop0.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    rw [zstep]
    simp only [bind_ok]
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, by scalar_tac⟩, by scalar_tac, fun y hy => ?_⟩
    rw [hy]
    have : (8 - b.val).toNat = (8 - bit1.val).toNat + 1 := by scalar_tac
    rw [this, zs_succ]
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : (8 - b.val).toNat = 0 := by scalar_tac
    rw [this]; rfl

abbrev Row := Std.Array Std.U32 256#usize

/-- Entry `i` of table `t`, as a register. -/
def ent {n : Std.Usize} (T : Std.Array Row n) (t i : Nat) : BitVec 32 :=
  ((T.val.getD t (Std.Array.repeat 256#usize 0#u32)).val.getD i 0#u32).bv

theorem ent_eq {n : Std.Usize} (T : Std.Array Row n) (t i : Nat) (ht : t < n.val) (hi : i < 256) :
    ent T t i = ((T.val[t]'(by simp; omega)).val[i]'(by simp; omega)).bv := by
  have h1 : t < T.val.length := by simp; omega
  have h2 : i < (T.val[t]'h1).val.length := by simp; omega
  simp only [ent, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getElem?_eq_getElem h2]

theorem ent_set {n : Std.Usize} (T : Std.Array Row n) (t : Std.Usize) (row : Row) (s i : Nat)
    (ht : t.val < n.val) :
    ent (T.set t row) s i = if s = t.val then (row.val.getD i 0#u32).bv else ent T s i := by
  have hl : T.val.length = n.val := by simp
  simp only [ent, Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : s = t.val
  · subst h; simp [hl, ht]
  · simp [Ne.symm h, h]

theorem row_set (row : Row) (i : Std.Usize) (x : Std.U32) (j : Nat) (hi : i.val < 256) :
    ((row.set i x).val.getD j 0#u32).bv = if j = i.val then x.bv else (row.val.getD j 0#u32).bv := by
  have hl : row.val.length = 256 := by simp
  simp only [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i.val
  · subst h; simp [hl, hi]
  · simp [Ne.symm h, h]

theorem row_getD (T : Std.Array Row n) (t i : Nat) (ht : t < n.val) :
    ((T.val[t]'(by simp; omega)).val.getD i 0#u32).bv = ent T t i := by
  have h1 : t < T.val.length := by simp; omega
  simp only [ent, List.getD_eq_getElem?_getD (l := T.val), List.getElem?_eq_getElem h1, Option.getD_some]

theorem bv_ofNat (k : Std.U32) : BitVec.ofNat 32 k.val = k.bv := by
  rw [show k.val = k.bv.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

abbrev T8 := Std.Array Row 8#usize

/-- Table 0 holds each byte after eight zero bits. -/
def Row0Upto (T : T8) (k : Nat) : Prop := ∀ i < k, ent T 0 i = zs 8 (BitVec.ofNat 32 i)

theorem tables_row0 (T : T8) (index : Std.U32) (hk : index.val ≤ 256) (hinv : Row0Upto T index.val) :
    crc32.TABLES_loop0 T index ⦃ r => Row0Upto r 256 ⦄ := by
  unfold crc32.TABLES_loop0
  refine loop_run _ (fun x : T8 × Std.U32 => 256 - x.2.val)
    (fun x : T8 × Std.U32 => x.2.val ≤ 256 ∧ Row0Upto x.1 x.2.val)
    (fun _ r => Row0Upto r 256) ?_ (T, index) ⟨hk, hinv⟩
  rintro ⟨T, k⟩ ⟨hk, hinv⟩
  dsimp only at hk hinv ⊢
  unfold crc32.TABLES_loop0.body
  split
  · rename_i hlt
    step with tables_bits
    step*
    simp only [Steps]
    have hi : i.val = k.val := by
      rw [i_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    refine ⟨⟨by scalar_tac, fun j hj => ?_⟩, by scalar_tac, fun _ h => h⟩
    rw [index_mut_back_post, a1_post, ent_set _ _ _ _ _ (by simp)]
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, ite_true]
    rw [row_set _ _ _ _ (by scalar_tac), a_post, row_getD T 0 j (by simp)]
    by_cases hj' : j = k.val
    · rw [ite_eq_left (by rw [hi]; exact hj'), value_post, hj', bv_ofNat]
      rfl
    · rw [ite_eq_right (by rw [hi]; exact hj')]
      exact hinv j (by scalar_tac)
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : k.val = 256 := by scalar_tac
    rw [← this]; exact hinv

/-- Table `s` holds each byte after `8 (s + 1)` zero bits. -/
def RowFull {n : Std.Usize} (T : Std.Array Row n) (s : Nat) : Prop :=
  ∀ i < 256, ent T s i = zs (8 * (s + 1)) (BitVec.ofNat 32 i)

theorem tables_row (t : Std.Usize) (ht1 : 1 ≤ t.val) (ht8 : t.val < 8) (T : T8) (index : Std.Usize)
    (hk : index.val ≤ 256) (hfull : ∀ s < t.val, RowFull T s)
    (hinv : ∀ i < index.val, ent T t.val i = zs (8 * (t.val + 1)) (BitVec.ofNat 32 i)) :
    crc32.TABLES_loop1_loop0 T t index ⦃ r => ∀ s ≤ t.val, RowFull r s ⦄ := by
  unfold crc32.TABLES_loop1_loop0
  refine loop_run _ (fun x : T8 × Std.Usize => 256 - x.2.val)
    (fun x : T8 × Std.Usize => x.2.val ≤ 256 ∧ (∀ s < t.val, RowFull x.1 s) ∧
      ∀ i < x.2.val, ent x.1 t.val i = zs (8 * (t.val + 1)) (BitVec.ofNat 32 i))
    (fun _ r => ∀ s ≤ t.val, RowFull r s) ?_ (T, index) ⟨hk, hfull, hinv⟩
  rintro ⟨T, k⟩ ⟨hk, hfull, hinv⟩
  dsimp only at hk hfull hinv ⊢
  unfold crc32.TABLES_loop1_loop0.body
  split
  · rename_i hlt
    step*
    have hk' : k.val < 256 := by scalar_tac
    have h8 : t.val < (8#usize : Std.Usize).val := by simp; omega
    have hprev : previous.bv = zs (8 * t.val) (BitVec.ofNat 32 k.val) := by
      rw [previous_post, a_post, ← ent_eq T i.val k.val (by scalar_tac) hk',
        hfull i.val (by omega) k.val hk']
      congr 1; omega
    have hi2 : i2.val ≤ 255 := by
      rw [i2_post, UScalar.val_and]; exact Nat.and_le_right
    have hi3 : i3.val = i2.val := by
      rw [i3_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have hi4 : i4.bv = zs 8 (previous.bv &&& 255#32) := by
      rw [i4_post, a1_post, ← ent_eq T 0 i3.val (by simp) (by omega),
        hfull 0 (by omega) _ (by omega), hi3, bv_ofNat]
      simp only [i2_post1]
      rfl
    have hi5 : i5.bv = zs (8 * (t.val + 1)) (BitVec.ofNat 32 k.val) := by
      simp only [i5_post1, i1_post1, hi4]
      rw [← zs8_split, hprev, ← zs_add]
      congr 1; omega
    simp only [Steps]
    refine ⟨⟨by scalar_tac, fun s hs j hj => ?_, fun j hj => ?_⟩, by scalar_tac, fun _ h => h⟩
    · rw [index_mut_back_post, ent_set _ _ _ _ _ h8, ite_eq_right (by omega)]
      exact hfull s hs j hj
    · rw [index_mut_back_post, ent_set _ _ _ _ _ h8, ite_eq_left rfl, a3_post, row_set _ _ _ _ hk',
        a2_post, row_getD T t.val j h8]
      by_cases hj' : j = k.val
      · rw [ite_eq_left hj', hi5, hj']
      · rw [ite_eq_right hj']
        exact hinv j (by omega)
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : k.val = 256 := by scalar_tac
    intro s hs
    rcases Nat.lt_or_ge s t.val with h | h
    · exact hfull s h
    · have : s = t.val := by omega
      subst this
      intro i hi; exact hinv i (by omega)

theorem tables_rows (T : T8) (t : Std.Usize) (ht1 : 1 ≤ t.val) (ht8 : t.val ≤ 8)
    (hfull : ∀ s < t.val, RowFull T s) :
    crc32.TABLES_loop1 T t ⦃ r => ∀ s < 8, RowFull r s ⦄ := by
  unfold crc32.TABLES_loop1
  refine loop_run _ (fun x : T8 × Std.Usize => 8 - x.2.val)
    (fun x : T8 × Std.Usize => 1 ≤ x.2.val ∧ x.2.val ≤ 8 ∧ ∀ s < x.2.val, RowFull x.1 s)
    (fun _ r => ∀ s < 8, RowFull r s) ?_ (T, t) ⟨ht1, ht8, hfull⟩
  rintro ⟨T, t⟩ ⟨ht1, ht8, hfull⟩
  dsimp only at ht1 ht8 hfull ⊢
  unfold crc32.TABLES_loop1.body
  have hS : crc32.SLICES.val = 8 := by simp [crc32.SLICES]
  split
  · rename_i hlt
    have ht : t.val < 8 := by scalar_tac
    step with tables_row t ht1 ht T 0#usize (by simp) hfull (fun i hi => by simp at hi)
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, by scalar_tac, fun s hs => ?_⟩, by scalar_tac, fun _ h => h⟩
    exact tables1_post s (by scalar_tac)
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    intro s hs
    exact hfull s (by scalar_tac)

/-- The slicing tables: table `t` holds each byte after `8 (t + 1)` zero bits. -/
theorem tables_spec : crc32.TABLES ⦃ T => ∀ s < 8, RowFull T s ⦄ := by
  unfold crc32.TABLES
  simp only
  apply WP.spec_bind (tables_row0 _ 0#u32 (by simp) (fun i hi => by simp at hi))
  intro T hT
  apply tables_rows T 1#usize (by simp) (by simp)
  intro s hs
  have : s = 0 := by simp at hs; omega
  subst this
  exact hT

/-- `TABLES` evaluates, without a panic, to the slicing tables: entry `i` of table `t` is byte `i`
after `8 (t + 1)` zero bits. -/
theorem tables_ok : ∃ T, crc32.TABLES = ok T ∧
    ∀ t < 8, ∀ i < 256, ent T t i = zs (8 * (t + 1)) (BitVec.ofNat 32 i) :=
  ok_of_spec tables_spec

/-- A table entry: byte `b` after `8 (t + 1)` zero bits. -/
@[step]
theorem table_spec (t : Std.Usize) (b : Std.U8) (ht : t.val < 8) :
    crc32.table t b ⦃ r => r.bv = zs (8 * (t.val + 1)) (wb b.bv) ⦄ := by
  obtain ⟨T, hT, hfull⟩ := ok_of_spec tables_spec
  unfold crc32.table
  rw [hT]
  simp only [bind_ok, massert, show t < 8#usize from by scalar_tac, ite_true, lift]
  have hfrom : (core.convert.num.FromUsizeU8.from b).val = b.val :=
    core.convert.num.FromUsizeU8.from_val_eq b
  have hb : b.val < 256 := by scalar_tac
  step*
  rw [r_post, a1_post, ← ent_eq T t.val _ (by simp; omega) (by rw [hfrom]; exact hb), hfull t.val ht _ (by rw [hfrom]; exact hb), hfrom]
  congr 1
  rw [show b.val = b.bv.toNat from rfl, BitVec.ofNat_toNat]

/-- The registers' bytes of a list of `u8`s. -/
abbrev bvs (l : List Std.U8) : List (BitVec 8) := l.map (·.bv)

theorem list8 {α : Type _} (l : List α) (h : l.length = 8) :
    l = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7]] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

/-- One word through the slicing tables is RFC 1952's register after its eight bytes. -/
@[step]
theorem word_spec (crc : Std.U32) (bytes : Std.Array Std.U8 8#usize) :
    crc32.word crc bytes ⦃ r => r.bv = crcL crc.bv (bvs bytes.val) ⦄ := by
  unfold crc32.word
  step*
  have hb : bytes.val = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    rw [b0_post, b1_post, b2_post, b3_post, b4_post, b5_post, b6_post, b7_post]
    exact list8 _ (by simp)
  have hi : i.bv = join4 b0.bv b1.bv b2.bv b3.bv := by
    rw [i_post]; exact fromLE4' _ _ _ _ _ (by simp) _
  have hl : a.val = [⟨i1.bv.setWidth 8⟩, ⟨(i1.bv >>> 8).setWidth 8⟩, ⟨(i1.bv >>> 16).setWidth 8⟩,
      ⟨(i1.bv >>> 24).setWidth 8⟩] := by
    rw [a_post, toLE4]; rfl
  have hl0 : l0.bv = i1.bv.setWidth 8 := by rw [l0_post]; simp only [hl]; rfl
  have hl1 : l1.bv = (i1.bv >>> 8).setWidth 8 := by rw [l1_post]; simp only [hl]; rfl
  have hl2 : l2.bv = (i1.bv >>> 16).setWidth 8 := by rw [l2_post]; simp only [hl]; rfl
  have hl3 : l3.bv = (i1.bv >>> 24).setWidth 8 := by rw [l3_post]; simp only [hl]; rfl
  have key : zs 64 (wb l0.bv) ^^^ zs 56 (wb l1.bv) ^^^ zs 48 (wb l2.bv) ^^^ zs 40 (wb l3.bv) =
      zs 64 crc.bv ^^^ (zs 64 (wb b0.bv) ^^^ zs 56 (wb b1.bv) ^^^ zs 48 (wb b2.bv) ^^^
        zs 40 (wb b3.bv)) := by
    rw [hl0, hl1, hl2, hl3, ← zs_join4, ← join4_bytes]
    simp only [i1_post1, hi]
    rw [zs_xor, zs_join4, BitVec.xor_comm]
  rw [hb]
  simp only [bvs, List.map_cons, List.map_nil, crcL_eight, UScalar.bv_xor, i14_post1, i12_post1,
    i10_post1, i8_post1, i6_post1, i4_post1, i2_post, i3_post, i5_post, i7_post, i9_post,
    i11_post, i13_post, i15_post, Nat.reduceAdd, Nat.reduceMul]
  have e : ∀ (A B C D E F G H : BitVec 32),
      A ^^^ B ^^^ C ^^^ D ^^^ E ^^^ F ^^^ G ^^^ H = (A ^^^ B ^^^ C ^^^ D) ^^^ (E ^^^ F ^^^ G ^^^ H) := by
    intros; ac_rfl
  rw [e, key]
  ac_rfl

theorem ite_ok {α : Type _} (c : Prop) [Decidable c] (x y : α) :
    (if c then ok x else ok y : Result α) = ok (if c then x else y) := by
  split <;> rfl

theorem and1_bne (v : Std.U32) : (v &&& 1#u32 != 0#u32) = v.bv.getLsbD 0 := by
  by_cases h : v &&& 1#u32 = 0#u32
  · have h' := (and1_eq v).mp h
    rw [h, h']; simp
  · have h' : v.bv.getLsbD 0 = true := by
      have := mt (and1_eq v).mpr h; simpa using this
    rw [h']; simpa using h

abbrev MulState := Std.U32 × Std.U32 × Std.I32

theorem multiply_loop_spec (a b0 : Std.U32) (b product : Std.U32) (bit : Std.I32)
    (h0 : 0 ≤ bit.val) (h32 : bit.val ≤ 32) (hb : b.bv = zs bit.val.toNat b0.bv)
    (hp : product.bv = mulTo a.bv b0.bv bit.val.toNat) :
    crc32.lanes.multiply_loop a b product bit ⦃ r => r.bv = mulTo a.bv b0.bv 32 ⦄ := by
  unfold crc32.lanes.multiply_loop
  refine loop_run _ (fun x : MulState => (32 - x.2.2.val).toNat)
    (fun x : MulState => 0 ≤ x.2.2.val ∧ x.2.2.val ≤ 32 ∧ x.1.bv = zs x.2.2.val.toNat b0.bv ∧
      x.2.1.bv = mulTo a.bv b0.bv x.2.2.val.toNat)
    (fun (_ : MulState) (r : Std.U32) => r.bv = mulTo a.bv b0.bv 32) ?_ (b, product, bit) ⟨h0, h32, hb, hp⟩
  rintro ⟨b, p, k⟩ ⟨hk0, hk32, hb, hp⟩
  dsimp only at hk0 hk32 hb hp ⊢
  unfold crc32.lanes.multiply_loop.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    step*
    simp only [ite_ok, bind_ok, zstep]
    step*
    simp only [Steps]
    have hk1 : bit1.val.toNat = k.val.toNat + 1 := by scalar_tac
    have hc : (i1 &&& 1#u32 != 0#u32) = a.bv.getLsbD (31 - k.val.toNat) := by
      rw [and1_bne]
      simp only [i1_post1, BitVec.getLsbD_ushiftRight]
      congr 1; scalar_tac
    refine ⟨⟨by scalar_tac, by scalar_tac, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
    · show zb b.bv = _
      rw [hk1, zs_succ', ← hb]
    · rw [hk1, mulTo, ← hp, hc]
      split <;> simp [*]
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : k.val.toNat = 32 := by scalar_tac
    rw [hp, this]

/-- `multiply` multiplies: each bit `31 - k` of `a` adds `b` after `k` zero bits. -/
@[step]
theorem multiply_spec (a b : Std.U32) :
    crc32.lanes.multiply a b ⦃ r => r.bv = mulTo a.bv b.bv 32 ⦄ := by
  unfold crc32.lanes.multiply
  exact multiply_loop_spec a b b 0#u32 0#i32 (by simp) (by simp) (by simp [zs]) (by simp [mulTo])

abbrev PowState := Std.Usize × Std.U32 × Std.U32

theorem power_loop_spec (N : Nat) (exponent : Std.Usize) (result square : Std.U32) (R S : Nat)
    (hr : result.bv = zs R e1) (hs : square.bv = zs S e1) (hN : R + S * exponent.val = N) :
    crc32.lanes.power_loop exponent result square ⦃ r => r.bv = zs N e1 ⦄ := by
  unfold crc32.lanes.power_loop
  refine loop_run _ (fun x : PowState => x.1.val)
    (fun x : PowState => ∃ R S : Nat, x.2.1.bv = zs R e1 ∧ x.2.2.bv = zs S e1 ∧ R + S * x.1.val = N)
    (fun (_ : PowState) (r : Std.U32) => r.bv = zs N e1) ?_ (exponent, result, square)
    ⟨R, S, hr, hs, hN⟩
  rintro ⟨x, res, sq⟩ ⟨R, S, hr, hs, hN⟩
  dsimp only at hr hs hN ⊢
  unfold crc32.lanes.power_loop.body
  simp only [lift, bind_ok]
  split
  · rename_i hne
    have hx : x.val ≠ 0 := by
      intro h; have : x = 0#usize := by scalar_tac
      simp [this] at hne
    have hpar : (x &&& 1#usize).val = x.val % 2 := by
      rw [UScalar.val_and]; exact Nat.and_one_is_mod _
    have hsh : (1#i32 : Std.I32).val < (System.Platform.numBits : Int) := by
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    have hsq := mulTo_power (zs S e1) S
    rw [zs_comm] at hsq
    split
    · rename_i hodd
      have hodd' : x.val % 2 = 1 := by
        have : (x &&& 1#usize).val ≠ 0 := by
          intro h0; have : x &&& 1#usize = 0#usize := by scalar_tac
          simp [this] at hodd
        omega
      step*
      simp only [Steps]
      have hrs := mulTo_power (zs R e1) S
      rw [zs_comm, ← zs_add] at hrs
      rw [← zs_add] at hsq
      refine ⟨⟨S + R, S + S, ?_, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
      · rw [result1_post, hr, hs, hrs, Nat.add_comm]
      · rw [square1_post, hs, hsq]
      · have he : exponent1.val = x.val / 2 := by scalar_tac
        have hx2 : x.val = 2 * (x.val / 2) + 1 := by omega
        rw [he, ← hN, hx2]
        simp only [Nat.mul_add_div (by omega : 0 < 2), Nat.add_mul, Nat.mul_add]
        ring_nf
    · rename_i hev
      have hev' : x.val % 2 = 0 := by simpa using hev
      step*
      simp only [Steps]
      rw [← zs_add] at hsq
      refine ⟨⟨R, S + S, hr, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
      · rw [square1_post, hs, hsq]
      · have he : exponent1.val = x.val / 2 := by scalar_tac
        have hx2 : x.val = 2 * (x.val / 2) := by omega
        rw [he, ← hN, hx2]
        simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        ring
  · rename_i heq
    simp only [WP.spec_ok, Steps]
    have : x.val = 0 := by simpa using heq
    rw [this] at hN; rw [hr]; simp at hN; rw [hN]

/-- `power n` is `x^n`: the unit after `n` zero bits. -/
@[step]
theorem power_spec (n : Std.Usize) : crc32.lanes.power n ⦃ r => r.bv = zs n.val e1 ⦄ := by
  unfold crc32.lanes.power
  rw [shl_ok _ _ (by simp) (by simp), shl_ok _ _ (by simp) (by simp)]
  simp only [bind_ok]
  apply power_loop_spec n.val n _ _ 0 1
  · show 1#32 <<< 31 = zs 0 e1
    rw [← BitVec.twoPow_eq]; rfl
  · show 1#32 <<< 30 = zs 1 e1
    rw [zs_e1 1 (by omega), ← BitVec.twoPow_eq]
  · simp

abbrev T4 := Std.Array Row 4#usize

/-- Skip table `t` holds byte `v` in place `t` after `n` zero bits. -/
def SkipRow (n : Nat) (S : T4) (t : Nat) : Prop :=
  ∀ v < 256, ent S t v = zs n (BitVec.ofNat 32 v <<< (8 * t))

theorem skip_row (n : Nat) (shift : Std.U32) (hs : shift.bv = zs n e1) (t : Std.Usize) (ht : t.val < 4)
    (S : T4) (value : Std.U32) (hv : value.val ≤ 256) (hfull : ∀ s < t.val, SkipRow n S s)
    (hinv : ∀ v < value.val, ent S t.val v = zs n (BitVec.ofNat 32 v <<< (8 * t.val))) :
    crc32.lanes.skip_tables_loop0_loop0 shift S t value ⦃ r => ∀ s ≤ t.val, SkipRow n r s ⦄ := by
  unfold crc32.lanes.skip_tables_loop0_loop0
  refine loop_run _ (fun x : T4 × Std.U32 => 256 - x.2.val)
    (fun x : T4 × Std.U32 => x.2.val ≤ 256 ∧ (∀ s < t.val, SkipRow n x.1 s) ∧
      ∀ v < x.2.val, ent x.1 t.val v = zs n (BitVec.ofNat 32 v <<< (8 * t.val)))
    (fun _ r => ∀ s ≤ t.val, SkipRow n r s) ?_ (S, value) ⟨hv, hfull, hinv⟩
  rintro ⟨S, k⟩ ⟨hk, hfull, hinv⟩
  dsimp only at hk hfull hinv ⊢
  unfold crc32.lanes.skip_tables_loop0_loop0.body
  split
  · rename_i hlt
    step*
    have hk' : k.val < 256 := by scalar_tac
    have h4 : t.val < (4#usize : Std.Usize).val := by simp; omega
    have hi3 : i3.val = k.val := by
      rw [i3_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have hi2 : i2.bv = zs n (BitVec.ofNat 32 k.val <<< (8 * t.val)) := by
      rw [i2_post, hs, mulTo_power, bv_ofNat]
      simp only [i1_post1, i_post]
    simp only [Steps]
    refine ⟨⟨by scalar_tac, fun s hs j hj => ?_, fun j hj => ?_⟩, by scalar_tac, fun _ h => h⟩
    · rw [index_mut_back_post, ent_set _ _ _ _ _ h4, ite_eq_right (by omega)]
      exact hfull s hs j hj
    · rw [index_mut_back_post, ent_set _ _ _ _ _ h4, ite_eq_left rfl, a1_post,
        row_set _ _ _ _ (by omega), a_post, row_getD S t.val j h4]
      by_cases hj' : j = k.val
      · rw [ite_eq_left (by omega), hi2, hj']
      · rw [ite_eq_right (by omega)]
        exact hinv j (by scalar_tac)
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : k.val = 256 := by scalar_tac
    intro s hs
    rcases Nat.lt_or_ge s t.val with h | h
    · exact hfull s h
    · have : s = t.val := by omega
      subst this
      intro i hi; exact hinv i (by omega)

theorem skip_rows (n : Nat) (shift : Std.U32) (hs : shift.bv = zs n e1) (S : T4) (t : Std.Usize)
    (ht : t.val ≤ 4) (hfull : ∀ s < t.val, SkipRow n S s) :
    crc32.lanes.skip_tables_loop0 shift S t ⦃ r => ∀ s < 4, SkipRow n r s ⦄ := by
  unfold crc32.lanes.skip_tables_loop0
  refine loop_run _ (fun x : T4 × Std.Usize => 4 - x.2.val)
    (fun x : T4 × Std.Usize => x.2.val ≤ 4 ∧ ∀ s < x.2.val, SkipRow n x.1 s)
    (fun _ r => ∀ s < 4, SkipRow n r s) ?_ (S, t) ⟨ht, hfull⟩
  rintro ⟨S, t⟩ ⟨ht, hfull⟩
  dsimp only at ht hfull ⊢
  unfold crc32.lanes.skip_tables_loop0.body
  split
  · rename_i hlt
    have ht4 : t.val < 4 := by scalar_tac
    step with skip_row n shift hs t ht4 S 0#u32 (by simp) hfull (fun i hi => by simp at hi)
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, fun s hs => ?_⟩, by scalar_tac, fun _ h => h⟩
    exact tables1_post s (by scalar_tac)
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    intro s hs
    exact hfull s (by scalar_tac)

/-- The skip tables for lanes of `lane_bytes` bytes. -/
theorem skip_tables_spec (lane_bytes : Std.Usize) (h : 8 * lane_bytes.val ≤ Usize.max) :
    crc32.lanes.skip_tables lane_bytes ⦃ r => ∀ s < 4, SkipRow (8 * lane_bytes.val) r s ⦄ := by
  unfold crc32.lanes.skip_tables
  step*
  rw [← i_post]
  exact skip_rows i.val shift shift_post _ 0#usize (by simp) (fun s hs => by simp at hs)

/-- Skipping a register through the tables is `n` zero bits. -/
theorem skip_spec (n : Nat) (S : T4) (hS : ∀ s < 4, SkipRow n S s) (crc : Std.U32) :
    crc32.lanes.skip S crc ⦃ r => r.bv = zs n crc.bv ⦄ := by
  unfold crc32.lanes.skip
  step*
  have hf : ∀ x : Std.U8, (core.convert.num.FromUsizeU8.from x).val = x.val :=
    core.convert.num.FromUsizeU8.from_val_eq
  have h0 := hf a1
  have h1 := hf b
  have h2 := hf c
  have h3 := hf d
  simp only [lift, bind_ok]
  step*
  have hl : a.val = [⟨crc.bv.setWidth 8⟩, ⟨(crc.bv >>> 8).setWidth 8⟩, ⟨(crc.bv >>> 16).setWidth 8⟩,
      ⟨(crc.bv >>> 24).setWidth 8⟩] := by
    rw [a_post, toLE4]; rfl
  have ha1 : a1.bv = crc.bv.setWidth 8 := by rw [a1_post]; simp only [hl]; rfl
  have hb : b.bv = (crc.bv >>> 8).setWidth 8 := by rw [b_post]; simp only [hl]; rfl
  have hc : c.bv = (crc.bv >>> 16).setWidth 8 := by rw [c_post]; simp only [hl]; rfl
  have hd : d.bv = (crc.bv >>> 24).setWidth 8 := by rw [d_post]; simp only [hl]; rfl
  have hu : ∀ x : Std.U8, BitVec.ofNat 32 x.val = wb x.bv := fun x => BitVec.ofNat_toNat _ _
  have hx : ∀ x : Std.U8, x.val < 256 := fun x => by scalar_tac
  have e0 : i1.bv = zs n (wb a1.bv) := by
    rw [i1_post, a2_post, ← ent_eq S 0 _ (by simp) (by rw [h0]; exact hx _), hS 0 (by omega) _
      (by rw [h0]; exact hx _), h0, hu]
    simp
  have e1' : i3.bv = zs n (wb b.bv <<< 8) := by
    rw [i3_post, a3_post, ← ent_eq S 1 _ (by simp) (by rw [h1]; exact hx _), hS 1 (by omega) _
      (by rw [h1]; exact hx _), h1, hu]
  have e2 : i6.bv = zs n (wb c.bv <<< 16) := by
    rw [i6_post, a4_post, ← ent_eq S 2 _ (by simp) (by rw [h2]; exact hx _), hS 2 (by omega) _
      (by rw [h2]; exact hx _), h2, hu]
  have e3 : i9.bv = zs n (wb d.bv <<< 24) := by
    rw [i9_post, a5_post, ← ent_eq S 3 _ (by simp) (by rw [h3]; exact hx _), hS 3 (by omega) _
      (by rw [h3]; exact hx _), h3, hu]
  simp only [UScalar.bv_xor]
  simp only [e0, e1', e2, e3, ha1, hb, hc, hd]
  rw [← zs_xor, ← zs_xor, ← zs_xor]
  conv => rhs; rw [join4_bytes crc.bv]
  rfl

/-- `SKIP_TABLES` evaluates, without a panic, to tables whose entry `v` of table `t` is byte `v` in
place `t` after a lane, 512 bytes, of zero bits. -/
theorem skip_tables_ok : ∃ S, crc32.lanes.SKIP_TABLES = ok S ∧
    ∀ t < 4, ∀ v < 256, ent S t v = zs 4096 (BitVec.ofNat 32 v <<< (8 * t)) := by
  have hL : crc32.lanes.LANE_BYTES = 512#usize := by unfold crc32.lanes.LANE_BYTES; rfl
  obtain ⟨S, hS, hrows⟩ := ok_of_spec (skip_tables_spec crc32.lanes.LANE_BYTES (by
    rw [hL]; scalar_tac))
  rw [hL] at hrows
  exact ⟨S, by unfold crc32.lanes.SKIP_TABLES; exact hS, hrows⟩

/-- `SKIP_WIDE_TABLES` evaluates, without a panic, to tables whose entry `v` of table `t` is byte
`v` in place `t` after a wide lane, 1024 bytes, of zero bits. -/
theorem skip_wide_tables_ok : ∃ S, crc32.lanes.SKIP_WIDE_TABLES = ok S ∧
    ∀ t < 4, ∀ v < 256, ent S t v = zs 8192 (BitVec.ofNat 32 v <<< (8 * t)) := by
  have hL : crc32.lanes.WIDE_LANE_BYTES = 1024#usize := by
    unfold crc32.lanes.WIDE_LANE_BYTES; rfl
  obtain ⟨S, hS, hrows⟩ := ok_of_spec (skip_tables_spec crc32.lanes.WIDE_LANE_BYTES (by
    rw [hL]; scalar_tac))
  rw [hL] at hrows
  exact ⟨S, by unfold crc32.lanes.SKIP_WIDE_TABLES; exact hS, hrows⟩

/-- Skipping a lane is 512 bytes of zero bits. -/
@[step]
theorem skip_lane_spec (crc : Std.U32) :
    crc32.lanes.skip_lane crc ⦃ r => r.bv = zs 4096 crc.bv ⦄ := by
  have hL : crc32.lanes.LANE_BYTES = 512#usize := by unfold crc32.lanes.LANE_BYTES; rfl
  obtain ⟨S, hS, hrows⟩ := ok_of_spec (skip_tables_spec crc32.lanes.LANE_BYTES (by
    rw [hL]; scalar_tac))
  unfold crc32.lanes.skip_lane
  have hT : crc32.lanes.SKIP_TABLES = ok S := by unfold crc32.lanes.SKIP_TABLES; exact hS
  rw [hT, bind_ok]
  rw [hL] at hrows
  exact skip_spec _ S hrows crc

/-- Skipping a wide lane is 1024 bytes of zero bits. -/
@[step]
theorem skip_wide_lane_spec (crc : Std.U32) :
    crc32.lanes.skip_wide_lane crc ⦃ r => r.bv = zs 8192 crc.bv ⦄ := by
  have hL : crc32.lanes.WIDE_LANE_BYTES = 1024#usize := by
    unfold crc32.lanes.WIDE_LANE_BYTES; rfl
  obtain ⟨S, hS, hrows⟩ := ok_of_spec (skip_tables_spec crc32.lanes.WIDE_LANE_BYTES (by
    rw [hL]; scalar_tac))
  unfold crc32.lanes.skip_wide_lane
  have hT : crc32.lanes.SKIP_WIDE_TABLES = ok S := by
    unfold crc32.lanes.SKIP_WIDE_TABLES; exact hS
  rw [hT, bind_ok]
  rw [hL] at hrows
  exact skip_spec _ S hrows crc

abbrev Word := Std.Array Std.U8 8#usize

/-- The bytes of a list of words, in order. -/
def wbytes (ws : List Word) : List (BitVec 8) := (ws.map (fun w => bvs w.val)).flatten

theorem wbytes_append (a b : List Word) : wbytes (a ++ b) = wbytes a ++ wbytes b := by
  simp [wbytes]

theorem wbytes_length (ws : List Word) : (wbytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => simp [wbytes]
  | cons w ws ih =>
    simp only [wbytes, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
    rw [ih]; simp [bvs]; ring

theorem crcL_seg_succ (c : BitVec 32) (ws : List Word) (s k : Nat) (h : s + k < ws.length) :
    crcL c (wbytes ((ws.drop s).take (k + 1))) =
      crcL (crcL c (wbytes ((ws.drop s).take k))) (bvs (ws[s + k]'h).val) := by
  have hk : k < (ws.drop s).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wbytes_append,
    crcL_append]
  simp [wbytes, List.getElem_drop]

/-- Two runs of words: the first's register moved past the second, plus the second's. -/
theorem crcL_lanes (c : BitVec 32) (ws : List Word) (m n : Nat) (h : m + n ≤ ws.length) :
    crcL c (wbytes (ws.take (m + n))) =
      zs (64 * n) (crcL c (wbytes (ws.take m))) ^^^ crcL 0 (wbytes ((ws.drop m).take n)) := by
  rw [List.take_add, wbytes_append, crcL_append, crcL_split, wbytes_length]
  congr 2
  simp; omega

theorem lane_words_ok : crc32.block_words.LANE_WORDS = ok 64#usize := by
  unfold crc32.block_words.LANE_WORDS crc32.lanes.LANE_BYTES crc32.SLICES; rfl

theorem wide_lane_words_ok : crc32.WIDE_LANE_WORDS = ok 128#usize := by
  unfold crc32.WIDE_LANE_WORDS crc32.lanes.WIDE_LANE_BYTES crc32.SLICES; rfl

abbrev BlockState := Std.U32 × Std.U32 × Std.U32 × Std.Usize

/-- What the three lanes hold after `k` words each. -/
def LanesAt (c : BitVec 32) (ws : List Word) (k : Nat) (x : Std.U32 × Std.U32 × Std.U32) : Prop :=
  x.1.bv = crcL c (wbytes (ws.take k)) ∧ x.2.1.bv = crcL 0 (wbytes ((ws.drop 64).take k)) ∧
    x.2.2.bv = crcL 0 (wbytes ((ws.drop 128).take k))

theorem block_loop_spec (c : BitVec 32) (words : Slice Word) (hw : words.length = 192)
    (crc one two : Std.U32) (at0 : Std.Usize) (hk : at0.val ≤ 64)
    (hinv : LanesAt c words.val at0.val (crc, one, two)) :
    crc32.block_words_loop 64#usize words crc one two at0 ⦃ r => LanesAt c words.val 64 r ⦄ := by
  unfold crc32.block_words_loop
  refine loop_run _ (fun x : BlockState => 64 - x.2.2.2.val)
    (fun x : BlockState => x.2.2.2.val ≤ 64 ∧ LanesAt c words.val x.2.2.2.val (x.1, x.2.1, x.2.2.1))
    (fun (_ : BlockState) r => LanesAt c words.val 64 r) ?_ (crc, one, two, at0) ⟨hk, hinv⟩
  rintro ⟨c1, o1, t1, k⟩ ⟨hk, h1, h2, h3⟩
  dsimp only at hk h1 h2 h3 ⊢
  unfold crc32.block_words_loop.body
  split
  · rename_i hlt
    have hk' : k.val < 64 := by scalar_tac
    have hl : words.val.length = 192 := hw
    step*
    simp only [Steps]
    have hat : at1.val = k.val + 1 := by scalar_tac
    refine ⟨⟨by scalar_tac, ?_, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
    · rw [hat, crc1_post, h1]
      have := crcL_seg_succ c words.val 0 k.val (by omega)
      simp only [List.drop_zero, Nat.zero_add] at this
      rw [this, a_post]
    · rw [hat, one1_post, h2, crcL_seg_succ 0 words.val 64 k.val (by omega), a1_post]
      congr 3; scalar_tac
    · rw [hat, two1_post, h3, crcL_seg_succ 0 words.val 128 k.val (by omega), a2_post]
      congr 3; scalar_tac
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : k.val = 64 := by scalar_tac
    rw [this] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

/-- Three lanes of 64 words, run side by side and joined, are the register after all of them. -/
theorem block_words_spec (crc : Std.U32) (words : Slice Word) (hw : words.length = 192) :
    crc32.block_words crc words ⦃ r => r.bv = crcL crc.bv (wbytes words.val) ⦄ := by
  unfold crc32.block_words
  rw [lane_words_ok]
  simp only [bind_ok, Slice.len]
  have h3 : crc32.LANES.val = 3 := by simp [crc32.LANES]
  step*
  have hl : words.val.length = 192 := hw
  apply WP.spec_bind (block_loop_spec crc.bv words hw crc 0#u32 0#u32 0#usize (by simp)
    ⟨by simp [wbytes, crcL_nil], by simp [wbytes, crcL_nil], by simp [wbytes, crcL_nil]⟩)
  rintro ⟨c1, one, two⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  step*
  simp only [UScalar.bv_xor]
  have e1 := crcL_lanes crc.bv words.val 64 64 (by omega)
  have e2 := crcL_lanes crc.bv words.val 128 64 (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMul] at e1 e2
  rw [List.take_of_length_le (by omega)] at e2
  rw [e2, e1]
  simp only [i4_post, crc2_post1, i3_post, h1, h2, h3]

theorem chunks_flatten {T : Type _} (n : Std.Usize) (hn : 0 < n.val) (l : List T) :
    ((chunksOf n hn l).map (·.val)).flatten = l.take (l.length / n.val * n.val) := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    unfold chunksOf
    split
    · rename_i hle
      simp only [List.map_cons, List.flatten_cons, Std.Array.make_val]
      rw [ih (l.length - n.val) (by omega) (l.drop n.val) (by simp)]
      have e : l.length / n.val * n.val = n.val + (l.length - n.val) / n.val * n.val := by
        have : l.length = (l.length - n.val) + n.val := by omega
        conv => lhs; rw [this]
        rw [Nat.add_div_right _ hn, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [← h, e, List.take_add]
    · rename_i hlt
      simp only [List.map_nil, List.flatten_nil]
      have : l.length / n.val * n.val = 0 := by
        rw [Nat.div_eq_of_lt (by omega)]; simp
      rw [← h, this, List.take_zero]

theorem wbytes_chunks (l : List Std.U8) (hn : 0 < (8#usize : Std.Usize).val) :
    wbytes (chunksOf 8#usize hn l) = bvs (l.take (l.length / 8 * 8)) := by
  have := chunks_flatten 8#usize hn l
  simp only [show (8#usize : Std.Usize).val = 8 from rfl] at this
  rw [← this, wbytes, bvs, List.map_flatten, List.map_map]
  rfl

/-- A block of three lanes. -/
@[step]
theorem block_spec (crc : Std.U32) (block : Std.Array Std.U8 1536#usize) :
    crc32.block crc block ⦃ r => r.bv = crcL crc.bv (bvs block.val) ⦄ := by
  unfold crc32.block
  have h8 : 0 < (8#usize : Std.Usize).val := by simp
  simp only [lift, bind_ok, core.slice.Slice.as_chunks, dite_eq_left h8, Array.to_slice]
  have hl : block.val.length = 1536 := by simp
  apply WP.spec_mono (block_words_spec crc _ (by
    simp [Slice.length, Slice.from_val, chunksOf_length, hl]))
  intro r hr
  rw [hr, Slice.from_val, wbytes_chunks]
  simp only [Slice.from_val]
  rw [hl, List.take_of_length_le (by omega)]

abbrev C7 := Std.Array Std.U32 7#usize

/-- Lane `l`'s register. -/
def lane7 (a : C7) (l : Nat) : BitVec 32 := (a.val.getD l 0#u32).bv

theorem lane7_eq (a : C7) (l : Nat) (h : l < 7) : lane7 a l = (a.val[l]'(by simp; omega)).bv := by
  simp [lane7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : l < a.val.length)]

theorem lane7_set (a : C7) (i : Std.Usize) (x : Std.U32) (l : Nat) (hi : i.val < 7) :
    lane7 (a.set i x) l = if l = i.val then x.bv else lane7 a l := by
  have hl : a.val.length = 7 := by simp
  simp only [lane7, Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : l = i.val
  · subst h; simp [hl, hi]
  · simp [Ne.symm h, h]

/-- Where lane `l` starts: lane 0 from the register, the others from zero. -/
def init7 (c : BitVec 32) (l : Nat) : BitVec 32 := if l = 0 then c else 0

/-- Lane `l` after its first `k` words. -/
def laneAt (c : BitVec 32) (ws : List Word) (l k : Nat) : BitVec 32 :=
  crcL (init7 c l) (wbytes ((ws.drop (128 * l)).take k))

abbrev WideInner := C7 × Std.Usize

theorem wide_inner_spec (c : BitVec 32) (words : Slice Word) (hw : words.length = 896)
    (k : Std.Usize) (hk : k.val < 128) (crcs : C7) (lane : Std.Usize) (hl : lane.val ≤ 7)
    (hinv : ∀ l < 7, lane7 crcs l = laneAt c words.val l (if l < lane.val then k.val + 1 else k.val)) :
    crc32.wide_words_loop0_loop0 128#usize words crcs k lane ⦃ r =>
      ∀ l < 7, lane7 r l = laneAt c words.val l (k.val + 1) ⦄ := by
  unfold crc32.wide_words_loop0_loop0
  refine loop_run _ (fun x : WideInner => 7 - x.2.val)
    (fun x : WideInner => x.2.val ≤ 7 ∧ ∀ l < 7, lane7 x.1 l =
      laneAt c words.val l (if l < x.2.val then k.val + 1 else k.val))
    (fun (_ : WideInner) r => ∀ l < 7, lane7 r l = laneAt c words.val l (k.val + 1)) ?_
    (crcs, lane) ⟨hl, hinv⟩
  rintro ⟨a, j⟩ ⟨hj, hinv⟩
  dsimp only at hj hinv ⊢
  unfold crc32.wide_words_loop0_loop0.body
  have h7 : crc32.WIDE_LANES.val = 7 := by simp [crc32.WIDE_LANES]
  have hlen : words.val.length = 896 := hw
  split
  · rename_i hlt
    have hj7 : j.val < 7 := by scalar_tac
    have hidx : j.val * 128 + k.val < 896 := by omega
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, fun l hl => ?_⟩, by scalar_tac, fun _ h => h⟩
    rw [a1_post, lane7_set _ _ _ _ hj7]
    have hj1 : lane1.val = j.val + 1 := by scalar_tac
    by_cases hlj : l = j.val
    · rw [ite_eq_left hlj, ite_eq_left (by omega), i4_post, i1_post, ← lane7_eq _ _ hj7, hinv j.val hj7,
        ite_eq_right (by omega), laneAt, laneAt, hlj]
      rw [crcL_seg_succ _ words.val (128 * j.val) k.val (by omega), a_post]
      have hi3 : i3.val = 128 * j.val + k.val := by scalar_tac
      simp only [hi3]
    · rw [ite_eq_right hlj, hinv l hl]
      congr 1
      by_cases h : l < j.val
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : j.val = 7 := by scalar_tac
    intro l hl
    rw [hinv l hl, ite_eq_left (by omega)]

abbrev WideOuter := C7 × Std.Usize

theorem wide_outer_spec (c : BitVec 32) (words : Slice Word) (hw : words.length = 896)
    (crcs : C7) (k : Std.Usize) (hk : k.val ≤ 128)
    (hinv : ∀ l < 7, lane7 crcs l = laneAt c words.val l k.val) :
    crc32.wide_words_loop0 128#usize words crcs k ⦃ r =>
      ∀ l < 7, lane7 r l = laneAt c words.val l 128 ⦄ := by
  unfold crc32.wide_words_loop0
  refine loop_run _ (fun x : WideOuter => 128 - x.2.val)
    (fun x : WideOuter => x.2.val ≤ 128 ∧ ∀ l < 7, lane7 x.1 l = laneAt c words.val l x.2.val)
    (fun (_ : WideOuter) r => ∀ l < 7, lane7 r l = laneAt c words.val l 128) ?_
    (crcs, k) ⟨hk, hinv⟩
  rintro ⟨a, k⟩ ⟨hk, hinv⟩
  dsimp only at hk hinv ⊢
  unfold crc32.wide_words_loop0.body
  split
  · rename_i hlt
    have hk' : k.val < 128 := by scalar_tac
    step with wide_inner_spec c words hw k hk' a 0#usize (by simp) (fun l hl => by
      rw [hinv l hl, ite_eq_right (by simp)])
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, fun l hl => ?_⟩, by scalar_tac, fun _ h => h⟩
    rw [crcs1_post l hl]
    congr 1; scalar_tac
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : k.val = 128 := by scalar_tac
    intro l hl; rw [hinv l hl, this]

theorem wide_join_spec (c : BitVec 32) (words : Slice Word) (hw : words.length = 896) (crcs : C7)
    (hfull : ∀ l < 7, lane7 crcs l = laneAt c words.val l 128) (crc : Std.U32) (lane : Std.Usize)
    (h1 : 1 ≤ lane.val) (h7 : lane.val ≤ 7) (hc : crc.bv = crcL c (wbytes (words.val.take (128 * lane.val)))) :
    crc32.wide_words_loop1 crcs crc lane ⦃ r => r.bv = crcL c (wbytes words.val) ⦄ := by
  unfold crc32.wide_words_loop1
  refine loop_run _ (fun x : Std.U32 × Std.Usize => 7 - x.2.val)
    (fun x : Std.U32 × Std.Usize => 1 ≤ x.2.val ∧ x.2.val ≤ 7 ∧
      x.1.bv = crcL c (wbytes (words.val.take (128 * x.2.val))))
    (fun (_ : Std.U32 × Std.Usize) (r : Std.U32) => r.bv = crcL c (wbytes words.val)) ?_
    (crc, lane) ⟨h1, h7, hc⟩
  rintro ⟨crc, j⟩ ⟨h1, h7, hc⟩
  dsimp only at h1 h7 hc ⊢
  unfold crc32.wide_words_loop1.body
  have hW : crc32.WIDE_LANES.val = 7 := by simp [crc32.WIDE_LANES]
  have hlen : words.val.length = 896 := hw
  split
  · rename_i hlt
    have hj7 : j.val < 7 := by scalar_tac
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac, fun _ h => h⟩
    have hj1 : lane1.val = j.val + 1 := by scalar_tac
    have e := crcL_lanes c words.val (128 * j.val) 128 (by omega)
    rw [hj1, show 128 * (j.val + 1) = 128 * j.val + 128 by ring, e]
    simp only [crc1_post1, i_post, i1_post, hc]
    simp only [(lane7_eq _ _ hj7).symm]
    rw [hfull j.val hj7, laneAt, init7, ite_eq_right (by omega)]
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : j.val = 7 := by scalar_tac
    rw [hc, this, List.take_of_length_le (by omega)]

/-- Seven wide lanes of 128 words, run side by side and joined. -/
theorem wide_words_spec (crc : Std.U32) (words : Slice Word) (hw : words.length = 896) :
    crc32.wide_words crc words ⦃ r => r.bv = crcL crc.bv (wbytes words.val) ⦄ := by
  unfold crc32.wide_words
  rw [wide_lane_words_ok]
  simp only [bind_ok, Slice.len]
  have hW : crc32.WIDE_LANES.val = 7 := by simp [crc32.WIDE_LANES]
  have hlen : words.val.length = 896 := hw
  step*
  apply WP.spec_bind (wide_outer_spec crc.bv words hw _ 0#usize (by simp) (fun l hl => by
    rw [a_post, lane7_set _ _ _ _ (by simp), laneAt, init7]
    simp only [show (0#usize : Std.Usize).val = 0 from rfl]
    by_cases h : l = 0
    · subst h; simp [wbytes, crcL_nil]
    · rw [ite_eq_right h, ite_eq_right h]
      have hz : lane7 (Std.Array.repeat 7#usize 0#u32) l = 0#32 := by
        simp only [lane7, Std.Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      rw [hz]; rfl))
  intro crcs1 hcrcs
  step*
  apply wide_join_spec crc.bv words hw crcs1 hcrcs crc1 1#usize (by simp) (by simp)
  rw [crc1_post]
  simp only [(lane7_eq _ _ (by omega : 0 < 7)).symm]
  rw [hcrcs 0 (by omega), laneAt, init7, ite_eq_left rfl]
  simp

/-- A wide block of seven lanes. -/
@[step]
theorem wide_block_spec (crc : Std.U32) (block : Std.Array Std.U8 7168#usize) :
    crc32.wide_block crc block ⦃ r => r.bv = crcL crc.bv (bvs block.val) ⦄ := by
  unfold crc32.wide_block
  have h8 : 0 < (8#usize : Std.Usize).val := by simp
  simp only [lift, bind_ok, core.slice.Slice.as_chunks, dite_eq_left h8, Array.to_slice]
  have hl : block.val.length = 7168 := by simp
  apply WP.spec_mono (wide_words_spec crc _ (by
    simp [Slice.length, Slice.from_val, chunksOf_length, hl]))
  intro r hr
  rw [hr, Slice.from_val, wbytes_chunks]
  simp only [Slice.from_val]
  rw [hl, List.take_of_length_le (by omega)]

/-- The bytes of a list of chunks, in order. -/
def cbytes {n : Std.Usize} (bs : List (Std.Array Std.U8 n)) : List (BitVec 8) :=
  (bs.map (fun b => bvs b.val)).flatten

theorem cbytes_chunks {n : Std.Usize} (hn : 0 < n.val) (l : List Std.U8) :
    cbytes (chunksOf n hn l) = bvs (l.take (l.length / n.val * n.val)) := by
  rw [← chunks_flatten n hn l, cbytes, bvs, List.map_flatten, List.map_map]
  rfl

theorem crcL_cbytes_succ {n : Std.Usize} (c : BitVec 32) (bs : List (Std.Array Std.U8 n)) (k : Nat)
    (h : k < bs.length) :
    crcL c (cbytes (bs.take (k + 1))) = crcL (crcL c (cbytes (bs.take k))) (bvs (bs[k]'h).val) := by
  simp only [cbytes]
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append,
    List.flatten_append, crcL_append]
  simp

theorem cbytes_all {n : Std.Usize} (bs : List (Std.Array Std.U8 n)) (k : Nat) (h : bs.length ≤ k) :
    cbytes (bs.take k) = cbytes bs := by rw [List.take_of_length_le h]

/-- The wide blocks' loop. -/
theorem portable_wide_spec (c : BitVec 32) (blocks : Slice (Std.Array Std.U8 7168#usize))
    (crc : Std.U32) (k : Std.Usize) (hk : k.val ≤ blocks.length)
    (hc : crc.bv = crcL c (cbytes (blocks.val.take k.val))) :
    crc32.portable_loop0 blocks crc k ⦃ r => r.bv = crcL c (cbytes blocks.val) ⦄ := by
  unfold crc32.portable_loop0
  refine loop_run _ (fun x : Std.U32 × Std.Usize => blocks.length - x.2.val)
    (fun x : Std.U32 × Std.Usize => x.2.val ≤ blocks.length ∧
      x.1.bv = crcL c (cbytes (blocks.val.take x.2.val)))
    (fun (_ : Std.U32 × Std.Usize) (r : Std.U32) => r.bv = crcL c (cbytes blocks.val)) ?_
    (crc, k) ⟨hk, hc⟩
  rintro ⟨crc, k⟩ ⟨hk, hc⟩
  dsimp only at hk hc ⊢
  unfold crc32.portable_loop0.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hkl : k.val < blocks.val.length := by scalar_tac
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac, fun _ h => h⟩
    have : at1.val = k.val + 1 := by scalar_tac
    rw [this, crcL_cbytes_succ _ _ _ hkl, ← hc, crc1_post, a_post]
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    rw [hc, cbytes_all _ _ (by scalar_tac)]

/-- The blocks' loop. -/
theorem portable_block_spec (c : BitVec 32) (blocks : Slice (Std.Array Std.U8 1536#usize))
    (crc : Std.U32) (k : Std.Usize) (hk : k.val ≤ blocks.length)
    (hc : crc.bv = crcL c (cbytes (blocks.val.take k.val))) :
    crc32.portable_loop1 crc k blocks ⦃ r => r.bv = crcL c (cbytes blocks.val) ⦄ := by
  unfold crc32.portable_loop1
  refine loop_run _ (fun x : Std.U32 × Std.Usize => blocks.length - x.2.val)
    (fun x : Std.U32 × Std.Usize => x.2.val ≤ blocks.length ∧
      x.1.bv = crcL c (cbytes (blocks.val.take x.2.val)))
    (fun (_ : Std.U32 × Std.Usize) (r : Std.U32) => r.bv = crcL c (cbytes blocks.val)) ?_
    (crc, k) ⟨hk, hc⟩
  rintro ⟨crc, k⟩ ⟨hk, hc⟩
  dsimp only at hk hc ⊢
  unfold crc32.portable_loop1.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hkl : k.val < blocks.val.length := by scalar_tac
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac, fun _ h => h⟩
    have : at1.val = k.val + 1 := by scalar_tac
    rw [this, crcL_cbytes_succ _ _ _ hkl, ← hc, crc1_post, a_post]
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    rw [hc, cbytes_all _ _ (by scalar_tac)]

abbrev RangeState := core.ops.range.Range Std.Usize × Std.U32

/-- The words' loop. -/
theorem portable_words_spec (c : BitVec 32) (words : Slice Word)
    (iter : core.ops.range.Range Std.Usize) (crc : Std.U32) (he : iter.end.val = words.length)
    (hs : iter.start.val ≤ words.length)
    (hc : crc.bv = crcL c (wbytes (words.val.take iter.start.val))) :
    crc32.portable_loop2 iter crc words ⦃ r => r.bv = crcL c (wbytes words.val) ⦄ := by
  unfold crc32.portable_loop2
  refine loop_run _ (fun x : RangeState => words.length - x.1.start.val)
    (fun x : RangeState => x.1.end.val = words.length ∧ x.1.start.val ≤ words.length ∧
      x.2.bv = crcL c (wbytes (words.val.take x.1.start.val)))
    (fun (_ : RangeState) (r : Std.U32) => r.bv = crcL c (wbytes words.val)) ?_
    (iter, crc) ⟨he, hs, hc⟩
  rintro ⟨it, crc⟩ ⟨he, hs, hc⟩
  dsimp only at he hs hc ⊢
  unfold crc32.portable_loop2.body
  step with core.iter.range.IteratorRange.next_UScalar_spec
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) it as ⟨o, it1, ho, he1⟩
  split
  · simp only [WP.spec_ok, Steps]
    have : ¬ it.start.val < it.end.val := by
      intro h; rw [ite_eq_left h] at ho; exact absurd ho.1 (by simp)
    rw [hc, List.take_of_length_le (by simp [Slice.length] at he; omega)]
  · rename_i k
    have hlt : it.start.val < it.end.val := by
      by_contra h; rw [ite_eq_right h] at ho; exact absurd ho.1 (by simp)
    rw [ite_eq_left hlt] at ho
    obtain ⟨hk', hs1⟩ := ho
    simp only [Option.some.injEq] at hk'
    subst hk'
    have hkl : it.start.val < words.val.length := by simp [Slice.length] at he; omega
    step*
    simp only [Steps]
    refine ⟨⟨by rw [he1, he], by omega, ?_⟩, by omega, fun _ h => h⟩
    rw [hs1, crc1_post, hc, a_post]
    have := crcL_seg_succ c words.val 0 it.start.val (by omega)
    simp only [List.drop_zero, Nat.zero_add] at this
    rw [this]

/-- The bytes' loop: one byte at a time through table 0. -/
theorem portable_bytes_spec (c : BitVec 32) (rest : Slice Std.U8) (crc : Std.U32) (k : Std.Usize)
    (hk : k.val ≤ rest.length) (hc : crc.bv = crcL c (bvs (rest.val.take k.val))) :
    crc32.portable_loop3 crc k rest ⦃ r => r.bv = crcL c (bvs rest.val) ⦄ := by
  unfold crc32.portable_loop3
  refine loop_run _ (fun x : Std.U32 × Std.Usize => rest.length - x.2.val)
    (fun x : Std.U32 × Std.Usize => x.2.val ≤ rest.length ∧
      x.1.bv = crcL c (bvs (rest.val.take x.2.val)))
    (fun (_ : Std.U32 × Std.Usize) (r : Std.U32) => r.bv = crcL c (bvs rest.val)) ?_
    (crc, k) ⟨hk, hc⟩
  rintro ⟨crc, k⟩ ⟨hk, hc⟩
  dsimp only at hk hc ⊢
  unfold crc32.portable_loop3.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hkl : k.val < rest.val.length := by scalar_tac
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac, fun _ h => h⟩
    have hat : at1.val = k.val + 1 := by scalar_tac
    have hi1 : i1.bv = crc.bv.setWidth 8 := by
      rw [i1_post]; simp only [a_post, toLE4]; rfl
    rw [hat, List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some, bvs,
      List.map_append, ← bvs, crcL_append, ← hc]
    simp only [crc1_post1, i4_post, i5_post1, i3_post1, hi1, i2_post]
    simp only [List.map_cons, List.map_nil, crcL_cons, crcL_nil]
    exact byte_step _ _
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    rw [hc, List.take_of_length_le (by scalar_tac)]

theorem crcL_take_drop (c : BitVec 32) (l : List Std.U8) (k : Nat) :
    crcL c (bvs l) = crcL (crcL c (bvs (l.take k))) (bvs (l.drop k)) := by
  rw [← crcL_append, bvs, bvs, bvs, ← List.map_append, List.take_append_drop]

/-- The portable CRC-32: RFC 1952's register after the bytes, from any register. -/
theorem crc_portable_spec (crc : Std.U32) (bytes : Slice Std.U8) :
    crc32.portable crc bytes ⦃ r => r.bv = crcL crc.bv (bvs bytes.val) ⦄ := by
  unfold crc32.portable
  have h1 : 0 < (7168#usize : Std.Usize).val := by simp
  have h2 : 0 < (1536#usize : Std.Usize).val := by simp
  have h3 : 0 < (8#usize : Std.Usize).val := by simp
  simp only [core.slice.Slice.as_chunks, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, bind_ok]
  have z : (0#usize : Std.Usize).val = 0 := rfl
  apply WP.spec_bind (portable_wide_spec crc.bv _ crc 0#usize (by simp)
    (by simp [z, cbytes, crcL_nil]))
  intro crc1 hc1
  apply WP.spec_bind (portable_block_spec crc1.bv _ crc1 0#usize (by simp)
    (by simp [z, cbytes, crcL_nil]))
  intro crc2 hc2
  apply WP.spec_bind (portable_words_spec crc2.bv _ _ crc2 (by simp [Slice.len]) (by simp [z])
    (by simp [z, wbytes, crcL_nil]))
  intro crc3 hc3
  apply WP.spec_mono (portable_bytes_spec crc3.bv _ crc3 0#usize (by simp)
    (by simp [z, crcL_nil]))
  intro r hr
  rw [hr, hc3, hc2, hc1]
  simp only [Slice.from_val, cbytes_chunks, wbytes_chunks, show (8#usize : Std.Usize).val = 8 from rfl]
  rw [← crcL_take_drop, ← crcL_take_drop, ← crcL_take_drop]

theorem u8_ofNat_bv (b : Std.U8) : (UInt8.ofNat b.val).toBitVec = b.bv := by
  change BitVec.ofNat 8 b.val = b.bv
  rw [show b.val = b.bv.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem fold_bv (l : List Std.U8) (u : UInt32) :
    (((nats l).map UInt8.ofNat).foldl Inflate.Spec.crcByte u).toBitVec = crcL u.toBitVec (bvs l) := by
  induction l generalizing u with
  | nil => rfl
  | cons b t ih =>
    simp only [nats, bvs, List.map_cons, List.foldl_cons] at ih ⊢
    rw [ih, spec_crcByte, u8_ofNat_bv]
    rfl

/-- RFC 1952's register after a list of bytes is `crcL`'s. -/
theorem crcRegister_eq (r0 : Nat) (l : List Std.U8) :
    crcRegister r0 (nats l) = (crcL (BitVec.ofNat 32 r0) (bvs l)).toNat := by
  rw [crcRegister, ← UInt32.toNat_toBitVec, fold_bv]
  rfl

theorem bvs_append (a b : List Std.U8) : bvs (a ++ b) = bvs a ++ bvs b := List.map_append

/-- The portable CRC-32 continues RFC 1952's register: given the register after the bytes before,
it returns the register after those bytes followed by these, so any split of the input into calls
gives RFC 1952's register of the whole. No panic, and every loop ends. -/
theorem portable_rfc1952 (r0 : Nat) (prev : List Std.U8) (register : Std.U32)
    (h : register.val = crcRegister r0 (nats prev)) (bytes : Slice Std.U8) :
    crc32.portable register bytes ⦃ r =>
      r.val = crcRegister r0 (nats (prev ++ bytes.val)) ⦄ := by
  apply WP.spec_mono (crc_portable_spec register bytes)
  intro r hr
  rw [crcRegister_eq] at h ⊢
  have hreg : register.bv = crcL (BitVec.ofNat 32 r0) (bvs prev) :=
    BitVec.eq_of_toNat_eq h
  rw [bvs_append, crcL_append, ← hreg, ← hr]
  rfl

/-- From any register, the portable CRC-32 returns RFC 1952's register after the bytes. -/
theorem portable_rfc1952_from (register : Std.U32) (bytes : Slice Std.U8) :
    crc32.portable register bytes ⦃ r => r.val = crcRegister register.val (nats bytes.val) ⦄ := by
  have h := portable_rfc1952 register.val [] register (by
    rw [crcRegister_eq, bv_ofNat]; rfl) bytes
  simpa using h

/-- RFC 1952's CRC-32 of a list of bytes: the register from all ones, inverted. -/
theorem spec_crc32_eq (l : List Std.U8) :
    Inflate.Spec.crc32 (bytesOf l) = (crcL (BitVec.allOnes 32) (bvs l) ^^^ BitVec.allOnes 32).toNat := by
  unfold Inflate.Spec.crc32
  rw [byteArray_foldl]
  have hd : (bytesOf l).data.toList = (nats l).map UInt8.ofNat := by
    simp [bytesOf, nats, List.map_map]
  rw [hd, ← UInt32.toNat_toBitVec, UInt32.toBitVec_xor, fold_bv]
  rfl

theorem not_bv (x : Std.U32) : (~~~x).bv = x.bv ^^^ BitVec.allOnes 32 := by
  rw [BitVec.xor_allOnes]; rfl

/-- The shipped CRC-32, its kernel taken at its premise, continues RFC 1952's CRC-32: given the
check of the bytes before, it returns the check of those bytes followed by these. -/
theorem crc32_rfc1952_of (kernel : Crc32Kernel) (prev : List Std.U8)
    (check : Std.U32) (hc : check.val = Inflate.Spec.crc32 (bytesOf prev)) (bytes : Slice Std.U8) :
    crc32.crc32 check bytes ⦃ r =>
      r.val = Inflate.Spec.crc32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  rw [spec_crc32_eq] at hc
  have hcb : check.bv = crcL (BitVec.allOnes 32) (bvs prev) ^^^ BitVec.allOnes 32 :=
    BitVec.eq_of_toNat_eq hc
  unfold crc32.crc32 arch.crc32
  simp only [lift, bind_ok]
  have hcrc : (~~~check).bv = crcL (BitVec.allOnes 32) (bvs prev) := by
    rw [not_bv, hcb, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  obtain ⟨v, hv, hk, hd⟩ := ok_of_spec (kernel (~~~check) bytes)
  rw [hv, bind_ok]
  obtain ⟨b, crc1⟩ := v
  have hgoal : ∀ crc2 : Std.U32, crc2.bv = crcL (~~~check).bv (bvs bytes.val) →
      (~~~crc2).val = Inflate.Spec.crc32 (bytesOf (prev ++ bytes.val)) := by
    intro crc2 h2
    rw [spec_crc32_eq, bvs_append, crcL_append, ← hcrc, ← h2, ← not_bv]
    rfl
  change (do
    let crc2 ← if b = true then ok crc1 else crc32.portable crc1 bytes
    ok (~~~crc2)) ⦃ r => r.val = Inflate.Spec.crc32 (bytesOf (prev ++ bytes.val)) ⦄
  simp only at hk hd
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have h1 : crc1 = ~~~check := hd rfl
    subst h1
    apply WP.spec_bind (crc_portable_spec (~~~check) bytes)
    intro crc2 h2
    rw [WP.spec_ok]
    exact hgoal crc2 h2
  · simp only [ite_true, bind_ok, WP.spec_ok]
    apply hgoal
    have := hk rfl
    rw [crcRegister_eq, bv_ofNat] at this
    exact BitVec.eq_of_toNat_eq this

end inflate_decoder
