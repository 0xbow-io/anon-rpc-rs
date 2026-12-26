/-
The sponge on the extracted code (`src/sponge.rs`) against `Keccak.SpongeBytes`, the byte-at-a-time
sponge `hash_eq` proves equal to FIPS 202's KECCAK[c]: adding a byte (`xor_byte_spec`), reading a
byte (`read_byte_spec`) and the pad step (`pad_spec`) are the model's operations on the state's
lanes. On them, `absorb_api`, `finalize_api` and `squeeze_then` state the incremental sponge
(`Absorbed`, `Squeezed`), `hash_one_block_then` and `hash_fixed_then` the one-call paths, and
`shake128_spec`, `shake256_spec`, `sha3_224_spec` to `sha3_512_spec`, `keccak256_spec` and the
`*_finalize` theorems prove the public functions equal to FIPS 202 and Keccak-256 on bytes.
-/
import KeccakKmac.Proofs.Permutation
import Keccak.SpongeBytes

open Aeneas Aeneas.Std Result
open Keccak.Lanes Keccak.SpongeBytes

namespace keccak_kmac.Sponge

open keccak_kmac.Spec

/-! ## Scalars -/

/-- A Rust byte as the model's byte. -/
def b8 (x : U8) : UInt8 := UInt8.ofBitVec x.bv

theorem testBit_b8 (x : U8) (j : Nat) : (b8 x).toNat.testBit j = x.bv.getLsbD j := by
  simp [b8]; rfl

theorem usize_ofNat_ok (n : Nat) (h : n ≤ UScalar.cMax .Usize) (x : Usize) (hx : x.val = n) :
    x = UScalar.ofNat (ty := .Usize) n h := by
  apply UScalar.val_eq_imp
  rw [hx, usize_val]

theorem usize_rem (x y : Usize) (hy : y.val ≠ 0) (h : x.val % y.val ≤ UScalar.cMax .Usize) :
    x % y = ok (UScalar.ofNat (ty := .Usize) (x.val % y.val) h) := by
  show UScalar.rem x y = _
  simp only [UScalar.rem, bne_iff_ne, ne_eq, hy, not_false_eq_true, ite_true]
  congr 1

theorem usize_div (x y : Usize) (hy : y.val ≠ 0) (h : x.val / y.val ≤ UScalar.cMax .Usize) :
    x / y = ok (UScalar.ofNat (ty := .Usize) (x.val / y.val) h) := by
  obtain ⟨z, hz, hzv, _⟩ := UScalar.div_bv_spec x hy
  rw [hz, usize_ofNat_ok _ h z hzv]

theorem shl_ok (x : U64) (s : Usize) (h : s.val < 64) :
    x <<< s = ok (⟨x.bv <<< s.val⟩ : U64) := by
  show UScalar.shiftLeft_UScalar x s = _
  simp only [UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
  rw [if_pos (by simpa using h)]
  rfl

/-! ## The state's bits -/

theorem stBit_toL (s : Array U64 25#usize) {t : Nat} (ht : t < 1600) :
    stBit (toL s) t = (s.val[t / 64]!).bv.getLsbD (t % 64) := by
  simp only [stBit, getD_lane _ _ (show t / 64 < 25 by omega), toL, Vector.getElem_ofFn, bit,
    toW, UInt64.toBitVec_ofBitVec]

theorem stBit_set (s : Array U64 25#usize) (k : Usize) (hk : k.val < 25) (v : U64) {t : Nat}
    (ht : t < 1600) :
    stBit (toL (s.set k v)) t =
      if t / 64 = k.val then v.bv.getLsbD (t % 64) else stBit (toL s) t := by
  have hl : s.val.length = 25 := s.property
  rw [stBit_toL _ ht, stBit_toL _ ht, Array.set_val_eq]
  rw [getElem!_pos _ (t / 64) (by simp [hl]; omega), getElem!_pos s.val (t / 64) (by omega)]
  by_cases e : t / 64 = k.val
  · simp only [e, ite_true, List.getElem_set_self]
  · simp only [e, ite_false, List.getElem_set_ne (Ne.symm e)]

theorem toL_inj {s s' : Array U64 25#usize} (h : toL s = toL s') : s = s' := by
  rw [← ofL_toL s, ← ofL_toL s', h]

/-! ## One byte -/

theorem xor_lane_bit (s : Array U64 25#usize) (p : Nat) (hp : p < 200) (b : U8) (hk : p / 8 < 25)
    (t : Nat) (ht : t < 1600) (e : t / 64 = p / 8) :
    (s.val[p / 8]! ^^^ (⟨(b.bv.setWidth 64) <<< (8 * (p % 8))⟩ : U64)).bv.getLsbD (t % 64) =
      (stBit (toL s) t ^^ (decide (8 * p ≤ t ∧ t < 8 * p + 8) && (b8 b).toNat.testBit (t - 8 * p))) := by
  have hz : t % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [stBit_toL _ ht, e, testBit_b8]
  show (s.val[p / 8]!.bv ^^^ (b.bv.setWidth 64) <<< (8 * (p % 8))).getLsbD (t % 64) = _
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  congr 1
  by_cases a1 : t % 64 < 8 * (p % 8)
  · have : ¬ (8 * p ≤ t ∧ t < 8 * p + 8) := by omega
    simp [a1, this]
  · have e2 : t - 8 * p = t % 64 - 8 * (p % 8) := by omega
    rw [e2]
    by_cases a2 : t % 64 - 8 * (p % 8) < 8
    · have : 8 * p ≤ t ∧ t < 8 * p + 8 := by omega
      simp [a1, this, hz, show t % 64 - 8 * (p % 8) < 64 by omega]
    · have : ¬ (8 * p ≤ t ∧ t < 8 * p + 8) := by omega
      simp only [this, decide_false, Bool.false_and]
      rw [BitVec.getLsbD_of_ge b.bv _ (by omega)]
      simp

/-- `xor_byte` adds the byte at the position, as the model's `xorByte`. -/
theorem xor_byte_spec (s : Array U64 25#usize) (pos : Usize) (b : U8) (hp : pos.val < 200) :
    sponge.xor_byte s pos b = ok (ofL (xorByte (toL s) pos.val (b8 b))) := by
  have hm : pos.val % 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  have hd : pos.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  have hm8 : 8 * (pos.val % 8) ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  have hk : (UScalar.ofNat (ty := .Usize) (pos.val / 8) hd).val < (25#usize : Usize).val := by
    rw [usize_val]; show pos.val / 8 < 25; omega
  unfold sponge.xor_byte
  simp only [lift_eq, bind_ok, usize_rem pos 8#usize (by decide) hm, usize_val,
    usize_mul 8 (pos.val % 8) hm8,
    shl_ok _ (UScalar.ofNat (ty := .Usize) (8 * (pos.val % 8)) hm8) (by rw [usize_val]; omega),
    usize_div pos 8#usize (by decide) hd, index_ok _ _ hk,
    update_ok _ _ _ hk]
  apply congrArg ok
  apply toL_inj
  rw [toL_ofL]
  apply lanes_ext
  intro t ht
  rw [stBit_set _ _ hk _ ht, xorByte, stBit_xorBits _ _ ht, usize_val,
    core.convert.num.FromU64U8.from_bv_eq]
  by_cases e : t / 64 = pos.val / 8
  · rw [if_pos e, xor_lane_bit s pos.val hp b (by omega) t ht e]
  · rw [if_neg e]
    have a : ¬ (8 * pos.val ≤ t ∧ t < 8 * pos.val + 8) := by omega
    simp only [a, decide_false, Bool.false_and, Bool.xor_false]

theorem byteOfFn_bit (g : Nat → Bool) (j : Nat) (hj : j < 8) :
    (byteOfFn g).toBitVec.getLsbD j = g j := by
  have h : ∀ (c : Bool) (v : UInt8) (k : Nat),
      (if c = true then v else 0).toBitVec.getLsbD k = (c && v.toBitVec.getLsbD k) := by
    intro c v k; cases c <;> simp
  simp only [byteOfFn, UInt8.toBitVec_or, BitVec.getLsbD_or, h]
  rcases j with _|_|_|_|_|_|_|_|j <;> simp
  omega

theorem le_byte_bit (x : U64) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    ((core.num.U64.to_le_bytes x).val[k]!).bv.getLsbD j = x.bv.getLsbD (8 * k + j) := by
  have hl : x.bv.toLEBytes.length = 8 := by simp [BitVec.toLEBytes_length]
  simp only [core.num.U64.to_le_bytes, Array.from_val]
  rw [getElem!_pos _ k (by simp [hl, hk]), List.getElem_map]
  have e := BitVec.getElem!_toLEBytes x.bv k j hj
  rw [getElem!_pos _ k (by simp [hl, hk])] at e
  simp only [BitVec.getElem!_eq_testBit_toNat] at e
  exact e

/-- `read_byte` reads the model's `getByte`. -/
theorem read_byte_spec (s : Array U64 25#usize) (pos : Usize) (hp : pos.val < 200) :
    ∃ v, sponge.read_byte s pos = ok v ∧ b8 v = getByte (toL s) pos.val := by
  have hm : pos.val % 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  have hd : pos.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  have hk : (UScalar.ofNat (ty := .Usize) (pos.val / 8) hd).val < (25#usize : Usize).val := by
    rw [usize_val]; show pos.val / 8 < 25; omega
  have hk8 : (UScalar.ofNat (ty := .Usize) (pos.val % 8) hm).val < (8#usize : Usize).val := by
    rw [usize_val]; show pos.val % 8 < 8; omega
  unfold sponge.read_byte
  simp only [lift_eq, bind_ok, usize_rem pos 8#usize (by decide) hm, usize_val,
    usize_div pos 8#usize (by decide) hd, index_ok _ _ hk, index_ok _ _ hk8]
  refine ⟨_, rfl, ?_⟩
  apply UInt8.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [b8, UInt8.toBitVec_ofBitVec, getByte, byteOfFn_bit _ _ hj,
    stBit_toL _ (show 8 * pos.val + j < 1600 by omega)]
  rw [le_byte_bit _ (pos.val % 8) j (by omega) hj, show (8 * pos.val + j) / 64 = pos.val / 8 by omega,
    show (8 * pos.val + j) % 64 = 8 * (pos.val % 8) + j by omega]

/-! ## Generic `usize` steps -/

theorem len_lt {α : Type} (s : Slice α) : s.val.length < 2 ^ UScalarTy.Usize.numBits := by
  have h := s.property
  have hp : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
  rw [Usize.max_def, Usize.numBits_def] at h
  omega

theorem tryMk_core (n : Nat) (h : n < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMk .Usize n = ok (UScalar.ofNatCore n h) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left_of_eq_true
    (by simpa [UScalar.check_bounds_eq_inBounds, UScalar.inBounds] using h)]
  rfl

theorem uadd (x y : Usize) (h : x.val + y.val < 2 ^ UScalarTy.Usize.numBits) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) h) :=
  tryMk_core _ h

theorem umul (x y : Usize) (h : x.val * y.val < 2 ^ UScalarTy.Usize.numBits) :
    x * y = ok (UScalar.ofNatCore (x.val * y.val) h) :=
  tryMk_core _ h

theorem usub (x y : Usize) (hle : y.val ≤ x.val) :
    x - y = ok (UScalar.ofNatCore (x.val - y.val) (by have := x.hBounds; omega)) := by
  show UScalar.sub _ _ = _
  unfold UScalar.sub
  simp only [show ¬ x.val < y.val by omega, ite_false]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have := x.hBounds
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem core_val (n : Nat) (h : n < 2 ^ UScalarTy.Usize.numBits) : (UScalar.ofNatCore (ty := .Usize) n h).val = n := rfl

theorem ult (x y : Usize) : (x < y) = (x.val < y.val) := rfl

theorem ule (x y : Usize) : (x ≤ y) = (x.val ≤ y.val) := rfl

theorem ueq (x y : Usize) : (x = y) = (x.val = y.val) := propext (UScalar.eq_equiv x y)

theorem lit_val (n : Nat) (h : n ≤ UScalar.cMax .Usize) :
    (UScalar.ofNat (ty := .Usize) n h).val = n := rfl

theorem and7 (x : Usize) : (x &&& 7#usize).val = x.val % 8 := by
  rw [UScalar.val_and]
  show x.val &&& (2 ^ 3 - 1) = x.val % 8
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem bne_zero (x : Usize) : (x != 0#usize) = decide (x.val ≠ 0) := by
  by_cases h : x.val = 0
  · have : x = 0#usize := UScalar.val_eq_imp _ _ (by rw [h]; rfl)
    subst this; rfl
  · have : x ≠ 0#usize := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem slice_index_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (h : i.val < s.length) :
    Slice.index_usize s i = ok s.val[i.val]! := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h, getElem!_pos s.val i.val h]

theorem slice_range_ok {α : Type} (s : Slice α) (a b : Usize) (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ s.length) :
    ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start := a, «end» := b } = ok t ∧ t.val = s.val.slice a.val b.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  rw [if_pos ⟨h1, h2⟩]
  exact ⟨_, rfl, Slice.from_val _ _⟩

theorem minU (a b : Usize) : sponge.min a b = ok (if a.val < b.val then a else b) := by
  unfold sponge.min
  by_cases h : a.val < b.val
  · simp only [ult, h, ite_true]
  · simp only [ult, h, ite_false]

/-! ## Bytes into the state, a lane at a time -/

/-- `n` bytes `g 0 .. g (n-1)` added into the state from byte `off`. -/
def xorG (A : Lanes) (off n : Nat) (g : Nat → UInt8) : Lanes :=
  xorBits A fun t => decide (8 * off ≤ t ∧ t < 8 * (off + n)) &&
    (g ((t - 8 * off) / 8)).toNat.testBit ((t - 8 * off) % 8)

theorem xorG_zero (A : Lanes) (off : Nat) (g : Nat → UInt8) : xorG A off 0 g = A := by
  unfold xorG
  rw [xorBits_congr _ (g := fun _ => false) (fun t _ => by
    simp only [Nat.add_zero, decide_eq_false (show ¬ (8 * off ≤ t ∧ t < 8 * off) by omega),
      Bool.false_and]), xorBits_false]

theorem xorG_congr (A : Lanes) (off n : Nat) {g h : Nat → UInt8} (e : ∀ k, k < n → g k = h k) :
    xorG A off n g = xorG A off n h := by
  unfold xorG
  apply xorBits_congr
  intro t _
  by_cases w : 8 * off ≤ t ∧ t < 8 * (off + n)
  · rw [e _ (by omega)]
  · simp only [decide_eq_false w, Bool.false_and]

theorem xorG_xorG (A : Lanes) (off n1 n2 : Nat) (g : Nat → UInt8) :
    xorG (xorG A off n1 g) (off + n1) n2 (fun k => g (n1 + k)) = xorG A off (n1 + n2) g := by
  unfold xorG
  rw [xorBits_xorBits]
  apply xorBits_congr
  intro t _
  by_cases w1 : 8 * off ≤ t ∧ t < 8 * (off + n1)
  · have w2 : ¬ (8 * (off + n1) ≤ t ∧ t < 8 * (off + n1 + n2)) := by omega
    have w3 : 8 * off ≤ t ∧ t < 8 * (off + (n1 + n2)) := by omega
    simp only [decide_eq_true w1, decide_eq_false w2, decide_eq_true w3, Bool.true_and,
      Bool.false_and, Bool.xor_false]
  · by_cases w2 : 8 * (off + n1) ≤ t ∧ t < 8 * (off + n1 + n2)
    · have w3 : 8 * off ≤ t ∧ t < 8 * (off + (n1 + n2)) := by omega
      have e1 : n1 + (t - 8 * (off + n1)) / 8 = (t - 8 * off) / 8 := by omega
      have e2 : (t - 8 * (off + n1)) % 8 = (t - 8 * off) % 8 := by omega
      simp only [decide_eq_false w1, decide_eq_true w2, decide_eq_true w3, Bool.true_and,
        Bool.false_and, Bool.false_xor, e1, e2]
    · have w3 : ¬ (8 * off ≤ t ∧ t < 8 * (off + (n1 + n2))) := by omega
      simp only [decide_eq_false w1, decide_eq_false w2, decide_eq_false w3, Bool.false_and,
        Bool.xor_false]

theorem xorByte_xorG (A : Lanes) (p : Nat) (v : UInt8) : xorByte A p v = xorG A p 1 (fun _ => v) := by
  unfold xorByte xorG
  apply xorBits_congr
  intro t _
  simp only [Nat.mul_add, Nat.mul_one]
  by_cases w : 8 * p ≤ t ∧ t < 8 * p + 8
  · simp only [decide_eq_true w, Bool.true_and, show (t - 8 * p) % 8 = t - 8 * p by omega]
  · simp only [decide_eq_false w, Bool.false_and]

/-- A lane `w` holding bytes `g` at byte offsets `a .. a + n - 1`, xored into lane `k`. -/
theorem lane_xorG (s : Array U64 25#usize) (k : Usize) (hk : k.val < 25) (kn : Nat)
    (hkn : k.val = kn) (a n : Nat)
    (han : a + n ≤ 8) (g : Nat → UInt8) (w : U64)
    (hw : ∀ z, z < 64 → w.bv.getLsbD z = (decide (8 * a ≤ z ∧ z < 8 * (a + n)) &&
      (g ((z - 8 * a) / 8)).toNat.testBit ((z - 8 * a) % 8))) :
    toL (s.set k (s.val[kn]! ^^^ w)) = xorG (toL s) (8 * kn + a) n g := by
  subst hkn
  apply lanes_ext
  intro t ht
  rw [stBit_set _ _ hk _ ht, xorG, stBit_xorBits _ _ ht]
  by_cases e : t / 64 = k.val
  · rw [if_pos e]
    show (s.val[k.val]!.bv ^^^ w.bv).getLsbD (t % 64) = _
    rw [BitVec.getLsbD_xor, hw _ (Nat.mod_lt _ (by decide)), stBit_toL _ ht, e]
    congr 1
    by_cases w1 : 8 * a ≤ t % 64 ∧ t % 64 < 8 * (a + n)
    · have w2 : 8 * (8 * k.val + a) ≤ t ∧ t < 8 * (8 * k.val + a + n) := by omega
      have e3 : t - 8 * (8 * k.val + a) = t % 64 - 8 * a := by omega
      simp only [decide_eq_true w1, decide_eq_true w2, e3, Bool.true_and]
    · have w2 : ¬ (8 * (8 * k.val + a) ≤ t ∧ t < 8 * (8 * k.val + a + n)) := by omega
      simp only [decide_eq_false w1, decide_eq_false w2, Bool.false_and]
  · rw [if_neg e]
    have w2 : ¬ (8 * (8 * k.val + a) ≤ t ∧ t < 8 * (8 * k.val + a + n)) := by omega
    simp only [decide_eq_false w2, Bool.false_and, Bool.xor_false]

theorem shl_bits (w : U64) (a n : Nat) (han : a + n ≤ 8) (g : Nat → UInt8)
    (hw : ∀ z, z < 64 → w.bv.getLsbD z = (decide (z < 8 * n) && (g (z / 8)).toNat.testBit (z % 8))) :
    ∀ z, z < 64 → (w.bv <<< (8 * a)).getLsbD z = (decide (8 * a ≤ z ∧ z < 8 * (a + n)) &&
      (g ((z - 8 * a) / 8)).toNat.testBit ((z - 8 * a) % 8)) := by
  intro z hz
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : z < 8 * a
  · simp only [decide_eq_true h, decide_eq_false (show ¬ (8 * a ≤ z ∧ z < 8 * (a + n)) by omega),
      Bool.not_true, Bool.and_false, Bool.false_and]
  · rw [hw _ (by omega)]
    by_cases h2 : z - 8 * a < 8 * n
    · simp only [decide_eq_false h, decide_eq_true h2,
        decide_eq_true (show 8 * a ≤ z ∧ z < 8 * (a + n) by omega), decide_eq_true hz,
        Bool.not_false, Bool.true_and]
    · simp only [decide_eq_false h, decide_eq_false h2,
        decide_eq_false (show ¬ (8 * a ≤ z ∧ z < 8 * (a + n)) by omega), Bool.false_and,
        Bool.and_false]

theorem bits0 (w : U64) (n : Nat) (g : Nat → UInt8)
    (hw : ∀ z, z < 64 → w.bv.getLsbD z = (decide (z < 8 * n) && (g (z / 8)).toNat.testBit (z % 8))) :
    ∀ z, z < 64 → w.bv.getLsbD z = (decide (8 * 0 ≤ z ∧ z < 8 * (0 + n)) &&
      (g ((z - 8 * 0) / 8)).toNat.testBit ((z - 8 * 0) % 8)) := by
  intro z hz
  rw [hw z hz]
  simp only [Nat.mul_zero, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]

/-- The bytes of a slice from index `i`, as the model's bytes. -/
def at8 (bytes : Slice U8) (i : Nat) : Nat → UInt8 := fun k => b8 bytes.val[i + k]!

theorem from_le_bytes_bit (a : Array U8 8#usize) (z : Nat) (hz : z < 64) :
    (core.num.U64.from_le_bytes a).bv.getLsbD z = (a.val[z / 8]!).bv.getLsbD (z % 8) := by
  have hl : (a.val.map U8.bv).length = 8 := by simp [a.length_eq]
  have h8 : a.val.length = 8 := a.length_eq
  have hz8 : z / 8 < a.val.length := by omega
  have e : (core.num.U64.from_le_bytes a).bv =
      (BitVec.fromLEBytes (a.val.map U8.bv)).cast (by simp only [hl]) := rfl
  rw [e, BitVec.getLsbD_cast, ← BitVec.testBit_toNat, ← BitVec.getElem!_eq_testBit_toNat,
    BitVec.fromLEBytes_getElem!, getElem!_pos (a.val.map U8.bv) (z / 8) (by rw [hl]; omega),
    List.getElem_map, getElem!_pos a.val _ hz8]
  rfl

theorem v8 : (8#usize : Usize).val = 8 := rfl

theorem load_lane_spec (bytes : Slice U8) (i : Usize) (h : i.val + 8 ≤ bytes.val.length) :
    ∃ w, sponge.load_lane bytes i = ok w ∧
      ∀ z, z < 64 → w.bv.getLsbD z = (at8 bytes i.val (z / 8)).toNat.testBit (z % 8) := by
  have hb := len_lt bytes
  unfold sponge.load_lane
  rw [uadd i 8#usize (by rw [v8]; omega)]
  simp only [bind_ok]
  obtain ⟨S, hS, hSv⟩ := slice_range_ok bytes i
    (UScalar.ofNatCore (i.val + (8#usize : Usize).val) (by rw [v8]; omega))
    (by rw [core_val, v8]; omega) (by rw [core_val, v8]; exact h)
  rw [hS]
  simp only [bind_ok]
  rw [core_val, v8] at hSv
  have hSl : S.length = 8 := by
    show S.val.length = 8
    rw [hSv, List.slice_length]; omega
  have key : ∀ k : Usize, k.val < 8 → S.val[k.val]! = bytes.val[i.val + k.val]! := fun k hk => by
    rw [hSv]; exact List.getElem!_slice _ _ _ _ ⟨h, by omega⟩
  rw [slice_index_ok S 0#usize (by rw [hSl]; decide), slice_index_ok S 1#usize (by rw [hSl]; decide),
    slice_index_ok S 2#usize (by rw [hSl]; decide), slice_index_ok S 3#usize (by rw [hSl]; decide),
    slice_index_ok S 4#usize (by rw [hSl]; decide), slice_index_ok S 5#usize (by rw [hSl]; decide),
    slice_index_ok S 6#usize (by rw [hSl]; decide), slice_index_ok S 7#usize (by rw [hSl]; decide)]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  intro z hz
  rw [from_le_bytes_bit _ z hz, at8, testBit_b8, Array.make_val]
  have hq : z / 8 < 8 := by omega
  generalize z / 8 = q at hq ⊢
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
  all_goals first
    | omega
    | (simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
       rw [key _ (by decide)]; rfl)


/-! ## Partial lanes -/

theorem v0 : (0#usize : Usize).val = 0 := rfl
theorem v1 : (1#usize : Usize).val = 1 := rfl
theorem v7 : (7#usize : Usize).val = 7 := rfl
theorem v25 : (25#usize : Usize).val = 25 := rfl
theorem v200 : sponge.STATE_BYTES.val = 200 := by simp only [sponge.STATE_BYTES]; rfl

/-- `sponge.min`'s result. -/
def minUs (a b : Usize) : Usize := if a.val < b.val then a else b

theorem minUs_val (a b : Usize) : (minUs a b).val = min a.val b.val := by
  unfold minUs
  by_cases h : a.val < b.val
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem minUs_eq (a b : Usize) : sponge.min a b = ok (minUs a b) := by
  unfold sponge.min minUs
  by_cases h : a.val < b.val
  · simp only [ult, h, ite_true]
  · simp only [ult, h, ite_false]

theorem w_big : 4294967295 < 2 ^ UScalarTy.Usize.numBits := by
  have := UScalar.bound_suffices .Usize (UScalar.cMax .Usize) (Nat.le_refl _)
  rw [cMax_usize] at this
  exact this

/-- Discharges the bounds of the `usize` steps. -/
macro "arith" : tactic => `(tactic| (have := w_big; (try simp only [core_val, usize_val, v0, v1,
  v7, v8, v25, v200, Slice.length, Slice.len_val, cMax_usize, and7, ule, ult, minUs_val, lit_val,
  Slice.set_val_eq, List.length_set] at *); first | done | omega))

theorem massert_ok (b : Prop) [Decidable b] (h : b) : massert b = ok () := by
  simp only [massert, h, ite_true]

/-- Lane `w` holds the `n` bytes `g 0 .. g (n-1)` from its low end, and zeros above them. -/
def LaneHas (w : U64) (n : Nat) (g : Nat → UInt8) : Prop :=
  ∀ z, z < 64 → w.bv.getLsbD z = (decide (z < 8 * n) && (g (z / 8)).toNat.testBit (z % 8))

theorem or_shl_bit (lane : U64) (b : U8) (s z : Nat) (hz : z < 64) :
    (lane ||| (⟨(core.convert.num.FromU64U8.from b).bv <<< s⟩ : U64)).bv.getLsbD z =
      (lane.bv.getLsbD z || (decide (s ≤ z) && b.bv.getLsbD (z - s))) := by
  show (lane.bv ||| ((core.convert.num.FromU64U8.from b).bv <<< s)).getLsbD z = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, core.convert.num.FromU64U8.from_bv_eq,
    BitVec.getLsbD_setWidth]
  by_cases h : z < s
  · simp only [decide_eq_true h, decide_eq_false (show ¬ s ≤ z by omega), decide_eq_true hz,
      Bool.not_true, Bool.and_false, Bool.false_and]
  · simp only [decide_eq_false h, decide_eq_true (show s ≤ z by omega), decide_eq_true hz,
      decide_eq_true (show z - s < 64 by omega), Bool.not_false, Bool.true_and]

theorem partial_lane_loop_step (bytes : Slice U8) (i len : Usize) (lane : U64) (j : Usize) :
    sponge.partial_lane_loop bytes i len lane j =
      (sponge.partial_lane_loop.body bytes i len lane j >>= fun r =>
        match r with
        | ControlFlow.cont (lane', j') => sponge.partial_lane_loop bytes i len lane' j'
        | ControlFlow.done x => ok x) := by
  unfold sponge.partial_lane_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨lane', j'⟩ | x <;> rfl

theorem lane_step (lane : U64) (b : U8) (j : Nat) (g : Nat → UInt8) (hb : b8 b = g j)
    (h : LaneHas lane j g) :
    LaneHas (lane ||| (⟨(core.convert.num.FromU64U8.from b).bv <<< (8 * j)⟩ : U64)) (j + 1) g := by
  intro z hz
  rw [or_shl_bit _ _ _ _ hz, h z hz]
  by_cases h1 : z < 8 * j
  · simp only [decide_eq_true h1, decide_eq_true (show z < 8 * (j + 1) by omega),
      decide_eq_false (show ¬ 8 * j ≤ z by omega), Bool.true_and, Bool.false_and, Bool.or_false]
  · by_cases h2 : z < 8 * (j + 1)
    · have e1 : z / 8 = j := by omega
      have e2 : z % 8 = z - 8 * j := by omega
      simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true (show 8 * j ≤ z by omega),
        Bool.false_and, Bool.false_or, Bool.true_and, e1, e2, ← hb, testBit_b8]
    · simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_true (show 8 * j ≤ z by omega),
        Bool.false_and, Bool.false_or, Bool.true_and]
      exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem partial_lane_loop_spec (bytes : Slice U8) (i len : Usize) (hl : len.val < 8)
    (hb : i.val + len.val ≤ bytes.val.length) (n : Nat) :
    ∀ (j : Usize) (lane : U64), len.val - j.val = n → j.val ≤ len.val →
      LaneHas lane j.val (at8 bytes i.val) →
      ∃ w, sponge.partial_lane_loop bytes i len lane j = ok w ∧
        LaneHas w len.val (at8 bytes i.val) := by
  have hW := len_lt bytes
  induction n with
  | zero =>
    intro j lane hn hj hlane
    rw [partial_lane_loop_step]
    simp only [sponge.partial_lane_loop.body, ult, show ¬ j.val < len.val by omega, ite_false,
      bind_ok, bind_tc_eq]
    exact ⟨lane, rfl, (show j.val = len.val by omega) ▸ hlane⟩
  | succ n ih =>
    intro j lane hn hj hlane
    have hjl : j.val < len.val := by omega
    rw [partial_lane_loop_step]
    simp (disch := arith) only [sponge.partial_lane_loop.body, ult, hjl, ite_true, bind_ok,
      bind_tc_eq, uadd, slice_index_ok, lift_eq, umul, shl_ok]
    apply ih _ _ (by arith) (by arith)
    simp only [core_val, v8, v1]
    exact lane_step _ _ _ _ rfl hlane

theorem partial_lane_spec (bytes : Slice U8) (i len : Usize) (hl : len.val < 8)
    (hb : i.val + len.val ≤ bytes.val.length) :
    ∃ w, sponge.partial_lane bytes i len = ok w ∧ LaneHas w len.val (at8 bytes i.val) := by
  have hW := len_lt bytes
  unfold sponge.partial_lane
  simp only [massert_ok _ (show len < 8#usize by rw [ult, v8]; exact hl), bind_ok]
  simp (disch := arith) only [uadd, bind_ok]
  rw [massert_ok _ (show _ ≤ Slice.len bytes by rw [ule, core_val, Slice.len_val]; exact hb)]
  simp only [bind_ok]
  apply partial_lane_loop_spec bytes i len hl hb _ 0#usize 0#u64 rfl (by rw [v0]; omega)
  intro z _
  rw [v0]
  simp only [Nat.mul_zero, Nat.not_lt_zero, decide_false, Bool.false_and]
  exact Nat.zero_testBit z

/-! ## `xor_bytes` -/

theorem xor_bytes_loop_step (lanes : Array U64 25#usize) (bytes : Slice U8) (pos i : Usize) :
    sponge.xor_bytes_loop lanes bytes pos i =
      (sponge.xor_bytes_loop.body bytes lanes pos i >>= fun r =>
        match r with
        | ControlFlow.cont (lanes', pos', i') => sponge.xor_bytes_loop lanes' bytes pos' i'
        | ControlFlow.done x => ok x) := by
  unfold sponge.xor_bytes_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨lanes', pos', i'⟩ | x <;> rfl

theorem at8_shift (bytes : Slice U8) (i k : Nat) : at8 bytes i k = at8 bytes 0 (i + k) := by
  simp only [at8, Nat.zero_add]

theorem xor_bytes_loop_spec (bytes : Slice U8) (off : Nat) (A : Lanes)
    (hoff : off + bytes.val.length ≤ 200) (n : Nat) :
    ∀ (lanes : Array U64 25#usize) (pos i : Usize), bytes.val.length - i.val ≤ n →
      i.val ≤ bytes.val.length → pos.val = off + i.val →
      (pos.val % 8 = 0 ∨ i.val = bytes.val.length) →
      toL lanes = xorG A off i.val (at8 bytes 0) →
      ∃ lanes' pos' i', sponge.xor_bytes_loop lanes bytes pos i = ok (lanes', pos', i') ∧
        i'.val ≤ bytes.val.length ∧ bytes.val.length < i'.val + 8 ∧ pos'.val = off + i'.val ∧
        (pos'.val % 8 = 0 ∨ i'.val = bytes.val.length) ∧
        toL lanes' = xorG A off i'.val (at8 bytes 0) := by
  induction n with
  | zero =>
    intro lanes pos i hn hi hp hm hl
    rw [xor_bytes_loop_step]
    simp (disch := arith) only [sponge.xor_bytes_loop.body, uadd, ule, core_val, v8, Slice.length,
      Slice.len_val, show ¬ i.val + 8 ≤ bytes.val.length by omega, ite_false, bind_ok, bind_tc_eq]
    exact ⟨lanes, pos, i, rfl, hi, by omega, hp, hm, hl⟩
  | succ n ih =>
    intro lanes pos i hn hi hp hm hl
    by_cases hlt : i.val + 8 ≤ bytes.val.length
    · have hm0 : pos.val % 8 = 0 := by omega
      obtain ⟨w, hw, hwb⟩ := load_lane_spec bytes i hlt
      have hd : pos.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
      have hk : (UScalar.ofNat (ty := .Usize) (pos.val / 8) hd).val < (25#usize : Usize).val := by
        rw [usize_val]; show pos.val / 8 < 25; omega
      rw [xor_bytes_loop_step]
      simp (disch := arith) only [sponge.xor_bytes_loop.body, uadd, ule, core_val, v8,
        Slice.length, Slice.len_val, hlt, ite_true, bind_ok, bind_tc_eq, hw, usize_div pos 8#usize (by decide) hd,
        index_ok _ _ hk, lift_eq, update_ok _ _ _ hk]
      apply ih _ _ _ (by arith) (by arith) (by arith) (by arith)
      simp only [core_val]
      rw [lane_xorG lanes _ hk _ (usize_val _) 0 8 (by omega) (at8 bytes i.val) w
        (bits0 w 8 _ (fun z hz => by rw [hwb z hz, decide_eq_true (show z < 8 * 8 by omega),
          Bool.true_and])), hl,
        show 8 * (pos.val / 8) + 0 = off + i.val by omega,
        xorG_congr _ _ 8 (fun k _ => at8_shift bytes i.val k), xorG_xorG]
    · rw [xor_bytes_loop_step]
      simp (disch := arith) only [sponge.xor_bytes_loop.body, uadd, ule, core_val, v8,
        Slice.length, Slice.len_val, hlt, ite_false, bind_ok, bind_tc_eq]
      exact ⟨lanes, pos, i, rfl, hi, by omega, hp, hm, hl⟩

theorem lane_eq (s : Array U64 25#usize) (p : Nat) (hp : p < 200)
    (h : p / 8 ≤ UScalar.cMax .Usize) (a n : Nat) (han : a + n ≤ 8) (g : Nat → UInt8) (w : U64)
    (hw : ∀ z, z < 64 → w.bv.getLsbD z = (decide (8 * a ≤ z ∧ z < 8 * (a + n)) &&
      (g ((z - 8 * a) / 8)).toNat.testBit ((z - 8 * a) % 8))) :
    s.set (UScalar.ofNat (ty := .Usize) (p / 8) h) (s.val[p / 8]! ^^^ w) =
      ofL (xorG (toL s) (8 * (p / 8) + a) n g) := by
  apply toL_inj
  rw [toL_ofL]
  exact lane_xorG s _ (by rw [usize_val]; omega) _ (usize_val _) a n han g w hw

theorem partial_then {β : Type} (bytes : Slice U8) (i len : Usize) (k : U64 → Result β)
    (r : Result β) (hl : len.val < 8) (hb : i.val + len.val ≤ bytes.val.length)
    (hk : ∀ w, LaneHas w len.val (at8 bytes i.val) → k w = r) :
    Aeneas.Std.bind (sponge.partial_lane bytes i len) k = r := by
  obtain ⟨w, hw, hwb⟩ := partial_lane_spec bytes i len hl hb
  rw [hw, bind_ok]
  exact hk w hwb

theorem loop_then {β : Type} (bytes : Slice U8) (off : Nat) (A : Lanes)
    (hoff : off + bytes.val.length ≤ 200) (lanes : Array U64 25#usize) (pos i : Usize)
    (k : (Array U64 25#usize) × Usize × Usize → Result β) (r : Result β)
    (hi : i.val ≤ bytes.val.length) (hp : pos.val = off + i.val)
    (hm : pos.val % 8 = 0 ∨ i.val = bytes.val.length)
    (hl : toL lanes = xorG A off i.val (at8 bytes 0))
    (hk : ∀ lanes' pos' i', i'.val ≤ bytes.val.length → bytes.val.length < i'.val + 8 →
      pos'.val = off + i'.val → (pos'.val % 8 = 0 ∨ i'.val = bytes.val.length) →
      toL lanes' = xorG A off i'.val (at8 bytes 0) → k (lanes', pos', i') = r) :
    Aeneas.Std.bind (sponge.xor_bytes_loop lanes bytes pos i) k = r := by
  obtain ⟨l', p', i', he, h1, h2, h3, h4, h5⟩ :=
    xor_bytes_loop_spec bytes off A hoff _ lanes pos i (Nat.le_refl _) hi hp hm hl
  rw [he, bind_ok]
  exact hk l' p' i' h1 h2 h3 h4 h5

theorem tail_spec (bytes : Slice U8) (off : Nat) (A : Lanes) (hoff : off + bytes.val.length ≤ 200)
    (lanes2 : Array U64 25#usize) (pos1 i4 : Usize) (h1 : i4.val ≤ bytes.val.length)
    (h2 : bytes.val.length < i4.val + 8) (h3 : pos1.val = off + i4.val)
    (h4 : pos1.val % 8 = 0 ∨ i4.val = bytes.val.length)
    (h5 : toL lanes2 = xorG A off i4.val (at8 bytes 0)) :
    (if i4 < Slice.len bytes
    then do
      let i7 ← Slice.len bytes - i4
      let i8 ← sponge.partial_lane bytes i4 i7
      let i9 ← pos1 / 8#usize
      let i10 ← Array.index_usize lanes2 i9
      Array.update lanes2 i9 (i10 ^^^ i8)
    else ok lanes2) = ok (ofL (xorG A off bytes.val.length (at8 bytes 0))) := by
  have hW := len_lt bytes
  by_cases ht : i4.val < bytes.val.length
  · have hm0 : pos1.val % 8 = 0 := by omega
    simp (disch := arith) only [ult, Slice.len_val, ht, ite_true, usub, bind_ok]
    apply partial_then _ _ _ _ _ (by arith) (by arith)
    intro w hw
    have hd : pos1.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    simp (disch := arith) only [usize_div pos1 8#usize (by decide) hd, bind_ok, index_ok,
      lift_eq, update_ok, usize_val, v8]
    rw [core_val] at hw
    rw [lane_eq lanes2 pos1.val (by omega) hd 0 _ (by arith) _ w (bits0 w _ _ hw), h5,
      show 8 * (pos1.val / 8) + 0 = off + i4.val by omega,
      xorG_congr _ _ _ (fun k _ => at8_shift bytes i4.val k), xorG_xorG,
      Nat.add_sub_cancel' (Nat.le_of_lt ht)]
  · simp only [ult, Slice.len_val, ht, ite_false]
    rw [show bytes.val.length = i4.val by omega, ← h5, ofL_toL]


/-- `xor_bytes` adds the bytes into the state from byte `off`, as the model's `xorG`. -/
theorem xor_bytes_spec (lanes : Array U64 25#usize) (off : Usize) (bytes : Slice U8)
    (h : off.val + bytes.val.length ≤ 200) :
    sponge.xor_bytes lanes off bytes =
      ok (ofL (xorG (toL lanes) off.val bytes.val.length (at8 bytes 0))) := by
  have hW := len_lt bytes
  unfold sponge.xor_bytes
  simp (disch := arith) only [massert_ok, bind_ok, usub, lift_eq, bne_zero, and7]
  by_cases hz : off.val % 8 = 0
  · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind_ok]
    apply loop_then bytes off.val (toL lanes) h _ _ _ _ _ (by arith) (by arith)
      (Or.inl (by arith)) (by rw [v0, xorG_zero])
    intro lanes' pos' i' h1 h2 h3 h4 h5
    exact tail_spec bytes off.val (toL lanes) h lanes' pos' i' h1 h2 h3 h4 h5
  · simp only [hz, ne_eq, not_false_eq_true, decide_true, ite_true, bind_ok,
      core.slice.Slice.is_empty]
    by_cases he : bytes.val.length = 0
    · simp only [decide_eq_true (show bytes.length = 0 from he), ite_true, bind_ok]
      apply loop_then bytes off.val (toL lanes) h _ _ _ _ _ (by arith) (by arith)
        (Or.inr (by arith)) (by rw [v0, xorG_zero])
      intro lanes' pos' i' h1 h2 h3 h4 h5
      exact tail_spec bytes off.val (toL lanes) h lanes' pos' i' h1 h2 h3 h4 h5
    · simp only [decide_eq_false (show ¬ bytes.length = 0 from he), Bool.false_eq_true,
        ite_false]
      simp (disch := arith) only [usub, bind_ok, minU, core_val, v8, and7, Slice.len_val]
      have hd : off.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
      by_cases hc : 8 - off.val % 8 < bytes.val.length
      all_goals
        simp only [hc, ite_true, ite_false, Std.bind_assoc]
        apply partial_then _ _ _ _ _ (by arith) (by arith)
        intro w hw
        rw [v0] at hw
        simp (disch := arith) only [lift_eq, bind_ok, umul, shl_ok, core_val, v8, and7,
          usize_div off 8#usize (by decide) hd, index_ok, update_ok, uadd, usize_val]
        rw [lane_eq lanes off.val (by omega) hd (off.val % 8) _ (by arith) _ _
          (shl_bits w _ _ (by arith) _ hw),
          show 8 * (off.val / 8) + off.val % 8 = off.val by omega]
        apply loop_then bytes off.val (toL lanes) h _ _ _ _ _ (by arith) (by arith)
          (by first | (left; arith) | (right; arith)) (by rw [toL_ofL])
        intro lanes' pos' i' h1 h2 h3 h4 h5
        exact tail_spec bytes off.val (toL lanes) h lanes' pos' i' h1 h2 h3 h4 h5


/-! ## The model's absorbing, a chunk at a time -/

/-- The bytes of a list, zero past its end. -/
def lg (l : List UInt8) : Nat → UInt8 := fun k => l.getD k 0

theorem xorG_cons (A : Lanes) (off : Nat) (a : UInt8) (l : List UInt8) :
    xorG (xorByte A off a) (off + 1) l.length (lg l) = xorG A off (l.length + 1) (lg (a :: l)) := by
  rw [xorByte_xorG, xorG_congr A off 1 (h := lg (a :: l))
    (fun k hk => by simp [lg, show k = 0 by omega])]
  have e := xorG_xorG A off 1 l.length (lg (a :: l))
  have e2 : (fun k => lg (a :: l) (1 + k)) = lg l := by
    funext k
    simp [lg, Nat.add_comm 1 k]
  rw [e2] at e
  rw [e, Nat.add_comm 1]

theorem absorb_lt (R : Nat) : ∀ (l : List UInt8) (A : Lanes) (off : Nat), off + l.length < R →
    absorb R (A, off) l = (xorG A off l.length (lg l), off + l.length)
  | [], A, off, _ => by simp [absorb, xorG_zero]
  | a :: l, A, off, h => by
    simp only [List.length_cons] at h
    have e : absorb R (A, off) (a :: l) = absorb R (xorByte A off a, off + 1) l := by
      simp only [absorb, List.foldl_cons, absorbByte, if_neg (show ¬ off + 1 = R by omega)]
    rw [e, absorb_lt R l _ _ (by omega), xorG_cons]
    simp only [List.length_cons]
    congr 1
    omega

theorem absorb_full (R : Nat) : ∀ (l : List UInt8) (A : Lanes) (off : Nat), l ≠ [] →
    off + l.length = R → absorb R (A, off) l = (keccakPL 24 (xorG A off l.length (lg l)), 0)
  | [], _, _, h, _ => absurd rfl h
  | [a], A, off, _, h => by
    simp only [List.length_singleton] at h
    simp only [absorb, List.foldl_cons, List.foldl_nil, absorbByte, if_pos h]
    have e := xorG_cons A off a []
    rw [List.length_nil, xorG_zero] at e
    rw [e]
    rfl
  | a :: b :: l, A, off, _, h => by
    simp only [List.length_cons] at h
    have e : absorb R (A, off) (a :: b :: l) = absorb R (xorByte A off a, off + 1) (b :: l) := by
      simp only [absorb, List.foldl_cons, absorbByte, if_neg (show ¬ off + 1 = R by omega)]
    rw [e, absorb_full R (b :: l) _ _ (by simp) (by simp only [List.length_cons]; omega),
      xorG_cons]
    rfl

theorem lg_chunk (data : Slice U8) (d t k : Nat) (hk : k < t) (h : d + t ≤ data.val.length) :
    lg (((data.val.map b8).drop d).take t) k = at8 data 0 (d + k) := by
  have hl : d + k < data.val.length := by omega
  simp only [lg, at8, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take, hk,
    ite_true, List.getElem?_drop, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some, getElem!_pos data.val (d + k) hl]

theorem chunk_len (data : Slice U8) (d t : Nat) (h : d + t ≤ data.val.length) :
    (((data.val.map b8).drop d).take t).length = t := by
  simp only [List.length_take, List.length_drop, List.length_map]
  omega

theorem take_chunk (data : Slice U8) (d t : Nat) :
    (data.val.map b8).take (d + t) =
      (data.val.map b8).take d ++ (((data.val.map b8).drop d).take t) :=
  List.take_add

/-! ## `SpongeCore.pad` -/

theorem b8_0x80 : b8 128#u8 = 0x80 := rfl

/-- `pad` is the model's `pad`. -/
theorem pad_spec (self : sponge.SpongeCore) (rate : Usize) (dom : sponge.Domain)
    (h1 : self.pos.val < rate.val) (h2 : rate.val ≤ 200) :
    sponge.SpongeCore.pad self rate dom =
      ok { lanes := ofL (Keccak.SpongeBytes.pad rate.val (b8 dom) (toL self.lanes, self.pos.val)),
           pos := 0#usize } := by
  unfold sponge.SpongeCore.pad
  rw [massert_ok _ (show self.pos < rate by rw [ult]; exact h1)]
  simp only [bind_ok, xor_byte_spec _ _ _ (show self.pos.val < 200 by omega)]
  rw [usub rate 1#usize (by rw [v1]; omega)]
  simp only [bind_ok]
  rw [xor_byte_spec _ _ _ (by rw [core_val, v1]; omega)]
  simp only [bind_ok, permute_spec, toL_ofL, core_val, v1, b8_0x80, Keccak.SpongeBytes.pad]


/-! ## `SpongeCore.absorb` -/

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (x y : Result α) (k : α → Result β) :
    Aeneas.Std.bind (if c then x else y) k =
      if c then Aeneas.Std.bind x k else Aeneas.Std.bind y k := by
  split <;> rfl

theorem slice_then {α β : Type} (s : Slice α) (a b : Usize) (k : Slice α → Result β)
    (r : Result β) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length)
    (hk : ∀ t : Slice α, t.val = s.val.slice a.val b.val → t.val.length = b.val - a.val →
      k t = r) :
    Aeneas.Std.bind (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start := a, «end» := b }) k = r := by
  obtain ⟨t, ht, htv⟩ := slice_range_ok s a b h1 h2
  rw [ht, bind_ok]
  apply hk t htv
  rw [htv, List.slice_length]
  omega

theorem at8_slice (data S : Slice U8) (d t : Nat) (hS : S.val = data.val.slice d (d + t))
    (h : d + t ≤ data.val.length) (k : Nat) (hk : k < t) : at8 S 0 k = at8 data 0 (d + k) := by
  simp only [at8, Nat.zero_add, hS]
  rw [List.getElem!_slice _ _ _ _ ⟨h, by omega⟩]

/-- One chunk of `SpongeCore.absorb`'s loop, on the model. -/
theorem absorb_chunk (R : Nat) (data S : Slice U8) (A0 : Lanes) (p0 : Nat) (a : Lanes)
    (i d t : Nat) (hd : d + t ≤ data.val.length) (ht : 0 < t) (hit : i + t ≤ R)
    (hS : S.val = data.val.slice d (d + t))
    (hst : (a, i) = absorb R (A0, p0) ((data.val.map b8).take d)) :
    absorb R (A0, p0) ((data.val.map b8).take (d + t)) =
      if i + t = R then (keccakPL 24 (xorG a i t (at8 S 0)), 0)
      else (xorG a i t (at8 S 0), i + t) := by
  have e1 : absorb R (A0, p0) ((data.val.map b8).take (d + t)) =
      absorb R (a, i) (((data.val.map b8).drop d).take t) := by
    rw [take_chunk, hst]
    simp only [absorb, List.foldl_append]
  have hl := chunk_len data d t hd
  have e2 : xorG a i (((data.val.map b8).drop d).take t).length
      (lg (((data.val.map b8).drop d).take t)) = xorG a i t (at8 S 0) := by
    rw [hl]
    apply xorG_congr
    intro k hk
    rw [lg_chunk data d t k hk hd, at8_slice data S d t hS hd k hk]
  rw [e1]
  by_cases hf : i + t = R
  · rw [if_pos hf, absorb_full R _ a i (by intro e; rw [e] at hl; simp at hl; omega)
      (by rw [hl]; exact hf), e2]
  · rw [if_neg hf, absorb_lt R _ a i (by rw [hl]; omega), e2, hl]

theorem absorb_loop_step (a : Array U64 25#usize) (i rate : Usize) (data : Slice U8)
    (done : Usize) :
    sponge.SpongeCore.absorb_loop a i rate data done =
      (sponge.SpongeCore.absorb_loop.body rate data a i done >>= fun r =>
        match r with
        | ControlFlow.cont (a', i', d') => sponge.SpongeCore.absorb_loop a' i' rate data d'
        | ControlFlow.done x => ok x) := by
  unfold sponge.SpongeCore.absorb_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨a', i', d'⟩ | x <;> rfl

/-- A `usize` of value `n`, when `n` fits. -/
def mkU (n : Nat) : Usize :=
  if h : n < 2 ^ UScalarTy.Usize.numBits then UScalar.ofNatCore n h else 0#usize

theorem mkU_val (n : Nat) (h : n < 2 ^ UScalarTy.Usize.numBits) : (mkU n).val = n := by
  unfold mkU
  rw [dif_pos h]
  rfl

theorem mkU_self (x : Usize) : mkU x.val = x :=
  UScalar.val_eq_imp _ _ (mkU_val _ x.hBounds)

theorem absorb_pos_lt (R : Nat) : ∀ (l : List UInt8) (A : Lanes) (p : Nat), p < R →
    (absorb R (A, p) l).2 < R
  | [], _, _, h => h
  | a :: l, A, p, h => by
    simp only [absorb, List.foldl_cons, absorbByte]
    split
    · exact absorb_pos_lt R l _ 0 (by omega)
    · exact absorb_pos_lt R l _ (p + 1) (by omega)

theorem absorb_loop_spec (rate : Usize) (data : Slice U8) (A0 : Lanes) (p0 : Nat)
    (hR2 : rate.val ≤ 200) (n : Nat) :
    ∀ (a : Array U64 25#usize) (i done : Usize), data.val.length - done.val ≤ n →
      done.val ≤ data.val.length → i.val < rate.val →
      (toL a, i.val) = absorb rate.val (A0, p0) ((data.val.map b8).take done.val) →
      sponge.SpongeCore.absorb_loop a i rate data done =
        ok (ofL (absorb rate.val (A0, p0) (data.val.map b8)).1,
          mkU (absorb rate.val (A0, p0) (data.val.map b8)).2) := by
  have hW := len_lt data
  induction n with
  | zero =>
    intro a i done hn hd hi hst
    have he : done.val = data.val.length := by omega
    rw [absorb_loop_step]
    simp only [sponge.SpongeCore.absorb_loop.body, ult, Slice.len_val,
      show ¬ done.val < data.val.length by omega, ite_false, bind_tc_eq, bind_ok]
    rw [he, List.take_of_length_le (by simp)] at hst
    rw [← hst, ofL_toL, mkU_self]
  | succ n ih =>
    intro a i done hn hd hi hst
    by_cases hlt : done.val < data.val.length
    · rw [absorb_loop_step]
      simp (disch := arith) only [sponge.SpongeCore.absorb_loop.body, ult, Slice.len_val, hlt,
        ite_true, bind_tc_eq, bind_ok, usub, minUs_eq, uadd, Std.bind_assoc]
      apply slice_then _ _ _ _ _ (by arith) (by arith)
      intro S hS hSl
      simp only [core_val, Nat.add_sub_cancel_left] at hS hSl
      rw [xor_bytes_spec _ _ _ (by arith), bind_ok]
      simp only [ueq, core_val, bind_ite, bind_ok, permute_spec]
      have hst' := absorb_chunk rate.val data S A0 p0 (toL a) i.val done.val _ (by arith)
        (by arith) (by arith) hS hst
      split
      · next hf =>
        apply ih _ _ _ (by arith) (by arith) (by arith)
        simp only [core_val, toL_ofL, v0]
        rw [hst', if_pos hf, hSl]
      · next hf =>
        apply ih _ _ _ (by arith) (by arith) (by arith)
        simp only [core_val, toL_ofL]
        rw [hst', if_neg hf, hSl]
    · rw [absorb_loop_step]
      simp only [sponge.SpongeCore.absorb_loop.body, ult, Slice.len_val, hlt, ite_false,
        bind_tc_eq, bind_ok]
      rw [show done.val = data.val.length by omega, List.take_of_length_le (by simp)] at hst
      rw [← hst, ofL_toL, mkU_self]

/-- `SpongeCore.absorb` is the model's `absorb`. -/
theorem absorb_spec (self : sponge.SpongeCore) (rate : Usize) (data : Slice U8)
    (h1 : self.pos.val < rate.val) (h2 : rate.val ≤ 200) :
    sponge.SpongeCore.absorb self rate data =
      ok { lanes := ofL (absorb rate.val (toL self.lanes, self.pos.val) (data.val.map b8)).1,
           pos := mkU (absorb rate.val (toL self.lanes, self.pos.val) (data.val.map b8)).2 } := by
  unfold sponge.SpongeCore.absorb
  rw [massert_ok _ (show self.pos < rate by rw [ult]; exact h1)]
  simp only [bind_ok]
  rw [absorb_loop_spec rate data (toL self.lanes) self.pos.val h2 _
    self.lanes self.pos 0#usize (Nat.le_refl _) (by rw [v0]; omega) h1
    (by rw [v0, List.take_zero]; rfl), bind_ok]
  rfl


/-! ## Reading bytes out -/

/-- Byte `p` of the state, as `read_byte` reads it. -/
def byteU (lanes : Array U64 25#usize) (p : Nat) : U8 :=
  (core.num.U64.to_le_bytes lanes.val[p / 8]!).val[p % 8]!

theorem byteU_spec (lanes : Array U64 25#usize) (p : Nat) (hp : p < 200) :
    b8 (byteU lanes p) = getByte (toL lanes) p := by
  apply UInt8.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [b8, UInt8.toBitVec_ofBitVec, getByte, byteOfFn_bit _ _ hj, byteU,
    stBit_toL _ (show 8 * p + j < 1600 by omega)]
  rw [le_byte_bit _ (p % 8) j (by omega) hj, show (8 * p + j) / 64 = p / 8 by omega,
    show (8 * p + j) % 64 = 8 * (p % 8) + j by omega]

theorem read_byte_eq (lanes : Array U64 25#usize) (pos : Usize) (hp : pos.val < 200) :
    sponge.read_byte lanes pos = ok (byteU lanes pos.val) := by
  have hm : pos.val % 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  have hd : pos.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
  have hk : (UScalar.ofNat (ty := .Usize) (pos.val / 8) hd).val < (25#usize : Usize).val := by
    rw [usize_val]; show pos.val / 8 < 25; omega
  have hk8 : (UScalar.ofNat (ty := .Usize) (pos.val % 8) hm).val < (8#usize : Usize).val := by
    rw [usize_val]; show pos.val % 8 < 8; omega
  unfold sponge.read_byte
  simp only [lift_eq, bind_ok, usize_rem pos 8#usize (by decide) hm, usize_val,
    usize_div pos 8#usize (by decide) hd, index_ok _ _ hk, index_ok _ _ hk8]
  rfl

theorem slice_update_ok {α : Type} (s : Slice α) (i : Usize) (x : α) (h : i.val < s.val.length) :
    Slice.update s i x = ok (s.set i x) := by
  unfold Slice.update
  rw [List.getElem?_eq_getElem h]
  rfl

theorem index_mut_then {α β : Type} (s : Slice α) (a b : Usize)
    (k : Slice α × (Slice α → Slice α) → Result β) (r : Result β) (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ s.val.length)
    (hk : ∀ t back, t.val = s.val.slice a.val b.val →
      (∀ s2 : Slice α, (back s2).val = s.val.setSlice! a.val s2.val) → k (t, back) = r) :
    Aeneas.Std.bind (core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice α) s { start := a, «end» := b }) k = r := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  rw [if_pos ⟨h1, h2⟩, bind_ok]
  apply hk
  · exact Slice.from_val _ _
  · intro s2
    exact Slice.from_val _ _

theorem list8 {α : Type} [Inhabited α] (l : List α) (h : l.length = 8) :
    l = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
    ⟨a8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

theorem store_lane_then {β : Type} (out : Slice U8) (i : Usize) (lane : U64)
    (k : Slice U8 → Result β) (r : Result β) (h : i.val + 8 ≤ out.val.length)
    (hk : ∀ out', out'.val = out.val.setSlice! i.val (core.num.U64.to_le_bytes lane).val →
      k out' = r) :
    Aeneas.Std.bind (sponge.store_lane out i lane) k = r := by
  have hW := len_lt out
  unfold sponge.store_lane
  simp (disch := arith) only [lift_eq, bind_ok, uadd, Std.bind_assoc]
  apply index_mut_then _ _ _ _ _ (by arith) (by arith)
  intro o back ho hback
  have hol : o.val.length = 8 := by
    rw [ho, List.slice_length, core_val, v8]; omega
  have h8 : (core.num.U64.to_le_bytes lane).val.length = 8 :=
    (core.num.U64.to_le_bytes lane).length_eq
  simp (disch := arith) only [Std.uncurry_apply_pair, index_ok, slice_update_ok, bind_ok]
  apply hk
  rw [hback]
  apply congrArg (List.setSlice! out.val i.val)
  simp only [Slice.set_val_eq, lit_val]
  rw [list8 o.val hol]
  simp only [List.set_cons_zero, List.set_cons_succ]
  exact (list8 _ h8).symm


/-- `out` holds the state's bytes from `off` at its first `i` positions, and `pos` is `off + i`. -/
def RInv (lanes : Array U64 25#usize) (off n0 : Nat) (out : Slice U8) (pos i : Usize) : Prop :=
  out.val.length = n0 ∧ pos.val = off + i.val ∧ i.val ≤ n0 ∧
    ∀ k, k < i.val → out.val[k]! = byteU lanes (off + k)

theorem rinv_set (lanes : Array U64 25#usize) (off n0 : Nat) (out : Slice U8) (pos i : Usize)
    (h : RInv lanes off n0 out pos i) (hi : i.val < n0) (hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hp : pos.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    RInv lanes off n0 (out.set i (byteU lanes pos.val))
      (UScalar.ofNatCore (pos.val + (1#usize : Usize).val) (by rw [v1]; exact hp))
      (UScalar.ofNatCore (i.val + (1#usize : Usize).val) (by rw [v1]; exact hb)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [Slice.set_val_eq, List.length_set, h1], by simp only [core_val, v1]; omega,
    by simp only [core_val, v1]; omega, ?_⟩
  intro k hk
  simp only [core_val, v1] at hk
  rw [Slice.set_val_eq]
  by_cases e : k = i.val
  · subst e
    rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self, h2]
  · rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (Ne.symm e),
      ← getElem!_pos out.val k (by omega), h4 k (by omega)]

theorem rd0_step (lanes : Array U64 25#usize) (out : Slice U8) (pos i : Usize) :
    sponge.read_bytes_loop0 lanes out pos i =
      (sponge.read_bytes_loop0.body lanes out pos i >>= fun r =>
        match r with
        | ControlFlow.cont (o, p, j) => sponge.read_bytes_loop0 lanes o p j
        | ControlFlow.done x => ok x) := by
  unfold sponge.read_bytes_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨o, p, j⟩ | x <;> rfl

theorem rd1_step (lanes : Array U64 25#usize) (out : Slice U8) (pos i : Usize) :
    sponge.read_bytes_loop1 lanes out pos i =
      (sponge.read_bytes_loop1.body lanes out pos i >>= fun r =>
        match r with
        | ControlFlow.cont (o, p, j) => sponge.read_bytes_loop1 lanes o p j
        | ControlFlow.done x => ok x) := by
  unfold sponge.read_bytes_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨o, p, j⟩ | x <;> rfl

theorem rd2_step (lanes : Array U64 25#usize) (out : Slice U8) (pos i : Usize) :
    sponge.read_bytes_loop2 lanes out pos i =
      (sponge.read_bytes_loop2.body lanes out pos i >>= fun r =>
        match r with
        | ControlFlow.cont (o, p, j) => sponge.read_bytes_loop2 lanes o p j
        | ControlFlow.done x => ok x) := by
  unfold sponge.read_bytes_loop2
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨o, p, j⟩ | x <;> rfl

theorem rd0_spec (lanes : Array U64 25#usize) (off n0 : Nat) (hoff : off + n0 ≤ 200) (n : Nat) :
    ∀ (out : Slice U8) (pos i : Usize), n0 - i.val ≤ n → RInv lanes off n0 out pos i →
      ∃ out' pos' i', sponge.read_bytes_loop0 lanes out pos i = ok (out', pos', i') ∧
        RInv lanes off n0 out' pos' i' ∧ (i'.val = n0 ∨ pos'.val % 8 = 0) := by
  induction n with
  | zero =>
    intro out pos i hn h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [rd0_step]
    simp only [sponge.read_bytes_loop0.body, ult, Slice.len_val, h1,
      show ¬ i.val < n0 by omega, ite_false, bind_tc_eq, bind_ok]
    exact ⟨out, pos, i, rfl, ⟨h1, h2, h3, h4⟩, Or.inl (by omega)⟩
  | succ n ih =>
    intro out pos i hn h
    have h' := h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hlt : i.val < n0
    · by_cases hz : pos.val % 8 = 0
      · rw [rd0_step]
        simp only [sponge.read_bytes_loop0.body, ult, Slice.len_val, h1, hlt, ite_true,
          bind_tc_eq, bind_ok, lift_eq, bne_zero, and7, hz, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ite_false]
        exact ⟨out, pos, i, rfl, h', Or.inr hz⟩
      · rw [rd0_step]
        simp only [sponge.read_bytes_loop0.body, ult, Slice.len_val, h1, hlt, ite_true,
          bind_tc_eq, bind_ok, lift_eq, bne_zero, and7, hz, ne_eq, not_false_eq_true,
          decide_true]
        simp (disch := arith) only [read_byte_eq, slice_update_ok, uadd, bind_ok]
        exact ih _ _ _ (by arith) (rinv_set lanes off n0 out pos i h' hlt (by arith) (by arith))
    · rw [rd0_step]
      simp only [sponge.read_bytes_loop0.body, ult, Slice.len_val, h1, hlt, ite_false,
        bind_tc_eq, bind_ok]
      exact ⟨out, pos, i, rfl, h', Or.inl (by omega)⟩

theorem rd2_spec (lanes : Array U64 25#usize) (off n0 : Nat) (hoff : off + n0 ≤ 200) (n : Nat) :
    ∀ (out : Slice U8) (pos i : Usize), n0 - i.val ≤ n → RInv lanes off n0 out pos i →
      ∃ out', sponge.read_bytes_loop2 lanes out pos i = ok out' ∧
        RInv lanes off n0 out' (UScalar.ofNatCore (off + n0) (by have := w_big; omega))
          (UScalar.ofNatCore n0 (by have := w_big; omega)) := by
  induction n with
  | zero =>
    intro out pos i hn h
    have h' := h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [rd2_step]
    simp only [sponge.read_bytes_loop2.body, ult, Slice.len_val, h1,
      show ¬ i.val < n0 by omega, ite_false, bind_tc_eq, bind_ok]
    refine ⟨out, rfl, h1, by simp only [core_val], by simp only [core_val]; omega, ?_⟩
    intro k hk
    rw [core_val] at hk
    exact h4 k (by omega)
  | succ n ih =>
    intro out pos i hn h
    have h' := h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hlt : i.val < n0
    · rw [rd2_step]
      simp only [sponge.read_bytes_loop2.body, ult, Slice.len_val, h1, hlt, ite_true,
        bind_tc_eq, bind_ok]
      simp (disch := arith) only [read_byte_eq, slice_update_ok, uadd, bind_ok]
      exact ih _ _ _ (by arith) (rinv_set lanes off n0 out pos i h' hlt (by arith) (by arith))
    · rw [rd2_step]
      simp only [sponge.read_bytes_loop2.body, ult, Slice.len_val, h1, hlt, ite_false,
        bind_tc_eq, bind_ok]
      refine ⟨out, rfl, h1, by simp only [core_val], by simp only [core_val]; omega, ?_⟩
      intro k hk
      rw [core_val] at hk
      exact h4 k (by omega)


theorem store_lane_eq (out : Slice U8) (i : Usize) (lane : U64) (h : i.val + 8 ≤ out.val.length) :
    sponge.store_lane out i lane =
      ok (out.setSlice! i.val (core.num.U64.to_le_bytes lane).val) := by
  have e := store_lane_then out i lane ok (ok (out.setSlice! i.val
    (core.num.U64.to_le_bytes lane).val)) h (fun out' h' => by
      apply congrArg ok
      apply Slice.ext
      rw [h', Slice.setSlice!_val])
  rwa [Std.bind_pure] at e

theorem le_bytes_byteU (lanes : Array U64 25#usize) (p j : Nat) (hp : p % 8 = 0) (hj : j < 8) :
    (core.num.U64.to_le_bytes lanes.val[p / 8]!).val[j]! = byteU lanes (p + j) := by
  simp only [byteU, show (p + j) / 8 = p / 8 by omega, show (p + j) % 8 = j by omega]

theorem rd1_spec (lanes : Array U64 25#usize) (off n0 : Nat) (hoff : off + n0 ≤ 200) (n : Nat) :
    ∀ (out : Slice U8) (pos i : Usize), n0 - i.val ≤ n → RInv lanes off n0 out pos i →
      (i.val = n0 ∨ pos.val % 8 = 0) →
      ∃ out' pos' i', sponge.read_bytes_loop1 lanes out pos i = ok (out', pos', i') ∧
        RInv lanes off n0 out' pos' i' ∧ n0 < i'.val + 8 := by
  induction n with
  | zero =>
    intro out pos i hn h _
    have h' := h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [rd1_step]
    simp (disch := arith) only [sponge.read_bytes_loop1.body, uadd, ule, core_val, v8,
      Slice.len_val, h1, show ¬ i.val + 8 ≤ n0 by omega, ite_false, bind_tc_eq, bind_ok]
    exact ⟨out, pos, i, rfl, h', by omega⟩
  | succ n ih =>
    intro out pos i hn h hm
    have h' := h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hlt : i.val + 8 ≤ n0
    · have hm0 : pos.val % 8 = 0 := by omega
      have hd : pos.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
      rw [rd1_step]
      simp (disch := arith) only [sponge.read_bytes_loop1.body, uadd, ule, core_val, v8,
        Slice.len_val, h1, hlt, ite_true, bind_tc_eq, bind_ok,
        usize_div pos 8#usize (by decide) hd, index_ok, store_lane_eq, usize_val]
      apply ih _ _ _ (by arith) _ (Or.inr (by simp only [core_val, v8]; omega))
      refine ⟨by rw [Slice.setSlice!_val, List.length_setSlice!, h1],
        by simp only [core_val, v8]; omega, by simp only [core_val, v8]; omega, ?_⟩
      intro k hk
      simp only [core_val, v8] at hk
      have hb8 : (core.num.U64.to_le_bytes lanes.val[pos.val / 8]!).val.length = 8 :=
        (core.num.U64.to_le_bytes lanes.val[pos.val / 8]!).length_eq
      rw [Slice.setSlice!_val]
      by_cases hk2 : k < i.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ hk2, h4 k hk2]
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
          le_bytes_byteU lanes pos.val (k - i.val) hm0 (by omega)]
        congr 1
        omega
    · rw [rd1_step]
      simp (disch := arith) only [sponge.read_bytes_loop1.body, uadd, ule, core_val, v8,
        Slice.len_val, h1, hlt, ite_false, bind_tc_eq, bind_ok]
      exact ⟨out, pos, i, rfl, h', by omega⟩

/-- `read_bytes` reads the state's bytes from `off`. -/
theorem read_bytes_spec (lanes : Array U64 25#usize) (off : Usize) (out : Slice U8)
    (h : off.val + out.val.length ≤ 200) :
    ∃ out', sponge.read_bytes lanes off out = ok out' ∧ out'.val.length = out.val.length ∧
      ∀ k, k < out.val.length → out'.val[k]! = byteU lanes (off.val + k) := by
  unfold sponge.read_bytes
  simp (disch := arith) only [massert_ok, bind_ok, usub]
  obtain ⟨o0, p0, i0, e0, r0, m0⟩ := rd0_spec lanes off.val out.val.length h _ out off 0#usize
    (Nat.le_refl _) ⟨rfl, by rw [v0]; omega, by rw [v0]; omega, fun k hk => by rw [v0] at hk; omega⟩
  rw [e0, bind_ok]
  obtain ⟨o1, p1, i1, e1, r1, _⟩ := rd1_spec lanes off.val out.val.length h _ o0 p0 i0
    (Nat.le_refl _) r0 m0
  simp only [Std.uncurry_apply_pair]
  rw [e1, bind_ok]
  simp only [Std.uncurry_apply_pair]
  obtain ⟨o2, e2, r2⟩ := rd2_spec lanes off.val out.val.length h _ o1 p1 i1 (Nat.le_refl _) r1
  obtain ⟨l2, _, _, f2⟩ := r2
  refine ⟨o2, e2, l2, fun k hk => f2 k (by simp only [core_val]; exact hk)⟩


/-- What `read_bytes` writes: the state's bytes from `off`, one per byte of `out`. -/
def rdS (lanes : Array U64 25#usize) (off : Nat) (out : Slice U8) : Slice U8 :=
  Slice.from (List.ofFn fun k : Fin out.val.length => byteU lanes (off + k))
    (by rw [List.length_ofFn]; exact out.property)

theorem rdS_get (lanes : Array U64 25#usize) (off : Nat) (out : Slice U8) (k : Nat)
    (hk : k < out.val.length) : (rdS lanes off out).val[k]! = byteU lanes (off + k) := by
  simp only [rdS, Slice.from_val]
  rw [getElem!_pos _ k (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]

theorem rdS_len (lanes : Array U64 25#usize) (off : Nat) (out : Slice U8) :
    (rdS lanes off out).val.length = out.val.length := by
  simp only [rdS, Slice.from_val, List.length_ofFn]

theorem read_bytes_eq (lanes : Array U64 25#usize) (off : Usize) (out : Slice U8)
    (h : off.val + out.val.length ≤ 200) :
    sponge.read_bytes lanes off out = ok (rdS lanes off.val out) := by
  obtain ⟨o, e, hl, hk⟩ := read_bytes_spec lanes off out h
  rw [e]
  apply congrArg ok
  apply Slice.ext
  apply List.ext_getElem (by rw [hl, rdS_len])
  intro k h1 h2
  rw [← getElem!_pos o.val k h1, ← getElem!_pos _ k h2, hk k (by omega),
    rdS_get _ _ _ k (by omega)]

theorem iterP_succ (A : Lanes) : ∀ q, iterP (q + 1) A = keccakPL 24 (iterP q A) := by
  intro q
  induction q generalizing A with
  | zero => rfl
  | succ q ih => exact ih (keccakPL 24 A)

theorem divmod_eq (q R r : Nat) (hr : r < R) : (q * R + r) / R = q ∧ (q * R + r) % R = r := by
  have hR : 0 < R := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Byte `k` of the output stream of a squeezing sponge that starts at `(A0, p0)`. -/
def sqByte (R : Nat) (A0 : Lanes) (p0 k : Nat) : UInt8 :=
  getByte (iterP ((p0 + k) / R) A0) ((p0 + k) % R)

/-- After `d` output bytes the sponge's state and position. -/
def SqInv (R : Nat) (A0 : Lanes) (p0 d : Nat) (a : Array U64 25#usize) (i : Usize) : Prop :=
  i.val ≤ R ∧ ∃ q, q * R + i.val = p0 + d ∧ toL a = iterP q A0

theorem sq_step (a : Array U64 25#usize) (i rate : Usize) (out : Slice U8) (done : Usize) :
    sponge.SpongeCore.squeeze_loop a i rate out done =
      (sponge.SpongeCore.squeeze_loop.body rate a i out done >>= fun r =>
        match r with
        | ControlFlow.cont (a', i', o', d') => sponge.SpongeCore.squeeze_loop a' i' rate o' d'
        | ControlFlow.done x => ok x) := by
  unfold sponge.SpongeCore.squeeze_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨a', i', o', d'⟩ | x <;> rfl

theorem squeeze_loop_then {β : Type} (rate : Usize) (A0 : Lanes) (p0 n0 : Nat) (hR : 0 < rate.val)
    (hR2 : rate.val ≤ 200) (k : (Array U64 25#usize) × Usize × (Slice U8) → Result β)
    (r : Result β) (hk : ∀ a' i' out', out'.val.length = n0 → SqInv rate.val A0 p0 n0 a' i' →
      (∀ j, j < n0 → b8 out'.val[j]! = sqByte rate.val A0 p0 j) → k (a', i', out') = r)
    (n : Nat) :
    ∀ (a : Array U64 25#usize) (i : Usize) (out : Slice U8) (done : Usize),
      n0 - done.val ≤ n → out.val.length = n0 → done.val ≤ n0 →
      SqInv rate.val A0 p0 done.val a i →
      (∀ j, j < done.val → b8 out.val[j]! = sqByte rate.val A0 p0 j) →
      Aeneas.Std.bind (sponge.SpongeCore.squeeze_loop a i rate out done) k = r := by
  induction n with
  | zero =>
    intro a i out done hn hl hd hs hb
    rw [sq_step]
    simp only [sponge.SpongeCore.squeeze_loop.body, ult, Slice.len_val, hl,
      show ¬ done.val < n0 by omega, ite_false, bind_tc_eq, bind_ok]
    exact hk a i out hl (show done.val = n0 by omega ▸ hs)
      (fun j hj => hb j (by omega))
  | succ n ih =>
    intro a i out done hn hl hd hs hb
    have hW := len_lt out
    by_cases hlt : done.val < n0
    · obtain ⟨hiR, q, hq, ha⟩ := hs
      rw [sq_step]
      simp only [sponge.SpongeCore.squeeze_loop.body, ult, Slice.len_val, hl, hlt, ite_true,
        bind_tc_eq, bind_ok, Std.bind_assoc, ueq, bind_ite, permute_spec]
      -- After an optional permutation: the state `a1` at position `i2`, `q1` blocks in.
      have key : ∀ (a1 : Array U64 25#usize) (i2 : Usize) (q1 : Nat), i2.val < rate.val →
          q1 * rate.val + i2.val = p0 + done.val → toL a1 = iterP q1 A0 →
          Aeneas.Std.bind (do
            let i3 ← rate - i2
            let i5 ← Slice.len out - done
            let take ← sponge.min i3 i5
            let i6 ← done + take
            let (s, index_mut_back) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) out { start := done, «end» := i6 }
            let s1 ← sponge.read_bytes a1 i2 s
            let i7 ← i2 + take
            ok (ControlFlow.cont (a1, i7, index_mut_back s1, i6)))
            (fun r => Aeneas.Std.bind (match r with
              | ControlFlow.cont (a', i', o', d') => sponge.SpongeCore.squeeze_loop a' i' rate o' d'
              | ControlFlow.done x => ok x) k) = r := by
        intro a1 i2 q1 hi2 hq1 ha1
        simp (disch := arith) only [usub, minUs_eq, uadd, bind_ok, Std.bind_assoc]
        apply index_mut_then _ _ _ _ _ (by arith) (by arith)
        intro s back hs hback
        have hsl : s.val.length = min (rate.val - i2.val) (n0 - done.val) := by
          rw [hs, List.slice_length]; simp only [core_val, minUs_val, Slice.len_val, Slice.length, hl]; omega
        have hs1 : s.val.length ≤ rate.val - i2.val := by rw [hsl]; exact Nat.min_le_left _ _
        have hs2 : s.val.length ≤ n0 - done.val := by rw [hsl]; exact Nat.min_le_right _ _
        simp only [Std.uncurry_apply_pair]
        rw [read_bytes_eq a1 i2 s (by omega)]
        simp (disch := arith) only [bind_ok, uadd]
        apply ih _ _ _ _ (by arith) (by rw [hback, List.length_setSlice!, hl])
          (by arith)
        · refine ⟨by arith, q1, by simp only [core_val, minUs_val, Slice.len_val, Slice.length, hl]; omega, ha1⟩
        · intro j hj
          simp only [core_val, minUs_val, Slice.len_val, Slice.length, hl] at hj
          rw [hback]
          by_cases hj2 : j < done.val
          · rw [List.getElem!_setSlice!_prefix _ _ _ _ hj2, hb j hj2]
          · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [rdS_len]; omega,
              by omega⟩, rdS_get _ _ _ _ (by omega), byteU_spec _ _ (by omega), ha1]
            have e := divmod_eq q1 rate.val (i2.val + (j - done.val)) (by omega)
            unfold sqByte
            rw [show p0 + j = q1 * rate.val + (i2.val + (j - done.val)) by omega, e.1, e.2]
      split
      · next hf =>
        exact key _ 0#usize (q + 1) (by rw [v0]; omega) (by rw [v0, Nat.succ_mul]; omega)
          (by rw [toL_ofL, iterP_succ, ha])
      · next hf =>
        exact key a i q (by omega) hq ha
    · rw [sq_step]
      simp only [sponge.SpongeCore.squeeze_loop.body, ult, Slice.len_val, hl, hlt, ite_false,
        bind_tc_eq, bind_ok]
      exact hk a i out hl (show done.val = n0 by omega ▸ hs) (fun j hj => hb j (by omega))


/-! ## The sponge API -/

theorem iterP_add (A : Lanes) (m : Nat) : ∀ q, iterP m (iterP q A) = iterP (q + m) A := by
  intro q
  induction q generalizing A with
  | zero => rw [Nat.zero_add]; rfl
  | succ q ih =>
    show iterP m (iterP q (keccakPL 24 A)) = iterP (q + 1 + m) A
    rw [ih, show q + 1 + m = q + m + 1 by omega]
    rfl

/-- The model's empty sponge. -/
def zeroL : Lanes := Vector.replicate 25 0

theorem toL_zero : toL (Array.repeat 25#usize 0#u64) = zeroL := by
  apply Vector.ext
  intro j hj
  simp only [toL, Vector.getElem_ofFn, zeroL, Vector.getElem_replicate, Array.repeat_val]
  rw [getElem!_pos _ j (by simp; omega), List.getElem_replicate]
  rfl

/-- `s` has absorbed the bytes `M`. -/
def Absorbed {R : Usize} (s : sponge.Absorbing R) (M : List UInt8) : Prop :=
  s.core.pos.val < R.val ∧ (toL s.core.lanes, s.core.pos.val) = absorb R.val (zeroL, 0) M

/-- `q` has squeezed `k` bytes of the output stream of the padded state `A`. -/
def Squeezed {R : Usize} (q : sponge.Squeezing R) (A : Lanes) (k : Nat) : Prop :=
  SqInv R.val A 0 k q.core.lanes q.core.pos

/-- A new sponge has absorbed nothing. -/
theorem new_spec (R : Usize) (hR : 0 < R.val) (h : sponge.Absorbing.RATE_IS_VALID R = ok ()) :
    ∃ s, sponge.Absorbing.new R = ok s ∧ Absorbed s [] := by
  unfold sponge.Absorbing.new
  rw [h, bind_ok]
  simp only [sponge.SpongeCore.new, bind_ok]
  exact ⟨_, rfl, by rw [v0]; exact hR, by rw [toL_zero, v0]; rfl⟩

/-- `absorb`'s stack wipe writes only memory the model has no value in: it leaves the sponge
`absorb_unwiped` leaves. -/
theorem absorb_eq_unwiped {R : Usize} (s : sponge.Absorbing R) (data : Slice U8) :
    sponge.Absorbing.absorb s data = sponge.Absorbing.absorb_unwiped s data := by
  simp only [sponge.Absorbing.absorb, sponge.Absorbing.absorb_unwiped, lift,
    keccak_kmac.wipe.wipe_frames, bind_ok, ite_self]

/-- As `absorb_eq_unwiped`, for `finalize`. -/
theorem finalize_eq_unwiped {R : Usize} (s : sponge.Absorbing R) (d : sponge.Domain) :
    sponge.Absorbing.finalize s d = sponge.Absorbing.finalize_unwiped s d := by
  simp only [sponge.Absorbing.finalize, keccak_kmac.wipe.wipe_frames, bind_ok, Std.bind_pure]

/-- As `absorb_eq_unwiped`, for `squeeze`. -/
theorem squeeze_eq_unwiped {R : Usize} (q : sponge.Squeezing R) (out : Slice U8) :
    sponge.Squeezing.squeeze q out = sponge.Squeezing.squeeze_unwiped q out := by
  simp only [sponge.Squeezing.squeeze, sponge.Squeezing.squeeze_unwiped, lift,
    keccak_kmac.wipe.wipe_frames, bind_ok, ite_self]

/-- `absorb` appends the data to what the sponge has absorbed. -/
theorem absorb_api {R : Usize} (s : sponge.Absorbing R) (M : List UInt8) (data : Slice U8)
    (hR2 : R.val ≤ 200) (h : Absorbed s M) :
    ∃ s', sponge.Absorbing.absorb s data = ok s' ∧ Absorbed s' (M ++ data.val.map b8) := by
  obtain ⟨h1, h2⟩ := h
  rw [absorb_eq_unwiped]
  unfold sponge.Absorbing.absorb_unwiped
  rw [absorb_spec _ _ _ h1 hR2, bind_ok]
  have hp := absorb_pos_lt R.val (data.val.map b8) (toL s.core.lanes) s.core.pos.val h1
  have e : absorb R.val (zeroL, 0) (M ++ data.val.map b8) =
      absorb R.val (toL s.core.lanes, s.core.pos.val) (data.val.map b8) := by
    rw [h2]
    simp only [absorb, List.foldl_append]
  refine ⟨_, rfl, ?_, ?_⟩
  · show (mkU _).val < R.val
    rw [mkU_val _ (by have := w_big; omega)]
    exact hp
  · show (toL (ofL _), (mkU _).val) = _
    rw [toL_ofL, mkU_val _ (by have := w_big; omega), e]

/-- `finalize` pads what the sponge has absorbed and permutes: its output stream starts. -/
theorem finalize_api {R : Usize} (s : sponge.Absorbing R) (M : List UInt8) (dom : sponge.Domain)
    (hR2 : R.val ≤ 200) (h : Absorbed s M) :
    ∃ q, sponge.Absorbing.finalize s dom = ok q ∧
      Squeezed q (Keccak.SpongeBytes.pad R.val (b8 dom) (absorb R.val (zeroL, 0) M)) 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [finalize_eq_unwiped]
  unfold sponge.Absorbing.finalize_unwiped
  rw [pad_spec _ _ _ h1 hR2, bind_ok]
  refine ⟨_, rfl, by show (0#usize : Usize).val ≤ R.val; rw [v0]; omega, 0, by
    show 0 * R.val + (0#usize : Usize).val = 0 + 0; rw [v0]; omega, ?_⟩
  show toL (ofL _) = _
  rw [toL_ofL, ← h2]
  rfl

/-- Padding the sponge and squeezing its core in place, as the one-call functions do, writes what
`finalize` and a squeeze of the `Squeezing` it returns write. -/
theorem pad_squeeze_in_place {R : Usize} (a : sponge.Absorbing R) (d : sponge.Domain)
    (out : Slice U8) :
    ((do
      let (core, _) ← sponge.Absorbing.core_mut a
      let core1 ← sponge.SpongeCore.pad core R d
      let (_, out1) ← sponge.SpongeCore.squeeze core1 R out
      ok out1) : Result (Slice U8)) = ((do
      let q ← sponge.Absorbing.finalize a d
      let (_, out1) ← sponge.Squeezing.squeeze q out
      ok out1) : Result (Slice U8)) := by
  simp only [finalize_eq_unwiped, squeeze_eq_unwiped]
  unfold sponge.Absorbing.core_mut sponge.Absorbing.finalize_unwiped sponge.Squeezing.squeeze_unwiped
  simp only [bind_ok, Std.bind_assoc, Std.uncurry_apply_pair]
  congr 1
  funext c
  congr 1
  funext p
  cases p
  simp only [Std.uncurry_apply_pair, bind_ok]

/-- The second half of a pair, read through the destructuring bind or through `.2`. -/
theorem bind_snd {α β : Type} (x : Result (α × β)) :
    ((do let (_, b) ← x; ok b) : Result β) = ((do let r ← x; ok r.2) : Result β) := by
  congr 1

theorem sqByte_shift (R : Nat) (hR : 0 < R) (A : Lanes) (q1 p k j : Nat) (hk : q1 * R + p = k) :
    sqByte R (iterP q1 A) p j = sqByte R A 0 (k + j) := by
  unfold sqByte
  rw [iterP_add, Nat.zero_add, ← hk, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hR,
    Nat.mul_add_mod]

/-- `squeeze` writes the next bytes of the output stream. -/
theorem squeeze_then {β : Type} {R : Usize} (q : sponge.Squeezing R) (A : Lanes) (k : Nat)
    (out : Slice U8) (K : sponge.Squeezing R × Slice U8 → Result β) (r : Result β)
    (hR : 0 < R.val) (hR2 : R.val ≤ 200) (h : Squeezed q A k)
    (hK : ∀ q' out', out'.val.length = out.val.length → Squeezed q' A (k + out.val.length) →
      (∀ j, j < out.val.length → b8 out'.val[j]! = sqByte R.val A 0 (k + j)) → K (q', out') = r) :
    Aeneas.Std.bind (sponge.Squeezing.squeeze q out) K = r := by
  obtain ⟨hiR, q1, hq1, ha1⟩ := h
  rw [squeeze_eq_unwiped]
  unfold sponge.Squeezing.squeeze_unwiped sponge.SpongeCore.squeeze
  rw [massert_ok _ (show q.core.pos ≤ R by rw [ule]; exact hiR)]
  simp only [bind_ok, Std.bind_assoc]
  apply squeeze_loop_then R (toL q.core.lanes) q.core.pos.val out.val.length hR hR2 _ _ _ out.val.length
    q.core.lanes q.core.pos out 0#usize (by have := v0; omega) rfl (by have := v0; omega)
    ⟨hiR, 0, by rw [v0]; omega, rfl⟩ (fun j hj => by rw [v0] at hj; exact absurd hj (Nat.not_lt_zero j))
  intro a' i' out' hl hs hb
  simp only [bind_ok, Std.uncurry_apply_pair]
  obtain ⟨hi', q2, hq2, ha2⟩ := hs
  apply hK _ _ hl
  · refine ⟨hi', q1 + q2, ?_, ?_⟩
    · show (q1 + q2) * R.val + i'.val = 0 + (k + out.val.length)
      rw [Nat.add_mul]; omega
    · show toL a' = _
      rw [ha2, ha1, iterP_add]
  · intro j hj
    rw [hb j hj, ha1, sqByte_shift R.val hR A q1 q.core.pos.val k j (by omega)]

/-- The model sponge's output is its output stream: `hash_eq` makes it FIPS 202's KECCAK[c]. -/
theorem stream_eq (R : Nat) (hR : 0 < R) (dom : UInt8) (M : List UInt8) (n : Nat) :
    Keccak.SpongeBytes.hash R dom M n = List.ofFn fun j : Fin n =>
      sqByte R (Keccak.SpongeBytes.pad R dom (absorb R (zeroL, 0) M)) 0 j := by
  unfold Keccak.SpongeBytes.hash
  rw [squeeze_eq R hR n _ 0 (Nat.zero_le _)]
  rfl


/-! ## SHAKE and the incremental hashers -/

/-- A model byte as an extracted byte. -/
def ofb8 (x : UInt8) : U8 := ⟨x.toBitVec⟩

theorem b8_ofb8 (x : UInt8) : b8 (ofb8 x) = x := rfl

theorem ofb8_b8 (x : U8) : ofb8 (b8 x) = x := rfl

/-- A slice's bytes as the spec's byte string. -/
def bytesOf (data : Slice U8) : ByteArray := ⟨(data.val.map b8).toArray⟩

theorem bytesOf_list (data : Slice U8) : (bytesOf data).data.toList = data.val.map b8 := by
  simp only [bytesOf, List.toList_toArray]

theorem hash_len (R : Nat) (hR : 0 < R) (dom : UInt8) (M : List UInt8) (n : Nat) :
    (Keccak.SpongeBytes.hash R dom M n).length = n := by
  rw [stream_eq R hR, List.length_ofFn]

theorem rate_valid (R : Usize) (h0 : 0 < R.val) (h1 : R.val < 200) (h8 : R.val % 8 = 0) :
    sponge.Absorbing.RATE_IS_VALID R = ok () := by
  unfold sponge.Absorbing.RATE_IS_VALID
  rw [massert_ok _ (show R > 0#usize by rw [gt_iff_lt, ult, v0]; exact h0), bind_ok,
    massert_ok _ (show R < sponge.STATE_BYTES by rw [ult, v200]; exact h1), bind_ok]
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok, v8, h8]
  rfl

/-- Model bytes as an extracted slice of the length of `out`. -/
def outOf (l : List UInt8) (out : Slice U8) (h : l.length = out.val.length) : Slice U8 :=
  Slice.from (l.map ofb8) (by rw [List.length_map, h]; exact out.property)

theorem map_b8_ofb8 (l : List UInt8) : (l.map ofb8).map b8 = l := by
  rw [List.map_map]
  exact List.map_id' l

theorem map_ofb8_b8 (l : List U8) : (l.map b8).map ofb8 = l := by
  rw [List.map_map]
  exact List.map_id' l

theorem outOf_bytes (l : List UInt8) (out : Slice U8) (h : l.length = out.val.length) :
    (outOf l out h).val.map b8 = l := by
  simp only [outOf, Slice.from_val, map_b8_ofb8]

/-- The bytes a squeeze wrote, read back as the model's output. -/
theorem squeezed_bytes (R : Nat) (hR : 0 < R) (dom : UInt8) (M : List UInt8) (n : Nat)
    (out' : Slice U8) (hl : out'.val.length = n)
    (hb : ∀ j, j < n → b8 out'.val[j]! =
      sqByte R (Keccak.SpongeBytes.pad R dom (absorb R (zeroL, 0) M)) 0 (0 + j)) :
    out'.val.map b8 = Keccak.SpongeBytes.hash R dom M n := by
  apply List.ext_getElem (by rw [List.length_map, hl, hash_len R hR])
  intro j h1 h2
  rw [List.getElem_map, ← getElem!_pos out'.val j (by rw [List.length_map] at h1; exact h1),
    hb j (by rw [List.length_map, hl] at h1; exact h1)]
  simp only [stream_eq R hR, List.getElem_ofFn, Nat.zero_add]

/-- A sponge's absorb, finalize and squeeze write the model hash of what it absorbed. -/
theorem absorb_squeeze (R : Usize) (hR : 0 < R.val) (hR2 : R.val < 200) (hR8 : R.val % 8 = 0)
    (dom : sponge.Domain) (data out : Slice U8) :
    ∃ out', (do
      let a ← sponge.Absorbing.new R
      let a1 ← sponge.Absorbing.absorb a data
      let q ← sponge.Absorbing.finalize a1 dom
      let r ← sponge.Squeezing.squeeze q out
      ok r.2) = ok out' ∧
      out'.val.map b8 = Keccak.SpongeBytes.hash R.val (b8 dom) (data.val.map b8) out.val.length := by
  obtain ⟨s, hs, ha⟩ := new_spec R hR (rate_valid R hR hR2 hR8)
  obtain ⟨s1, hs1, ha1⟩ := absorb_api s [] data (by omega) ha
  obtain ⟨q, hq, hsq⟩ := finalize_api s1 _ dom (by omega) ha1
  rw [List.nil_append] at hsq
  rw [hs, bind_ok, hs1, bind_ok, hq, bind_ok]
  have hlen := len_lt out
  have hh := hash_len R.val hR (b8 dom) (data.val.map b8) out.val.length
  refine ⟨outOf _ out hh, ?_, outOf_bytes _ _ _⟩
  refine squeeze_then q _ 0 out _ _ hR (by omega) hsq ?_
  intro q' out' hl _ hb
  apply congrArg ok
  apply Slice.ext
  rw [← map_ofb8_b8 out'.val, squeezed_bytes R.val hR _ _ _ out' hl hb]
  simp only [outOf, Slice.from_val]

theorem shake256_eq (data out : Slice U8) : fips202.shake256 data out = (do
      let a ← sponge.Absorbing.new 136#usize
      let a1 ← sponge.Absorbing.absorb a data
      let q ← sponge.Absorbing.finalize a1 sponge.Domain.SHAKE
      let r ← sponge.Squeezing.squeeze q out
      ok r.2) := by
  unfold fips202.shake256
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, absorb_eq_unwiped]
  simp only [fips202.SHAKE256_RATE, pad_squeeze_in_place]
  simp only [bind_snd]

theorem shake128_eq (data out : Slice U8) : fips202.shake128 data out = (do
      let a ← sponge.Absorbing.new 168#usize
      let a1 ← sponge.Absorbing.absorb a data
      let q ← sponge.Absorbing.finalize a1 sponge.Domain.SHAKE
      let r ← sponge.Squeezing.squeeze q out
      ok r.2) := by
  unfold fips202.shake128
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, absorb_eq_unwiped]
  simp only [fips202.SHAKE128_RATE, pad_squeeze_in_place]
  simp only [bind_snd]

theorem b8_shake : b8 sponge.Domain.SHAKE = 0x1f := by
  unfold sponge.Domain.SHAKE
  rfl

/-- `fips202::shake256` writes FIPS 202's SHAKE256 of `data`. -/
theorem shake256_spec (data out : Slice U8) :
    ∃ out', fips202.shake256 data out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.shake256 (bytesOf data) out.val.length).data.toList := by
  rw [shake256_eq, shake256_hash, bytesOf_list, ← b8_shake]
  exact absorb_squeeze 136#usize (by decide) (by decide) (by decide) _ data out

/-- `fips202::shake128` writes FIPS 202's SHAKE128 of `data`. -/
theorem shake128_spec (data out : Slice U8) :
    ∃ out', fips202.shake128 data out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.shake128 (bytesOf data) out.val.length).data.toList := by
  rw [shake128_eq, shake128_hash, bytesOf_list, ← b8_shake]
  exact absorb_squeeze 168#usize (by decide) (by decide) (by decide) _ data out

/-! ## The one-call hashes -/

theorem xm_step (lanes : Array U64 25#usize) (bytes : Slice U8) (i : Usize) :
    sponge.xor_message_loop lanes bytes i =
      (sponge.xor_message_loop.body bytes lanes i >>= fun r =>
        match r with
        | ControlFlow.cont (l', i') => sponge.xor_message_loop l' bytes i'
        | ControlFlow.done x => ok x) := by
  unfold sponge.xor_message_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨l', i'⟩ | x <;> rfl

theorem xm_loop_spec (bytes : Slice U8) (A : Lanes) (hb : bytes.val.length ≤ 200) (n : Nat) :
    ∀ (lanes : Array U64 25#usize) (i : Usize), bytes.val.length - i.val ≤ n →
      i.val ≤ bytes.val.length → i.val % 8 = 0 →
      toL lanes = xorG A 0 i.val (at8 bytes 0) →
      ∃ lanes' i', sponge.xor_message_loop lanes bytes i = ok (lanes', i') ∧
        i'.val ≤ bytes.val.length ∧ bytes.val.length < i'.val + 8 ∧ i'.val % 8 = 0 ∧
        toL lanes' = xorG A 0 i'.val (at8 bytes 0) := by
  induction n with
  | zero =>
    intro lanes i hn hi hm hl
    rw [xm_step]
    simp (disch := arith) only [sponge.xor_message_loop.body, uadd, ule, core_val, v8,
      Slice.length, Slice.len_val, show ¬ i.val + 8 ≤ bytes.val.length by omega, ite_false,
      bind_ok, bind_tc_eq]
    exact ⟨lanes, i, rfl, hi, by omega, hm, hl⟩
  | succ n ih =>
    intro lanes i hn hi hm hl
    by_cases hlt : i.val + 8 ≤ bytes.val.length
    · obtain ⟨w, hw, hwb⟩ := load_lane_spec bytes i hlt
      have hd : i.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
      have hk : (UScalar.ofNat (ty := .Usize) (i.val / 8) hd).val < (25#usize : Usize).val := by
        rw [usize_val]; show i.val / 8 < 25; omega
      rw [xm_step]
      simp (disch := arith) only [sponge.xor_message_loop.body, uadd, ule, core_val, v8,
        Slice.length, Slice.len_val, hlt, ite_true, bind_ok, bind_tc_eq, hw,
        usize_div i 8#usize (by decide) hd, index_ok _ _ hk, lift_eq, update_ok _ _ _ hk]
      apply ih _ _ (by arith) (by arith) (by arith)
      simp only [core_val]
      rw [lane_xorG lanes _ hk _ (usize_val _) 0 8 (by omega) (at8 bytes i.val) w
        (bits0 w 8 _ (fun z hz => by rw [hwb z hz, decide_eq_true (show z < 8 * 8 by omega),
          Bool.true_and])), hl,
        show 8 * (i.val / 8) + 0 = 0 + i.val by omega,
        xorG_congr _ _ 8 (fun k _ => at8_shift bytes i.val k), xorG_xorG]
    · rw [xm_step]
      simp (disch := arith) only [sponge.xor_message_loop.body, uadd, ule, core_val, v8,
        Slice.length, Slice.len_val, hlt, ite_false, bind_ok, bind_tc_eq]
      exact ⟨lanes, i, rfl, hi, by omega, hm, hl⟩

/-- `xor_message` adds the bytes into the state from byte 0. -/
theorem xor_message_spec (lanes : Array U64 25#usize) (bytes : Slice U8)
    (h : bytes.val.length ≤ 200) :
    sponge.xor_message lanes bytes =
      ok (ofL (xorG (toL lanes) 0 bytes.val.length (at8 bytes 0))) := by
  have hW := len_lt bytes
  unfold sponge.xor_message
  simp (disch := arith) only [massert_ok, bind_ok]
  obtain ⟨l1, i1, e1, h1, h2, h3, h4⟩ := xm_loop_spec bytes (toL lanes) h _ lanes 0#usize
    (Nat.le_refl _) (by arith) (by arith) (by rw [v0, xorG_zero])
  rw [e1, bind_ok]
  simp only [Std.uncurry_apply_pair]
  by_cases ht : i1.val < bytes.val.length
  · simp (disch := arith) only [ult, Slice.len_val, ht, ite_true, usub, bind_ok]
    apply partial_then _ _ _ _ _ (by arith) (by arith)
    intro w hw
    have hd : i1.val / 8 ≤ UScalar.cMax .Usize := by rw [cMax_usize]; omega
    simp (disch := arith) only [usize_div i1 8#usize (by decide) hd, bind_ok, index_ok,
      lift_eq, update_ok, usize_val, v8]
    rw [core_val] at hw
    rw [lane_eq l1 i1.val (by omega) hd 0 _ (by arith) _ w (bits0 w _ _ hw), h4,
      show 8 * (i1.val / 8) + 0 = 0 + i1.val by omega,
      xorG_congr _ _ _ (fun k _ => at8_shift bytes i1.val k), xorG_xorG,
      Nat.add_sub_cancel' (Nat.le_of_lt ht)]
  · simp only [ult, Slice.len_val, ht, ite_false]
    rw [show bytes.val.length = i1.val by omega, ← h4, ofL_toL]

/-- The state `hash_last_block` reads its output from. -/
def lastL (R : Nat) (A : Lanes) (tail : Slice U8) (dom : UInt8) : Lanes :=
  Keccak.SpongeBytes.pad R dom (xorG A 0 tail.val.length (at8 tail 0), tail.val.length)

theorem hash_last_block_then {β : Type} (rate : Usize) (lanes : Array U64 25#usize)
    (tail : Slice U8) (dom : sponge.Domain) (out : Slice U8)
    (k : (Array U64 25#usize) × Slice U8 → Result β) (r : Result β)
    (ht : tail.val.length < rate.val) (ho : out.val.length ≤ rate.val) (hR : rate.val ≤ 200)
    (hk : ∀ z, k (z, rdS (ofL (lastL rate.val (toL lanes) tail (b8 dom))) 0 out) = r) :
    Aeneas.Std.bind (sponge.hash_last_block rate lanes tail dom out) k = r := by
  have hW := len_lt tail
  unfold sponge.hash_last_block
  simp (disch := arith) only [massert_ok, bind_ok, Std.bind_assoc, xor_message_spec, usub]
  rw [xor_byte_spec _ _ _ (by simp only [Slice.len_val, Slice.length]; omega), bind_ok,
    xor_byte_spec _ _ _ (by simp only [core_val]; omega), bind_ok, permute_spec, bind_ok,
    read_bytes_eq _ _ _ (by rw [v0]; omega), bind_ok]
  simp only [wipe.wipe, bind_ok]
  have e := hk (Array.repeat 25#usize 0#u64)
  simp only [lastL, Keccak.SpongeBytes.pad] at e
  simp only [toL_ofL, core_val, b8_0x80, Slice.len_val]
  exact e

/-- The model's hash when what remains after whole blocks fits in one block. -/
theorem last_block_model (R : Nat) (hR : 0 < R) (hR2 : R ≤ 200) (M : List UInt8) (A : Lanes)
    (hst : absorb R (zeroL, 0) M = (A, 0)) (tail out : Slice U8) (dom : UInt8)
    (ht : tail.val.length < R) (ho : out.val.length ≤ R) :
    (rdS (ofL (lastL R A tail dom)) 0 out).val.map b8 =
      Keccak.SpongeBytes.hash R dom (M ++ tail.val.map b8) out.val.length := by
  have e1 : absorb R (zeroL, 0) (M ++ tail.val.map b8) = absorb R (A, 0) (tail.val.map b8) := by
    rw [← hst]
    simp only [absorb, List.foldl_append]
  have e2 : absorb R (A, 0) (tail.val.map b8) = (xorG A 0 tail.val.length (at8 tail 0),
      tail.val.length) := by
    have hg : ∀ k, k < tail.val.length → lg (tail.val.map b8) k = at8 tail 0 k := by
      intro k hk
      have := lg_chunk tail 0 tail.val.length k hk (by omega)
      rw [List.drop_zero, List.take_of_length_le (by rw [List.length_map]), Nat.zero_add] at this
      exact this
    rw [absorb_lt R _ A 0 (by rw [List.length_map]; omega), List.length_map, Nat.zero_add,
      xorG_congr A 0 _ hg]
  apply List.ext_getElem (by rw [List.length_map, rdS_len, hash_len R hR])
  intro j h1 h2
  rw [List.length_map, rdS_len] at h1
  rw [List.getElem_map, ← getElem!_pos _ j (by rw [rdS_len]; exact h1), rdS_get _ _ _ j h1,
    Nat.zero_add, byteU_spec _ _ (by omega), toL_ofL]
  simp only [stream_eq R hR, List.getElem_ofFn]
  unfold sqByte
  rw [Nat.zero_add, Nat.div_eq_of_lt (show j < R by omega), Nat.mod_eq_of_lt (show j < R by omega),
    e1, e2]
  rfl

theorem hash_one_block_then {β : Type} (rate : Usize) (data : Slice U8) (dom : sponge.Domain)
    (out : Slice U8) (k : Slice U8 → Result β) (r : Result β) (hR : 0 < rate.val)
    (hR2 : rate.val ≤ 200) (ht : data.val.length < rate.val) (ho : out.val.length ≤ rate.val)
    (hk : ∀ out', out'.val.length = out.val.length →
      out'.val.map b8 = Keccak.SpongeBytes.hash rate.val (b8 dom) (data.val.map b8)
        out.val.length → k out' = r) :
    Aeneas.Std.bind (sponge.hash_one_block rate data dom out) k = r := by
  unfold sponge.hash_one_block
  simp only [Std.bind_assoc]
  apply hash_last_block_then _ _ _ _ _ _ _ ht ho hR2
  intro z
  simp only [Std.uncurry_apply_pair, bind_ok]
  apply hk _ (rdS_len _ _ _)
  have e := last_block_model rate.val hR hR2 [] zeroL rfl data out (b8 dom) ht ho
  rw [List.nil_append, ← toL_zero] at e
  exact e

theorem hf_step (R : Usize) (data : Slice U8) (lanes : Array U64 25#usize) (d : Usize) :
    sponge.hash_fixed_loop R data lanes d =
      (sponge.hash_fixed_loop.body R data lanes d >>= fun r =>
        match r with
        | ControlFlow.cont (l', d') => sponge.hash_fixed_loop R data l' d'
        | ControlFlow.done x => ok x) := by
  unfold sponge.hash_fixed_loop
  rw [loop]
  congr 1
  funext r
  rcases r with ⟨l', d'⟩ | x <;> rfl

theorem hash_fixed_loop_then {β : Type} (R : Usize) (hR : 0 < R.val) (hR2 : R.val ≤ 200)
    (data : Slice U8) (k : (Array U64 25#usize) × Usize → Result β) (r : Result β)
    (hk : ∀ l' d', d'.val ≤ data.val.length → data.val.length < d'.val + R.val →
      absorb R.val (zeroL, 0) ((data.val.map b8).take d'.val) = (toL l', 0) → k (l', d') = r)
    (n : Nat) :
    ∀ (lanes : Array U64 25#usize) (d : Usize), data.val.length - d.val ≤ n →
      d.val ≤ data.val.length →
      absorb R.val (zeroL, 0) ((data.val.map b8).take d.val) = (toL lanes, 0) →
      Aeneas.Std.bind (sponge.hash_fixed_loop R data lanes d) k = r := by
  have hW := len_lt data
  induction n with
  | zero =>
    intro lanes d hn hd hst
    rw [hf_step]
    simp (disch := arith) only [sponge.hash_fixed_loop.body, usub, Slice.len_val, ge_iff_le, ule,
      core_val, show ¬ R.val ≤ data.val.length - d.val by omega, ite_false, bind_tc_eq, bind_ok]
    exact hk lanes d hd (by omega) hst
  | succ n ih =>
    intro lanes d hn hd hst
    by_cases hge : R.val ≤ data.val.length - d.val
    · rw [hf_step]
      simp (disch := arith) only [sponge.hash_fixed_loop.body, usub, Slice.len_val, ge_iff_le,
        ule, core_val, hge, ite_true, bind_tc_eq, bind_ok, uadd, Std.bind_assoc]
      apply slice_then _ _ _ _ _ (by arith) (by arith)
      intro S hS hSl
      simp only [core_val] at hS hSl
      rw [xor_message_spec _ _ (by omega), bind_ok, permute_spec, bind_ok]
      apply ih _ _ (by arith) (by arith)
      simp only [core_val, toL_ofL]
      rw [absorb_chunk R.val data S zeroL 0 (toL lanes) 0 d.val R.val (by omega) hR (by omega) hS
        hst.symm, if_pos (Nat.zero_add _), hSl, Nat.add_sub_cancel_left]
    · rw [hf_step]
      simp (disch := arith) only [sponge.hash_fixed_loop.body, usub, Slice.len_val, ge_iff_le,
        ule, core_val, hge, ite_false, bind_tc_eq, bind_ok]
      exact hk lanes d hd (by omega) hst

theorem range_from_then {α β : Type} (s : Slice α) (a : Usize) (k : Slice α → Result β)
    (r : Result β) (h : a.val ≤ s.val.length)
    (hk : ∀ t : Slice α, t.val = s.val.drop a.val → k t = r) :
    Aeneas.Std.bind (core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := a }) k = r := by
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst]
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
  rw [if_pos h, bind_ok]
  exact hk _ (Slice.getElem!_val_drop _ _)

theorem hash_fixed_then {β : Type} (R : Usize) (data : Slice U8) (dom : sponge.Domain)
    (out : Slice U8) (k : Slice U8 → Result β) (r : Result β) (hR : 0 < R.val)
    (hR2 : R.val ≤ 200) (ho : out.val.length ≤ R.val)
    (hk : ∀ out', out'.val.length = out.val.length →
      out'.val.map b8 = Keccak.SpongeBytes.hash R.val (b8 dom) (data.val.map b8)
        out.val.length → k out' = r) :
    Aeneas.Std.bind (sponge.hash_fixed R data dom out) k = r := by
  unfold sponge.hash_fixed
  simp only [Std.bind_assoc]
  apply hash_fixed_loop_then R hR hR2 data _ _ _ data.val.length _ 0#usize (by omega)
    (by rw [v0]; omega) (by rw [v0, List.take_zero, toL_zero]; rfl)
  intro l' d' h1 h2 h3
  simp only [Std.uncurry_apply_pair, Std.bind_assoc]
  apply range_from_then _ _ _ _ h1
  intro t ht
  have htl : t.val.length = data.val.length - d'.val := by rw [ht, List.length_drop]
  apply hash_last_block_then _ _ _ _ _ _ _ (by omega) ho hR2
  intro z
  simp only [Std.uncurry_apply_pair, bind_ok]
  apply hk _ (rdS_len _ _ _)
  rw [last_block_model R.val hR hR2 _ _ h3 t out (b8 dom) (by omega) ho, ht, List.map_drop,
    List.take_append_drop]

/-! ## The SHA-3 functions and hashers -/

/-- Model bytes as an extracted array. -/
def arrOf (l : List UInt8) (n : Usize) (h : l.length = n.val) : Array U8 n :=
  Array.make n (l.map ofb8) (by rw [List.length_map, h])

theorem arrOf_eq (l1 l2 : List UInt8) (n : Usize) (h1 : l1.length = n.val)
    (h2 : l2.length = n.val) (e : l1 = l2) : arrOf l1 n h1 = arrOf l2 n h2 := by
  subst e
  rfl

theorem repeat_len (n : Usize) : (Array.to_slice (Array.repeat n 0#u8)).val.length = n.val := by
  simp [Array.to_slice]

theorem back_eq (n : Usize) (out' : Slice U8) (l : List UInt8) (h : l.length = n.val)
    (hm : out'.val.map b8 = l) : Array.from_slice (Array.repeat n 0#u8) out' = arrOf l n h := by
  have hl : out'.val.length = n.val := by rw [← h, ← hm, List.length_map]
  refine Aeneas.Std.Array.ext _ _ ?_
  rw [Array.from_slice_val _ _ hl, ← map_ofb8_b8 out'.val, hm]
  simp only [arrOf, Array.make_val]

/-- The one-call fixed-output hash: one block, or whole blocks then the last. -/
theorem one_call (R : Usize) (hR : 0 < R.val) (hR2 : R.val ≤ 200) (n : Usize)
    (hn : n.val ≤ R.val) (dom : sponge.Domain) (data : Slice U8) :
    (if Slice.len data < R
    then do
      let out := Array.repeat n 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let s1 ← sponge.hash_one_block R data dom s
      ok (to_slice_mut_back s1)
    else do
      let out := Array.repeat n 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let s1 ← sponge.hash_fixed R data dom s
      ok (to_slice_mut_back s1)) =
      ok (arrOf (Keccak.SpongeBytes.hash R.val (b8 dom) (data.val.map b8) n.val) n
        (hash_len R.val hR _ _ _)) := by
  split
  · next hlt =>
    simp only [lift_eq, bind_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
    apply hash_one_block_then _ _ _ _ _ _ hR hR2 (by rw [ult, Slice.len_val] at hlt; exact hlt)
      (by rw [repeat_len]; exact hn)
    intro out' _ hm
    rw [repeat_len] at hm
    exact congrArg ok (back_eq n out' _ _ hm)
  · simp only [lift_eq, bind_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
    apply hash_fixed_then _ _ _ _ _ _ hR hR2 (by rw [repeat_len]; exact hn)
    intro out' _ hm
    rw [repeat_len] at hm
    exact congrArg ok (back_eq n out' _ _ hm)

/-- An incremental hasher's `finalize`: pad, then squeeze `n` bytes. -/
theorem finalize_fixed {R : Usize} (s : sponge.Absorbing R) (M : List UInt8) (hR : 0 < R.val)
    (hR2 : R.val ≤ 200) (n : Usize) (dom : sponge.Domain) (h : Absorbed s M) :
    (do
      let out := Array.repeat n 0#u8
      let q ← sponge.Absorbing.finalize s dom
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let (_, s2) ← sponge.Squeezing.squeeze q s1
      ok (to_slice_mut_back s2)) =
      ok (arrOf (Keccak.SpongeBytes.hash R.val (b8 dom) M n.val) n (hash_len R.val hR _ _ _)) := by
  obtain ⟨q, hq, hsq⟩ := finalize_api s M dom hR2 h
  rw [hq, bind_ok]
  simp only [lift_eq, bind_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
  apply squeeze_then q _ 0 _ _ _ hR hR2 hsq
  intro q' out' hl _ hb
  simp only [Std.uncurry_apply_pair]
  rw [repeat_len] at hl hb
  exact congrArg ok (back_eq n out' _ _ (squeezed_bytes R.val hR _ _ _ out' hl hb))

theorem b8_sha3 : b8 sponge.Domain.SHA3 = 0x06 := by
  unfold sponge.Domain.SHA3
  rfl

theorem b8_keccak : b8 sponge.Domain.KECCAK = 0x01 := by
  unfold sponge.Domain.KECCAK
  rfl

/-- `fips202::sha3_224` is FIPS 202's SHA3-224. -/
theorem sha3_224_spec (data : Slice U8) :
    fips202.sha3_224 data = ok (arrOf (Keccak.Spec.Bytes.sha3_224 (bytesOf data)).data.toList
      28#usize (by rw [sha3_224_hash, hash_len 144 (by decide)]; rfl)) := by
  unfold fips202.sha3_224 fips202.SHA3_224_RATE
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok]
  refine (one_call 144#usize (by decide) (by decide) 28#usize (by decide) _ data).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [sha3_224_hash, bytesOf_list, b8_sha3]; rfl))

/-- `fips202::sha3_256` is FIPS 202's SHA3-256. -/
theorem sha3_256_spec (data : Slice U8) :
    fips202.sha3_256 data = ok (arrOf (Keccak.Spec.Bytes.sha3_256 (bytesOf data)).data.toList
      32#usize (by rw [sha3_256_hash, hash_len 136 (by decide)]; rfl)) := by
  unfold fips202.sha3_256 fips202.SHA3_256_RATE
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok]
  refine (one_call 136#usize (by decide) (by decide) 32#usize (by decide) _ data).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [sha3_256_hash, bytesOf_list, b8_sha3]; rfl))

/-- `fips202::sha3_384` is FIPS 202's SHA3-384. -/
theorem sha3_384_spec (data : Slice U8) :
    fips202.sha3_384 data = ok (arrOf (Keccak.Spec.Bytes.sha3_384 (bytesOf data)).data.toList
      48#usize (by rw [sha3_384_hash, hash_len 104 (by decide)]; rfl)) := by
  unfold fips202.sha3_384 fips202.SHA3_384_RATE
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok]
  refine (one_call 104#usize (by decide) (by decide) 48#usize (by decide) _ data).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [sha3_384_hash, bytesOf_list, b8_sha3]; rfl))

/-- `fips202::sha3_512` is FIPS 202's SHA3-512. -/
theorem sha3_512_spec (data : Slice U8) :
    fips202.sha3_512 data = ok (arrOf (Keccak.Spec.Bytes.sha3_512 (bytesOf data)).data.toList
      64#usize (by rw [sha3_512_hash, hash_len 72 (by decide)]; rfl)) := by
  unfold fips202.sha3_512 fips202.SHA3_512_RATE
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok]
  refine (one_call 72#usize (by decide) (by decide) 64#usize (by decide) _ data).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [sha3_512_hash, bytesOf_list, b8_sha3]; rfl))

/-- `Sha3_256::finalize` is FIPS 202's SHA3-256 of what the hasher absorbed. -/
theorem sha3_256_finalize (s : fips202.Sha3_256) (M : ByteArray) (h : Absorbed s M.data.toList) :
    fips202.Sha3_256.finalize s = ok (arrOf (Keccak.Spec.Bytes.sha3_256 M).data.toList 32#usize
      (by rw [sha3_256_hash, hash_len 136 (by decide)]; rfl)) := by
  unfold fips202.Sha3_256.finalize
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, ← finalize_eq_unwiped, ← squeeze_eq_unwiped]
  refine (finalize_fixed s _ (by decide) (by decide) 32#usize _ h).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [sha3_256_hash, b8_sha3]; rfl))

/-- `Sha3_224::finalize` is FIPS 202's SHA3-224 of what the hasher absorbed. -/
theorem sha3_224_finalize (s : fips202.Sha3_224) (M : ByteArray) (h : Absorbed s M.data.toList) :
    fips202.Sha3_224.finalize s = ok (arrOf (Keccak.Spec.Bytes.sha3_224 M).data.toList 28#usize
      (by rw [sha3_224_hash, hash_len 144 (by decide)]; rfl)) := by
  unfold fips202.Sha3_224.finalize
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, ← finalize_eq_unwiped, ← squeeze_eq_unwiped]
  refine (finalize_fixed s _ (by decide) (by decide) 28#usize _ h).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [sha3_224_hash, b8_sha3]; rfl))

/-- `Sha3_384::finalize` is FIPS 202's SHA3-384 of what the hasher absorbed. -/
theorem sha3_384_finalize (s : fips202.Sha3_384) (M : ByteArray) (h : Absorbed s M.data.toList) :
    fips202.Sha3_384.finalize s = ok (arrOf (Keccak.Spec.Bytes.sha3_384 M).data.toList 48#usize
      (by rw [sha3_384_hash, hash_len 104 (by decide)]; rfl)) := by
  unfold fips202.Sha3_384.finalize
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, ← finalize_eq_unwiped, ← squeeze_eq_unwiped]
  refine (finalize_fixed s _ (by decide) (by decide) 48#usize _ h).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [sha3_384_hash, b8_sha3]; rfl))

/-- `Sha3_512::finalize` is FIPS 202's SHA3-512 of what the hasher absorbed. -/
theorem sha3_512_finalize (s : fips202.Sha3_512) (M : ByteArray) (h : Absorbed s M.data.toList) :
    fips202.Sha3_512.finalize s = ok (arrOf (Keccak.Spec.Bytes.sha3_512 M).data.toList 64#usize
      (by rw [sha3_512_hash, hash_len 72 (by decide)]; rfl)) := by
  unfold fips202.Sha3_512.finalize
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, ← finalize_eq_unwiped, ← squeeze_eq_unwiped]
  refine (finalize_fixed s _ (by decide) (by decide) 64#usize _ h).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [sha3_512_hash, b8_sha3]; rfl))

/-- `Keccak256::finalize` is the Keccak submission's Keccak-256 of what the hasher absorbed. -/
theorem keccak256_finalize (s : fips202.Keccak256) (M : ByteArray)
    (h : Absorbed s M.data.toList) :
    fips202.Keccak256.finalize s = ok (arrOf (Keccak.Spec.Bytes.keccak256 M).data.toList 32#usize
      (by rw [keccak256_hash, hash_len 136 (by decide)]; rfl)) := by
  unfold fips202.Keccak256.finalize
  simp only [keccak_kmac.wipe.wipe_frames, bind_ok, ← finalize_eq_unwiped, ← squeeze_eq_unwiped]
  refine (finalize_fixed s _ (by decide) (by decide) 32#usize _ h).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [keccak256_hash, b8_keccak]; rfl))

/-- `fips202::keccak256` is Keccak-256 on every input but the 64-byte one, which takes the
node path that `keccak256_64_eq` covers. -/
theorem keccak256_spec (data : Slice U8) (h64 : data.val.length ≠ 64) :
    fips202.keccak256 data = ok (arrOf (Keccak.Spec.Bytes.keccak256 (bytesOf data)).data.toList
      32#usize (by rw [keccak256_hash, hash_len 136 (by decide)]; rfl)) := by
  unfold fips202.keccak256 fips202.SHA3_256_RATE core.array.TryFromSharedArraySlice.try_from
  simp only [keccak_kmac.wipe.wipe_frames, keccak_kmac.wipe.wipe_node_frames, bind_ok,
    Std.bind_pure]
  rw [dif_neg (by rw [ueq, Slice.len_val]; exact h64), bind_ok]
  refine (one_call 136#usize (by decide) (by decide) 32#usize (by decide) _ data).trans ?_
  exact congrArg ok (arrOf_eq _ _ _ _ _ (by rw [keccak256_hash, bytesOf_list, b8_keccak]; rfl))

end keccak_kmac.Sponge
