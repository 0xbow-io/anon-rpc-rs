import AeadCiphers.Proofs.Registers
import Chacha20Poly1305.Proofs.X86
import Chacha20Poly1305.Wasm32.Funs

/-!
# The WebAssembly extraction: ChaCha20 on simd128

`src/chacha20/simd128.rs` holds a block's state in the rows the NEON code uses, so its rounds
meet the NEON proofs' statements on `Neon.rows` (`simd_rounds_spec`). `xor_passes` XORs whole
four-block passes and leaves the rest to the portable keystream, and `xor_keystream` on wasm32
matches the statement of the aarch64 and x86_64 ones, so every caller's proof holds there too.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305 ArmA64
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)
open Chacha20Poly1305.ChaCha20 Chacha20Poly1305.Poly1305 Chacha20Poly1305.Keystream Chacha20Poly1305.Encrypt
  Chacha20Poly1305.Neon
open core.core_arch.wasm32.simd128 Chacha20Poly1305.Wasm

namespace Chacha20Poly1305.Wasm32

open Aead.Spec.ChaCha20 (State rotl quarterRound)

/-! ## The intrinsics on a register's words and octets -/

/-- Octet `i` of `a` and `b` side by side, as `i8x16.shuffle` numbers them. -/
def octet (a b : BitVec 128) (i : Nat) : BitVec 8 :=
  if i < 16 then a.extractLsb' (8 * i) 8 else b.extractLsb' (8 * (i - 16)) 8

/-- Word `i` of `a` and `b` side by side. -/
def word (a b : BitVec 128) (i : Nat) : BitVec 32 :=
  if i < 4 then a.extractLsb' (32 * i) 32 else b.extractLsb' (32 * (i - 4)) 32

/-- The register of four words, word 0 first. -/
def ofWords (w0 w1 w2 w3 : BitVec 32) : BitVec 128 := w3 ++ w2 ++ w1 ++ w0

/-- The register whose word `i` is `f i`. -/
def words (f : Nat → BitVec 32) : BitVec 128 := ofWords (f 0) (f 1) (f 2) (f 3)

/-- The register of sixteen octets, octet 0 first. -/
def ofOctets (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) : BitVec 128 :=
  b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++ b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

theorem extract_split (r : BitVec 128) (k : Fin 2) (s w : Nat) (h : s + w ≤ 64) :
    (split r k).extractLsb' s w = r.extractLsb' (64 * k.val + s) w := by
  ext i hi
  simp only [split, BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb',
    show s + i < 64 by omega, decide_true, Bool.true_and, Nat.add_assoc]

theorem lane32_split (r : BitVec 128) (k : Fin 4) :
    (split r).lane32 k = r.extractLsb' (32 * k.val) 32 := by
  unfold WasmSimd128.V128.lane32
  rw [extract_split _ _ _ _ (by omega)]
  congr 1
  simp only
  omega

theorem octet_split (r : BitVec 128) (k : Fin 16) :
    (split r).octet k = r.extractLsb' (8 * k.val) 8 := by
  unfold WasmSimd128.V128.octet
  rw [extract_split _ _ _ _ (by omega)]
  congr 1
  simp only
  omega

theorem join_ofLanes32 (f : Fin 4 → BitVec 32) :
    join (WasmSimd128.ofLanes32 f) = ofWords (f 0) (f 1) (f 2) (f 3) := by
  show (f 3 ++ f 2) ++ (f 1 ++ f 0) = f 3 ++ f 2 ++ f 1 ++ f 0
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d
  bits

theorem u32x4_words (a0 a1 a2 a3 : Std.U32) :
    u32x4 a0 a1 a2 a3 = ok (ofWords a0.bv a1.bv a2.bv a3.bv) :=
  congrArg ok (join_ofLanes32 _)

theorem i32x4_add_words (a b : BitVec 128) :
    i32x4_add a b = ok (words fun i => word a a i + word b b i) := by
  unfold i32x4_add WasmSimd128.i32x4_add
  rw [join_ofLanes32]
  simp only [lane32_split]
  rfl

theorem i32x4_shl_words (a : BitVec 128) (amt : Std.U32) :
    i32x4_shl a amt = ok (words fun i => word a a i <<< (amt.val % 32)) := by
  unfold i32x4_shl WasmSimd128.i32x4_shl
  rw [join_ofLanes32]
  simp only [lane32_split]
  rfl

theorem u32x4_shr_words (a : BitVec 128) (amt : Std.U32) :
    u32x4_shr a amt = ok (words fun i => word a a i >>> (amt.val % 32)) := by
  unfold u32x4_shr WasmSimd128.u32x4_shr
  rw [join_ofLanes32]
  simp only [lane32_split]
  rfl

theorem join_split (r : BitVec 128) : join (split r) = r := by
  show r.extractLsb' 64 64 ++ r.extractLsb' 0 64 = r
  bits

theorem v128_or_bits (a b : BitVec 128) : v128_or a b = ok (a ||| b) := by
  rw [← join_split (a ||| b)]
  refine congrArg (fun v => ok (join v)) (funext fun k => ?_)
  exact (BitVec.extractLsb'_or ..).symm

theorem v128_xor_bits (a b : BitVec 128) : v128_xor a b = ok (a ^^^ b) := by
  rw [← join_split (a ^^^ b)]
  refine congrArg (fun v => ok (join v)) (funext fun k => ?_)
  exact (BitVec.extractLsb'_xor ..).symm

theorem i32x4_shuffle_words (I0 I1 I2 I3 : Std.Usize) (a b : BitVec 128)
    (h : I0.val < 8 ∧ I1.val < 8 ∧ I2.val < 8 ∧ I3.val < 8) :
    i32x4_shuffle I0 I1 I2 I3 a b =
      ok (ofWords (word a b I0.val) (word a b I1.val) (word a b I2.val) (word a b I3.val)) := by
  unfold i32x4_shuffle WasmSimd128.i32x4_shuffle WasmSimd128.u32x4
  rw [dite_eq_left h, join_ofLanes32]
  simp only [lane32_split, dite_eq_ite]
  rfl

theorem i8x16_shuffle_octets (I0 I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 : Std.Usize)
    (a b : BitVec 128)
    (h : ∀ k : Fin 16, ([I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13, I14,
      I15][k]).val < 32) :
    i8x16_shuffle I0 I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 a b =
      ok (ofOctets (octet a b I0.val) (octet a b I1.val) (octet a b I2.val) (octet a b I3.val)
        (octet a b I4.val) (octet a b I5.val) (octet a b I6.val) (octet a b I7.val)
        (octet a b I8.val) (octet a b I9.val) (octet a b I10.val) (octet a b I11.val)
        (octet a b I12.val) (octet a b I13.val) (octet a b I14.val) (octet a b I15.val)) := by
  have assoc : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8,
      (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++
        (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) =
      ofOctets b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    intros
    unfold ofOctets
    bits
  unfold i8x16_shuffle
  simp only
  rw [dite_eq_left h]
  unfold WasmSimd128.i8x16_shuffle join
  simp only [octet_split, dite_eq_ite]
  exact congrArg ok (assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-! ## The intrinsics on four words -/

theorem word_0 (a b c d : BitVec 32) (v : BitVec 128) : word (lanes32 a b c d) v 0 = a := by
  simp only [word, Nat.reduceLT, ↓reduceIte, Nat.reduceMul]; bits
theorem word_1 (a b c d : BitVec 32) (v : BitVec 128) : word (lanes32 a b c d) v 1 = b := by
  simp only [word, Nat.reduceLT, ↓reduceIte, Nat.reduceMul]; bits
theorem word_2 (a b c d : BitVec 32) (v : BitVec 128) : word (lanes32 a b c d) v 2 = c := by
  simp only [word, Nat.reduceLT, ↓reduceIte, Nat.reduceMul]; bits
theorem word_3 (a b c d : BitVec 32) (v : BitVec 128) : word (lanes32 a b c d) v 3 = d := by
  simp only [word, Nat.reduceLT, ↓reduceIte, Nat.reduceMul]; bits

theorem words_eq (f : Nat → BitVec 32) : words f = lanes32 (f 0) (f 1) (f 2) (f 3) := rfl

theorem i32x4_add_eq (a b : BitVec 128) : i32x4_add a b = ok (vaddq_u32 a b) := by
  simp only [i32x4_add_words, words_eq, word, vaddq_u32, Nat.reduceLT, ↓reduceIte, Nat.reduceMul]
  obtain ⟨a0, a1, a2, a3, ha⟩ : ∃ a0 a1 a2 a3, a = lanes32 a0 a1 a2 a3 :=
    ⟨a.extractLsb' 0 32, a.extractLsb' 32 32, a.extractLsb' 64 32, a.extractLsb' 96 32, by bits⟩
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ a0 a1 a2 a3, b = lanes32 a0 a1 a2 a3 :=
    ⟨b.extractLsb' 0 32, b.extractLsb' 32 32, b.extractLsb' 64 32, b.extractLsb' 96 32, by bits⟩
  subst ha hb
  rw [ADD32_lanes]
  have e0 : ∀ x y z w : BitVec 32, (lanes32 x y z w).extractLsb' 0 32 = x := by intros; bits
  have e1 : ∀ x y z w : BitVec 32, (lanes32 x y z w).extractLsb' 32 32 = y := by intros; bits
  have e2 : ∀ x y z w : BitVec 32, (lanes32 x y z w).extractLsb' 64 32 = z := by intros; bits
  have e3 : ∀ x y z w : BitVec 32, (lanes32 x y z w).extractLsb' 96 32 = w := by intros; bits
  simp only [e0, e1, e2, e3]

theorem v128_xor_L (a b c d e f g h : UInt32) :
    v128_xor (L a b c d) (L e f g h) = ok (L (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h)) := by
  simp only [v128_xor_bits, L, UInt32.toBitVec_xor, ← xor_lanes32]

theorem or_lanes32 (a b c d e f g h : BitVec 32) :
    lanes32 a b c d ||| lanes32 e f g h = lanes32 (a ||| e) (b ||| f) (c ||| g) (d ||| h) := by
  bits

theorem shl_shr_12 (x : BitVec 32) : x <<< 12 ||| x >>> 20 = x.rotateLeft 12 := by bits
theorem shl_shr_7 (x : BitVec 32) : x <<< 7 ||| x >>> 25 = x.rotateLeft 7 := by bits

theorem rotate12_L (a b c d : UInt32) :
    wasm32.chacha20.simd128.rotate12 (L a b c d) =
      ok (L (rotl a 12) (rotl b 12) (rotl c 12) (rotl d 12)) := by
  unfold wasm32.chacha20.simd128.rotate12
  simp only [i32x4_shl_words, u32x4_shr_words, v128_or_bits, bind_ok, L, words_eq, word_0, word_1, word_2, word_3,
    show (12#u32).val % 32 = 12 by simp, show (20#u32).val % 32 = 20 by simp, rotl12_bv,
    ← shl_shr_12, ← or_lanes32]

theorem rotate7_L (a b c d : UInt32) :
    wasm32.chacha20.simd128.rotate7 (L a b c d) =
      ok (L (rotl a 7) (rotl b 7) (rotl c 7) (rotl d 7)) := by
  unfold wasm32.chacha20.simd128.rotate7
  simp only [i32x4_shl_words, u32x4_shr_words, v128_or_bits, bind_ok, L, words_eq, word_0, word_1, word_2, word_3,
    show (7#u32).val % 32 = 7 by simp, show (25#u32).val % 32 = 25 by simp, rotl7_bv,
    ← shl_shr_7, ← or_lanes32]

/-- The lane indices the shuffles name. -/
theorem index_vals : (0#usize).val = 0 ∧ (1#usize).val = 1 ∧ (2#usize).val = 2 ∧
    (3#usize).val = 3 ∧ (4#usize).val = 4 ∧ (5#usize).val = 5 ∧ (6#usize).val = 6 ∧
    (7#usize).val = 7 ∧ (8#usize).val = 8 ∧ (9#usize).val = 9 ∧ (10#usize).val = 10 ∧
    (11#usize).val = 11 ∧ (12#usize).val = 12 ∧ (13#usize).val = 13 ∧ (14#usize).val = 14 ∧
    (15#usize).val = 15 := by simp

theorem octets_rotate16 (a b c d : BitVec 32) :
    ofOctets
      ((lanes32 a b c d).extractLsb' 16 8) ((lanes32 a b c d).extractLsb' 24 8)
      ((lanes32 a b c d).extractLsb' 0 8) ((lanes32 a b c d).extractLsb' 8 8)
      ((lanes32 a b c d).extractLsb' 48 8) ((lanes32 a b c d).extractLsb' 56 8)
      ((lanes32 a b c d).extractLsb' 32 8) ((lanes32 a b c d).extractLsb' 40 8)
      ((lanes32 a b c d).extractLsb' 80 8) ((lanes32 a b c d).extractLsb' 88 8)
      ((lanes32 a b c d).extractLsb' 64 8) ((lanes32 a b c d).extractLsb' 72 8)
      ((lanes32 a b c d).extractLsb' 112 8) ((lanes32 a b c d).extractLsb' 120 8)
      ((lanes32 a b c d).extractLsb' 96 8) ((lanes32 a b c d).extractLsb' 104 8) =
      lanes32 (a.rotateLeft 16) (b.rotateLeft 16) (c.rotateLeft 16) (d.rotateLeft 16) := by
  unfold ofOctets
  bits

theorem rotate16_L (a b c d : UInt32) :
    wasm32.chacha20.simd128.rotate16 (L a b c d) =
      ok (L (rotl a 16) (rotl b 16) (rotl c 16) (rotl d 16)) := by
  unfold wasm32.chacha20.simd128.rotate16
  rw [i8x16_shuffle_octets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
  simp only [L, rotl16_bv, index_vals, octet, Nat.reduceLT, ↓reduceIte, Nat.reduceMul]
  rw [octets_rotate16]

theorem octets_rotate8 (a b c d : BitVec 32) :
    ofOctets
      ((lanes32 a b c d).extractLsb' 24 8) ((lanes32 a b c d).extractLsb' 0 8)
      ((lanes32 a b c d).extractLsb' 8 8) ((lanes32 a b c d).extractLsb' 16 8)
      ((lanes32 a b c d).extractLsb' 56 8) ((lanes32 a b c d).extractLsb' 32 8)
      ((lanes32 a b c d).extractLsb' 40 8) ((lanes32 a b c d).extractLsb' 48 8)
      ((lanes32 a b c d).extractLsb' 88 8) ((lanes32 a b c d).extractLsb' 64 8)
      ((lanes32 a b c d).extractLsb' 72 8) ((lanes32 a b c d).extractLsb' 80 8)
      ((lanes32 a b c d).extractLsb' 120 8) ((lanes32 a b c d).extractLsb' 96 8)
      ((lanes32 a b c d).extractLsb' 104 8) ((lanes32 a b c d).extractLsb' 112 8) =
      lanes32 (a.rotateLeft 8) (b.rotateLeft 8) (c.rotateLeft 8) (d.rotateLeft 8) := by
  unfold ofOctets
  bits

theorem rotate8_L (a b c d : UInt32) :
    wasm32.chacha20.simd128.rotate8 (L a b c d) =
      ok (L (rotl a 8) (rotl b 8) (rotl c 8) (rotl d 8)) := by
  unfold wasm32.chacha20.simd128.rotate8
  rw [i8x16_shuffle_octets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
  simp only [L, rotl8_bv, index_vals, octet, Nat.reduceLT, ↓reduceIte, Nat.reduceMul]
  rw [octets_rotate8]

theorem shuffle1_L (a b c d : UInt32) :
    i32x4_shuffle 1#usize 2#usize 3#usize 0#usize (L a b c d) (L a b c d) = ok (L b c d a) := by
  rw [i32x4_shuffle_words _ _ _ _ _ _ (by simp)]
  simp only [L, index_vals, word_0, word_1, word_2, word_3, ofWords]; rfl

theorem shuffle2_L (a b c d : UInt32) :
    i32x4_shuffle 2#usize 3#usize 0#usize 1#usize (L a b c d) (L a b c d) = ok (L c d a b) := by
  rw [i32x4_shuffle_words _ _ _ _ _ _ (by simp)]
  simp only [L, index_vals, word_0, word_1, word_2, word_3, ofWords]; rfl

theorem shuffle3_L (a b c d : UInt32) :
    i32x4_shuffle 3#usize 0#usize 1#usize 2#usize (L a b c d) (L a b c d) = ok (L d a b c) := by
  rw [i32x4_shuffle_words _ _ _ _ _ _ (by simp)]
  simp only [L, index_vals, word_0, word_1, word_2, word_3, ofWords]; rfl

/-! ## The rounds on rows -/

theorem quarter_rounds_rows (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : UInt32) :
    wasm32.chacha20.simd128.quarter_rounds
      (Array.make 4#usize [L a0 a1 a2 a3, L b0 b1 b2 b3, L c0 c1 c2 c3, L d0 d1 d2 d3])
      ⦃ r => r = Array.make 4#usize [
        L (quarterRound a0 b0 c0 d0).1 (quarterRound a1 b1 c1 d1).1
          (quarterRound a2 b2 c2 d2).1 (quarterRound a3 b3 c3 d3).1,
        L (quarterRound a0 b0 c0 d0).2.1 (quarterRound a1 b1 c1 d1).2.1
          (quarterRound a2 b2 c2 d2).2.1 (quarterRound a3 b3 c3 d3).2.1,
        L (quarterRound a0 b0 c0 d0).2.2.1 (quarterRound a1 b1 c1 d1).2.2.1
          (quarterRound a2 b2 c2 d2).2.2.1 (quarterRound a3 b3 c3 d3).2.2.1,
        L (quarterRound a0 b0 c0 d0).2.2.2 (quarterRound a1 b1 c1 d1).2.2.2
          (quarterRound a2 b2 c2 d2).2.2.2 (quarterRound a3 b3 c3 d3).2.2.2] ⦄ := by
  unfold wasm32.chacha20.simd128.quarter_rounds
  simp [Array.index_usize, Array.update, Array.make, i32x4_add_eq, add_L,
    v128_xor_L, rotate16_L, rotate12_L, rotate8_L, rotate7_L, quarterRound]

theorem diagonalize_rows (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : UInt32) :
    wasm32.chacha20.simd128.diagonalize
      (Array.make 4#usize [L a0 a1 a2 a3, L b0 b1 b2 b3, L c0 c1 c2 c3, L d0 d1 d2 d3])
      ⦃ r => r = Array.make 4#usize [L a0 a1 a2 a3, L b1 b2 b3 b0, L c2 c3 c0 c1,
        L d3 d0 d1 d2] ⦄ := by
  unfold wasm32.chacha20.simd128.diagonalize
  simp [Array.index_usize, Array.update, Array.make, shuffle1_L, shuffle2_L,
    shuffle3_L]

theorem undiagonalize_rows (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : UInt32) :
    wasm32.chacha20.simd128.undiagonalize
      (Array.make 4#usize [L a0 a1 a2 a3, L b0 b1 b2 b3, L c0 c1 c2 c3, L d0 d1 d2 d3])
      ⦃ r => r = Array.make 4#usize [L a0 a1 a2 a3, L b3 b0 b1 b2, L c2 c3 c0 c1,
        L d1 d2 d3 d0] ⦄ := by
  unfold wasm32.chacha20.simd128.undiagonalize
  simp [Array.index_usize, Array.update, Array.make, shuffle1_L, shuffle2_L,
    shuffle3_L]

theorem rounds_inner_spec {N : Std.Usize} (s : Array Rows N) (k : Std.Usize) (hk : k.val ≤ N.val)
    (sts : Nat → State)
    (h : ∀ j < N.val, s.val[j]! = rows (if j < k.val then Aead.Spec.ChaCha20.innerBlock (sts j)
      else sts j)) :
    wasm32.chacha20.simd128.rounds_loop0_loop0 s k ⦃ r =>
      ∀ j < N.val, r.val[j]! = rows (Aead.Spec.ChaCha20.innerBlock (sts j)) ⦄ := by
  unfold wasm32.chacha20.simd128.rounds_loop0_loop0
  apply loop.spec_decr_nat (fun (p : Array Rows N × Std.Usize) => N.val - p.2.val)
    (fun p => p.2.val ≤ N.val ∧ ∀ j < N.val, p.1.val[j]! =
      rows (if j < p.2.val then Aead.Spec.ChaCha20.innerBlock (sts j) else sts j))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold wasm32.chacha20.simd128.rounds_loop0_loop0.body
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      clear hlt
      have hl : i.val < t.val.length := by simp; omega
      have hti : t.val[i.val] = rows (sts i.val) := by
        rw [← getElem!_pos t.val i.val hl, ht i.val hlt', ite_eq_right (by omega)]
      have hset : ∀ (u : Array Rows N) (x : Rows), (u.set i x).val[i.val]'(by simp; omega) = x := by
        intro u x; simp
      step as ⟨a, back, ha', hback⟩
      rw [hti, rows] at ha'
      subst ha' hback
      step with quarter_rounds_rows as ⟨a1, h1⟩
      subst h1
      step as ⟨a2, back1, ha2, hb1⟩
      rw [hset] at ha2
      subst ha2 hb1
      step with diagonalize_rows as ⟨a3, h3⟩
      subst h3
      step as ⟨a4, back2, ha4, hb2⟩
      rw [hset] at ha4
      subst ha4 hb2
      step with quarter_rounds_rows as ⟨a5, h5⟩
      subst h5
      step as ⟨a6, back3, ha6, hb3⟩
      rw [hset] at ha6
      subst ha6 hb3
      step with undiagonalize_rows as ⟨a7, h7⟩
      subst h7
      step as ⟨i1, hi1⟩
      simp only [set_set]
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; omega)]
      split
      · rename_i hji
        rw [ite_eq_left (by omega), hji]
        rw [Aeneas.Std.Array.eq_iff]
        simp [rows, Aead.Spec.ChaCha20.innerBlock, Aead.Spec.ChaCha20.qround, quarterRound]
      · rename_i hji
        rw [ht j hj]
        by_cases hj' : j < i.val
        · rw [ite_eq_left hj', ite_eq_left (by omega)]
        · rw [ite_eq_right hj', ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      intro j hj
      rw [ht j hj, ite_eq_left (by scalar_tac)]
  · exact ⟨hk, h⟩

theorem rounds_outer_spec {N : Std.Usize} (s : Array Rows N) (round : Std.Usize)
    (hr : round.val ≤ 10) (st : Nat → State)
    (h : ∀ j < N.val, s.val[j]! = rows (Nat.repeat Aead.Spec.ChaCha20.innerBlock round.val (st j))) :
    wasm32.chacha20.simd128.rounds_loop0 s round ⦃ r =>
      ∀ j < N.val, r.val[j]! = rows (Aead.Spec.ChaCha20.rounds (st j)) ⦄ := by
  unfold wasm32.chacha20.simd128.rounds_loop0
  apply loop.spec_decr_nat (fun (p : Array Rows N × Std.Usize) => 10 - p.2.val)
    (fun p => p.2.val ≤ 10 ∧ ∀ j < N.val, p.1.val[j]! =
      rows (Nat.repeat Aead.Spec.ChaCha20.innerBlock p.2.val (st j)))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold wasm32.chacha20.simd128.rounds_loop0.body
    have hD : wasm32.chacha20.DOUBLE_ROUNDS = 10#usize := by simp [wasm32.chacha20.DOUBLE_ROUNDS]
    simp only [hD]
    split
    · step with rounds_inner_spec t 0#usize (by simp)
        (fun j => Nat.repeat Aead.Spec.ChaCha20.innerBlock i.val (st j))
        (fun j hj => by rw [ht j hj, ite_eq_right (by simp)]) as ⟨t1, ht1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [ht1 j hj, hi1]
      rfl
    · simp only [WP.spec_ok]
      have : i.val = 10 := by scalar_tac
      intro j hj
      rw [ht j hj, this]
      rfl
  · exact ⟨hr, h⟩

/-- `rounds`: section 2.3's twenty rounds of each interleaved block, on its rows. -/
@[step] theorem simd_rounds_spec {N : Std.Usize} (s : Array Rows N) (st : Nat → State)
    (h : ∀ j < N.val, s.val[j]! = rows (st j)) :
    wasm32.chacha20.simd128.rounds s ⦃ r =>
      ∀ j < N.val, r.val[j]! = rows (Aead.Spec.ChaCha20.rounds (st j)) ⦄ := by
  unfold wasm32.chacha20.simd128.rounds
  exact rounds_outer_spec s 0#usize (by simp) st
    (fun j hj => by rw [h j hj, show (0#usize).val = 0 by simp]; rfl)

/-! ## The input rows and the counter steps -/

open Chacha20Poly1305.ChaCha20 (wd initW)

@[step] theorem input_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    wasm32.chacha20.simd128.input key counter nonce
      ⦃ r => r = rows (initW key counter nonce) ⦄ := by
  unfold wasm32.chacha20.simd128.input wasm32.chacha20.CONSTANTS
  simp only [u32x4_words, ofWords]
  step*
  subst_vars
  rw [Aeneas.Std.Array.eq_iff]
  simp [rows, initW, L, lanes32, wd, getElem!_pos, Aead.Spec.ChaCha20.constants]

theorem counter_row (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (k : Nat) (hk : k < 4) :
    (rows (initW key counter nonce)).set 3#usize
      (vaddq_u32 ((rows (initW key counter nonce)).val[3]!)
        (ofWords (wasm32.chacha20.simd128.COUNTER_STEPS.val[k]!).bv (0#u32).bv (0#u32).bv
          (0#u32).bv)) =
    rows (initW key (ctrAt counter k) nonce) := by
  rw [Aeneas.Std.Array.eq_iff]
  have e : ∀ a b c d, ofWords a b c d = lanes32 a b c d := fun _ _ _ _ => rfl
  interval_cases k <;>
  simp [rows, initW, L, e, vaddq_u32, ADD32_lanes, wd, ctrAt_bv,
    wasm32.chacha20.simd128.COUNTER_STEPS]

theorem counter_loop_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (s : Array Rows 4#usize) (k : Std.Usize) (hk : k.val ≤ 4)
    (h : ∀ j < 4, s.val[j]! =
      rows (initW key (ctrAt counter (if j < k.val then j else 0)) nonce)) :
    wasm32.chacha20.simd128.xor_pass_loop0 (rows (initW key counter nonce)) s k ⦃ r =>
      ∀ j < 4, r.val[j]! = rows (initW key (ctrAt counter j) nonce) ⦄ := by
  unfold wasm32.chacha20.simd128.xor_pass_loop0
  have hLanes : wasm32.chacha20.simd128.LANES = 4#usize := by
    simp [wasm32.chacha20.simd128.LANES]
  apply loop.spec_decr_nat (fun (p : Array Rows 4#usize × Std.Usize) => 4 - p.2.val)
    (fun p => p.2.val ≤ 4 ∧ ∀ j < 4, p.1.val[j]! =
      rows (initW key (ctrAt counter (if j < p.2.val then j else 0)) nonce))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold wasm32.chacha20.simd128.xor_pass_loop0.body
    simp only [hLanes, i32x4_add_eq, u32x4_words, bind_ok]
    split
    · rename_i hlt
      have hlt' : i.val < 4 := by scalar_tac
      clear hlt
      have hl : i.val < t.val.length := by simp; omega
      have hti : t.val[i.val] = rows (initW key counter nonce) := by
        rw [← getElem!_pos t.val i.val hl, ht i.val hlt', ite_eq_right (by omega), ctrAt_zero]
      step as ⟨v, hv⟩
      step as ⟨a, ha⟩
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨a2, ha2⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [hti] at ha1
      subst hback ha2 ha1 hv ha
      rw [Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; omega)]
      split
      · rename_i hji
        subst hji
        rw [ite_eq_left (by omega), ← getElem!_pos, ← getElem!_pos]
        exact counter_row key counter nonce i.val (by omega)
      · rename_i hji
        rw [ht j hj]
        by_cases hj' : j < i.val
        · rw [ite_eq_left hj', ite_eq_left (by omega)]
        · rw [ite_eq_right hj', ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      intro j hj
      rw [ht j hj, ite_eq_left (by scalar_tac)]
  · exact ⟨hk, h⟩

/-! ## One pass of four blocks on the buffer -/

theorem u64x2_halves (v : BitVec 128) :
    join (WasmSimd128.u64x2 (v.setWidth 64) ((v >>> 64).setWidth 64)) = v :=
  AeadCiphers.Registers.halves_append v

@[step] theorem extract_low (v : BitVec 128) :
    u64x2_extract_lane 0#usize v ⦃ r => r.bv = v.extractLsb' 0 64 ⦄ := by
  simp [u64x2_extract_lane, WasmSimd128.u64x2_extract_lane, split]

@[step] theorem extract_high (v : BitVec 128) :
    u64x2_extract_lane 1#usize v ⦃ r => r.bv = v.extractLsb' 64 64 ⦄ := by
  simp [u64x2_extract_lane, WasmSimd128.u64x2_extract_lane, split]

theorem widen_bv (c : Std.U64) :
    (core.convert.num.FromU128U64.from c).bv = c.bv.setWidth 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_toNat, core.convert.num.FromU128U64.from_val_eq, ← UScalar.bv_toNat,
    BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (lt_trans c.bv.isLt (by decide))).symm

@[step] theorem load_spec (o : Slice Std.U8) (at_ : Std.Usize) (h : at_.val + 16 ≤ o.length) :
    wasm32.chacha20.simd128.load o at_ ⦃ v => v = ld1Octets o.val at_.val ⦄ := by
  unfold wasm32.chacha20.simd128.load
  have hmax := Slice.property o
  step with Array.to_slice_mut_spec (Array.repeat 16#usize 0#u8) as ⟨s, back, hs, hback⟩
  step as ⟨i, hi⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨s1, hs1, hs1l⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1
    (by rw [hs1l, hi]; simp only [Slice.length, hs]; simp) as ⟨s2, hs2⟩
  subst hs2
  step with AeadCiphers.Registers.from_le_bytes_lift as ⟨row, hrow⟩
  have hrow' : row.bv = ld1Octets o.val at_.val := by
    rw [hrow, hback, Array.from_slice_val _ _ (by rw [← Slice.length, hs1l, hi]; simp), hs1, hi]
    exact AeadCiphers.Registers.ld1Octets_slice _ _ h
  simp only [lift, bind_ok]
  step as ⟨high, _, hhigh⟩
  simp only [u64x2, WP.spec_ok]
  rw [← hrow', ← u64x2_halves row.bv]
  exact congrArg
    (fun w : BitVec 128 => join (WasmSimd128.u64x2 (row.bv.setWidth 64) (w.setWidth 64))) hhigh

@[step] theorem store_spec (o : Slice Std.U8) (at_ : Std.Usize) (v : BitVec 128)
    (h : at_.val + 16 ≤ o.length) :
    wasm32.chacha20.simd128.store o at_ v ⦃ r => r.val = st1Into o.val at_.val v ⦄ := by
  unfold wasm32.chacha20.simd128.store
  have hmax := Slice.property o
  step as ⟨low, hlow⟩
  simp only [lift, bind_ok]
  step as ⟨high, hhigh⟩
  step as ⟨i, hi⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec as
    ⟨s, back, hs, hsl, hback⟩
  step as ⟨i3, _, hi3⟩
  have hlow' := widen_bv low
  rw [hlow] at hlow'
  rw [widen_bv, hhigh] at hi3
  have hbv : (i3 ||| core.convert.num.FromU128U64.from low).bv = v := by
    rw [UScalar.bv_or]
    exact (congrArg₂ (fun a b : BitVec 128 => a ||| b) hi3 hlow').trans (AeadCiphers.Registers.halves_or v)
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
    (Array.to_slice (core.num.U128.to_le_bytes (i3 ||| core.convert.num.FromU128U64.from low)))
    (by rw [hsl, hi]; simp only [Slice.length, Array.val_to_slice]; simp) as ⟨s2, hs2⟩
  rw [hs2, hback, Slice.setSlice!_val, Array.val_to_slice, AeadCiphers.Registers.to_le_bytes_val,
    st1Into_eq _ _ _ h]
  exact congrArg (fun w : BitVec 128 => o.val.setSlice! at_.val (st1Octets w)) hbv

theorem v128_xor_eq (a b : BitVec 128) : v128_xor a b = ok (EOR a b) := by
  rw [v128_xor_bits, eor_eq]

/-- `xor_rows` XORs block state `B`'s serialization onto a whole block. -/
theorem xor_rows_spec (chunk : Slice Std.U8) (s start : Rows) (B : State)
    (hB : ∀ r < 4, vaddq_u32 (s.val[r]!) (start.val[r]!) = (rows B).val[r]!)
    (hl : chunk.length = 64) :
    wasm32.chacha20.simd128.xor_rows chunk s start ⦃ r =>
      r.length = 64 ∧ ∀ i < 64, r.val[i]! = chunk.val[i]! ^^^ serS B i ⦄ := by
  unfold wasm32.chacha20.simd128.xor_rows wasm32.chacha20.simd128.xor_rows_loop
  simp only [Slice.length] at hl ⊢
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => 4 - p.2.val)
    (fun p => p.2.val ≤ 4 ∧ p.1.val.length = 64 ∧ ∀ i < 64, p.1.val[i]! =
      if i < 16 * p.2.val then chunk.val[i]! ^^^ serS B i else chunk.val[i]!)
  · rintro ⟨b, row⟩ ⟨hrow, hbl, hbv⟩
    simp only at hrow hbl hbv ⊢
    unfold wasm32.chacha20.simd128.xor_rows_loop.body
    simp only [i32x4_add_eq, v128_xor_eq, bind_ok]
    split
    · rename_i hlt
      have hlt' : row.val < 4 := by scalar_tac
      clear hlt
      step as ⟨v, hv⟩
      step as ⟨v1, hv1⟩
      have hw : vaddq_u32 v v1 = (rows B).val[row.val]! := by
        rw [← hB row.val hlt', hv, hv1, ← getElem!_pos, ← getElem!_pos]
      rw [hw]
      step as ⟨i, hi⟩
      step as ⟨text, htext⟩
      step as ⟨b2, hb2⟩
      step as ⟨row1, hrow1⟩
      refine ⟨by omega, ?_, fun j hj => ?_, by omega⟩
      · rw [hb2, st1Into_length _ _ _ (by omega)]
        exact hbl
      · rw [hb2, htext, xor16 _ _ _ (by omega), hbv j hj]
        by_cases hj1 : i.val ≤ j ∧ j < i.val + 16
        · rw [ite_eq_left hj1, ite_eq_right (by omega), ite_eq_left (by omega),
            row_octet B row.val _ hlt' (by omega),
            show 16 * row.val + (j - i.val) = j by omega]
        · rw [ite_eq_right hj1]
          by_cases hj2 : j < 16 * row.val
          · rw [ite_eq_left hj2, ite_eq_left (by omega)]
          · rw [ite_eq_right hj2, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have h4 : row.val = 4 := by scalar_tac
      refine ⟨hbl, fun i hi => ?_⟩
      rw [hbv i hi, h4, ite_eq_left (by omega)]
  · refine ⟨by simp, hl, fun i _ => ?_⟩
    rw [ite_eq_right (by simp)]

/-- `xor_pass` XORs the keystream from block `counter` onto the 256 octets from `at`. -/
@[step] theorem xor_pass_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buffer : Slice Std.U8) (at_ : Std.Usize)
    (hb : at_.val + 256 ≤ buffer.length) :
    wasm32.chacha20.simd128.xor_pass key counter nonce buffer at_ ⦃ r =>
      r.length = buffer.length ∧ ∀ i, r.val[i]! =
        if at_.val ≤ i ∧ i < at_.val + 256 then
          buffer.val[i]! ^^^ ks key counter nonce (i - at_.val)
        else buffer.val[i]! ⦄ := by
  unfold wasm32.chacha20.simd128.xor_pass
  step as ⟨first, hfirst⟩
  subst hfirst
  step with counter_loop_spec key counter nonce
    (Array.repeat 4#usize (rows (initW key counter nonce))) 0#usize (by simp)
    (fun j hj => by interval_cases j <;> simp [ctrAt_zero]) as ⟨s1, hs1⟩
  step with simd_rounds_spec s1 (fun j => initW key (ctrAt counter j) nonce)
    (fun j hj => hs1 j (by simpa using hj)) as ⟨s2, hs2⟩
  have hB : ∀ j < 4, ∀ r < 4, vaddq_u32 (s2.val[j]!.val[r]!) (s1.val[j]!.val[r]!) =
      (rows (blockW key (ctrAt counter j) nonce)).val[r]! := fun j hj r hr => by
    rw [hs2 j (by simpa using hj), hs1 j hj, add_rows _ _ _ hr]; rfl
  unfold wasm32.chacha20.simd128.xor_pass_loop1
  have hLanes : wasm32.chacha20.simd128.LANES = 4#usize := by
    simp [wasm32.chacha20.simd128.LANES]
  have hBB : wasm32.chacha20.BLOCK_BYTES = 64#usize := by simp [wasm32.chacha20.BLOCK_BYTES]
  simp only [Slice.length] at hb
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => 4 - p.2.val)
    (fun p => p.2.val ≤ 4 ∧ p.1.length = buffer.length ∧ ∀ i, p.1.val[i]! =
      if at_.val ≤ i ∧ i < at_.val + 64 * p.2.val then
        buffer.val[i]! ^^^ ks key counter nonce (i - at_.val)
      else buffer.val[i]!)
  · rintro ⟨b, k⟩ ⟨hk, hbl, hbv⟩
    simp only at hk hbl hbv ⊢
    simp only [Slice.length] at hbl
    unfold wasm32.chacha20.simd128.xor_pass_loop1.body
    simp only [hLanes, hBB]
    split
    · rename_i hlt
      have hlt' : k.val < 4 := by scalar_tac
      clear hlt
      have hsk : k.val < s2.val.length := by simp; omega
      have hstk : k.val < s1.val.length := by simp; omega
      have hBk := hB k.val hlt'
      rw [getElem!_pos s2.val k.val hsk, getElem!_pos s1.val k.val hstk] at hBk
      have hmax := Slice.property buffer
      step as ⟨i, hi⟩
      step as ⟨block, hblock⟩
      step as ⟨i1, hi1⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec as
        ⟨c, back, hc, hcl, hback⟩
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step with xor_rows_spec c a a1 (blockW key (ctrAt counter k.val) nonce)
        (by rw [ha, ha1]; exact hBk) (by rw [hcl]; omega) as ⟨c1, hc1l, hc1⟩
      step as ⟨k1, hk1⟩
      simp only [Slice.length] at hc1l
      refine ⟨by omega, ?_, fun j => ?_, by omega⟩
      · rw [hback]
        simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]
        exact hbl
      · rw [hback, Slice.setSlice!_val,
          setSlice_rows _ _ (blockW key (ctrAt counter k.val) nonce) _ (by omega) hc1l
            (fun i hi64 => by rw [hc1 i hi64, hc, hi1]), hbv j]
        by_cases hj : block.val ≤ j ∧ j < block.val + 64
        · rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_left (by omega),
            show j - at_.val = 64 * k.val + (j - block.val) by omega, ks_at _ _ _ _ _ (by omega)]
        · rw [ite_eq_right hj]
          by_cases hj2 : at_.val ≤ j ∧ j < at_.val + 64 * k.val
          · rw [ite_eq_left hj2, ite_eq_left (by omega)]
          · rw [ite_eq_right hj2, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have hk4 : k.val = 4 := by scalar_tac
      rw [hk4] at hbv
      exact ⟨hbl, hbv⟩
  · refine ⟨by simp, rfl, fun i => ?_⟩
    rw [ite_eq_right (by simp)]

/-! ## The keystream over a whole buffer -/

/-- `xor_passes` XORs the keystream onto the whole 256-octet passes and returns their length. -/
@[step] theorem xor_passes_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buffer : Slice Std.U8) :
    wasm32.chacha20.simd128.xor_passes key counter nonce buffer ⦃ r =>
      r.1.val ≤ buffer.length ∧ r.1.val % 64 = 0 ∧ r.2.length = buffer.length ∧
      ∀ i, r.2.val[i]! = if i < r.1.val then buffer.val[i]! ^^^ ks key counter nonce i
        else buffer.val[i]! ⦄ := by
  unfold wasm32.chacha20.simd128.xor_passes wasm32.chacha20.simd128.xor_passes_loop
  have hPB : wasm32.chacha20.simd128.xor_passes.PASS_BYTES = 4#usize * 64#usize := by
    simp [wasm32.chacha20.simd128.xor_passes.PASS_BYTES, wasm32.chacha20.simd128.LANES,
      wasm32.chacha20.BLOCK_BYTES]
  have hlen : (Slice.len buffer).val = buffer.val.length := by simp
  have hS : wasm32.chacha20.simd128.STEP = 4#u32 := by simp [wasm32.chacha20.simd128.STEP]
  simp only [Slice.length]
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U32 × Std.Usize) => buffer.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ buffer.val.length ∧ p.2.2.val % 64 = 0 ∧
      p.2.1 = ctrAt counter (p.2.2.val / 64) ∧ p.1.val.length = buffer.val.length ∧
      ∀ i, p.1.val[i]! = if i < p.2.2.val then buffer.val[i]! ^^^ ks key counter nonce i
        else buffer.val[i]!)
  · rintro ⟨b, ctr, off⟩ ⟨hoff, hmod, hctr, hbl, hbv⟩
    simp only at hoff hmod hctr hbl hbv ⊢
    unfold wasm32.chacha20.simd128.xor_passes_loop.body
    simp only [hPB, hS]
    step as ⟨i, hi⟩
    step as ⟨pb, hpb⟩
    split
    · rename_i hge
      have hge' : 256 ≤ buffer.val.length - off.val := by scalar_tac
      clear hge
      have hpb' : pb.val = 256 := by rw [hpb]
      step with xor_pass_spec key ctr nonce b off (by simp only [Slice.length]; omega) as
        ⟨b1, hb1l, hb1⟩
      step as ⟨ctr1, hctr1⟩
      step as ⟨off1, hoff1⟩
      simp only [Slice.length] at hb1l
      refine ⟨by omega, by omega, ?_, by omega, fun j => ?_, by omega⟩
      · rw [hctr1, hctr, ctrAt_add4, hoff1]
        congr 1
        omega
      · rw [hb1 j, hbv j, hoff1]
        by_cases hj : off.val ≤ j ∧ j < off.val + 256
        · rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_left (by omega), hctr, ks_shift,
            show 64 * (off.val / 64) + (j - off.val) = j by omega]
        · rw [ite_eq_right hj]
          by_cases hj2 : j < off.val
          · rw [ite_eq_left hj2, ite_eq_left (by omega)]
          · rw [ite_eq_right hj2, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      exact ⟨hoff, hmod, hbl, hbv⟩
  · refine ⟨by simp, by simp, by simp [ctrAt_zero], rfl, fun i => ?_⟩
    rw [ite_eq_right (by simp)]

/-- `xor_keystream` on wasm32: the passes, then the portable keystream from the next block. The
passes' block count goes through `u32::try_from`, which succeeds because a wasm32 `usize` has 32
bits (`h32`). -/
theorem xor_keystream_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U32 8#usize)
    (counter : Std.U32) (nonce : Array Std.U32 3#usize) (buf : Slice Std.U8)
    (hfit : counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32) :
    wasm32.chacha20.xor_keystream key counter nonce buf ⦃ r =>
      r.length = buf.length ∧
        ∀ k < buf.length, r.val[k]! = buf.val[k]! ^^^ ks key counter nonce k ⦄ := by
  unfold wasm32.chacha20.xor_keystream
  have hBB : wasm32.chacha20.BLOCK_BYTES = 64#usize := by simp [wasm32.chacha20.BLOCK_BYTES]
  simp only [hBB]
  step as ⟨b, hb⟩
  have hl : (Slice.len buf).val = buf.length := by simp
  rw [hb, hl, decide_eq_true hfit]
  step
  step as ⟨done1, b1, hdone, hmod, hb1l, hb1⟩
  step as ⟨i1, hi1⟩
  step as ⟨r, hr, _⟩
  have hmax : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have hi1lt : i1.val < 2 ^ 32 := by
    have := i1.hBounds
    rwa [show UScalarTy.Usize.numBits = 32 from h32] at this
  obtain ⟨blocks, hrb, hblocks⟩ := hr (by rw [hmax]; omega)
  subst hrb
  simp only [core.result.Result.expect, bind_ok]
  step as ⟨i2, hi2⟩
  simp only [Slice.length] at hfit hdone hb1l ⊢
  have hi2v : i2 = ctrAt counter (done1.val / 64) := by
    apply UScalar.eq_of_val_eq
    rw [hi2, core.num.U32.wrapping_add_val_eq, hblocks, hi1]
    show _ = (BitVec.ofNat 32 (counter.val + done1.val / 64)).toNat
    rw [BitVec.toNat_ofNat]
    simp [U32.size, U32.numBits]
  step as ⟨s1, back, hs1, hs1l, hback⟩
  simp only [Slice.length] at hs1l
  have hval : i2.val = (counter.val + done1.val / 64) % 2 ^ 32 := by
    rw [hi2v]
    show (BitVec.ofNat 32 (counter.val + done1.val / 64)).toNat = _
    rw [BitVec.toNat_ofNat]
  step with Chacha20Poly1305.Keystream.xor_keystream_portable_spec key i2 nonce s1 (by
    simp only [Slice.length]
    rw [hval, hs1l, hb1l]
    have := Nat.mod_le (counter.val + done1.val / 64) (2 ^ 32)
    by_cases hrest : buf.val.length - done1.val = 0
    · rw [hrest]
      have := Nat.mod_lt (counter.val + done1.val / 64) (show 0 < 2 ^ 32 by simp)
      omega
    · omega) as ⟨s2, hs2l, hs2⟩
  simp only [Slice.length] at hs2l hs2
  have hlen2 : (back s2).val.length = buf.val.length := by
    rw [hback, List.length_setSlice!, hb1l]
  refine ⟨hlen2, fun j hj => ?_⟩
  rw [hback]
  by_cases hjd : j < done1.val
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), hb1 j, ite_eq_left hjd]
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
      hs2 _ (by omega), hs1, List.getElem!_drop, Nat.add_sub_cancel' (by omega), hb1 j,
      ite_eq_right hjd, hi2v, ks_shift, show 64 * (done1.val / 64) + (j - done1.val) = j by omega]

/-- `first_half_block` on wasm32: the portable first half block. -/
@[step] theorem first_half_block_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    wasm32.chacha20.first_half_block key counter nonce ⦃ out =>
      ∀ i < 32, out.val[i]! = serS (blockW key counter nonce) i ⦄ := by
  unfold wasm32.chacha20.first_half_block
  exact X86.first_half_block_portable_spec key counter nonce

end Chacha20Poly1305.Wasm32
