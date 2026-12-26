import Keccak.SpongeLanes
import Keccak.Spec.Bytes
import Keccak.Spec.Keccak256
import Keccak.Sp800185Bytes

/-!
# KECCAK[c] a byte at a time

An implementation that keeps the state in 64-bit lanes absorbs a message a byte at a time into the
lanes, pads the last block with a domain byte and `0x80`, and reads the output a byte at a time.
`hash` is that procedure: `absorb` adds each byte at the sponge's byte position and applies
`keccakPL 24` when the position reaches the rate `R`, `pad` adds the domain byte at the position
and `0x80` at byte `R - 1`, and `squeeze` reads bytes and applies `keccakPL 24` at the end of each
block.

`hash_eq` proves `hash` equal to FIPS 202's `KECCAK[1600 - 8R]` on the message's bits followed by
the domain byte's suffix bits, for every rate below 200 bytes, message and output length. The
domain byte holds the suffix bits and then the first bit of `pad10*1` (FIPS 202 Appendix B.2):
`0x06` is SHA-3's `01`, `0x1f` SHAKE's `1111`, `0x04` cSHAKE's `00` and `0x01` Keccak-256's empty
suffix. The corollaries state SHA3-224 to SHA3-512, SHAKE128, SHAKE256 and Keccak-256 on bytes.
-/

namespace Keccak.SpongeBytes

open Keccak.Spec Keccak.Lanes
open Bits (zeros trunc)

/-! ## The state's bits -/

/-- Bit `t` of the state's string: bit `t mod 64` of lane `t / 64`, as FIPS 202 section 3.1.2
orders the state. -/
def stBit (A : Lanes) (t : Nat) : Bool := bit (A.toArray.getD (t / 64) 0) (t % 64)

/-- The state with the bit string `f` added into its first 1600 bits. -/
def xorBits (A : Lanes) (f : Nat → Bool) : Lanes :=
  Vector.ofFn fun j => A[j] ^^^ Keccak.Lanes.ofBits fun z => f (64 * j.val + z)

theorem getD_lane (A : Lanes) (j : Nat) (hj : j < 25) : A.toArray.getD j 0 = A[j] := by
  simp [Array.getD, hj]

theorem stBit_xorBits (A : Lanes) (f : Nat → Bool) {t : Nat} (ht : t < 1600) :
    stBit (xorBits A f) t = (stBit A t ^^ f t) := by
  have hj : t / 64 < 25 := by omega
  have hz : t % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [stBit, getD_lane _ _ hj, xorBits, Vector.getElem_ofFn, bit_xor, bit_ofBits _ hz]
  congr 2
  omega

theorem lanes_ext {A B : Lanes} (h : ∀ t, t < 1600 → stBit A t = stBit B t) : A = B := by
  apply Vector.ext
  intro j hj
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have e := h (64 * j + z) (by omega)
  simp only [stBit, show (64 * j + z) / 64 = j by omega, show (64 * j + z) % 64 = z by omega,
    getD_lane _ _ hj, bit] at e
  exact e

theorem xorBits_congr (A : Lanes) {f g : Nat → Bool} (h : ∀ t, t < 1600 → f t = g t) :
    xorBits A f = xorBits A g :=
  lanes_ext fun t ht => by rw [stBit_xorBits _ _ ht, stBit_xorBits _ _ ht, h t ht]

theorem xorBits_xorBits (A : Lanes) (f g : Nat → Bool) :
    xorBits (xorBits A f) g = xorBits A (fun t => f t ^^ g t) :=
  lanes_ext fun t ht => by
    rw [stBit_xorBits _ _ ht, stBit_xorBits _ _ ht, stBit_xorBits _ _ ht, Bool.xor_assoc]

theorem xorBits_false (A : Lanes) : xorBits A (fun _ => false) = A :=
  lanes_ext fun t ht => by rw [stBit_xorBits _ _ ht, Bool.xor_false]

theorem xorBits_lt_zero (A : Lanes) (n : Nat) (g : Nat → Bool) (hn : n = 0) :
    xorBits A (fun t => decide (t < n) && g t) = A := by
  subst hn
  rw [xorBits_congr _ (g := fun _ => false) (fun t _ => by simp), xorBits_false]

theorem xorBlock_eq (A : Lanes) (P : Bits) (base r : Nat) :
    xorBlock A P base r = xorBits A (fun t => decide (t < r) && P.getD (base + t) false) := by
  apply lanes_ext
  intro t ht
  rw [stBit_xorBits _ _ ht]
  have hj : t / 64 < 25 := by omega
  have hz : t % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [stBit, getD_lane _ _ hj, xorBlock, Vector.getElem_ofFn, bit_xor,
    bit_pack _ _ _ 64 (Nat.le_refl _)]
  have e : base + 64 * (t / 64) + t % 64 = base + t := by omega
  rw [e]
  show (bit A[t / 64] (t % 64) ^^ _) = _
  by_cases h : t < r
  · simp [h, hz, show t % 64 < r - 64 * (t / 64) by omega]
  · simp [h, show ¬ t % 64 < r - 64 * (t / 64) by omega]

/-! ## The byte-at-a-time sponge -/

/-- The state with the byte `v` added into byte `p`. -/
def xorByte (A : Lanes) (p : Nat) (v : UInt8) : Lanes :=
  xorBits A fun t => decide (8 * p ≤ t ∧ t < 8 * p + 8) && v.toNat.testBit (t - 8 * p)

/-- Byte `p` of the state. -/
def getByte (A : Lanes) (p : Nat) : UInt8 := byteOfFn fun j => stBit A (8 * p + j)

/-- One byte into a sponge of rate `R` bytes whose position is `st.2`. -/
def absorbByte (R : Nat) (st : Lanes × Nat) (v : UInt8) : Lanes × Nat :=
  if st.2 + 1 = R then (keccakPL 24 (xorByte st.1 st.2 v), 0)
  else (xorByte st.1 st.2 v, st.2 + 1)

/-- The bytes `M` into the sponge `st`. -/
def absorb (R : Nat) (st : Lanes × Nat) (M : List UInt8) : Lanes × Nat :=
  M.foldl (absorbByte R) st

/-- The domain byte at the position and `0x80` at byte `R - 1`, then the permutation. -/
def pad (R : Nat) (dom : UInt8) (st : Lanes × Nat) : Lanes :=
  keccakPL 24 (xorByte (xorByte st.1 st.2 dom) (R - 1) 0x80)

/-- `n` bytes from a squeezing sponge at position `st.2`, permuting first at the end of a block. -/
def squeeze (R : Nat) : (n : Nat) → (st : Lanes × Nat) → List UInt8
  | 0, _ => []
  | n + 1, (A, p) =>
    if p = R then getByte (keccakPL 24 A) 0 :: squeeze R n (keccakPL 24 A, 1)
    else getByte A p :: squeeze R n (A, p + 1)

/-- `n` output bytes of the sponge of rate `R` bytes on `M` with the domain byte `dom`. -/
def hash (R : Nat) (dom : UInt8) (M : List UInt8) (n : Nat) : List UInt8 :=
  squeeze R n (pad R dom (absorb R (Vector.replicate 25 0, 0) M), 0)

/-! ## Absorbing -/

/-- The state after the first `k` blocks of `r` bits of `P`, as `keccakCL` absorbs them. -/
def blocks (P : Bits) (r k : Nat) : Lanes :=
  (List.range k).foldl (fun A i => keccakPL 24 (xorBlock A P (i * r) r)) (Vector.replicate 25 0)

theorem blocks_succ (P : Bits) (r k : Nat) :
    blocks P r (k + 1) = keccakPL 24 (xorBlock (blocks P r k) P (k * r) r) := by
  simp only [blocks, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Bit `t` of the byte string `m`, as `h2b` orders it. -/
def byteBit (m : List UInt8) (t : Nat) : Bool := (m.getD (t / 8) 0).toNat.testBit (t % 8)

theorem div_mod_succ (n R : Nat) (hR : 0 < R) :
    (n % R + 1 = R → (n + 1) / R = n / R + 1 ∧ (n + 1) % R = 0) ∧
    (n % R + 1 ≠ R → (n + 1) / R = n / R ∧ (n + 1) % R = n % R + 1) := by
  have hd := Nat.div_add_mod n R
  have hm := Nat.mod_lt n hR
  constructor
  · intro h
    have e : n + 1 = 0 + R * (n / R + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.add_mul_div_left _ _ hR, Nat.add_mul_mod_self_left]
    simp
  · intro h
    have e : n + 1 = (n % R + 1) + R * (n / R) := by omega
    rw [e, Nat.add_mul_div_left _ _ hR, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp

/-- The sponge state `absorb_eq` states after the bytes `m`. -/
def absorbed (R : Nat) (P : Bits) (n : Nat) : Lanes × Nat :=
  (xorBits (blocks P (8 * R) (n / R))
    (fun t => decide (t < 8 * (n % R)) && P.getD (n / R * (8 * R) + t) false), n % R)

theorem absorb_step (R : Nat) (hR : 0 < R) (P : Bits) (l : List UInt8) (a : UInt8)
    (ha : ∀ j, j < 8 → P.getD (8 * l.length + j) false = a.toNat.testBit j) :
    absorbByte R (absorbed R P l.length) a = absorbed R P (l.length + 1) := by
  have hk := Nat.div_add_mod l.length R
  have hp := Nat.mod_lt l.length hR
  have hbit : ∀ t, t < 1600 →
      ((decide (t < 8 * (l.length % R)) && P.getD (l.length / R * (8 * R) + t) false) ^^
        (decide (8 * (l.length % R) ≤ t ∧ t < 8 * (l.length % R) + 8) &&
          a.toNat.testBit (t - 8 * (l.length % R)))) =
        (decide (t < 8 * (l.length % R) + 8) &&
          P.getD (l.length / R * (8 * R) + t) false) := by
    intro t _
    by_cases h1 : t < 8 * (l.length % R)
    · simp [h1, show t < 8 * (l.length % R) + 8 by omega,
        show ¬ 8 * (l.length % R) ≤ t by omega]
    · by_cases h2 : t < 8 * (l.length % R) + 8
      · have hk' : l.length / R * R + l.length % R = l.length := by
          rw [Nat.mul_comm]; exact hk
        have e8 : l.length / R * (8 * R) = 8 * (l.length / R * R) := by
          rw [Nat.mul_left_comm]
        have e : l.length / R * (8 * R) + t = 8 * l.length + (t - 8 * (l.length % R)) := by
          rw [e8]; omega
        simp [h1, h2, e, ha _ (show t - 8 * (l.length % R) < 8 by omega)] <;> omega
      · simp [h1, h2] <;> omega
  unfold absorbByte absorbed
  obtain ⟨hc, hn⟩ := div_mod_succ l.length R hR
  simp only
  split
  · rename_i h
    obtain ⟨e1, e2⟩ := hc h
    simp only [xorByte, xorBits_xorBits]
    rw [xorBits_congr _ hbit, e1, e2, blocks_succ, xorBlock_eq]
    rw [show 8 * (l.length % R) + 8 = 8 * R by omega, xorBits_lt_zero _ (8 * 0)]
    rfl
  · rename_i h
    obtain ⟨e1, e2⟩ := hn h
    simp only [xorByte, xorBits_xorBits]
    rw [xorBits_congr _ hbit, e1, e2]
    simp only [Nat.mul_add, Nat.mul_one]

/-- After the bytes `m`, a sponge of rate `R` bytes holds the `m.length / R` whole blocks of any
`P` that starts with `m`'s bits, permuted, plus the bits of the block so far. -/
theorem absorb_eq (R : Nat) (hR : 0 < R) (P : Bits) (m : List UInt8)
    (hP : ∀ t, t < 8 * m.length → P.getD t false = byteBit m t) :
    absorb R (Vector.replicate 25 0, 0) m = absorbed R P m.length := by
  suffices h : ∀ n (m : List UInt8), m.length = n →
      (∀ t, t < 8 * m.length → P.getD t false = byteBit m t) →
      absorb R (Vector.replicate 25 0, 0) m = absorbed R P m.length from h _ m rfl hP
  intro n
  induction n with
  | zero =>
    intro m hm _
    rw [List.eq_nil_of_length_eq_zero hm]
    unfold absorbed
    apply Prod.ext
    · apply lanes_ext
      intro t ht
      rw [stBit_xorBits _ _ ht]
      simp [absorb, blocks]
    · simp [absorb]
  | succ n ih =>
    intro m hm hP
    have hne : m ≠ [] := by intro h; rw [h] at hm; simp at hm
    obtain ⟨l, a, rfl⟩ : ∃ l a, m = l ++ [a] :=
      ⟨m.dropLast, m.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    simp only [List.length_append, List.length_singleton] at hm hP ⊢
    have hl : ∀ t, t < 8 * l.length → P.getD t false = byteBit l t := by
      intro t ht
      rw [hP t (by omega)]
      simp only [byteBit, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (show t / 8 < l.length by omega)]
    have ha : ∀ j, j < 8 → P.getD (8 * l.length + j) false = a.toNat.testBit j := by
      intro j hj
      rw [hP _ (by omega)]
      simp only [byteBit, show (8 * l.length + j) / 8 = l.length by omega,
        show (8 * l.length + j) % 8 = j by omega, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
    simp only [absorb, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih l (by omega) hl, absorb_step R hR P l a ha]

/-! ## Padding -/

theorem getD_append (X Y : Bits) (i : Nat) :
    (X ++ Y).getD i false = if i < X.size then X.getD i false else Y.getD (i - X.size) false := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl

theorem pad101_len (s r k : Nat) (hr : 0 < r) (h1 : k * r ≤ s) (h2 : s + 2 ≤ (k + 1) * r) :
    ((-(s : Int) - 2) % (r : Int)).toNat = (k + 1) * r - s - 2 := by
  have hq : (k + 1) * r = k * r + r := Nat.succ_mul k r
  have hm : ((k + 1 : Nat) : Int) * (r : Int) = (k : Int) * r + r := by
    rw [Int.natCast_add, Int.add_mul]; simp
  have e : -(s : Int) - 2 = (((k + 1) * r - s - 2 : Nat) : Int) + (-((k + 1 : Nat) : Int)) * r := by
    rw [Int.neg_mul, hm]
    omega
  rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem single_getD (i : Nat) : (#[true] : Bits).getD i false = decide (i = 0) := by
  cases i <;> simp [Array.getD_eq_getD_getElem?]

theorem zeros_getD (j i : Nat) : (zeros j).getD i false = false := by
  simp only [zeros, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem pad101_getD (x m i : Nat) :
    (pad101 x m).getD i false =
      (decide (i = 0) || decide (i = ((-(m : Int) - 2) % (x : Int)).toNat + 1)) := by
  simp only [pad101]
  generalize ((-(m : Int) - 2) % (x : Int)).toNat = j
  rw [getD_append, getD_append]
  simp only [Array.size_append, zeros, Array.size_replicate, List.size_toArray, List.length_cons,
    List.length_nil]
  rw [← zeros, single_getD, single_getD, zeros_getD]
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h1 : i < 0 + 1 + j
    · simp [h0, h1]; omega
    · simp [h0, h1]; omega

/-- The bits of `N ++ pad10*1(r, |N|)` from the start of the block that `N` ends in. -/
theorem padded_getD (N : Bits) (r k t : Nat) (hr : 0 < r) (h1 : k * r ≤ N.size)
    (h2 : N.size + 2 ≤ (k + 1) * r) (ht : k * r + t ≥ N.size) :
    (N ++ pad101 r N.size).getD (k * r + t) false =
      (decide (k * r + t = N.size) || decide (k * r + t = (k + 1) * r - 1)) := by
  have hq : (k + 1) * r = k * r + r := Nat.succ_mul k r
  rw [getD_append, if_neg (by omega), pad101_getD, pad101_len N.size r k hr h1 h2]
  by_cases e0 : k * r + t = N.size
  · simp [e0]
  · by_cases e1 : k * r + t = (k + 1) * r - 1
    · simp [e0, e1]; omega
    · simp [e0, e1]; omega

theorem testBit_0x80 : ∀ x, x < 8 → (0x80 : UInt8).toNat.testBit x = decide (x = 7) := by decide

theorem term_0x80 (R t : Nat) (hR : 0 < R) :
    (decide (8 * (R - 1) ≤ t ∧ t < 8 * (R - 1) + 8) &&
      (0x80 : UInt8).toNat.testBit (t - 8 * (R - 1))) = decide (t = 8 * R - 1) := by
  by_cases h : 8 * (R - 1) ≤ t ∧ t < 8 * (R - 1) + 8
  · rw [testBit_0x80 _ (by omega)]
    simp only [h, decide_true, Bool.true_and]
    by_cases e : t = 8 * R - 1
    · simp [e]; omega
    · simp [e]; omega
  · simp only [h, decide_false, Bool.false_and]
    by_cases e : t = 8 * R - 1
    · exfalso; omega
    · simp [e]

theorem term_dom (dom : UInt8) (S : Bits) (hS : S.size ≤ 6)
    (hdom : ∀ j, j < 8 → dom.toNat.testBit j = (S ++ #[true]).getD j false) (q t : Nat) :
    (decide (q ≤ t ∧ t < q + 8) && dom.toNat.testBit (t - q)) =
      if q ≤ t ∧ t < q + S.size then S.getD (t - q) false else decide (t = q + S.size) := by
  by_cases h : q ≤ t ∧ t < q + 8
  · rw [hdom _ (by omega), getD_append, single_getD, decide_eq_true h, Bool.true_and]
    by_cases h2 : t - q < S.size
    · rw [if_pos h2, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h2, if_neg (fun h' => h2 (by omega))]
      by_cases e : t = q + S.size
      · simp [e]
      · simp [e]; omega
  · rw [decide_eq_false h, Bool.false_and, if_neg (fun h' => h ⟨h'.1, by omega⟩)]
    by_cases e : t = q + S.size
    · exfalso; omega
    · simp [e]

/-- The pad step completes the block: the domain byte and `0x80` add the suffix bits and
`pad10*1`'s bits. -/
theorem pad_eq (R : Nat) (hR : 0 < R) (dom : UInt8) (S : Bits) (hS : S.size ≤ 6)
    (hdom : ∀ j, j < 8 → dom.toNat.testBit j = (S ++ #[true]).getD j false)
    (X : Bits) (n : Nat) (hX : X.size = 8 * n) :
    pad R dom (absorbed R ((X ++ S) ++ pad101 (8 * R) (X ++ S).size) n) =
      blocks ((X ++ S) ++ pad101 (8 * R) (X ++ S).size) (8 * R) (n / R + 1) := by
  generalize hN : X ++ S = N
  generalize hP : N ++ pad101 (8 * R) N.size = P
  have hNs : N.size = 8 * n + S.size := by rw [← hN, Array.size_append, hX]
  have hk := Nat.div_add_mod n R
  have hp := Nat.mod_lt n hR
  have hkr : n / R * (8 * R) = 8 * n - 8 * (n % R) := by
    rw [Nat.mul_left_comm, Nat.mul_comm (n / R) R]; omega
  have hq : (n / R + 1) * (8 * R) = n / R * (8 * R) + 8 * R := Nat.succ_mul _ _
  have h1 : n / R * (8 * R) ≤ N.size := by omega
  have h2 : N.size + 2 ≤ (n / R + 1) * (8 * R) := by omega
  have hPt : ∀ t, P.getD (n / R * (8 * R) + t) false =
      if t < 8 * (n % R) + S.size then
        (if t < 8 * (n % R) then N.getD (n / R * (8 * R) + t) false
          else S.getD (t - 8 * (n % R)) false)
      else (decide (t = 8 * (n % R) + S.size) || decide (t = 8 * R - 1)) := by
    intro t
    by_cases a : t < 8 * (n % R) + S.size
    · rw [if_pos a, ← hP, getD_append, if_pos (by omega)]
      by_cases b : t < 8 * (n % R)
      · rw [if_pos b]
      · rw [if_neg b, ← hN, getD_append, if_neg (by omega), hX]
        congr 1; omega
    · rw [if_neg a, ← hP, padded_getD N (8 * R) (n / R) t (by omega) h1 h2 (by omega)]
      congr 1
      · simp only [decide_eq_decide]; omega
      · simp only [decide_eq_decide]; omega
  unfold pad absorbed
  simp only [xorByte, xorBits_xorBits]
  rw [blocks_succ, xorBlock_eq]
  apply congrArg (keccakPL 24)
  apply xorBits_congr
  intro t _
  rw [term_0x80 R t hR, term_dom dom S hS hdom, hPt t]
  by_cases a1 : t < 8 * (n % R)
  · simp [a1, show t < 8 * (n % R) + S.size by omega, show ¬ 8 * (n % R) ≤ t by omega,
      show t < 8 * R by omega, show ¬ t = 8 * (n % R) + S.size by omega,
      show ¬ t = 8 * R - 1 by omega]
  · by_cases a3 : t < 8 * (n % R) + S.size
    · simp [a1, a3, show 8 * (n % R) ≤ t by omega, show t < 8 * R by omega,
        show ¬ t = 8 * R - 1 by omega]
    · by_cases a4 : t = 8 * (n % R) + S.size
      · simp [a1, a3, a4, show ¬ 8 * (n % R) + S.size = 8 * R - 1 by omega,
          show 8 * (n % R) + S.size < 8 * R by omega]
      · by_cases a5 : t = 8 * R - 1
        · simp [a1, a3, a4, a5, show 8 * R - 1 < 8 * R by omega,
            show ¬ 8 * R - 1 < 8 * (n % R) + S.size by omega,
            show ¬ 8 * R - 1 < 8 * (n % R) by omega,
            show ¬ 8 * R - 1 = 8 * (n % R) + S.size by omega]
        · simp [a1, a3, a4, a5]

/-! ## Squeezing -/

/-- `keccakPL 24` applied `n` times. -/
def iterP : Nat → Lanes → Lanes
  | 0, A => A
  | n + 1, A => iterP n (keccakPL 24 A)

theorem lanesBits_size (A : Lanes) (k : Nat) : (lanesBits A k).size = min k 1600 := by
  simp [lanesBits, pushFn_eq]

theorem lanesBits_getD (A : Lanes) (k i : Nat) (hi : i < min k 1600) :
    (lanesBits A k).getD i false = stBit A i := by
  simp [lanesBits, pushFn_eq, Array.getD_eq_getD_getElem?, hi, stBit]

theorem trunc_size (d : Nat) (X : Bits) (h : d ≤ X.size) : (trunc d X).size = d := by
  simp [trunc]; omega

theorem trunc_getD (d : Nat) (X : Bits) (t : Nat) (h : t < d) :
    (trunc d X).getD t false = X.getD t false := by
  simp only [trunc, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases h2 : t < X.size
  · simp [h2, Nat.lt_min.2 ⟨h, h2⟩]
  · simp [h2]

/-- `squeezeL` reads bit `t` of the output from bit `t mod r` of the state after `t / r` more
permutations. -/
theorem squeezeL_eq (r d : Nat) (hr : 0 < r) (hr' : r ≤ 1600) :
    ∀ fuel A Z, Z.size ≤ d → d ≤ Z.size + fuel * r →
      (squeezeL r d fuel A Z).size = d ∧ ∀ t, t < d → (squeezeL r d fuel A Z).getD t false =
        if t < Z.size then Z.getD t false
        else stBit (iterP ((t - Z.size) / r) A) ((t - Z.size) % r) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A Z h1 h2
    have e : d = Z.size := by omega
    refine ⟨trunc_size _ _ (by omega), fun t ht => ?_⟩
    rw [show squeezeL r d 0 A Z = trunc d Z from rfl, trunc_getD _ _ _ ht, if_pos (by omega)]
  | succ fuel ih =>
    intro A Z h1 h2
    rw [squeezeL, Nat.min_eq_left hr']
    split
    · rename_i h
      have hs : (Z ++ lanesBits A (d - Z.size)).size = d := by
        rw [Array.size_append, lanesBits_size]; omega
      refine ⟨trunc_size _ _ (by omega), fun t ht => ?_⟩
      rw [trunc_getD _ _ _ ht, getD_append]
      split
      · rfl
      · rw [lanesBits_getD _ _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        rfl
    · rename_i h
      have hs : (Z ++ lanesBits A r).size = Z.size + r := by
        rw [Array.size_append, lanesBits_size, Nat.min_eq_left hr']
      obtain ⟨e1, e2⟩ := ih (keccakPL 24 A) (Z ++ lanesBits A r) (by omega)
        (by rw [hs, Nat.succ_mul] at *; omega)
      refine ⟨e1, fun t ht => ?_⟩
      rw [e2 t ht, hs]
      by_cases a1 : t < Z.size
      · rw [if_pos (by omega), if_pos a1, getD_append, if_pos a1]
      · rw [if_neg a1]
        by_cases a2 : t < Z.size + r
        · rw [if_pos a2, getD_append, if_neg a1, lanesBits_getD _ _ _ (by omega),
            Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rfl
        · rw [if_neg a2]
          have e3 : (t - Z.size) / r = (t - (Z.size + r)) / r + 1 := by
            rw [Nat.div_eq_sub_div hr (show r ≤ t - Z.size by omega)]; congr 2; omega
          have e4 : (t - Z.size) % r = (t - (Z.size + r)) % r := by
            rw [Nat.mod_eq_sub_mod (show t - Z.size ≥ r by omega)]; congr 1; omega
          rw [e3, e4]
          rfl

/-- `squeeze` reads byte `p + i` from byte `(p + i) mod R` of the state after `(p + i) / R` more
permutations. -/
theorem squeeze_eq (R : Nat) (hR : 0 < R) : ∀ n A p, p ≤ R →
    squeeze R n (A, p) =
      List.ofFn (n := n) fun i => getByte (iterP ((p + i.val) / R) A) ((p + i.val) % R) := by
  intro n
  induction n with
  | zero => intro A p _; rfl
  | succ n ih =>
    intro A p hp
    rw [squeeze, List.ofFn_succ]
    split
    · rename_i h
      subst h
      rw [ih _ 1 hR]
      congr 1
      · simp only [Fin.val_zero, Nat.add_zero, Nat.div_self hR, Nat.mod_self]
        rfl
      · congr 1
        funext i
        simp only [Fin.val_succ]
        rw [show p + (i.val + 1) = (1 + i.val) + p by omega, Nat.add_div_right _ hR,
          Nat.add_mod_right]
        rfl
    · rename_i h
      rw [ih _ (p + 1) (by omega)]
      congr 1
      · simp only [Fin.val_zero, Nat.add_zero, Nat.div_eq_of_lt (show p < R by omega),
          Nat.mod_eq_of_lt (show p < R by omega)]
        rfl
      · congr 1
        funext i
        simp only [Fin.val_succ]
        rw [show p + (i.val + 1) = p + 1 + i.val by omega]

theorem byteOfFn_congr {f g : Nat → Bool} (h : ∀ j, j < 8 → f j = g j) :
    byteOfFn f = byteOfFn g := by
  unfold byteOfFn
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem div_mod_bytes (R i j : Nat) (hR : 0 < R) (hj : j < 8) :
    (8 * i + j) / (8 * R) = i / R ∧ (8 * i + j) % (8 * R) = 8 * (i % R) + j := by
  have hi := Nat.div_add_mod i R
  have hs := Nat.mod_lt i hR
  have e : 8 * i + j = (8 * (i % R) + j) + 8 * R * (i / R) := by
    rw [Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp

/-- The bytes of `squeezeL`'s `8n` bits are `squeeze`'s `n` bytes. -/
theorem ofBits_squeezeL (R n : Nat) (hR : 0 < R) (hR' : R ≤ 200) (A : Lanes) :
    (b2h (squeezeL (8 * R) (8 * n) (8 * n + 1) A #[])).data.toList = squeeze R n (A, 0) := by
  have h0 : (#[] : Bits).size = 0 := rfl
  have hf : 8 * n ≤ (8 * n + 1) * (8 * R) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨hsz, hget⟩ := squeezeL_eq (8 * R) (8 * n) (by omega) (by omega) (8 * n + 1) A #[]
    (by rw [h0]; omega) (by rw [h0, Nat.zero_add]; exact hf)
  generalize squeezeL (8 * R) (8 * n) (8 * n + 1) A #[] = S at hsz hget
  rw [squeeze_eq R hR n A 0 (by omega), b2h_eq_b2hFast]
  apply List.ext_getElem
  · simp [b2hFast, hsz]
  · intro i h1 h2
    simp only [b2hFast, Array.toList_ofFn, List.getElem_ofFn, Nat.zero_add]
    unfold getByte
    apply byteOfFn_congr
    intro j hj
    have hi : i < n := by simpa using h2
    rw [hget _ (by omega)]
    obtain ⟨e1, e2⟩ := div_mod_bytes R i j hR hj
    simp [e1, e2]

/-! ## KECCAK[c] -/

theorem toBits_getD (M : ByteArray) (t : Nat) (ht : t < 8 * M.size) :
    (Bytes.toBits M).getD t false = byteBit M.data.toList t := by
  rw [Bytes.toBits, h2b_eq_h2bFast]
  simp only [h2bFast, pushFn_eq, Array.getD_eq_getD_getElem?, byteBit]
  simp [ht, show t / 8 < M.size by omega]
  rfl

theorem keccakCL_eq (c : Nat) (N : Bits) (d : Nat) :
    keccakCL c N d = squeezeL (1600 - c) d (d + 1)
      (blocks (N ++ pad101 (1600 - c) N.size) (1600 - c)
        ((N ++ pad101 (1600 - c) N.size).size / (1600 - c))) #[] := rfl

/-- The byte-at-a-time sponge of rate `R` bytes is `KECCAK[1600 - 8R]` on the message's bits and
the domain byte's suffix bits `S`. -/
theorem hash_eq (R : Nat) (hR : 0 < R) (hR' : R < 200) (dom : UInt8) (S : Bits)
    (hS : S.size ≤ 6) (hdom : ∀ j, j < 8 → dom.toNat.testBit j = (S ++ #[true]).getD j false)
    (M : ByteArray) (n : Nat) :
    hash R dom M.data.toList n =
      (Bytes.ofBits (keccakC (1600 - 8 * R) (Bytes.toBits M ++ S) (8 * n))).data.toList := by
  have hX : (Bytes.toBits M).size = 8 * M.data.toList.length := by
    simp [Bytes.toBits, h2b, trunc]
  have hk : M.data.toList.length / R * R + M.data.toList.length % R = M.data.toList.length := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hp := Nat.mod_lt M.data.toList.length hR
  have h8 : M.data.toList.length / R * (8 * R) = 8 * (M.data.toList.length / R * R) :=
    Nat.mul_left_comm _ _ _
  have hq : (M.data.toList.length / R + 1) * (8 * R) =
      M.data.toList.length / R * (8 * R) + 8 * R := Nat.succ_mul _ _
  have hNs : (Bytes.toBits M ++ S).size = 8 * M.data.toList.length + S.size := by
    rw [Array.size_append, hX]
  have hsz : ((Bytes.toBits M ++ S) ++ pad101 (8 * R) (Bytes.toBits M ++ S).size).size =
      (M.data.toList.length / R + 1) * (8 * R) := by
    rw [Array.size_append (xs := Bytes.toBits M ++ S), hNs, pad101,
      pad101_len _ (8 * R) (M.data.toList.length / R) (by omega) (by omega) (by omega)]
    simp only [Array.size_append, zeros, Array.size_replicate, List.size_toArray,
      List.length_cons, List.length_nil]
    omega
  have hbits : ∀ t, t < 8 * M.data.toList.length →
      ((Bytes.toBits M ++ S) ++ pad101 (8 * R) (Bytes.toBits M ++ S).size).getD t false =
        byteBit M.data.toList t := by
    intro t ht
    rw [getD_append, if_pos (by rw [hNs]; omega), getD_append, if_pos (by omega),
      toBits_getD M t (by simpa using ht)]
  rw [Bytes.ofBits, keccakC_eq_keccakCL, keccakCL_eq, show 1600 - (1600 - 8 * R) = 8 * R by omega,
    hsz, Nat.mul_div_cancel _ (by omega), ofBits_squeezeL R n hR (by omega)]
  unfold hash
  rw [absorb_eq R hR _ M.data.toList hbits, pad_eq R hR dom S hS hdom _ _ hX]

/-! ## FIPS 202, Keccak-256 and SP 800-185 a byte at a time -/

theorem sha3_224_hash (M : ByteArray) :
    (Bytes.sha3_224 M).data.toList = hash 144 0x06 M.data.toList 28 := by
  rw [hash_eq 144 (by decide) (by decide) 0x06 #[false, true] (by decide) (by decide)]; rfl

theorem sha3_256_hash (M : ByteArray) :
    (Bytes.sha3_256 M).data.toList = hash 136 0x06 M.data.toList 32 := by
  rw [hash_eq 136 (by decide) (by decide) 0x06 #[false, true] (by decide) (by decide)]; rfl

theorem sha3_384_hash (M : ByteArray) :
    (Bytes.sha3_384 M).data.toList = hash 104 0x06 M.data.toList 48 := by
  rw [hash_eq 104 (by decide) (by decide) 0x06 #[false, true] (by decide) (by decide)]; rfl

theorem sha3_512_hash (M : ByteArray) :
    (Bytes.sha3_512 M).data.toList = hash 72 0x06 M.data.toList 64 := by
  rw [hash_eq 72 (by decide) (by decide) 0x06 #[false, true] (by decide) (by decide)]; rfl

theorem shake128_hash (M : ByteArray) (outLen : Nat) :
    (Bytes.shake128 M outLen).data.toList = hash 168 0x1f M.data.toList outLen := by
  rw [hash_eq 168 (by decide) (by decide) 0x1f #[true, true, true, true] (by decide) (by decide)]
  rfl

theorem shake256_hash (M : ByteArray) (outLen : Nat) :
    (Bytes.shake256 M outLen).data.toList = hash 136 0x1f M.data.toList outLen := by
  rw [hash_eq 136 (by decide) (by decide) 0x1f #[true, true, true, true] (by decide) (by decide)]
  rfl

theorem keccak256_hash (M : ByteArray) :
    (Bytes.keccak256 M).data.toList = hash 136 0x01 M.data.toList 32 := by
  rw [hash_eq 136 (by decide) (by decide) 0x01 #[] (by decide) (by decide), Array.append_empty]
  rfl

open Keccak.Sp800185Bytes in
theorem ofList_append_data (l : List UInt8) (X : ByteArray) :
    (ofList l ++ X).data.toList = l ++ X.data.toList := by
  simp [ofList, ByteArray.data_append]

open Keccak.Sp800185Bytes in
/-- cSHAKE128 with a name or customization string: the sponge of rate 168 with domain byte
`0x04` on `bytepad(encode_string(N) || encode_string(S), 168) || X`. -/
theorem cshake128_hash (X N S : ByteArray) (outLen : Nat) (h : N.size ≠ 0 ∨ S.size ≠ 0) :
    (Spec.Bytes.cshake128 X outLen N S).data.toList =
      hash 168 0x04 (bytepadBytes (encodeStringBytes N.data.toList ++
        encodeStringBytes S.data.toList) 168 ++ X.data.toList) outLen := by
  rw [cshake128_bytes X N S outLen h, ← ofList_append_data,
    hash_eq 168 (by decide) (by decide) 0x04 #[false, false] (by decide) (by decide)]

open Keccak.Sp800185Bytes in
/-- cSHAKE256 with a name or customization string: the sponge of rate 136 with domain byte
`0x04`. -/
theorem cshake256_hash (X N S : ByteArray) (outLen : Nat) (h : N.size ≠ 0 ∨ S.size ≠ 0) :
    (Spec.Bytes.cshake256 X outLen N S).data.toList =
      hash 136 0x04 (bytepadBytes (encodeStringBytes N.data.toList ++
        encodeStringBytes S.data.toList) 136 ++ X.data.toList) outLen := by
  rw [cshake256_bytes X N S outLen h, ← ofList_append_data,
    hash_eq 136 (by decide) (by decide) 0x04 #[false, false] (by decide) (by decide)]

open Keccak.Sp800185Bytes in
theorem kmac_input_data (A B : List UInt8) (X : ByteArray) (E : List UInt8) :
    (ofList (A ++ B) ++ X ++ ofList E).data.toList = A ++ B ++ X.data.toList ++ E := by
  simp [ofList, ByteArray.data_append]

open Keccak.Sp800185Bytes in
/-- KMAC128: the sponge of rate 168 with domain byte `0x04` on the two bytepads, the message and
`right_encode(L)`. -/
theorem kmac128_hash (K X S : ByteArray) (outLen : Nat) :
    (Spec.Bytes.kmac128 K X outLen S).data.toList =
      hash 168 0x04 (bytepadBytes (encodeStringBytes kmacName ++ encodeStringBytes S.data.toList)
        168 ++ bytepadBytes (encodeStringBytes K.data.toList) 168 ++ X.data.toList ++
        rightEncodeBytes (8 * outLen)) outLen := by
  rw [kmac128_bytes K X S outLen, ← kmac_input_data,
    hash_eq 168 (by decide) (by decide) 0x04 #[false, false] (by decide) (by decide)]

open Keccak.Sp800185Bytes in
/-- KMAC256: the sponge of rate 136 with domain byte `0x04`. -/
theorem kmac256_hash (K X S : ByteArray) (outLen : Nat) :
    (Spec.Bytes.kmac256 K X outLen S).data.toList =
      hash 136 0x04 (bytepadBytes (encodeStringBytes kmacName ++ encodeStringBytes S.data.toList)
        136 ++ bytepadBytes (encodeStringBytes K.data.toList) 136 ++ X.data.toList ++
        rightEncodeBytes (8 * outLen)) outLen := by
  rw [kmac256_bytes K X S outLen, ← kmac_input_data,
    hash_eq 136 (by decide) (by decide) 0x04 #[false, false] (by decide) (by decide)]

open Keccak.Sp800185Bytes in
/-- KMACXOF128: KMAC128 with `right_encode(0)`. -/
theorem kmacxof128_hash (K X S : ByteArray) (outLen : Nat) :
    (Spec.Bytes.kmacxof128 K X outLen S).data.toList =
      hash 168 0x04 (bytepadBytes (encodeStringBytes kmacName ++ encodeStringBytes S.data.toList)
        168 ++ bytepadBytes (encodeStringBytes K.data.toList) 168 ++ X.data.toList ++
        rightEncodeBytes 0) outLen := by
  rw [kmacxof128_bytes K X S outLen, ← kmac_input_data,
    hash_eq 168 (by decide) (by decide) 0x04 #[false, false] (by decide) (by decide)]

open Keccak.Sp800185Bytes in
/-- KMACXOF256: KMAC256 with `right_encode(0)`. -/
theorem kmacxof256_hash (K X S : ByteArray) (outLen : Nat) :
    (Spec.Bytes.kmacxof256 K X outLen S).data.toList =
      hash 136 0x04 (bytepadBytes (encodeStringBytes kmacName ++ encodeStringBytes S.data.toList)
        136 ++ bytepadBytes (encodeStringBytes K.data.toList) 136 ++ X.data.toList ++
        rightEncodeBytes 0) outLen := by
  rw [kmacxof256_bytes K X S outLen, ← kmac_input_data,
    hash_eq 136 (by decide) (by decide) 0x04 #[false, false] (by decide) (by decide)]

end Keccak.SpongeBytes
