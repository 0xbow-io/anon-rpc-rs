/-
FIPS 204's bit unpacking in closed form: SimpleBitUnpack(v, b) reads coefficient `i` as bits
`c·i` to `c·i + c - 1` of the little-endian integer that `v` encodes, `c = bitlen b`. The proofs
of `src/encode.rs` meet the specification here.
-/
import MlDsa.Spec.Encode
import Mathlib.Tactic.Ring

open MlDsa.Spec

namespace MlDsaVerify

/-- The integer whose little-endian base-256 digits are `z`. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: r => b.toNat + 256 * leNat r

/-- `n` bits of `y` from index `s`, lowest first, as an integer. -/
def bitsNat (y : Bits) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (y[s]!).toNat + 2 * bitsNat y (s + 1) n

theorem bitsToInteger_eq (y : Bits) (c : Nat) : BitsToInteger y c = bitsNat y 0 c := by
  have key : ∀ n, n ≤ c → ∀ x, (List.range' 1 n).foldl (fun b a => 2 * b + (y[c - a]!).toNat) x =
      x * 2^n + bitsNat y (c - n) n := by
    intro n
    induction n with
    | zero => intro _ x; simp [bitsNat]
    | succ n ih =>
      intro hn x
      rw [List.range'_concat, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      simp only [bitsNat, Nat.one_mul, Nat.pow_succ]
      rw [show c - (n + 1) + 1 = c - n by omega, show c - (1 + n) = c - (n + 1) by omega]
      ring
  simp only [BitsToInteger, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Nat.add_sub_cancel, Nat.div_one, bind_pure]
  rw [key c (le_refl _) 0]
  simp; rfl

theorem bitsNat_congr (y y' : Bits) (s s' n : Nat) (h : ∀ t < n, y[s + t]! = y'[s' + t]!) :
    bitsNat y s n = bitsNat y' s' n := by
  induction n generalizing s s' with
  | zero => rfl
  | succ n ih =>
    simp only [bitsNat]
    rw [show y[s]! = y'[s']! by simpa using h 0 (by omega),
      ih (s + 1) (s' + 1) (fun t ht => by
        have := h (t + 1) (by omega); rwa [show s + (t + 1) = s + 1 + t by omega,
          show s' + (t + 1) = s' + 1 + t by omega] at this)]

theorem bitsNat_of_testBit (y : Bits) (N s s' n : Nat)
    (h : ∀ t < n, y[s + t]! = N.testBit (s' + t)) : bitsNat y s n = N / 2^s' % 2^n := by
  induction n generalizing s s' with
  | zero => simp [bitsNat, Nat.mod_one]
  | succ n ih =>
    simp only [bitsNat]
    rw [show y[s]! = N.testBit s' by simpa using h 0 (by omega), Nat.toNat_testBit,
      ih (s + 1) (s' + 1) (fun t ht => by
        have := h (t + 1) (by omega); rwa [show s + (t + 1) = s + 1 + t by omega,
          show s' + (t + 1) = s' + 1 + t by omega] at this)]
    rw [show N / 2^(s' + 1) = N / 2^s' / 2 by rw [Nat.pow_succ, Nat.div_div_eq_div_mul],
      show (2:Nat)^(n + 1) = 2 * 2^n by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]

theorem beq_nat_decide (a b : Nat) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem arr_set!_get {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (x : α)
    (hj : j < a.size) : (a.set! i x)[j]! = if i = j then x else a[j]! := by
  split
  · rename_i h; subst h; exact Array.getElem!_set!_self _ _ _ hj
  · rename_i h; exact Array.getElem!_set!_ne _ _ _ _ h

theorem testBit_leNat (z : List UInt8) (i j : Nat) (hi : i < z.length) (hj : j < 8) :
    (leNat z).testBit (8 * i + j) = (z[i]!.toNat).testBit j := by
  induction z generalizing i with
  | nil => simp at hi
  | cons b r ih =>
    simp only [leNat]
    rw [Nat.add_comm b.toNat, show (256 : Nat) = 2^8 from rfl,
      Nat.testBit_two_pow_mul_add _ (by have := b.toNat_lt; simpa using this)]
    cases i with
    | zero => simp [hj]
    | succ i =>
      simp only [List.length_cons] at hi
      rw [ite_eq_right (by omega), show 8 * (i + 1) + j - 8 = 8 * i + j by omega, ih i (by omega)]
      simp

/-- One step of Algorithm 13's inner loop on byte `a`. -/
def btbInner (a : Nat) (b : Array Nat × Bits) (j : Nat) : Array Nat × Bits :=
  (b.fst.set! a (b.fst[a]! / 2), Array.set! b.snd (8 * a + j) (b.fst[a]! % 2 == 1))

theorem btbInner_eq (a : Nat) (b : Array Nat × Bits) (j : Nat) :
    btbInner a b j = (b.fst.set! a (b.fst[a]! / 2), Array.set! b.snd (8 * a + j) (b.fst[a]! % 2 == 1)) :=
  rfl

/-- FIPS 204 Algorithm 13: bit `k` of BytesToBits(z) is bit `k` of the integer `z` encodes. -/
theorem bytesToBits_get (z : List UInt8) :
    (BytesToBits z).size = 8 * z.length ∧
      ∀ k < 8 * z.length, (BytesToBits z)[k]! = (leNat z).testBit k := by
  simp only [BytesToBits, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Nat.sub_zero, Nat.div_one,
    Nat.add_sub_cancel, Id.run_pure]
  simp only [← btbInner_eq, Prod.mk.eta]
  -- The inner loop on byte `i`: `m` bits written and the byte shifted right by `m`.
  have inner : ∀ (i : Nat) (hi : i < z.length) (m : Nat) (hm : m ≤ 8) (st : Array Nat × Bits),
      st.1.size = z.length → st.2.size = 8 * z.length → st.1[i]! = z[i]!.toNat →
      let r := (List.range' 0 m).foldl (btbInner i) st
      r.1.size = z.length ∧ r.2.size = 8 * z.length ∧ r.1[i]! = z[i]!.toNat / 2^m ∧
        (∀ i', i' ≠ i → i' < z.length → r.1[i']! = st.1[i']!) ∧
        (∀ j < m, r.2[8 * i + j]! = (z[i]!.toNat).testBit j) ∧
        (∀ k, k < 8 * z.length → (k < 8 * i ∨ 8 * i + m ≤ k) → r.2[k]! = st.2[k]!) := by
    intro i hi m
    induction m with
    | zero => intro _ st h1 h2 h3; simp [h1, h2, h3]
    | succ m ih =>
      intro hm st h1 h2 h3
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih (by omega) st h1 h2 h3
      simp only [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.zero_add, Nat.one_mul, btbInner]
      generalize (List.range' 0 m).foldl _ st = r at r1 r2 r3 r4 r5 r6
      refine ⟨by simp only [Array.size_set!, r1], by simp only [Array.size_set!, r2], ?_, ?_, ?_,
        ?_⟩
      · rw [arr_set!_get _ _ _ _ (by omega), ite_eq_left rfl, r3, Nat.pow_succ, Nat.div_div_eq_div_mul]
      · intro i' hne hi'
        rw [arr_set!_get _ _ _ _ (by omega), ite_eq_right (Ne.symm hne), r4 i' hne hi']
      · intro j hj
        rw [arr_set!_get _ _ _ _ (by omega)]
        by_cases hjm : j = m
        · subst hjm
          rw [ite_eq_left rfl, r3, Nat.testBit_eq_decide_div_mod_eq]
          exact beq_nat_decide _ _
        · rw [ite_eq_right (by omega), r5 j (by omega)]
      · intro k hk hk'
        rw [arr_set!_get _ _ _ _ (by omega), ite_eq_right (by omega), r6 k hk (by omega)]
  have outer : ∀ n ≤ z.length,
      let r := (List.range' 0 n).foldl (fun b a => (List.range' 0 8).foldl (btbInner a) b)
        ((z.map UInt8.toNat).toArray, Array.replicate (8 * z.length) false)
      r.1.size = z.length ∧ r.2.size = 8 * z.length ∧
        (∀ i, n ≤ i → i < z.length → r.1[i]! = z[i]!.toNat) ∧
        (∀ k < 8 * n, r.2[k]! = (z[k / 8]!.toNat).testBit (k % 8)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simp, by simp, fun i _ hi => ?_, fun k hk => by omega⟩
      simp [hi]
    | succ n ih =>
      intro hn
      obtain ⟨r1, r2, r3, r4⟩ := ih (by omega)
      rw [show List.range' 0 (n + 1) = List.range' 0 n ++ [n] by
          rw [List.range'_concat]; simp, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range' 0 n).foldl _ _ = r at r1 r2 r3 r4
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := inner n (by omega) 8 (le_refl _) r r1 r2
        (r3 n (le_refl _) (by omega))
      refine ⟨s1, s2, fun i hi hi' => ?_, fun k hk => ?_⟩
      · rw [s4 i (by omega) hi', r3 i (by omega) hi']
      · by_cases hk' : k < 8 * n
        · rw [s6 k (by omega) (Or.inl hk'), r4 k hk']
        · have := s5 (k - 8 * n) (by omega)
          rw [show 8 * n + (k - 8 * n) = k by omega] at this
          rw [this, show k / 8 = n by omega, show k % 8 = k - 8 * n by omega]
  obtain ⟨o1, o2, _, o4⟩ := outer z.length (le_refl _)
  refine ⟨o2, fun k hk => ?_⟩
  rw [o4 k hk, ← testBit_leNat z (k / 8) (k % 8) (by omega) (by omega),
    show 8 * (k / 8) + k % 8 = k by omega]

theorem extract_bits (v : Bytes) (c i : Nat) (hv : v.length = 32 * c) (hi : i < 256) :
    bitsNat ((BytesToBits v).extract (i * c) (i * c + c)) 0 c = leNat v / 2^(i * c) % 2^c := by
  obtain ⟨hs, hb⟩ := bytesToBits_get v
  apply bitsNat_of_testBit
  intro t ht
  have hlt : i * c + t < 8 * v.length := by
    have := Nat.mul_le_mul_right c (show i ≤ 255 by omega); rw [hv]; omega
  rw [← hb (i * c + t) hlt]
  have hlt' : t < ((BytesToBits v).extract (i * c) (i * c + c)).size := by
    simp only [Array.size_extract, hs]; omega
  rw [Nat.zero_add, getElem!_pos ((BytesToBits v).extract (i * c) (i * c + c)) t hlt',
    getElem!_pos (BytesToBits v) (i * c + t) (by omega), Array.getElem_extract]

/-- FIPS 204 Algorithm 18: coefficient `i` of SimpleBitUnpack(v, b) is bits `c·i` to
`c·i + c - 1` of the integer `v` encodes, `c = bitlen b`. -/
theorem simpleBitUnpack_get (v : Bytes) (b : Nat) (hv : v.length = 32 * bitlen b) (i : Nat)
    (hi : i < 256) :
    (SimpleBitUnpack v b)[i]! = ((leNat v / 2^(i * bitlen b) % 2^(bitlen b) : Nat) : Int) := by
  rw [getElem!_pos (SimpleBitUnpack v b) i hi]
  simp only [SimpleBitUnpack, Vector.getElem_ofFn, bitsToInteger_eq]
  rw [extract_bits v _ i hv hi]

/-- FIPS 204 Algorithm 19: coefficient `i` of BitUnpack(v, a, b) is `b` minus bits `c·i` to
`c·i + c - 1` of the integer `v` encodes, `c = bitlen(a + b)`. -/
theorem bitUnpack_get (v : Bytes) (a b : Nat) (hv : v.length = 32 * bitlen (a + b)) (i : Nat)
    (hi : i < 256) :
    (BitUnpack v a b)[i]! =
      (b : Int) - ((leNat v / 2^(i * bitlen (a + b)) % 2^(bitlen (a + b)) : Nat) : Int) := by
  rw [getElem!_pos (BitUnpack v a b) i hi]
  simp only [BitUnpack, Vector.getElem_ofFn, bitsToInteger_eq]
  rw [extract_bits v _ i hv hi]

theorem leNat_append (l1 l2 : List UInt8) :
    leNat (l1 ++ l2) = leNat l1 + 2^(8 * l1.length) * leNat l2 := by
  induction l1 with
  | nil => simp [leNat]
  | cons b r ih =>
    simp only [List.cons_append, leNat, ih, List.length_cons]
    rw [show 8 * (r.length + 1) = 8 + 8 * r.length by ring, Nat.pow_add]
    ring

theorem leNat_lt (l : List UInt8) : leNat l < 2^(8 * l.length) := by
  induction l with
  | nil => simp [leNat]
  | cons b r ih =>
    simp only [leNat, List.length_cons]
    have hb := b.toNat_lt
    rw [show 8 * (r.length + 1) = 8 + 8 * r.length by ring, Nat.pow_add]
    have := Nat.mul_le_mul_left 256 (show leNat r + 1 ≤ 2^(8 * r.length) by omega)
    rw [Nat.mul_add] at this
    have h8 : (2:Nat)^8 = 256 := rfl
    rw [h8] at hb ⊢
    omega

theorem leNat_take_succ (l : List UInt8) (n : Nat) (h : n < l.length) :
    leNat (l.take (n + 1)) = leNat (l.take n) + 2^(8 * n) * l[n]!.toNat := by
  rw [List.take_add_one, leNat_append, List.length_take, Nat.min_eq_left (by omega)]
  simp [h, leNat]

theorem leNat_split (l : List UInt8) (n : Nat) (h : n ≤ l.length) :
    leNat l = leNat (l.take n) + 2^(8 * n) * leNat (l.drop n) := by
  conv_lhs => rw [← List.take_append_drop n l]
  rw [leNat_append, List.length_take, Nat.min_eq_left h]
