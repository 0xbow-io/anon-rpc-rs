import AesGcm.Proofs.Clmul

/-!
# The carry-less product on numbers, for GHASH's soft and PMULL backends

The arithmetic behind `src/ghash/soft.rs` and `src/ghash/pmull.rs`, on natural numbers, for
SP 800-38D section 6.3's multiplication before its reduction:

- bit `q` of `clmul n a b` is the parity of `cc n a b q`, the number of terms in column `q`
  (`testBit_clmul`);
- the integer product is the sum of the column counts times powers of two (`mul_eq_sum_cc`).
  When the factors keep only every fourth bit, only every fourth column has terms, and a column
  below bit 60 holds at most 15 (`cc_masked_le`), so no column carries into the next one with
  terms below bit 64, and the integer product's bit `q < 64` is column `q`'s parity
  (`testBit_mul_masked`). Columns 60 to 63 can hold 16 terms (`x = y = M0` at column 60), but
  their carries land at bit 64 or above, which the wrapping multiplication drops. `bmul64_nat`
  assembles `bmul64` from the four masked products of each residue;
- reversing both 64-bit factors reverses the 127-bit product (`cc_rev`, `clmul64_nat`);
- the product is linear in each factor under exclusive-or, which gives Karatsuba's three
  products (`karatsuba`).
-/

namespace AesGcm.ClmulSoft

open AesGcm.Clmul

/-- The number of terms in column `q` of the product of the low `n` bits of `a` with `b`. -/
def cc (n a b q : Nat) : Nat :=
  ∑ i ∈ Finset.range n, (a.testBit i && decide (i ≤ q) && b.testBit (q - i)).toNat

theorem clmul_zero (a b : Nat) : clmul 0 a b = 0 := rfl

theorem clmul_succ (n a b : Nat) :
    clmul (n + 1) a b = if a.testBit n then clmul n a b ^^^ (b <<< n) else clmul n a b := by
  unfold clmul
  rw [List.range_succ, List.foldl_append]
  rfl

/-- Bit `q` of the carry-less product is the parity of column `q`'s term count. -/
theorem testBit_clmul (n a b q : Nat) :
    (clmul n a b).testBit q = decide (cc n a b q % 2 = 1) := by
  induction n with
  | zero => simp [clmul_zero, cc]
  | succ n ih =>
    rw [clmul_succ, cc, Finset.sum_range_succ, ← cc]
    rcases Nat.mod_two_eq_zero_or_one (cc n a b q) with h | h <;>
    cases ha : a.testBit n <;> cases hb : b.testBit (q - n) <;>
      cases hq : decide (n ≤ q) <;>
      simp_all [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.add_mod]

/-- A number below `2^n` is the sum of the powers of two at its set bits. -/
theorem sum_bits (n u : Nat) (hu : u < 2 ^ n) :
    ∑ i ∈ Finset.range n, (u.testBit i).toNat * 2 ^ i = u := by
  induction n generalizing u with
  | zero => simp at hu; simp [hu]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range n, (u.testBit i).toNat * 2 ^ i = u % 2 ^ n := by
      rw [← ih (u % 2 ^ n) (Nat.mod_lt _ (by positivity))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp [Nat.testBit_mod_two_pow, hi]
    rw [h1]
    have h2 : u / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hu; linarith)
    have h3 : (u.testBit n).toNat = u / 2 ^ n := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ h2) with h | h <;> simp [h]
    rw [h3]
    have := Nat.mod_add_div u (2 ^ n)
    linarith [mul_comm (2 ^ n) (u / 2 ^ n)]

/-- The integer product as the sum of its columns' term counts, before carries. -/
theorem mul_eq_sum_cc (n u v : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    u * v = ∑ q ∈ Finset.range (2 * n), cc n u v q * 2 ^ q := by
  have eu := sum_bits n u hu
  have ev := sum_bits n v hv
  calc u * v = (∑ i ∈ Finset.range n, (u.testBit i).toNat * 2 ^ i) *
        (∑ k ∈ Finset.range n, (v.testBit k).toNat * 2 ^ k) := by rw [eu, ev]
    _ = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (u.testBit i).toNat * 2 ^ i * ((v.testBit k).toNat * 2 ^ k) := Finset.sum_mul_sum ..
    _ = ∑ i ∈ Finset.range n, ∑ q ∈ Finset.range (2 * n),
          (u.testBit i && decide (i ≤ q) && v.testBit (q - i)).toNat * 2 ^ q := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [show 2 * n = i + (n + (n - i)) by omega, Finset.sum_range_add, Finset.sum_range_add]
        have z1 : ∑ q ∈ Finset.range i,
            (u.testBit i && decide (i ≤ q) && v.testBit (q - i)).toNat * 2 ^ q = 0 := by
          apply Finset.sum_eq_zero
          intro q hq
          rw [Finset.mem_range] at hq
          simp [show ¬ i ≤ q by omega]
        have z2 : ∑ k ∈ Finset.range (n - i),
            (u.testBit i && decide (i ≤ i + (n + k)) &&
              v.testBit (i + (n + k) - i)).toNat * 2 ^ (i + (n + k)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have : v.testBit (n + k) = false := Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [this]
        rw [z1, z2, zero_add, add_zero]
        apply Finset.sum_congr rfl
        intro k _
        rw [Nat.add_sub_cancel_left]
        cases u.testBit i <;> cases v.testBit k <;> simp [pow_add]
    _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        rw [cc, Finset.sum_mul]

/-- Bit `p` of a sum of digits times powers of two is the parity of digit `p` when the digits
below `p` sum to less than `2^p`: nothing carries into bit `p`. -/
theorem testBit_sum_digits (N p : Nat) (c : Nat → Nat) (hp : p < N)
    (hlow : ∑ q ∈ Finset.range p, c q * 2 ^ q < 2 ^ p) :
    (∑ q ∈ Finset.range N, c q * 2 ^ q).testBit p = decide (c p % 2 = 1) := by
  rw [show N = p + (1 + (N - p - 1)) by omega, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_one]
  have hR : ∑ k ∈ Finset.range (N - p - 1), c (p + (1 + k)) * 2 ^ (p + (1 + k)) =
      2 ^ p * (2 * ∑ k ∈ Finset.range (N - p - 1), c (p + (1 + k)) * 2 ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add, pow_add]
    ring
  rw [hR, Nat.testBit_eq_decide_div_mod_eq]
  generalize ∑ k ∈ Finset.range (N - p - 1), c (p + (1 + k)) * 2 ^ k = R
  generalize ∑ q ∈ Finset.range p, c q * 2 ^ q = L at hlow
  simp only [add_zero]
  rw [show L + (c p * 2 ^ p + 2 ^ p * (2 * R)) = L + 2 ^ p * (c p + 2 * R) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow]
  simp only [zero_add, decide_eq_decide]
  omega

/-- Digits that vanish off one residue mod 4 and are at most 15 on it sum, below a position of
that residue, to less than the position's power: `15 · (1 + 16 + ... + 16^(m-1)) < 16^m`. -/
theorem low_bound (c : Nat → Nat) (s : Nat) (hz : ∀ q, q % 4 ≠ s → c q = 0) :
    ∀ p, p % 4 = s → (∀ q < p, q % 4 = s → c q ≤ 15) →
      ∑ q ∈ Finset.range p, c q * 2 ^ q < 2 ^ p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp hc
  by_cases h4 : p < 4
  · rw [Finset.sum_eq_zero]
    · positivity
    intro q hq
    rw [Finset.mem_range] at hq
    rw [hz q (by omega)]
    simp
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 4 := ⟨p - 4, by omega⟩
    have ih' := ih p' (by omega) (by omega) (fun q hq hs => hc q (by omega) hs)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hz (p' + 1) (by omega), hz (p' + 2) (by omega),
      hz (p' + 3) (by omega)]
    have h15 := Nat.mul_le_mul_right (2 ^ p') (hc p' (by omega) (by omega))
    rw [show 2 ^ (p' + 4) = 2 ^ p' * 16 by rw [pow_add]; norm_num]
    simp only [zero_mul, add_zero]
    linarith

/-- The masks `M0` to `M3` of `soft.rs`: the bits at positions `≡ a (mod 4)`. -/
def mask : Nat → Nat
  | 0 => 0x1111111111111111
  | 1 => 0x2222222222222222
  | 2 => 0x4444444444444444
  | _ => 0x8888888888888888

theorem mask_lt (a : Nat) : mask a < 2 ^ 64 := by
  unfold mask; split <;> norm_num

theorem mask_testBit (a i : Nat) (ha : a < 4) :
    (mask a).testBit i = decide (i < 64 ∧ i % 4 = a) := by
  by_cases hi : i < 64
  · have key : ∀ a < 4, ∀ i < 64, (mask a).testBit i = decide (i % 4 = a) := by decide
    simp [key a ha i hi, hi]
  · rw [Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (mask_lt a) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem and_mask_lt (x a : Nat) : x &&& mask a < 2 ^ 64 := Nat.and_lt_two_pow x (mask_lt a)

theorem testBit_and_mask (x a i : Nat) (ha : a < 4) :
    (x &&& mask a).testBit i = (x.testBit i && decide (i < 64 ∧ i % 4 = a)) := by
  rw [Nat.testBit_and, mask_testBit a i ha]

/-- The bits of `x` at positions `≡ a` times those of `y` at positions `≡ b (mod 4)` have terms
only in the columns `≡ a + b`. -/
theorem cc_masked_off (x y a b q : Nat) (ha : a < 4) (hb : b < 4) (hq : q % 4 ≠ (a + b) % 4) :
    cc 64 (x &&& mask a) (y &&& mask b) q = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  cases h : ((x &&& mask a).testBit i && decide (i ≤ q) && (y &&& mask b).testBit (q - i))
  · rfl
  · exfalso
    simp only [testBit_and_mask _ _ _ ha, testBit_and_mask _ _ _ hb, Bool.and_eq_true,
      decide_eq_true_eq] at h
    omega

/-- Below bit 60 a column of a masked product has at most 15 terms, one per position `≡ a`. -/
theorem cc_masked_le (x y a b q : Nat) (ha : a < 4) (hq : q ≤ 59) :
    cc 64 (x &&& mask a) (y &&& mask b) q ≤ 15 := by
  calc cc 64 (x &&& mask a) (y &&& mask b) q
      ≤ ∑ i ∈ Finset.range 64, (decide (i % 4 = a ∧ i ≤ 59)).toNat := by
        apply Finset.sum_le_sum
        intro i _
        cases h : ((x &&& mask a).testBit i && decide (i ≤ q) && (y &&& mask b).testBit (q - i))
        · simp
        · simp only [testBit_and_mask _ _ _ ha, Bool.and_eq_true, decide_eq_true_eq] at h
          simp [show i % 4 = a by omega, show i ≤ 59 by omega]
    _ ≤ 15 := by interval_cases a <;> decide

/-- The masked integer product's bit `q < 64`, in a column `≡ a + b (mod 4)`, is the parity of
the column's term count: soft.rs's base-16 digit argument. -/
theorem testBit_mul_masked (x y a b q : Nat) (ha : a < 4) (hb : b < 4) (hq : q < 64)
    (hs : q % 4 = (a + b) % 4) :
    ((x &&& mask a) * (y &&& mask b)).testBit q =
      decide (cc 64 (x &&& mask a) (y &&& mask b) q % 2 = 1) := by
  rw [mul_eq_sum_cc 64 _ _ (and_mask_lt x a) (and_mask_lt y b)]
  apply testBit_sum_digits _ _ _ (by omega)
  apply low_bound _ ((a + b) % 4) (fun q' h => cc_masked_off x y a b q' ha hb h) q hs
  intro q' hq' _
  exact cc_masked_le x y a b q' ha (by omega)

/-- Column `q < 64` of `x · y` splits into the columns of the four masked products whose
residues add up to `q`'s. -/
theorem cc_split (x y q : Nat) (hq : q < 64) :
    cc 64 x y q =
      ∑ a ∈ Finset.range 4, cc 64 (x &&& mask a) (y &&& mask ((q % 4 + 4 - a) % 4)) q := by
  unfold cc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have key : ∀ a ∈ Finset.range 4,
      ((x &&& mask a).testBit i && decide (i ≤ q) &&
        (y &&& mask ((q % 4 + 4 - a) % 4)).testBit (q - i)).toNat =
      if a = i % 4 then (x.testBit i && decide (i ≤ q) && y.testBit (q - i)).toNat else 0 := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [testBit_and_mask _ _ _ ha, testBit_and_mask _ _ _ (by omega)]
    by_cases hiq : i ≤ q
    · by_cases hai : a = i % 4
      · subst hai
        have : (q - i) % 4 = (q % 4 + 4 - i % 4) % 4 := by omega
        simp [hi, hiq, this, show q - i < 64 by omega]
      · have : i % 4 ≠ a := fun h => hai h.symm
        simp [hai, this]
    · simp [hiq]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  simp [Nat.mod_lt]

/-- One of `bmul64`'s sixteen wrapped products: the bits of `x` at positions `≡ a` times those of
`y` at positions `≡ j - a (mod 4)`. -/
def mprod (x y a j : Nat) : Nat := (x &&& mask a) * (y &&& mask ((j + 4 - a) % 4)) % 2 ^ 64

theorem testBit_prod (x y a q : Nat) (ha : a < 4) (hq : q < 64) :
    (mprod x y a (q % 4)).testBit q =
      decide (cc 64 (x &&& mask a) (y &&& mask ((q % 4 + 4 - a) % 4)) q % 2 = 1) := by
  rw [mprod, Nat.testBit_mod_two_pow, testBit_mul_masked _ _ _ _ _ ha (by omega) hq (by omega)]
  simp [hq]

theorem xor4_parity (c0 c1 c2 c3 : Nat) :
    (decide (c0 % 2 = 1) ^^ decide (c1 % 2 = 1) ^^ decide (c2 % 2 = 1) ^^ decide (c3 % 2 = 1)) =
      decide ((c0 + c1 + c2 + c3) % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one c0 with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one c1 with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one c2 with h2 | h2 <;>
  rcases Nat.mod_two_eq_zero_or_one c3 with h3 | h3 <;>
  by_cases e : (c0 + c1 + c2 + c3) % 2 = 1 <;> simp [h0, h1, h2, h3, e] <;> omega

/-- `bmul64`'s `z_j`: the exclusive-or of the four products whose residues add up to `j`. -/
def zcol (x y j : Nat) : Nat :=
  mprod x y 0 j ^^^ mprod x y 1 j ^^^ mprod x y 2 j ^^^ mprod x y 3 j

theorem testBit_zcol (x y q : Nat) (hq : q < 64) :
    (zcol x y (q % 4)).testBit q = (clmul 64 x y).testBit q := by
  rw [zcol, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
    testBit_prod _ _ _ _ (by norm_num) hq, testBit_prod _ _ _ _ (by norm_num) hq,
    testBit_prod _ _ _ _ (by norm_num) hq, testBit_prod _ _ _ _ (by norm_num) hq,
    xor4_parity, testBit_clmul, cc_split x y q hq]
  simp [Finset.sum_range_succ]

/-- `bmul64` on numbers: each `z_j` masked to the positions `≡ j (mod 4)` gives the low 64 bits of
the carry-less product. -/
theorem bmul64_nat (x y : Nat) :
    (zcol x y 0 &&& mask 0 ||| zcol x y 1 &&& mask 1 ||| zcol x y 2 &&& mask 2 |||
      zcol x y 3 &&& mask 3) = clmul 64 x y % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [Nat.testBit_or, Nat.testBit_and, mask_testBit _ _ (by norm_num : (0:ℕ) < 4),
    mask_testBit _ _ (by norm_num : (1:ℕ) < 4), mask_testBit _ _ (by norm_num : (2:ℕ) < 4),
    mask_testBit _ _ (by norm_num : (3:ℕ) < 4), Nat.testBit_mod_two_pow]
  by_cases hq : q < 64
  · have := testBit_zcol x y q hq
    rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3) with h | h | h | h <;>
    · rw [h] at this
      simp [h, hq, this]
  · simp [hq]

/-! ## The full 127-bit product from bit reversals -/

/-- The product of the low `n` bits of `a` with `b < 2^m` has degree below `n + m - 1`. -/
theorem clmul_lt (n m a b : Nat) (hn : 0 < n) (hb : b < 2 ^ m) :
    clmul n a b < 2 ^ (n + m - 1) := by
  apply Nat.lt_pow_two_of_testBit
  intro q hq
  rw [testBit_clmul, cc, Finset.sum_eq_zero]
  · simp
  intro i hi
  rw [Finset.mem_range] at hi
  have : b.testBit (q - i) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
  simp [this]

/-- Reversing both 64-bit factors reverses the 127-bit product: column `p` of the reversed
factors' product is column `126 - p` of the product. -/
theorem cc_rev (x y x' y' p : Nat) (hy : y < 2 ^ 64)
    (hx' : ∀ i, x'.testBit i = (decide (i < 64) && x.testBit (63 - i)))
    (hy' : ∀ i, y'.testBit i = (decide (i < 64) && y.testBit (63 - i))) (hp : p < 64) :
    cc 64 x' y' p = cc 64 x y (126 - p) := by
  unfold cc
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hx', hy']
  by_cases h : 63 - j ≤ p
  · have e2 : 63 - (p - (63 - j)) = 126 - p - j := by omega
    have e3 : 63 - (63 - j) = j := by omega
    simp [e2, e3, h, show 63 - j < 64 by omega, show p - (63 - j) < 64 by omega,
      show j ≤ 126 - p by omega]
  · have : y.testBit (126 - p - j) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h, this]

/-- `clmul64` on numbers: the low half from `bmul64` of the factors, the high half as the low
half of the reversed factors' product, reversed and shifted right by one. -/
theorem clmul64_nat (x y x' y' zr : Nat) (hy : y < 2 ^ 64)
    (hx' : ∀ i, x'.testBit i = (decide (i < 64) && x.testBit (63 - i)))
    (hy' : ∀ i, y'.testBit i = (decide (i < 64) && y.testBit (63 - i)))
    (hzr : ∀ t, zr.testBit t = (decide (t < 64) && (clmul 64 x' y' % 2 ^ 64).testBit (63 - t))) :
    (zr >>> 1) <<< 64 ||| clmul 64 x y % 2 ^ 64 = clmul 64 x y := by
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hzr,
    Nat.testBit_mod_two_pow]
  by_cases hq : q < 64
  · simp [hq]
  · by_cases hq' : q < 127
    · have e : 63 - (1 + (q - 64)) = 126 - q := by omega
      rw [e, testBit_clmul, testBit_clmul, cc_rev x y x' y' _ hy hx' hy' (by omega),
        show 126 - (126 - q) = q by omega]
      simp [hq, show q ≥ 64 by omega, show 1 + (q - 64) < 64 by omega, show 126 - q < 64 by omega]
    · have : (clmul 64 x y).testBit q = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (clmul_lt 64 64 x y (by norm_num) hy)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this, hq, show ¬ 1 + (q - 64) < 64 by omega]

/-! ## Karatsuba -/

theorem xor_left_comm' (x y z : Nat) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← Nat.xor_assoc, Nat.xor_comm x y, Nat.xor_assoc]

theorem xor_cancel_left' (x y : Nat) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem clmul_xor_right (n a b b' : Nat) :
    clmul n a (b ^^^ b') = clmul n a b ^^^ clmul n a b' := by
  induction n with
  | zero => simp [clmul_zero]
  | succ n ih =>
    rw [clmul_succ, clmul_succ, clmul_succ, ih]
    split
    · rw [Nat.shiftLeft_xor_distrib]
      simp only [Nat.xor_assoc, Nat.xor_comm, xor_left_comm']
    · rfl

theorem clmul_xor_left (n a a' b : Nat) :
    clmul n (a ^^^ a') b = clmul n a b ^^^ clmul n a' b := by
  induction n with
  | zero => simp [clmul_zero]
  | succ n ih =>
    rw [clmul_succ, clmul_succ, clmul_succ, ih, Nat.testBit_xor]
    cases a.testBit n <;> cases a'.testBit n <;>
      simp [Nat.xor_assoc, Nat.xor_comm, xor_left_comm', xor_cancel_left']

theorem clmul_shiftLeft_right (n a b s : Nat) : clmul n a (b <<< s) = clmul n a b <<< s := by
  induction n with
  | zero => simp [clmul_zero]
  | succ n ih =>
    rw [clmul_succ, clmul_succ, ih]
    split
    · rw [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, ← Nat.shiftLeft_add,
        Nat.add_comm s n]
    · rfl

theorem clmul_add (m n a b : Nat) :
    clmul (m + n) a b = clmul m a b ^^^ (clmul n (a >>> m) b <<< m) := by
  induction n with
  | zero => simp [clmul_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, clmul_succ, clmul_succ, ih, Nat.testBit_shiftRight]
    split
    · rw [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.add_comm n m, Nat.xor_assoc]
    · rfl

theorem clmul_congr_left (n a a' b : Nat) (h : ∀ i < n, a.testBit i = a'.testBit i) :
    clmul n a b = clmul n a' b := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_clmul, testBit_clmul, cc, cc, Finset.sum_congr rfl]
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem halves_eq (h : Nat) : h = h % 2 ^ 64 ^^^ (h >>> 64) <<< 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases hi : i < 64
  · simp [hi, show ¬ i ≥ 64 by omega]
  · simp [hi, show i ≥ 64 by omega, show 64 + (i - 64) = i by omega]

/-- The 256-bit product of 128-bit numbers from the four products of their 64-bit halves. -/
theorem clmul128_halves (x h : Nat) :
    clmul 128 x h = clmul 64 (x % 2 ^ 64) (h % 2 ^ 64) ^^^
      ((clmul 64 (x >>> 64) (h % 2 ^ 64) ^^^ clmul 64 (x % 2 ^ 64) (h >>> 64)) <<< 64) ^^^
      (clmul 64 (x >>> 64) (h >>> 64) <<< 128) := by
  have ex : clmul 64 x = clmul 64 (x % 2 ^ 64) := by
    funext b
    exact clmul_congr_left _ _ _ _ (fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [hi])
  rw [show (128 : Nat) = 64 + 64 from rfl, clmul_add, ex]
  conv_lhs => rw [halves_eq h]
  rw [clmul_xor_right, clmul_xor_right, clmul_shiftLeft_right, clmul_shiftLeft_right,
    Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.shiftLeft_xor_distrib]
  simp only [Nat.xor_assoc, Nat.xor_comm]

/-- Karatsuba on numbers, as `soft::clmul` and `pmull::clmul_pmull` compute it from the three
64-bit products `hi`, `lo` and `mm`: the high and low 128-bit halves of the 256-bit product. No
bound on `x` or `h` is needed, since `clmul 128` reads only `x`'s low 128 bits and `hi` takes
all of `h >>> 64`. -/
theorem karatsuba (x h : Nat) :
    let hi := clmul 64 (x >>> 64) (h >>> 64)
    let lo := clmul 64 (x % 2 ^ 64) (h % 2 ^ 64)
    let mm := clmul 64 ((x >>> 64) ^^^ x % 2 ^ 64) ((h >>> 64) ^^^ h % 2 ^ 64)
    let mid := mm ^^^ hi ^^^ lo
    (hi ^^^ mid >>> 64) = clmul 128 x h >>> 128 ∧
      (lo ^^^ (mid <<< 64) % 2 ^ 128) = clmul 128 x h % 2 ^ 128 := by
  intro hi lo mm mid
  have hmid : mid = clmul 64 (x >>> 64) (h % 2 ^ 64) ^^^ clmul 64 (x % 2 ^ 64) (h >>> 64) := by
    simp only [mid, mm, hi, lo, clmul_xor_left, clmul_xor_right]
    simp only [Nat.xor_assoc, Nat.xor_comm, xor_left_comm', xor_cancel_left', Nat.xor_self,
      Nat.zero_xor]
  have hlo : lo < 2 ^ 128 := lt_of_lt_of_le (clmul_lt 64 64 _ _ (by norm_num)
    (Nat.mod_lt _ (by norm_num))) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have ehi : clmul 64 (x >>> 64) (h >>> 64) = hi := rfl
  have elo : clmul 64 (x % 2 ^ 64) (h % 2 ^ 64) = lo := rfl
  rw [clmul128_halves, ehi, elo, ← hmid]
  clear_value hi lo mm mid
  constructor
  · have a1 : lo >>> 128 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlo
    have a2 : mid <<< 64 >>> 128 = mid >>> 64 := by
      rw [show (128 : Nat) = 64 + 64 from rfl, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]
    rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_xor_distrib, a1, a2,
      Nat.shiftLeft_shiftRight, Nat.zero_xor, Nat.xor_comm]
  · rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hlo, Nat.shiftLeft_eq hi,
      Nat.mul_mod_left, Nat.xor_zero]

/-- The 256-bit product of 128-bit operands has degree at most 254, so its high half is below
`2^127`. -/
theorem clmul128_lt (x h : Nat) (hh : h < 2 ^ 128) : clmul 128 x h < 2 ^ 255 :=
  clmul_lt 128 128 x h (by norm_num) hh

end AesGcm.ClmulSoft
