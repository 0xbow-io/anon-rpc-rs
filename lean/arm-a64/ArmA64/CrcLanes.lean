import ArmA64.ChecksumIntrinsics

/-!
# The CRC-32 instructions bit by bit

`CRC32B` and `CRC32X` (the intrinsics `__crc32b` and `__crc32d`) run RFC 1952's reflected CRC-32
register, polynomial `0xEDB88320`, over 8 and 64 data bits. Each theorem here says what one
instruction model computes as that many single-bit steps of the register (`crcStep`), the form the
kernel proof in inflate builds on.
-/

namespace ArmA64

/-- One bit through RFC 1952's reflected register. -/
def crcStep (r : BitVec 32) : BitVec 32 := (r >>> 1) ^^^ (if r.getLsbD 0 then 0xEDB88320#32 else 0)

/-- `k` bits through the register, a set bit entering at its top after step `j` when
`bits j`. -/
def crcFeed (bits : Nat → Bool) : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | k + 1, c => crcStep (crcFeed bits k c) ^^^ (if bits k then BitVec.twoPow 32 31 else 0)

theorem crcFeed_congr (b1 b2 : Nat → Bool) (n : Nat) (c : BitVec 32)
    (h : ∀ k, k < n → b1 k = b2 k) : crcFeed b1 n c = crcFeed b2 n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [crcFeed, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem forLoop_succ {α : Type} (n : Nat) (body : Nat → α → α) (init : α) :
    forLoop (n + 1) body init = body n (forLoop n body init) := by
  simp [forLoop, List.range_succ, List.foldl_append]

theorem getLsbD_setSlice {N : Nat} (x : BitVec N) (lo w : Nat) (v : BitVec w) (p : Nat) :
    (setSlice x lo w v).getLsbD p =
      if lo ≤ p ∧ p < lo + w ∧ p < N then v.getLsbD (p - lo) else x.getLsbD p := by
  unfold setSlice
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hN : p < N
  · by_cases h1 : lo ≤ p
    · by_cases h2 : p < lo + w
      · have : p - lo < w := by omega
        simp [hN, h1, h2, this, show ¬ p < lo by omega, show p - lo < N by omega]
      · have : ¬ p - lo < w := by omega
        simp [hN, h2, this, show ¬ p < lo by omega, BitVec.getLsbD_of_ge v (p - lo) (by omega)]
    · simp [hN, h1, show p < lo by omega]
  · simp [hN, BitVec.getLsbD_of_ge x p (by omega)]

theorem getLsbD_setElem1 {N : Nat} (x : BitVec N) (e : Nat) (v : BitVec 1) (p : Nat) :
    (setElem x e 1 v).getLsbD p = if p = e ∧ p < N then v.getLsbD 0 else x.getLsbD p := by
  unfold setElem
  rw [getLsbD_setSlice]
  by_cases h : p = e
  · subst h; simp
  · have : ¬ (e * 1 ≤ p ∧ p < e * 1 + 1 ∧ p < N) := by omega
    have h2 : ¬ (p = e ∧ p < N) := fun h' => h h'.1
    simp only [this, h2, ↓reduceIte]

theorem getLsbD_elem1 {N : Nat} (x : BitVec N) (i : Nat) :
    (elem x i 1).getLsbD 0 = x.getLsbD i := by
  simp [elem]

theorem getLsbD_BitReverse {N : Nat} (x : BitVec N) (j : Nat) :
    (BitReverse x).getLsbD j = (decide (j < N) && x.getLsbD (N - 1 - j)) := by
  have key : ∀ m, m ≤ N → ∀ j,
      (forLoop m (fun i result => setElem result ((N - i) - 1) 1 (elem x i 1))
        (Zeros N)).getLsbD j = (decide (N - m ≤ j ∧ j < N) && x.getLsbD (N - 1 - j)) := by
    intro m
    induction m with
    | zero => intro _ j; simp [forLoop, Zeros, show ¬ (N ≤ j ∧ j < N) by omega]
    | succ m ih =>
      intro hm j
      rw [forLoop_succ, getLsbD_setElem1, getLsbD_elem1, ih (by omega)]
      by_cases h : j = N - m - 1
      · subst h
        have e : N - 1 - (N - m - 1) = m := by omega
        simp [e, show N - m - 1 < N by omega, show N - (m + 1) ≤ N - m - 1 by omega]
      · have : ¬ (j = N - m - 1 ∧ j < N) := by omega
        simp only [this, ↓reduceIte]
        by_cases h2 : N - m ≤ j ∧ j < N
        · simp [h2, show N - (m + 1) ≤ j by omega]
        · have : ¬ (N - (m + 1) ≤ j ∧ j < N) := by omega
          simp only [decide_eq_false h2, decide_eq_false this, Bool.false_and]
  unfold BitReverse
  rw [key N (Nat.le_refl N)]
  by_cases h : j < N <;> simp [h]

/-- The reversed polynomial's bits are the polynomial's, top down. -/
theorem rpoly_bits : ∀ j, j < 32 →
    (0xEDB88320#32).getLsbD j = (0x04C11DB7#32).getLsbD (31 - j) := by
  decide

/-- One step of the division: with bit `i` set, the polynomial is added below it. -/
theorem getLsbD_divStep {N : Nat} (data : BitVec N) (poly : BitVec 32) (i p : Nat)
    (hiN : i < N) :
    (setSlice data 0 i (data.extractLsb' 0 i ^^^ (poly ++ Zeros (i - 32)).setWidth i)).getLsbD p =
      (data.getLsbD p ^^ (decide (i - 32 ≤ p ∧ p < i) && poly.getLsbD (p - (i - 32)))) := by
  rw [getLsbD_setSlice]
  by_cases hp : p < i
  · have : 0 ≤ p ∧ p < 0 + i ∧ p < N := by omega
    simp only [this, and_self, ↓reduceIte, Nat.sub_zero, BitVec.getLsbD_xor,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, Zeros,
      BitVec.getLsbD_zero, Nat.zero_add, hp, decide_true, Bool.true_and]
    by_cases h2 : p < i - 32
    · simp [h2, show ¬ i - 32 ≤ p by omega]
    · simp [h2, show i - 32 ≤ p by omega]
  · simp [hp]

/-- The body of `Poly32Mod2`'s loop, pass `k`. -/
def divBody (N : Nat) (poly : BitVec 32) (k : Nat) (data : BitVec N) : BitVec N :=
  let i := (N - 1) - k
  if data.getLsbD i then
    setSlice data 0 i (data.extractLsb' 0 i ^^^ (poly ++ Zeros (i - 32)).setWidth i)
  else data

theorem Poly32Mod2_eq {N : Nat} (data : BitVec N) (poly : BitVec 32) :
    Poly32Mod2 data poly = slice (forLoop (N - 32) (divBody N poly) data) 31 0 := rfl

theorem getLsbD_divBody (N : Nat) (k : Nat) (data : BitVec N) (p : Nat) (hk : k < N) :
    (divBody N 0x04C11DB7#32 k data).getLsbD p =
      (data.getLsbD p ^^ (data.getLsbD (N - 1 - k) &&
        (decide (N - 1 - k - 32 ≤ p ∧ p < N - 1 - k) &&
          (0x04C11DB7#32).getLsbD (p - (N - 1 - k - 32))))) := by
  unfold divBody
  simp only
  split
  · next h => rw [getLsbD_divStep _ _ _ _ (by omega), h, Bool.true_and]
  · next h => simp only [Bool.not_eq_true] at h; simp [h]

/-- `Poly32Mod2` read reversed: bit `j` of the remainder from the top is bit `j` of the register
after `s` steps, from the top 32 bits reversed, the bits below entering in turn. -/
theorem Poly32Mod2_feed (s : Nat) (data_in : BitVec (32 + s)) (j : Nat) (hj : j < 32) :
    (Poly32Mod2 data_in 0x04C11DB7#32).getLsbD (31 - j) =
      (crcFeed (fun k => data_in.getLsbD (s - 1 - k)) s
        (BitReverse (data_in.extractLsb' s 32))).getLsbD j := by
  have inv : ∀ k, k ≤ s →
      (∀ p, p < s - k →
        (forLoop k (divBody (32 + s) 0x04C11DB7#32) data_in).getLsbD p = data_in.getLsbD p) ∧
      (∀ j, j < 32 →
        (forLoop k (divBody (32 + s) 0x04C11DB7#32) data_in).getLsbD (31 + s - k - j) =
          (crcFeed (fun k => data_in.getLsbD (s - 1 - k)) k
            (BitReverse (data_in.extractLsb' s 32))).getLsbD j) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun p _ => rfl, fun j hj => ?_⟩
      simp only [forLoop, List.range_zero, List.foldl_nil, crcFeed, getLsbD_BitReverse,
        BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
        show 32 - 1 - j < 32 by omega]
      congr 1
      omega
    | succ k ih =>
      intro hk
      obtain ⟨ha, hb⟩ := ih (by omega)
      rw [forLoop_succ]
      generalize forLoop k (divBody (32 + s) 0x04C11DB7#32) data_in = d at ha hb
      generalize hF : crcFeed (fun k => data_in.getLsbD (s - 1 - k)) k
        (BitReverse (data_in.extractLsb' s 32)) = F at hb
      have hc : d.getLsbD (32 + s - 1 - k) = F.getLsbD 0 := by
        have := hb 0 (by omega)
        rw [show 31 + s - k - 0 = 32 + s - 1 - k by omega] at this
        exact this
      refine ⟨fun p hp => ?_, fun j hj => ?_⟩
      · rw [getLsbD_divBody _ _ _ _ (by omega), ha p (by omega)]
        have : ¬ (32 + s - 1 - k - 32 ≤ p ∧ p < 32 + s - 1 - k) := by omega
        rw [decide_eq_false this]
        simp
      · rw [getLsbD_divBody _ _ _ _ (by omega), hc]
        have hw : 32 + s - 1 - k - 32 ≤ 31 + s - (k + 1) - j ∧
            31 + s - (k + 1) - j < 32 + s - 1 - k := by omega
        have hpj : 31 + s - (k + 1) - j - (32 + s - 1 - k - 32) = 31 - j := by omega
        simp only [hw, and_self, decide_true, Bool.true_and, hpj]
        simp only [crcFeed, hF, crcStep, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
        rw [← rpoly_bits j hj]
        by_cases hj31 : j = 31
        · subst hj31
          rw [show 31 + s - (k + 1) - 31 = s - 1 - k by omega, ha (s - 1 - k) (by omega)]
          have : F.getLsbD (1 + 31) = false := BitVec.getLsbD_of_ge _ _ (by omega)
          rw [this]
          cases hF0 : F.getLsbD 0 <;> by_cases hd : data_in.getLsbD (s - 1 - k) = true <;>
            simp_all <;> decide
        · rw [show 31 + s - (k + 1) - j = 31 + s - k - (1 + j) by omega, hb (1 + j) (by omega)]
          have : (BitVec.twoPow 32 31).getLsbD j = false := by
            simp [BitVec.getLsbD_twoPow]; omega
          by_cases hd : data_in.getLsbD (s - 1 - k) = true <;>
            by_cases h0 : F.getLsbD 0 = true <;> simp_all
  have fin := (inv s (Nat.le_refl s)).2 j hj
  rw [show 31 + s - s - j = 31 - j by omega] at fin
  rw [Poly32Mod2_eq, show 32 + s - 32 = s by omega]
  simp only [slice, BitVec.getLsbD_extractLsb', show 31 - j < 31 + 1 - 0 by omega, decide_true,
    Bool.true_and, Nat.zero_add]
  exact fin

/-- `CRC32 size acc val` is the register from `acc XOR val`, moved past `size` bits, `val`'s
bits from 32 up entering in turn. -/
theorem CRC32_feed (size : Nat) (acc : BitVec 32) (val : BitVec size) :
    CRC32 size acc val =
      crcFeed (fun k => val.getLsbD (32 + k)) size (acc ^^^ val.setWidth 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold CRC32
  rw [getLsbD_BitReverse]
  simp only [hj, decide_true, Bool.true_and]
  rw [show 32 - 1 - j = 31 - j by omega, Poly32Mod2_feed size _ j hj]
  generalize hD : (BitReverse acc ++ Zeros size) ^^^
      (BitReverse val ++ Zeros 32).cast (Nat.add_comm size 32) = D
  have hA : ∀ k, k < size → D.getLsbD (size - 1 - k) = val.getLsbD (32 + k) := by
    intro k hk
    rw [← hD]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_cast, BitVec.getLsbD_append, Zeros,
      BitVec.getLsbD_zero, getLsbD_BitReverse, show size - 1 - k < size by omega,
      ↓reduceIte, Bool.false_xor]
    by_cases h2 : size - 1 - k < 32
    · simp only [h2, ↓reduceIte]
      exact (BitVec.getLsbD_of_ge val _ (by omega)).symm
    · simp only [h2, ↓reduceIte, show size - 1 - k - 32 < size by omega, decide_true,
        Bool.true_and]
      congr 1; omega
  have hB : BitReverse (D.extractLsb' size 32) = acc ^^^ val.setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [← hD]
    simp only [getLsbD_BitReverse, hi, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
      show 32 - 1 - i < 32 by omega, BitVec.getLsbD_xor, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, Zeros, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth,
      show ¬ size + (32 - 1 - i) < size by omega, ↓reduceIte,
      show size + (32 - 1 - i) - size = 31 - i by omega, show 32 - 1 - (31 - i) = i by omega]
    by_cases h2 : size + (32 - 1 - i) < 32
    · simp only [h2, ↓reduceIte, Bool.xor_false]
      rw [BitVec.getLsbD_of_ge val i (by omega)]; simp
    · simp only [h2, ↓reduceIte, show size + (32 - 1 - i) - 32 < size by omega, decide_true,
        Bool.true_and, show size - 1 - (size + (32 - 1 - i) - 32) = i by omega]
  rw [hB, crcFeed_congr _ _ size _ hA]

/-- `n` bits through the register, none entering. -/
def crcSteps : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | n + 1, c => crcStep (crcSteps n c)

theorem crcStep_xor (a b : BitVec 32) : crcStep (a ^^^ b) = crcStep a ^^^ crcStep b := by
  unfold crcStep
  rw [BitVec.ushiftRight_xor_distrib, BitVec.getLsbD_xor]
  generalize a >>> 1 = x
  generalize b >>> 1 = y
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> simp only [BitVec.getLsbD_xor, Bool.false_eq_true,
    ↓reduceIte, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] <;>
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases (3988292384#32).getLsbD i <;>
    simp [BitVec.getLsbD_zero]

theorem crcSteps_xor (n : Nat) (a b : BitVec 32) :
    crcSteps n (a ^^^ b) = crcSteps n a ^^^ crcSteps n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [crcSteps, ih, crcStep_xor]

theorem crcSteps_add (m n : Nat) (c : BitVec 32) : crcSteps (m + n) c = crcSteps m (crcSteps n c) := by
  induction m with
  | zero => simp [crcSteps]
  | succ m ih => rw [Nat.add_right_comm, crcSteps, ih, crcSteps]

theorem crcFeed_quiet (b : Nat → Bool) (n : Nat) (c : BitVec 32)
    (h : ∀ k, k < n → b k = false) : crcFeed b n c = crcSteps n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [crcFeed, crcSteps, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem crcFeed_add (b : Nat → Bool) (n m : Nat) (c : BitVec 32)
    (h : ∀ k, n ≤ k → k < n + m → b k = false) :
    crcFeed b (n + m) c = crcSteps m (crcFeed b n c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp [crcFeed, crcSteps, ih (fun k h1 h2 => h k h1 (by omega)), h (n + m) (by omega) (by omega)]

/-- A word's bits entering at the top, one per step: after `k ≤ 32` steps its low `k` bits sit at
the register's top. -/
theorem crcFeed_word (hi c : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    crcFeed (fun j => hi.getLsbD j) k c = crcSteps k c ^^^ (hi <<< (32 - k)) := by
  induction k with
  | zero => simp [crcFeed, crcSteps]
  | succ k ih =>
    rw [crcFeed, ih (by omega), crcStep_xor, crcSteps, BitVec.xor_assoc]
    congr 1
    have h0 : (hi <<< (32 - k)).getLsbD 0 = false := by
      simp; omega
    unfold crcStep
    rw [h0]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi32
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h31 : i = 31
    · subst h31
      have e : 31 - (31 - k) = k := by omega
      by_cases hb : hi.getLsbD k = true <;>
        simp [hb, e]
    · have t : (if hi.getLsbD k = true then BitVec.twoPow 32 31 else 0).getLsbD i = false := by
        split <;> simp [BitVec.getLsbD_twoPow]; omega
      rw [t]
      simp only [Bool.xor_false, show 1 + i < 32 by omega, hi32,
        decide_true, Bool.true_and]
      by_cases h : i < 32 - (k + 1)
      · simp [show 1 + i < 32 - k by omega]; omega
      · simp only [h, show ¬ 1 + i < 32 - k by omega, decide_false, Bool.not_false,
          Bool.true_and]
        have z : BitVec.getLsbD (0 : BitVec 32) i = false := by simp
        rw [z, Bool.xor_false]
        congr 1; omega

/-- `__crc32b(crc, data)` is the register from `crc XOR data`, eight bits on. -/
theorem crc32b_eq (crc : BitVec 32) (data : BitVec 8) :
    crc32b crc data = crcSteps 8 (crc ^^^ data.setWidth 32) := by
  unfold crc32b CRC32B
  rw [CRC32_feed]
  exact crcFeed_quiet _ _ _ (fun k _ => BitVec.getLsbD_of_ge _ _ (by omega))

/-- `__crc32d(crc, data)` is the register from `crc XOR` the low word, 64 bits on, plus the high
word 32 bits on. -/
theorem crc32d_eq (crc : BitVec 32) (data : BitVec 64) :
    crc32d crc data =
      crcSteps 64 (crc ^^^ data.setWidth 32) ^^^ crcSteps 32 ((data >>> 32).setWidth 32) := by
  unfold crc32d CRC32X
  rw [CRC32_feed]
  have split := crcFeed_add (fun k => data.getLsbD (32 + k)) 32 32 (crc ^^^ data.setWidth 32)
    (fun k h _ => BitVec.getLsbD_of_ge _ _ (by omega))
  rw [show 32 + 32 = 64 from rfl] at split
  rw [split, show crcSteps 64 (crc ^^^ data.setWidth 32) =
    crcSteps (32 + 32) (crc ^^^ data.setWidth 32) from rfl]
  rw [crcFeed_congr _ (fun j => ((data >>> 32).setWidth 32).getLsbD j) 32 _ (fun k hk => by
      simp [BitVec.getLsbD_ushiftRight, hk]),
    crcFeed_word _ _ 32 (Nat.le_refl 32), crcSteps_xor, ← crcSteps_add]
  simp

end ArmA64
