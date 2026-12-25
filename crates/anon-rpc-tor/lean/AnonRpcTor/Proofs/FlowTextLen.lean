/-
`dirclient::controls`, the SWAR mask `text_len` scans eight octets at a time with, and the chunk
loop of `text_len` itself.
-/
import AnonRpcTor.Funs

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.TextLen

/-- The top bit of a lane after subtracting `c` (with borrow `bor` from the lanes below) is set
and was clear before exactly when the lane is below `c + bor`. `A` is the minuend from this lane
up, `C` the subtrahend, `N` the multiple of 256 that keeps the difference natural. -/
theorem bit7_sub (A C N bor c : Nat) (hN : N % 256 = 0) (hc : C % 256 = c) (hc64 : c ≤ 64)
    (hb : bor ≤ 1) (hge : C + bor ≤ A + N) :
    ((A + N - C - bor) / 128 % 2 = 1 ∧ A / 128 % 2 = 0) ↔ A % 256 < c + bor := by
  omega

/-- Dividing a difference: the quotients subtract, less one when the remainders borrow. -/
theorem div_sub_borrow (A B M : Nat) (hM : 0 < M) (h : B ≤ A) :
    (A - B) / M + B / M + (if A % M < B % M then 1 else 0) = A / M := by
  have ha := Nat.div_add_mod A M
  have hb := Nat.div_add_mod B M
  have hra := Nat.mod_lt A hM
  have hrb := Nat.mod_lt B hM
  generalize A / M = qa at *
  generalize B / M = qb at *
  generalize A % M = ra at *
  generalize B % M = rb at *
  subst ha hb
  split
  · have hq : qb + 1 ≤ qa := by
      by_contra hc
      have : M * qa ≤ M * qb := Nat.mul_le_mul_left M (by omega)
      omega
    have e : M * qa = M * (qa - qb - 1) + M * qb + M := by
      rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
    have hk : (M * qa + ra - (M * qb + rb)) = (ra + M - rb) + M * (qa - qb - 1) := by omega
    rw [hk, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega)]
    omega
  · have hq : qb ≤ qa := by
      by_contra hc
      have : M * (qa + 1) ≤ M * qb := Nat.mul_le_mul_left M (by omega)
      rw [Nat.mul_succ] at this
      omega
    have e : M * qa = M * (qa - qb) + M * qb := by
      rw [← Nat.mul_add]; congr 1; omega
    have hk : (M * qa + ra - (M * qb + rb)) = (ra - rb) + M * (qa - qb) := by omega
    rw [hk, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega)]
    omega

/-- No borrow reaches lane `j` when every lane below it is at least the subtrahend's. -/
theorem no_borrow (y C : Nat) : ∀ j, (∀ i < j, C / 2 ^ (8 * i) % 256 ≤ y / 2 ^ (8 * i) % 256) →
    C % 2 ^ (8 * j) ≤ y % 2 ^ (8 * j)
  | 0, _ => by simp [Nat.mod_one]
  | j + 1, h => by
    have ih := no_borrow y C j (fun i hi => h i (by omega))
    have hj := h j (by omega)
    have e : 2 ^ (8 * (j + 1)) = 2 ^ (8 * j) * 256 := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [e, Nat.mod_mul, Nat.mod_mul]
    have := Nat.mul_le_mul_left (2 ^ (8 * j)) hj
    omega

/-- Bits below 64 of a number and of its remainder modulo `2^64` agree. -/
theorem bit_mod64 (z q : Nat) (hq : q < 64) : z % 2 ^ 64 / 2 ^ q % 2 = z / 2 ^ q % 2 := by
  have e : 2 ^ 64 = 2 ^ q * 2 ^ (64 - q) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  have := Nat.pow_dvd_pow 2 (show 1 ≤ 64 - q by omega)
  simpa using this

/-- The detector at lane `j`: with no borrow from below, the top bit of lane `j` of
`y - C` is set and that of `y` clear exactly when lane `j` of `y` is below that of `C`. -/
theorem flag (y C j : Nat) (hy : y < 2 ^ 64) (hC : C ≤ 2 ^ 64) (hj : j < 8)
    (hc64 : C / 2 ^ (8 * j) % 256 ≤ 64) (hlow : C % 2 ^ (8 * j) ≤ y % 2 ^ (8 * j)) :
    ((y + 2 ^ 64 - C) % 2 ^ 64 / 2 ^ (8 * j + 7) % 2 = 1 ∧ y / 2 ^ (8 * j + 7) % 2 = 0) ↔
      y / 2 ^ (8 * j) % 256 < C / 2 ^ (8 * j) % 256 := by
  rw [bit_mod64 _ _ (by omega)]
  have hM : 0 < 2 ^ (8 * j) := Nat.two_pow_pos _
  have e7 : 2 ^ (8 * j + 7) = 2 ^ (8 * j) * 128 := by rw [Nat.pow_add]
  rw [e7, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have eN : 2 ^ 64 = 2 ^ (8 * j) * 2 ^ (64 - 8 * j) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hsub := div_sub_borrow (y + 2 ^ 64) C (2 ^ (8 * j)) hM (by omega)
  have hA : (y + 2 ^ 64) / 2 ^ (8 * j) = y / 2 ^ (8 * j) + 2 ^ (64 - 8 * j) := by
    rw [eN, Nat.add_mul_div_left _ _ hM]
  have hAm : (y + 2 ^ 64) % 2 ^ (8 * j) = y % 2 ^ (8 * j) := by
    rw [eN, Nat.add_mul_mod_self_left]
  rw [hA, hAm, ite_eq_right_of_eq_false _ _ (by simp only [eq_iff_iff, iff_false]; omega)] at hsub
  have hz : (y + 2 ^ 64 - C) / 2 ^ (8 * j) =
      y / 2 ^ (8 * j) + 2 ^ (64 - 8 * j) - C / 2 ^ (8 * j) - 0 := by
    clear * - hsub
    generalize (y + 2 ^ 64 - C) / 2 ^ (8 * j) = a at *
    generalize C / 2 ^ (8 * j) = b at *
    generalize y / 2 ^ (8 * j) = c at *
    generalize 2 ^ (64 - 8 * j) = d at *
    omega
  have hN : 2 ^ (64 - 8 * j) % 256 = 0 := by
    have e : 2 ^ (64 - 8 * j) = 2 ^ (64 - 8 * j - 8) * 256 := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mul_mod_left]
  rw [hz]
  have := bit7_sub (y / 2 ^ (8 * j)) (C / 2 ^ (8 * j)) (2 ^ (64 - 8 * j)) 0
    (C / 2 ^ (8 * j) % 256) hN rfl hc64 (by omega) (by omega)
  rw [this, Nat.add_zero]

/-! `controls` -/

theorem spaces_eq : dirclient.SPACES = ok 0x2020202020202020#u64 := by
  unfold dirclient.SPACES; rfl
theorem highs_eq : dirclient.HIGHS = ok 0x8080808080808080#u64 := by
  unfold dirclient.HIGHS; rfl
theorem deletes_eq : dirclient.DELETES = ok 0x7f7f7f7f7f7f7f7f#u64 := by
  unfold dirclient.DELETES; rfl
theorem ones_eq : dirclient.ONES = ok 0x0101010101010101#u64 := by
  unfold dirclient.ONES; rfl

/-- The `controls` detector for subtrahend lanes `C` at lane `j` of `v`: the lane's top bit set
after the subtraction and clear before. -/
def Flag (v C j : Nat) : Prop :=
  (v + 2 ^ 64 - C) % 2 ^ 64 / 2 ^ (8 * j + 7) % 2 = 1 ∧ v / 2 ^ (8 * j + 7) % 2 = 0

theorem tb_and (a b : Std.U64) (q : Nat) :
    (a &&& b).val.testBit q = (a.val.testBit q && b.val.testBit q) := by
  rw [UScalar.val_and, Nat.testBit_and]
theorem tb_or (a b : Std.U64) (q : Nat) :
    (a ||| b).val.testBit q = (a.val.testBit q || b.val.testBit q) := by
  rw [UScalar.val_or, Nat.testBit_or]
theorem tb_not (a : Std.U64) (q : Nat) :
    (~~~a).val.testBit q = (decide (q < 64) && !a.val.testBit q) := by
  show (~~~a.bv).toNat.testBit q = _
  rw [BitVec.testBit_toNat, BitVec.getLsbD_not]; rfl
theorem tb_highs : ∀ q < 64, (0x8080808080808080#u64).val.testBit q = decide (q % 8 = 7) := by
  decide
theorem tb_high (a : Std.U64) (q : Nat) (hq : 64 ≤ q) : a.val.testBit q = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (by have := a.hBounds; simpa using this)
    (Nat.pow_le_pow_right (by norm_num) hq))

theorem testBit_iff (n q : Nat) : n.testBit q = true ↔ n / 2 ^ q % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp

/-- `controls` sets only top bits of lanes, and sets lane `j`'s exactly when one of its two
detectors fires: a lane below a space, or a lane equal to DEL (zero after the XOR with `0x7f`). -/
theorem controls_spec (x : Std.U64) : ∃ c, dirclient.controls x = ok c ∧
    (∀ q, q % 8 ≠ 7 → c.val.testBit q = false) ∧
    (∀ j < 8, c.val.testBit (8 * j + 7) = true ↔
      (Flag x.val 0x2020202020202020 j ∨
        Flag (x.val ^^^ 0x7f7f7f7f7f7f7f7f) 0x0101010101010101 j)) := by
  unfold dirclient.controls
  simp only [spaces_eq, highs_eq, deletes_eq, ones_eq, lift, bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro q hq
    rcases Nat.lt_or_ge q 64 with h | h
    · simp only [tb_or, tb_and, tb_highs q h, hq, decide_false, Bool.and_false, Bool.or_false]
    · exact tb_high _ q h
  · intro j hj
    have hq : 8 * j + 7 < 64 := by omega
    simp only [tb_or, tb_and, tb_not, tb_highs _ hq, hq, decide_true, Bool.true_and,
      Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      show (8 * j + 7) % 8 = 7 by omega]
    unfold Flag
    simp only [core.num.U64.wrapping_sub_val_eq, UScalar.val_xor,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, decide_eq_true_eq,
      Nat.mod_two_ne_one]
    have hs : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
    have h1 : (2314885530818453536#u64).val = 2314885530818453536 := rfl
    have h2 : (9187201950435737471#u64).val = 9187201950435737471 := rfl
    have h3 : (72340172838076673#u64).val = 72340172838076673 := rfl
    rw [hs, h1, h2, h3, ← Nat.add_sub_assoc (by norm_num), ← Nat.add_sub_assoc (by norm_num)]

/-- Lane `j` (octet `j`, little-endian) of a 64-bit word. -/
def lane (v j : Nat) : Nat := v / 2 ^ (8 * j) % 256

/-- An octet `controls` leaves unflagged: at least a space and not DEL. -/
def Plain (b : Nat) : Prop := 32 ≤ b ∧ b ≠ 127

theorem lanes_spaces : ∀ j < 8, lane 0x2020202020202020 j = 32 := by decide
theorem lanes_ones : ∀ j < 8, lane 0x0101010101010101 j = 1 := by decide
theorem lanes_deletes : ∀ j < 8, lane 0x7f7f7f7f7f7f7f7f j = 127 := by decide
theorem xor127 (b : Nat) : b ^^^ 127 = 0 ↔ b = 127 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases b.testBit i <;> cases (127 : Nat).testBit i <;> simp
  · rintro rfl; exact Nat.xor_self 127

theorem lane_xor (v w j : Nat) : lane (v ^^^ w) j = lane v j ^^^ lane w j := by
  unfold lane
  rw [Nat.xor_div_two_pow, show (256 : Nat) = 2 ^ 8 by norm_num, Nat.xor_mod_two_pow]

/-- The space detector at lane `j` of `v` fires exactly when the lane is below a space, given
lanes before it at least a space. -/
theorem flag_spaces (v j : Nat) (hv : v < 2 ^ 64) (hj : j < 8)
    (hlow : ∀ i < j, 32 ≤ lane v i) : Flag v 0x2020202020202020 j ↔ lane v j < 32 := by
  have h := flag v 0x2020202020202020 j hv (by norm_num) hj
    (by have := lanes_spaces j hj; unfold lane at this; omega)
    (no_borrow v _ j (fun i hi => by
      have := lanes_spaces i (by omega); have := hlow i hi; unfold lane at *; omega))
  unfold Flag; rw [h]
  have := lanes_spaces j hj; unfold lane at *; omega

/-- The DEL detector at lane `j` fires exactly when the lane is DEL, given lanes before it not
DEL. -/
theorem flag_deletes (v j : Nat) (hv : v < 2 ^ 64) (hj : j < 8)
    (hlow : ∀ i < j, lane v i ≠ 127) :
    Flag (v ^^^ 0x7f7f7f7f7f7f7f7f) 0x0101010101010101 j ↔ lane v j = 127 := by
  have hy : v ^^^ 0x7f7f7f7f7f7f7f7f < 2 ^ 64 := Nat.xor_lt_two_pow hv (by norm_num)
  have hl : ∀ i < 8, lane (v ^^^ 0x7f7f7f7f7f7f7f7f) i = 0 ↔ lane v i = 127 := by
    intro i hi
    rw [lane_xor, lanes_deletes i hi]
    exact xor127 _
  have h := flag _ 0x0101010101010101 j hy (by norm_num) hj
    (by have := lanes_ones j hj; unfold lane at this; omega)
    (no_borrow _ _ j (fun i hi => by
      have h1 := lanes_ones i (by omega)
      have h2 := (hl i (by omega)).not.mpr (hlow i hi)
      unfold lane at *; omega))
  unfold Flag; rw [h, ← hl j hj]
  have := lanes_ones j hj; unfold lane at *; omega

/-- What `text_len` reads from `controls`: no bit below lane `k` is set when every lane before `k`
is plain, and lane `k`'s top bit is set when lane `k` is not. -/
theorem controls_first (x : Std.U64) (k : Nat) (hk : k ≤ 8) (hp : ∀ i < k, Plain (lane x.val i)) :
    ∃ c, dirclient.controls x = ok c ∧ (∀ q < 8 * k, c.val.testBit q = false) ∧
      (∀ q, q % 8 ≠ 7 → c.val.testBit q = false) ∧
      (k < 8 → ¬ Plain (lane x.val k) → c.val.testBit (8 * k + 7) = true) := by
  obtain ⟨c, hc, hoff, hon⟩ := controls_spec x
  have hx : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
  refine ⟨c, hc, fun q hq => ?_, hoff, fun hk8 hnp => ?_⟩
  · by_cases h7 : q % 8 = 7
    · have e : q = 8 * (q / 8) + 7 := by omega
      have hj : q / 8 < k := by omega
      rw [e]
      cases hb : c.val.testBit (8 * (q / 8) + 7)
      · rfl
      · exfalso
        have := (hon (q / 8) (by omega)).mp hb
        rcases this with h | h
        · rw [flag_spaces _ _ hx (by omega) (fun i hi => (hp i (by omega)).1)] at h
          exact absurd (hp _ hj).1 (by omega)
        · rw [flag_deletes _ _ hx (by omega) (fun i hi => (hp i (by omega)).2)] at h
          exact (hp _ hj).2 h
    · exact hoff q h7
  · rw [hon k hk8]
    unfold Plain at hnp
    by_cases h32 : 32 ≤ lane x.val k
    · right
      rw [flag_deletes _ _ hx hk8 (fun i hi => (hp i hi).2)]
      omega
    · left
      rw [flag_spaces _ _ hx hk8 (fun i hi => (hp i hi).1)]
      omega

/-! `text_len`

Aeneas cannot translate `text_len` ("Nested borrows are not supported yet": `as_chunks` yields
`&[[u8; 8]]`; the same with `-loops-to-rec` and `-loops-no-rec`, and with `text_len` alone as
the root), so the hub keeps it external. `textLenRust` is its body written out in Lean
statement for statement, calling the extracted `dirclient.controls`; `text_len_rust` proves it
computes the external model, the length of the longest prefix whose octets pass `is_text`. -/

/-- `u64::from_le_bytes` on the octets of a chunk. -/
def wordOf : List Std.U8 → Nat
  | [] => 0
  | b :: l => b.val + 256 * wordOf l

/-- `u64::trailing_zeros` from bit `i` with `f` bits left. -/
def tzGo (n : Nat) : Nat → Nat → Nat
  | i, 0 => i
  | i, f + 1 => if n.testBit i then i else tzGo n (i + 1) f

/-- `u64::trailing_zeros`. -/
def tz (n : Nat) : Nat := tzGo n 0 64

/-- The word `controls` returns (it always returns, `controls_spec`), as a number. -/
noncomputable def controlsN (n : Nat) : Nat :=
  (Classical.choose (controls_spec ⟨BitVec.ofNat 64 n⟩)).val

theorem controlsN_eq (n : Nat) :
    dirclient.controls ⟨BitVec.ofNat 64 n⟩ = ok ⟨BitVec.ofNat 64 (controlsN n)⟩ := by
  have h := (Classical.choose_spec (controls_spec ⟨BitVec.ofNat 64 n⟩)).1
  rw [h]; congr 1
  unfold controlsN
  generalize Classical.choose (controls_spec ⟨BitVec.ofNat 64 n⟩) = c
  cases c with | mk bv => simp [UScalar.val]

/-- The chunk loop: `.inl` is the early `return len + lane`, `.inr len` the `len` after the loop
(by `break` or by running out of whole chunks). -/
noncomputable def chunkLoop (l : List Std.U8) (len : Nat) : Nat ⊕ Nat :=
  if h : 8 ≤ l.length then
    let chunk := l.take 8
    let found := controlsN (wordOf chunk)
    if found ≠ 0 then
      let ln := tz found / 8
      if chunk[ln]?.map (·.val) ≠ some 9 then .inl (len + ln) else .inr (len + ln)
    else chunkLoop (l.drop 8) (len + 8)
  else .inr len
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

/-- `text_len` written out: the chunk loop, then the position of the first octet that fails
`is_text` in the rest, or the rest's length. -/
noncomputable def textLenRust (l : List Std.U8) : Nat :=
  match chunkLoop l 0 with
  | .inl r => r
  | .inr len => len + (l.drop len).findIdx (fun b => !flowIsText b)

theorem wordOf_lt : ∀ l : List Std.U8, wordOf l < 256 ^ l.length
  | [] => by simp [wordOf]
  | b :: l => by
    have := wordOf_lt l
    have hb : b.val < 256 := by have := b.hBounds; simpa using this
    simp only [wordOf, List.length_cons, Nat.pow_succ]
    have : 256 * wordOf l + 256 ≤ 256 * 256 ^ l.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
    rw [Nat.mul_comm (256 ^ l.length)]; omega

theorem lane_wordOf : ∀ (l : List Std.U8) (i : Nat) (h : i < l.length), lane (wordOf l) i = l[i].val
  | [], i, h => by simp at h
  | b :: l, 0, _ => by
    have hb : b.val < 256 := by have := b.hBounds; simpa using this
    simp only [lane, wordOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
    omega
  | b :: l, i + 1, h => by
    have hb : b.val < 256 := by have := b.hBounds; simpa using this
    have ih := lane_wordOf l i (by simp at h; omega)
    simp only [lane, wordOf, List.getElem_cons_succ] at *
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      show (2 : Nat) ^ 8 = 256 by norm_num,
      show (b.val + 256 * wordOf l) / 256 = wordOf l by omega]
    exact ih

theorem tzGo_eq (n p : Nat) : ∀ f i, i ≤ p → p < i + f → (∀ q, i ≤ q → q < p → n.testBit q = false) →
    n.testBit p = true → tzGo n i f = p
  | 0, i, h1, h2, _, _ => by omega
  | f + 1, i, h1, h2, hlow, hp => by
    unfold tzGo
    by_cases hi : i = p
    · subst hi; simp [hp]
    · rw [hlow i (le_refl _) (by omega)]
      simp only [Bool.false_eq_true, ite_false]
      exact tzGo_eq n p f (i + 1) (by omega) (by omega) (fun q h1 h2 => hlow q (by omega) h2) hp

theorem findIdx_not (l : List Std.U8) :
    l.findIdx (fun b => !flowIsText b) = (l.takeWhile flowIsText).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.findIdx_cons, List.takeWhile_cons]
    cases flowIsText b <;> simp [ih]

/-- The prefix length past `k` octets that all pass `is_text`. -/
theorem takeWhile_skip (l : List Std.U8) (k : Nat) (hk : k ≤ l.length)
    (h : ∀ i (hi : i < k), flowIsText (l[i]'(by omega)) = true) :
    (l.takeWhile flowIsText).length = k + ((l.drop k).takeWhile flowIsText).length := by
  conv => lhs; rw [← List.take_append_drop k l]
  rw [List.takeWhile_append_of_pos]
  · simp only [List.length_append, List.length_take]; omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take]; exact h i (by omega)

theorem plain_text (b : Std.U8) (h : Plain b.val) : flowIsText b = true := by
  unfold flowIsText Plain at *; simp; omega

theorem not_text (b : Std.U8) (h : ¬ Plain b.val) (h9 : b.val ≠ 9) : flowIsText b = false := by
  unfold flowIsText Plain at *; simp; omega

instance (b : Nat) : Decidable (Plain b) := by unfold Plain; infer_instance

theorem controlsN_val (n : Nat) (c : Std.U64) (h : dirclient.controls ⟨BitVec.ofNat 64 n⟩ = ok c) :
    controlsN n = c.val := by
  have e := controlsN_eq n
  rw [h] at e
  have e' := Result.ok_injective e
  rw [e']
  show _ = (BitVec.ofNat 64 (controlsN n)).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold controlsN
  have := (Classical.choose (controls_spec ⟨BitVec.ofNat 64 n⟩)).hBounds
  simpa using this

/-- What `controls` gives `text_len` on a whole chunk whose first non-plain octet is at `k`
(`k = 8` when all are plain): zero when `k = 8`, else trailing zeros `8 k + 7`. -/
theorem chunk_controls (ch : List Std.U8) (hch : ch.length = 8) (k : Nat) (hk : k ≤ 8)
    (hp : ∀ i (hi : i < k), Plain (ch[i]'(by omega)).val)
    (hn : ∀ hk8 : k < 8, ¬ Plain (ch[k]'(by omega)).val) :
    (k = 8 → controlsN (wordOf ch) = 0) ∧ (k < 8 → controlsN (wordOf ch) ≠ 0 ∧
      tz (controlsN (wordOf ch)) / 8 = k) := by
  have hw : wordOf ch < 2 ^ 64 := by
    have := wordOf_lt ch; rw [hch] at this; simpa using this
  set x : Std.U64 := ⟨BitVec.ofNat 64 (wordOf ch)⟩ with hx
  have hxv : x.val = wordOf ch := by
    show (BitVec.ofNat 64 (wordOf ch)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have hl : ∀ i (hi : i < 8), lane x.val i = (ch[i]'(by omega)).val := by
    intro i hi; rw [hxv]; exact lane_wordOf ch i (by omega)
  obtain ⟨c, hc, hlow, hoff, hbit⟩ := controls_first x k hk (fun i hi => by
    rw [hl i (by omega)]; exact hp i hi)
  have hcv := controlsN_val _ c hc
  rw [hcv]
  refine ⟨fun h8 => ?_, fun hk8 => ?_⟩
  · subst h8
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.zero_testBit]
    rcases Nat.lt_or_ge q 64 with h | h
    · exact hlow q (by omega)
    · exact tb_high c q h
  · have hb := hbit hk8 (by rw [hl k hk8]; exact hn hk8)
    refine ⟨fun h0 => by rw [h0, Nat.zero_testBit] at hb; exact absurd hb (by simp), ?_⟩
    unfold tz
    rw [tzGo_eq c.val (8 * k + 7) 64 0 (by omega) (by omega)
      (fun q _ hq => if h : q < 8 * k then hlow q h else hoff q (by omega)) hb]
    omega

/-- What the chunk loop leaves: an early return of the whole prefix length, or a position no
further than it with the rest of the prefix after it. -/
theorem chunkLoop_spec (l : List Std.U8) (len : Nat) :
    match chunkLoop l len with
    | .inl r => r = len + (l.takeWhile flowIsText).length
    | .inr m => len ≤ m ∧ m - len ≤ l.length ∧
        (l.takeWhile flowIsText).length =
          (m - len) + ((l.drop (m - len)).takeWhile flowIsText).length := by
  rw [chunkLoop]
  by_cases h8 : 8 ≤ l.length
  · rw [dite_eq_left_of_eq_true (eq_true h8)]
    have hch : (l.take 8).length = 8 := by simp; omega
    have hget : ∀ i (hi : i < 8), (l.take 8)[i]'(by omega) = l[i]'(by omega) := by
      intro i hi; rw [List.getElem_take]
    let k := (l.take 8).findIdx (fun b => !decide (Plain b.val))
    have hk : k ≤ 8 := by
      have := List.findIdx_le_length (xs := l.take 8) (p := fun b : Std.U8 => !decide (Plain b.val))
      omega
    have hp : ∀ i (hi : i < k), Plain ((l.take 8)[i]'(by omega)).val := by
      intro i hi
      have := List.not_of_lt_findIdx (p := fun b : Std.U8 => !decide (Plain b.val)) hi
      simpa using this
    have hn : ∀ hk8 : k < 8, ¬ Plain ((l.take 8)[k]'(by omega)).val := by
      intro hk8
      have := List.findIdx_getElem (p := fun b : Std.U8 => !decide (Plain b.val)) (w := by rw [hch]; exact hk8)
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
      exact this
    obtain ⟨h0, hnz⟩ := chunk_controls (l.take 8) hch k hk hp hn
    have htext : ∀ i (hi : i < k), flowIsText (l[i]'(by omega)) = true := by
      intro i hi; rw [← hget i (by omega)]; exact plain_text _ (hp i hi)
    have hskip := takeWhile_skip l k (by omega) htext
    rcases Nat.lt_or_ge k 8 with hk8 | hk8
    · obtain ⟨hne, htz⟩ := hnz hk8
      simp only [ne_eq, hne, not_false_eq_true, ite_true, htz]
      have hgk : (l.take 8)[k]? = some (l[k]'(by omega)) := by
        rw [List.getElem?_eq_getElem (by omega), hget k hk8]
      rw [hgk]
      have hnk := hn hk8
      rw [hget k hk8] at hnk
      by_cases h9 : (l[k]'(by omega)).val = 9
      · simp only [Option.map_some, h9, not_true_eq_false, ite_false]
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.add_sub_cancel_left]; exact hskip
      · simp only [Option.map_some, Option.some.injEq, h9, not_false_eq_true, ite_true]
        rw [hskip]
        have hz : ((l.drop k).takeWhile flowIsText).length = 0 := by
          rw [List.drop_eq_getElem_cons (by omega), List.takeWhile_cons,
            not_text _ hnk h9]
          simp
        rw [hz]; omega
    · have hk8' : k = 8 := by omega
      simp only [h0 hk8', ne_eq, not_true_eq_false, ite_false]
      have ih := chunkLoop_spec (l.drop 8) (len + 8)
      rw [hk8'] at hskip
      revert ih
      cases chunkLoop (l.drop 8) (len + 8) with
      | inl r => intro ih; simp only at ih ⊢; omega
      | inr m =>
        intro ih
        simp only [List.length_drop] at ih ⊢
        obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨by omega, by omega, ?_⟩
        have hd : l.drop (m - len) = (l.drop 8).drop (m - (len + 8)) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hd, hskip, h3]
        omega
  · rw [dite_eq_right_of_eq_false (eq_false h8)]
    simp
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

/-- `text_len`'s body computes the external model: the length of the longest prefix whose
octets pass `is_text`. -/
theorem text_len_rust (l : List Std.U8) : textLenRust l = (l.takeWhile flowIsText).length := by
  have h := chunkLoop_spec l 0
  unfold textLenRust
  revert h
  cases chunkLoop l 0 with
  | inl r => intro h; simpa using h
  | inr m =>
    intro h
    simp only [Nat.sub_zero, Nat.zero_le, true_and] at h ⊢
    rw [findIdx_not, h.2]

/-- The external `text_len` returns what its Rust body computes, for any slice. -/
theorem text_len_spec (s : Slice Std.U8) :
    dirclient.text_len s ⦃ n => n.val = textLenRust s.val ∧
      n.val = (s.val.takeWhile flowIsText).length ⦄ := by
  unfold dirclient.text_len
  have hl : (s.val.takeWhile flowIsText).length ≤ Std.Usize.max := by
    have := (List.takeWhile_prefix (p := flowIsText) (l := s.val)).length_le
    have := s.property
    omega
  rw [dite_eq_left_of_eq_true (eq_true hl)]
  simp only [WP.spec_ok, Usize.ofNatCore_val_eq, text_len_rust, and_self]

/-- `controls` on `"GET /\r\n\t"` flags the CR (lane 5) first. -/
example : ∃ c, dirclient.controls 0x090a0d2f20544547#u64 = ok c ∧ tz c.val / 8 = 5 := by
  obtain ⟨c, hc, hlow', hoff', hbit⟩ :=
    controls_first 0x090a0d2f20544547#u64 5 (by omega) (by decide)
  refine ⟨c, hc, ?_⟩
  have hb := hbit (by omega) (by decide)
  unfold tz
  rw [tzGo_eq c.val 47 64 0 (by omega) (by omega)
    (fun q _ hq => if h : q < 40 then hlow' q h else hoff' q (by omega)) hb]

/-- Nine octets `"Host: a\tb"` less the last: a whole plain chunk, then a tab found in the tail;
`text_len` reaches `Ok 9` on `"Host: a\tb\r"`. -/
example : dirclient.text_len (Slice.from [72#u8, 111#u8, 115#u8, 116#u8, 58#u8, 32#u8, 97#u8,
    9#u8, 98#u8, 13#u8] (by simp; scalar_tac)) ⦃ n => n.val = 9 ⦄ := by
  apply WP.spec_mono (text_len_spec _)
  rintro n ⟨-, h⟩
  rw [h]; decide

end AnonRpcTor.Proofs.TextLen
