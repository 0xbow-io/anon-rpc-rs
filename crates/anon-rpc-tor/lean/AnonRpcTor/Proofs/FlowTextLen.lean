/-
`dirclient::controls`, the SWAR mask `text_len` scans eight octets at a time with, and the chunk
loop of `text_len` itself.
-/
import AnonRpcTor.Funs
import KeccakKmac.Proofs.Sponge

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

/-! Searching a slice with a closure that only reads the octet -/

theorem positionFrom_pure {T C : Type} (inst : core.ops.function.FnMut C T Bool) (f : T → Bool)
    (u : C) (hf : ∀ x, inst.call_mut u x = ok (f x, u)) :
    ∀ (l : List T) (n : Nat), positionFrom inst l u n = ok ((l.findIdx? f).map (· + n))
  | [], n => by simp [positionFrom]
  | x :: l, n => by
    simp only [positionFrom, hf, bind_ok, List.findIdx?_cons]
    cases hx : f x
    · show positionFrom inst l u (n + 1) = _
      rw [positionFrom_pure inst f u hf l (n + 1)]
      simp only [Bool.false_eq_true, ite_false, Option.map_map]
      congr 2; funext i; simp [Function.comp]; omega
    · show ok (some n) = _
      simp

/-- `position` from the front of a slice: the index of the first octet `f` accepts. -/
theorem position_spec {C : Type} (inst : core.ops.function.FnMut C Std.U8 Bool)
    (f : Std.U8 → Bool) (u : C) (hf : ∀ x, inst.call_mut u x = ok (f x, u)) (s : Slice Std.U8) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position inst ⟨s, 0⟩ u
      ⦃ o _ => o.map (·.val) = s.val.findIdx? f ⦄ := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  simp only [List.drop_zero, positionFrom_pure inst f u hf, Nat.add_zero, Option.map_id',
    bind_ok]
  cases h : s.val.findIdx? f with
  | none => simp
  | some k =>
    have : k < s.val.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
    have hk : k ≤ Usize.max := by have := s.property; omega
    simp [hk]

/-- With `unwrap_or(len)`: the index of the first octet `f` accepts, or the length. -/
theorem unwrap_len (s : Slice Std.U8) (f : Std.U8 → Bool) (o : Option Std.Usize)
    (h : o.map (·.val) = s.val.findIdx? f) :
    (core.option.Option.unwrap_or o (Slice.len s)).val = s.val.findIdx f := by
  cases o with
  | none =>
    simp only [Option.map_none] at h
    simp only [core.option.Option.unwrap_or, Slice.len_val]
    rw [(List.findIdx?_eq_none_iff_findIdx_eq.mp h.symm)]
  | some k =>
    simp only [Option.map_some] at h
    simp only [core.option.Option.unwrap_or]
    exact ((List.findIdx?_eq_some_iff_findIdx_eq.mp h.symm).2).symm

/-! `text_len`

`text_len` reads eight octets at a time (`lanes_at`) until a lane holds a control, moves to that
lane, and then reads octet by octet. `text_len_spec` proves it returns the length of the longest
prefix whose octets pass `is_text`. -/

/-- `u64::trailing_zeros`, the external model's `trailingFrom` over the word's 64 bits. -/
def tz (n : Nat) : Nat := trailingFrom n 64 0

theorem trailingFrom_eq (n p : Nat) : ∀ f i, i ≤ p → p < i + f →
    (∀ q, i ≤ q → q < p → n.testBit q = false) → n.testBit p = true → trailingFrom n f i = p
  | 0, i, h1, h2, _, _ => by omega
  | f + 1, i, h1, h2, hlow, hp => by
    unfold trailingFrom
    by_cases hi : i = p
    · subst hi; simp [hp]
    · rw [hlow i (le_refl _) (by omega)]
      simp only [Bool.false_eq_true, ite_false]
      exact trailingFrom_eq n p f (i + 1) (by omega) (by omega)
        (fun q h1 h2 => hlow q (by omega) h2) hp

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

instance (b : Nat) : Decidable (Plain b) := by unfold Plain; infer_instance

theorem is_text_flow (b : Std.U8) : dirclient.is_text b = ok (flowIsText b) := by
  unfold dirclient.is_text flowIsText
  by_cases h9 : b = 9#u8
  · subst h9; rfl
  · have h9' : b.val ≠ 9 := fun h => h9 (UScalar.eq_of_val_eq (by simpa using h))
    rw [if_neg h9]
    by_cases h32 : b >= 32#u8
    · have h32' : 32 ≤ b.val := by scalar_tac
      rw [if_pos h32]
      congr 1
      by_cases h127 : b = 127#u8
      · subst h127; rfl
      · have h127' : b.val ≠ 127 := fun h => h127 (UScalar.eq_of_val_eq (by simpa using h))
        simp [h127, h9', h32', h127']
    · have h32' : ¬ 32 ≤ b.val := by scalar_tac
      rw [if_neg h32]
      simp [h9', h32']

/-- Lane `i` of `u64::from_le_bytes` is octet `i`. -/
theorem lane_from_le (a : Std.Array Std.U8 8#usize) (i : Nat) (hi : i < 8) :
    lane (core.num.U64.from_le_bytes a).val i = (a.val[i]!).val := by
  apply Nat.eq_of_testBit_eq
  intro b
  unfold lane
  rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hb : b < 8
  · simp only [hb, decide_true, Bool.true_and]
    show (core.num.U64.from_le_bytes a).bv.toNat.testBit _ = (a.val[i]!).bv.toNat.testBit b
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat,
      keccak_kmac.Sponge.from_le_bytes_bit a _ (by omega)]
    rw [show (b + 8 * i) / 8 = i by omega, show (b + 8 * i) % 8 = b by omega]
  · simp only [hb, decide_false, Bool.false_and]
    have h8 : (a.val[i]!).val < 2 ^ 8 := by have := (a.val[i]!).hBounds; simpa using this
    have h256 : (a.val[i]!).val < 2 ^ b :=
      lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h256]

/-- `lanes_at`: `None` short of eight octets from `at`, else the word whose lanes are the next
eight octets. -/
theorem lanes_at_none (s : Slice Std.U8) (at' : Std.Usize) (h : s.length < at'.val + 8) :
    dirclient.lanes_at s at' = ok none := by
  unfold dirclient.lanes_at
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases hle : at' ≤ s.length
  · have hlt : ¬ 8 ≤ s.val.length - at'.val := by
      have : s.length = s.val.length := rfl
      omega
    simp [hle, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.slice.Slice.first_chunk, hlt,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · simp [hle, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem lanes_at_some (s : Slice Std.U8) (at' : Std.Usize) (h : at'.val + 8 ≤ s.length) :
    ∃ x, dirclient.lanes_at s at' = ok (some x) ∧
      ∀ i (hi : i < 8), lane x.val i = (s.val[at'.val + i]'(by scalar_tac)).val := by
  unfold dirclient.lanes_at
  have hle : at' ≤ s.length := by scalar_tac
  have h8 : (8#usize : Std.Usize).val ≤ (s.drop at').length := by
    simp [Slice.drop, Slice.length] at *; scalar_tac
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, hle, ite_true, bind_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.slice.Slice.first_chunk,
    dite_eq_left_of_eq_true (eq_true h8), lift, bind_ok]
  refine ⟨_, rfl, fun i hi => ?_⟩
  rw [lane_from_le _ i hi]
  simp [Array.make, Slice.drop, List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_take, if_pos (by simpa using hi), List.getElem?_drop,
    List.getElem?_eq_getElem (by scalar_tac)]
  rfl

/-- What the word loop keeps: `len` within the octets, and the prefix length `len` plus the
prefix length of the octets from `len`. -/
def TextInv (s : Slice Std.U8) (m : Nat) : Prop :=
  m ≤ s.length ∧
    (s.val.takeWhile flowIsText).length = m + ((s.val.drop m).takeWhile flowIsText).length

theorem lanes_eq : dirclient.LANES = 8#usize := by unfold dirclient.LANES; rfl

theorem text_len_body_spec (s : Slice Std.U8) (len : Std.Usize) (hI : TextInv s len.val) :
    dirclient.text_len_loop.body s len ⦃ r => match r with
      | .done m => TextInv s m.val
      | .cont len' => TextInv s len'.val ∧ s.length - len'.val < s.length - len.val ⦄ := by
  unfold dirclient.text_len_loop.body
  by_cases h8 : len.val + 8 ≤ s.length
  · have h8' : len.val + 8 ≤ s.val.length := h8
    obtain ⟨x, hx, hl⟩ := lanes_at_some s len h8
    rw [hx]
    simp only [bind_ok]
    let w := (s.val.drop len.val).take 8
    have hw : w.length = 8 := by simp [w]; scalar_tac
    have hwget : ∀ i (hi : i < 8), w[i]'(by omega) = s.val[len.val + i]'(by scalar_tac) := by
      intro i hi; simp [w]
    let k := w.findIdx (fun b => !decide (Plain b.val))
    have hk : k ≤ 8 := by
      have := List.findIdx_le_length (xs := w) (p := fun b : Std.U8 => !decide (Plain b.val))
      omega
    have hp : ∀ i (hi : i < k), Plain (w[i]'(by omega)).val := by
      intro i hi
      have := List.not_of_lt_findIdx (p := fun b : Std.U8 => !decide (Plain b.val)) hi
      simpa using this
    have hpx : ∀ i < k, Plain (lane x.val i) := by
      intro i hi; rw [hl i (by omega), ← hwget i (by omega)]; exact hp i hi
    obtain ⟨c, hc, hlow, hoff, hbit⟩ := controls_first x k hk hpx
    rw [hc]
    simp only [bind_ok]
    have htext : ∀ i (hi : i < k),
        flowIsText ((s.val.drop len.val)[i]'(by simp; omega)) = true := by
      intro i hi
      have := plain_text _ (hp i hi)
      simpa [w] using this
    have hskip := takeWhile_skip (s.val.drop len.val) k (by simp; omega) htext
    obtain ⟨hIl, hIp⟩ := hI
    rcases Nat.lt_or_ge k 8 with hk8 | hk8
    · have hnp : ¬ Plain (lane x.val k) := by
        rw [hl k hk8, ← hwget k hk8]
        have := List.findIdx_getElem (p := fun b : Std.U8 => !decide (Plain b.val))
          (w := by rw [hw]; exact hk8)
        simpa using this
      have hb := hbit hk8 hnp
      have hc0 : c ≠ 0#u64 := by
        intro h0; rw [h0] at hb; simp at hb
      have htz : trailingFrom c.val 64 0 = 8 * k + 7 :=
        trailingFrom_eq c.val (8 * k + 7) 64 0 (by omega) (by omega)
          (fun q _ hq => if h : q < 8 * k then hlow q h else hoff q (by omega)) hb
      simp only [hc0, bne_iff_ne, ne_eq, not_false_eq_true, ite_true,
        core.num.U64.trailing_zeros, htz, lanes_eq]
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = 8 * k + 7 := by
        have hk7 : 8 * k + 7 < 2 ^ 32 := by omega
        have hp2 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> simp [h]
        rw [hi1]; simp [UScalar.val, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = k := by rw [hi2, hi1v]; omega
      step as ⟨len1, hlen1'⟩
      have hlen1 : len1.val = len.val + k := by rw [hlen1', hi2v]
      refine ⟨by rw [hlen1]; omega, ?_⟩
      rw [hlen1, hIp, hskip, List.drop_drop]
      omega
    · have hk8' : k = 8 := by omega
      have hc0 : c = 0#u64 := by
        apply UScalar.eq_of_val_eq
        apply Nat.eq_of_testBit_eq
        intro q
        rw [show (0#u64 : Std.U64).val = 0 from rfl, Nat.zero_testBit]
        rcases Nat.lt_or_ge q 64 with hq | hq
        · exact hlow q (by omega)
        · exact tb_high c q hq
      simp only [hc0, bne_self_eq_false, Bool.false_eq_true, ite_false, lanes_eq]
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [len1_post, hIp, hskip, hk8', List.drop_drop]
      omega
  · rw [lanes_at_none s len (by omega)]
    simp only [bind_ok, WP.spec_ok]
    exact hI

theorem text_len_loop_spec (s : Slice Std.U8) (len : Std.Usize) (hI : TextInv s len.val) :
    dirclient.text_len_loop len s ⦃ m => TextInv s m.val ⦄ := by
  unfold dirclient.text_len_loop
  apply loop.spec_decr_nat (fun len : Std.Usize => s.length - len.val)
    (fun len => TextInv s len.val)
  · intro len h
    apply WP.spec_mono (text_len_body_spec s len h)
    intro r hr
    cases r <;> exact hr
  · exact hI

/-- `text_len` is the length of the longest prefix whose octets pass `is_text`. -/
theorem text_len_spec (s : Slice Std.U8) :
    dirclient.text_len s ⦃ n => n.val = (s.val.takeWhile flowIsText).length ⦄ := by
  unfold dirclient.text_len
  apply WP.spec_bind (text_len_loop_spec s 0#usize ⟨by simp, by simp⟩)
  intro m ⟨hm, hpre⟩
  have hle : m ≤ s.length := by scalar_tac
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, hle, ite_true, bind_ok,
    core.option.Option.unwrap_or_default, core.slice.Slice.iter]
  have hf : ∀ x, dirclient.text_len.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
      () x = ok (!flowIsText x, ()) := by
    intro x
    simp [dirclient.text_len.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut,
      is_text_flow]
  step with position_spec dirclient.text_len.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
    (fun b => !flowIsText b) () hf (s.drop m) as ⟨o, it, ho⟩
  have hl := unwrap_len (s.drop m) _ o ho
  simp only [lift, bind_ok]
  have hfi : ((s.drop m).val.findIdx fun b => !flowIsText b) =
      ((s.val.drop m.val).takeWhile flowIsText).length := by
    rw [← findIdx_not]; simp
  have hlen : ((s.val.drop m.val).takeWhile flowIsText).length ≤ s.length - m.val := by
    have := (List.takeWhile_prefix (p := flowIsText) (l := s.val.drop m.val)).length_le
    simp at this; exact this
  step*

/-- `controls` on `"GET /\r\n\t"` flags the CR (lane 5) first. -/
example : ∃ c, dirclient.controls 0x090a0d2f20544547#u64 = ok c ∧ tz c.val / 8 = 5 := by
  obtain ⟨c, hc, hlow', hoff', hbit⟩ :=
    controls_first 0x090a0d2f20544547#u64 5 (by omega) (by decide)
  refine ⟨c, hc, ?_⟩
  have hb := hbit (by omega) (by decide)
  unfold tz
  rw [trailingFrom_eq c.val 47 64 0 (by omega) (by omega)
    (fun q _ hq => if h : q < 40 then hlow' q h else hoff' q (by omega)) hb]

/-- `"Host: a\tb\r"`: the word loop stops at the tab in lane 7, the octet scan passes it and the
`b`, and `text_len` returns 9. -/
example : dirclient.text_len (Slice.from [72#u8, 111#u8, 115#u8, 116#u8, 58#u8, 32#u8, 97#u8,
    9#u8, 98#u8, 13#u8] (by simp; scalar_tac)) ⦃ n => n.val = 9 ⦄ := by
  apply WP.spec_mono (text_len_spec _)
  intro n h
  rw [h]; decide

end AnonRpcTor.Proofs.TextLen
