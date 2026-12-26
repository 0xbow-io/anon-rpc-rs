/-
The word arithmetic of the text scan and the parser, proved on the extracted code against what it
means octet by octet: `scan::first_escape` answers the index of a word's first octet that stops a
string, `read::eight_digits` the value of eight digits or `None` where one isn't a digit, and
`read::word_hit` whether a key's text spells a predicted name's words.
-/
module
public import Json.Funs
public import Json.Proofs.Scan
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result

/-- An octet that a JSON string can't hold as it is (RFC 8259, section 7): a control character, the
quotation mark or the reverse solidus. -/
def json.scan.Stops (b : Std.U8) : Bool :=
  decide (b.val < 32 ∨ b.val = 34 ∨ b.val = 92)

/-- The index of the word's first octet that stops a string, if any. -/
def json.scan.firstEscapeSpec (word : Array Std.U8 8#usize) : Result (Option Std.Usize) :=
  ok (match h : word.val.findIdx? json.scan.Stops with
    | some i => some (.ofNatCore i (by
        have := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
        have hl : word.val.length = 8 := by simp
        have := Usize.cMax_bound
        scalar_tac))
    | none => none)

/-- The value of eight decimal digits, the first the most significant. -/
def json.eightValue (ds : List Nat) : Nat := ds.foldl (fun v d => v * 10 + (d - 0x30)) 0

/-- The eight octets of `word`, little-endian: the first in its lowest octet. -/
def json.wordOctets (word : Nat) : List Nat := (List.range 8).map fun i => word / 256 ^ i % 256

/-- The value of the word's eight octets read as decimal digits, the first in its lowest octet, or
`None` where one isn't a digit. -/
def json.read.eightDigitsSpec (word : Std.U64) : Result (Option Std.U64) :=
  ok (if (json.wordOctets word.val).all (fun b => 0x30 ≤ b ∧ b ≤ 0x39)
    then some ⟨BitVec.ofNat 64 (json.eightValue (json.wordOctets word.val))⟩ else none)

/-- What `word_hit` answers of a key's text at `start`: a length `q` of 1 to 16, and for `q` up to
8 the text's first `q` octets, a missing one read as zero, against the first word's, whose other
octets are zero; past 8, the text's 8 octets at `start` against the first word and its 8 ending
`q` octets in against the second. -/
def json.wordHit (src : List Std.U8) (start q : Nat) (first last : List Std.U8) : Prop :=
  1 ≤ q ∧ q ≤ 16 ∧ start < src.length ∧
    if q ≤ 8 then
      ∀ i < 8, if i < q then src.getD (start + i) 0#u8 = first.getD i 0#u8
        else first.getD i 0#u8 = 0#u8
    else
      start + q ≤ src.length ∧ ∀ i < 8, src.getD (start + i) 0#u8 = first.getD i 0#u8 ∧
        src.getD (start + q - 8 + i) 0#u8 = last.getD i 0#u8

instance (src : List Std.U8) (start q : Nat) (first last : List Std.U8) :
    Decidable (json.wordHit src start q first last) := by
  unfold json.wordHit; infer_instance

namespace json.words
open json.scan

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => rw [bind_vis] at h; exact absurd h vis_not_ok
  | div => rw [bind_div] at h; exact absurd h div_not_ok

/-- Octet `i` of `x`, little-endian. -/
def byteAt (x i : Nat) : Nat := x / 2 ^ (8 * i) % 256

theorem byteAt_testBit (x i k : Nat) :
    (byteAt x i).testBit k = (decide (k < 8) && x.testBit (8 * i + k)) := by
  unfold byteAt
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rw [Nat.add_comm k]

theorem byteAt_land (x y i : Nat) : byteAt (x &&& y) i = byteAt x i &&& byteAt y i := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [byteAt_testBit, Nat.testBit_land]
  cases decide (k < 8) <;> simp

theorem byteAt_lor (x y i : Nat) : byteAt (x ||| y) i = byteAt x i ||| byteAt y i := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [byteAt_testBit, Nat.testBit_lor]
  cases decide (k < 8) <;> simp

theorem byteAt_xor (x y i : Nat) : byteAt (x ^^^ y) i = byteAt x i ^^^ byteAt y i := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [byteAt_testBit, Nat.testBit_xor]
  cases decide (k < 8) <;> simp

theorem byteAt_lt (x i : Nat) : byteAt x i < 256 := Nat.mod_lt _ (by decide)

theorem byteAt_sub (a b i : Nat) (hi : i < 8) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    byteAt ((a + 2 ^ 64 - b) % 2 ^ 64) i =
      (byteAt a i + 256 - byteAt b i - (if a % 2 ^ (8 * i) < b % 2 ^ (8 * i) then 1 else 0)) % 256 := by
  unfold byteAt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp only [Nat.mul_zero, Nat.mul_one, Nat.reducePow, Nat.reduceMul] <;> split <;> omega

theorem byteAt_not (a i : Nat) (hi : i < 8) (ha : a < 2 ^ 64) :
    byteAt (2 ^ 64 - 1 - a) i = 255 - byteAt a i := by
  unfold byteAt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp only [Nat.mul_zero, Nat.mul_one, Nat.reducePow, Nat.reduceMul] <;> omega

theorem byteAt_const_all : ∀ c < 256, ∀ i < 8, byteAt (0x0101010101010101 * c) i = c := by
  decide +kernel

theorem byteAt_const (c i : Nat) (hi : i < 8) (hc : c < 256) :
    byteAt (0x0101010101010101 * c) i = c := byteAt_const_all c hc i hi

theorem mod_succ_bytes (x j : Nat) :
    x % 2 ^ (8 * (j + 1)) = x % 2 ^ (8 * j) + 2 ^ (8 * j) * byteAt x j := by
  rw [show 8 * (j + 1) = 8 * j + 8 by omega, Nat.pow_add, Nat.mod_mul]
  rfl

theorem low_le {x y : Nat} : ∀ j, (∀ i < j, byteAt y i ≤ byteAt x i) →
    y % 2 ^ (8 * j) ≤ x % 2 ^ (8 * j)
  | 0, _ => by simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one]; exact Nat.le_refl _
  | j + 1, h => by
    rw [mod_succ_bytes x j, mod_succ_bytes y j]
    have := low_le j (fun i hi => h i (by omega))
    have := Nat.mul_le_mul_left (2 ^ (8 * j)) (h j (by omega))
    omega

theorem zero_of_bytes {x : Nat} (hx : x < 2 ^ 64) (h : ∀ i < 8, byteAt x i = 0) : x = 0 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [byteAt, Nat.mul_zero, Nat.mul_one, Nat.reducePow, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- The octets that stop a string, as numbers. -/
def stops (b : Nat) : Bool := decide (b < 32 ∨ b = 34 ∨ b = 92)

/-- `first_escape`'s word arithmetic, on the number the word's octets spell. -/
def feFound (w : Nat) : Nat :=
  let C := ((w + 2 ^ 64 - 0x0101010101010101 * 32) % 2 ^ 64) &&& (2 ^ 64 - 1 - w)
  let q := w ^^^ (0x0101010101010101 * 34)
  let Q := ((q + 2 ^ 64 - 0x0101010101010101 * 1) % 2 ^ 64) &&& (2 ^ 64 - 1 - q)
  let b := w ^^^ (0x0101010101010101 * 92)
  let B := ((b + 2 ^ 64 - 0x0101010101010101 * 1) % 2 ^ 64) &&& (2 ^ 64 - 1 - b)
  (C ||| Q ||| B) &&& (0x0101010101010101 * 128)

/-- What `feFound` makes of one octet, with nothing borrowed from below. -/
def feByte (b : Nat) : Nat :=
  ((((b + 256 - 32) % 256) &&& (255 - b)) |||
    ((((b ^^^ 34) + 256 - 1) % 256) &&& (255 - (b ^^^ 34))) |||
    ((((b ^^^ 92) + 256 - 1) % 256) &&& (255 - (b ^^^ 92)))) &&& 128

theorem feByte_eq : ∀ b < 256, feByte b = if stops b then 128 else 0 := by decide +kernel

theorem xor_ne_zero : ∀ b < 256, ∀ c < 256, b ≠ c → 1 ≤ b ^^^ c := by decide +kernel

theorem byteAt_feFound {w : Nat} (hw : w < 2 ^ 64) {j : Nat} (hj : j < 8)
    (hpre : ∀ i < j, stops (byteAt w i) = false) : byteAt (feFound w) j = feByte (byteAt w j) := by
  have hO : ∀ c < 256, 0x0101010101010101 * c < 2 ^ 64 := fun c hc => by omega
  have hq : w ^^^ (0x0101010101010101 * 34) < 2 ^ 64 := Nat.xor_lt_two_pow hw (hO 34 (by decide))
  have hb : w ^^^ (0x0101010101010101 * 92) < 2 ^ 64 := Nat.xor_lt_two_pow hw (hO 92 (by decide))
  have hC : ¬ w % 2 ^ (8 * j) < (0x0101010101010101 * 32) % 2 ^ (8 * j) := by
    apply Nat.not_lt.mpr
    apply low_le j
    intro i hi
    rw [byteAt_const 32 i (by omega) (by decide)]
    have := hpre i hi
    simp only [stops, decide_eq_false_iff_not] at this
    omega
  have hX : ∀ c, c < 256 → c ≠ 32 → (∀ i < j, byteAt w i ≠ c) →
      ¬ (w ^^^ (0x0101010101010101 * c)) % 2 ^ (8 * j) < (0x0101010101010101 * 1) % 2 ^ (8 * j) := by
    intro c hc _ hne
    apply Nat.not_lt.mpr
    apply low_le j
    intro i hi
    rw [byteAt_const 1 i (by omega) (by decide), byteAt_xor, byteAt_const c i (by omega) hc]
    exact xor_ne_zero _ (byteAt_lt w i) c hc (hne i hi)
  have hQ := hX 34 (by decide) (by decide) (fun i hi h => by
    have := hpre i hi; rw [h] at this; exact absurd this (by decide))
  have hB := hX 92 (by decide) (by decide) (fun i hi h => by
    have := hpre i hi; rw [h] at this; exact absurd this (by decide))
  unfold feFound
  simp only []
  rw [byteAt_land, byteAt_lor, byteAt_lor, byteAt_land, byteAt_land, byteAt_land,
    byteAt_sub _ _ _ hj hw (hO 32 (by decide)), byteAt_sub _ _ _ hj hq (hO 1 (by decide)),
    byteAt_sub _ _ _ hj hb (hO 1 (by decide)), byteAt_not _ _ hj hw, byteAt_not _ _ hj hq,
    byteAt_not _ _ hj hb, ite_cond_eq_false _ _ (eq_false hC), ite_cond_eq_false _ _ (eq_false hQ), ite_cond_eq_false _ _ (eq_false hB), byteAt_xor, byteAt_xor,
    byteAt_const 32 j hj (by decide), byteAt_const 1 j hj (by decide),
    byteAt_const 34 j hj (by decide), byteAt_const 92 j hj (by decide),
    byteAt_const 128 j hj (by decide)]
  rfl

theorem trailingFrom_eq (x : Nat) : ∀ d n i, d < n → (∀ j < d, x.testBit (i + j) = false) →
    x.testBit (i + d) = true → trailingFrom x n i = i + d
  | 0, n + 1, i, _, _, hd => by simp only [Nat.add_zero] at hd; simp [trailingFrom, hd]
  | d + 1, n + 1, i, hdn, hlow, hd => by
    have h0 := hlow 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [trailingFrom, h0, Bool.false_eq_true, ite_false]
    rw [trailingFrom_eq x d n (i + 1) (by omega) (fun j hj => by
      have := hlow (j + 1) (by omega); rwa [show i + (j + 1) = i + 1 + j by omega] at this)
      (by rwa [show i + (d + 1) = i + 1 + d by omega] at hd)]
    omega

theorem ones_eq : scan.first_escape.ONES = ok 72340172838076673#u64 := by
  unfold scan.first_escape.ONES; rfl
theorem high_eq : scan.first_escape.HIGH = ok 9259542123273814144#u64 := by
  unfold scan.first_escape.HIGH; rw [ones_eq, bind_ok]
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  rw [if_pos (by decide), if_pos (by decide)]
  rfl
theorem m32 : (72340172838076673#u64 : Std.U64) * 32#u64 = ok 2314885530818453536#u64 := by rfl
theorem m34 : (72340172838076673#u64 : Std.U64) * 34#u64 = ok 2459565876494606882#u64 := by rfl
theorem m92 : (72340172838076673#u64 : Std.U64) * 92#u64 = ok 6655295901103053916#u64 := by rfl

theorem byteAt_word (word : Array Std.U8 8#usize) (i : Nat) (hi : i < 8) :
    byteAt (core.num.U64.from_le_bytes word).val i = (word.val[i]!).val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [byteAt_testBit]
  have hlen : word.val.length = 8 := by simp
  by_cases hk : k < 8
  · simp only [hk, decide_true, Bool.true_and]
    show (core.num.U64.from_le_bytes word).bv.toNat.testBit (8 * i + k) = _
    rw [← BitVec.getElem!_eq_testBit_toNat]
    simp only [core.num.U64.from_le_bytes]
    erw [BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
    rw [show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]
    rw [List.getElem!_map_eq _ _ _ (by omega)]
    · rfl
    · simp
  · simp only [hk, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    have : (word.val[i]!).val < 2 ^ 8 := (word.val[i]!).hBounds
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

theorem val_not64 (x : Std.U64) : (~~~x).val = 2 ^ 64 - 1 - x.val := by
  show (~~~x.bv).toNat = _
  rw [BitVec.toNat_not]; rfl

theorem val_wsub64 (x y : Std.U64) :
    (core.num.U64.wrapping_sub x y).val = (x.val + 2 ^ 64 - y.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_sub_val_eq]
  have := y.hBounds
  have : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
  rw [this]; congr 1; simp only [UScalarTy.U64_numBits_eq] at *; omega

theorem found_val (c : Std.U64) :
    (((core.num.U64.wrapping_sub c 2314885530818453536#u64 &&& ~~~c) |||
      (core.num.U64.wrapping_sub (c ^^^ 2459565876494606882#u64) 72340172838076673#u64 &&&
        ~~~(c ^^^ 2459565876494606882#u64)) |||
      (core.num.U64.wrapping_sub (c ^^^ 6655295901103053916#u64) 72340172838076673#u64 &&&
        ~~~(c ^^^ 6655295901103053916#u64))) &&& 9259542123273814144#u64).val = feFound c.val := by
  simp only [UScalar.val_and, UScalar.val_or, UScalar.val_xor, val_not64, val_wsub64]
  rfl

theorem feFound_lt (w : Nat) : feFound w < 2 ^ 64 := by
  unfold feFound
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem stops_word (word : Array Std.U8 8#usize) (i : Nat) (hi : i < 8) :
    stops (byteAt (core.num.U64.from_le_bytes word).val i) = json.scan.Stops (word.val[i]'(by simp; omega)) := by
  rw [byteAt_word word i hi]
  have : word.val[i]! = word.val[i]'(by simp; omega) := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
  rw [this]; rfl

theorem testBit_bytes (x m : Nat) : x.testBit m = (byteAt x (m / 8)).testBit (m % 8) := by
  rw [byteAt_testBit]
  simp only [Nat.mod_lt _ (by decide : 8 > 0), decide_true, Bool.true_and]
  congr 1; omega

/-- **`first_escape` is its statement.** The word arithmetic of `scan::first_escape` answers the
index of the word's first octet that stops a string. -/
theorem feImpl_eq (word : Array Std.U8 8#usize) : scan.first_escape word = scan.firstEscapeSpec word := by
  have hlen : word.val.length = 8 := by simp
  unfold scan.firstEscapeSpec
  split
  all_goals unfold scan.first_escape
  all_goals simp only [lift, bind_ok, ones_eq, m32, m34, m92, high_eq]
  all_goals generalize hc : core.num.U64.from_le_bytes word = c
  all_goals have hw : c.val < 2 ^ 64 := c.hBounds
  all_goals have hst : ∀ i (hi : i < 8), stops (byteAt c.val i) = json.scan.Stops (word.val[i]'(by omega)) := (fun i hi => by rw [← hc]; exact stops_word word i hi)
  · rename_i k hk
    obtain ⟨hk1, hstop, hpre⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    have hk8 : k < 8 := by omega
    have hpre' : ∀ i < k, stops (byteAt c.val i) = false := fun i hi => by
      rw [hst i (by omega)]; simpa using hpre i hi
    have hb : ∀ i, i ≤ k → byteAt (feFound c.val) i = if i = k then 128 else 0 := by
      intro i hi
      rw [byteAt_feFound hw (by omega) (fun j hj => hpre' j (by omega)), feByte_eq _ (byteAt_lt _ _)]
      by_cases hik : i = k
      · subst hik; rw [hst i hk8]; simp [hstop]
      · rw [hpre' i (by omega)]; simp [hik]
    have hne : ¬ (((core.num.U64.wrapping_sub c 2314885530818453536#u64 &&& ~~~c) |||
      (core.num.U64.wrapping_sub (c ^^^ 2459565876494606882#u64) 72340172838076673#u64 &&&
        ~~~(c ^^^ 2459565876494606882#u64)) |||
      (core.num.U64.wrapping_sub (c ^^^ 6655295901103053916#u64) 72340172838076673#u64 &&&
        ~~~(c ^^^ 6655295901103053916#u64))) &&& 9259542123273814144#u64) = 0#u64 := by
      intro h
      have := congrArg UScalar.val h
      rw [found_val] at this
      have := hb k le_rfl
      simp_all [byteAt]
    rw [if_neg hne]
    simp only [core.num.U64.trailing_zeros, found_val, bind_ok]
    have hF0 : feFound c.val ≠ 0 := by
      intro h; have := hb k le_rfl; rw [h] at this; simp [byteAt] at this
    have htz : trailingFrom (feFound c.val) 64 0 = 8 * k + 7 := by
      rw [trailingFrom_eq _ (8 * k + 7) 64 0 (by omega)]
      · omega
      · intro j hj
        rw [testBit_bytes, Nat.zero_add, hb (j / 8) (by omega)]
        by_cases h : j / 8 = k
        · rw [if_pos h]
          have : j % 8 < 7 := by omega
          have hj7 : j % 8 = 0 ∨ j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 3 ∨ j % 8 = 4 ∨ j % 8 = 5 ∨ j % 8 = 6 := by omega
          rcases hj7 with h | h | h | h | h | h | h <;> rw [h] <;> decide
        · rw [if_neg h]; simp
      · rw [testBit_bytes, Nat.zero_add, show (8 * k + 7) / 8 = k by omega,
          show (8 * k + 7) % 8 = 7 by omega, hb k le_rfl, if_pos rfl]
        decide
    simp only [htz]
    have hcv : (UScalar.cast UScalarTy.Usize (⟨BitVec.ofNat 32 (8 * k + 7)⟩ : Std.U32)).val = 8 * k + 7 := by
      rw [UScalar.cast_val_eq]
      have : (⟨BitVec.ofNat 32 (8 * k + 7)⟩ : Std.U32).val = 8 * k + 7 := by
        show (BitVec.ofNat 32 (8 * k + 7)).toNat = _
        rw [BitVec.toNat_ofNat]; omega
      rw [this, UScalarTy.Usize_numBits_eq]
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (UScalar.cast UScalarTy.Usize (⟨BitVec.ofNat 32 (8 * k + 7)⟩ : Std.U32)) (y := 8#usize) (by decide)
    rw [hq, bind_ok]
    congr 2
    apply UScalar.eq_of_val_eq
    rw [hqv, hcv]
    simp; omega
  · rename_i hk
    have hall : ∀ i < 8, stops (byteAt c.val i) = false := by
      intro i hi
      rw [hst i hi]
      have := List.findIdx?_eq_none_iff.mp hk (word.val[i]'(by omega)) (List.getElem_mem _)
      simpa using this
    have h0 : feFound c.val = 0 := by
      apply zero_of_bytes (feFound_lt _)
      intro i hi
      rw [byteAt_feFound hw hi (fun j hj => hall j (by omega)), feByte_eq _ (byteAt_lt _ _),
        hall i hi]
      rfl
    have : (((core.num.U64.wrapping_sub c 2314885530818453536#u64 &&& ~~~c) |||
      (core.num.U64.wrapping_sub (c ^^^ 2459565876494606882#u64) 72340172838076673#u64 &&&
        ~~~(c ^^^ 2459565876494606882#u64)) |||
      (core.num.U64.wrapping_sub (c ^^^ 6655295901103053916#u64) 72340172838076673#u64 &&&
        ~~~(c ^^^ 6655295901103053916#u64))) &&& 9259542123273814144#u64) = 0#u64 := by
      apply UScalar.eq_of_val_eq
      rw [found_val, h0]; rfl
    rw [ite_cond_eq_true _ _ (eq_true this)]

theorem byteAt_add (a b i : Nat) (hi : i < 8) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    byteAt ((a + b) % 2 ^ 64) i =
      (byteAt a i + byteAt b i + (if 2 ^ (8 * i) ≤ a % 2 ^ (8 * i) + b % 2 ^ (8 * i) then 1 else 0)) % 256 := by
  unfold byteAt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp only [Nat.mul_zero, Nat.mul_one, Nat.reducePow, Nat.reduceMul] <;> split <;> omega

theorem low_add {x y : Nat} : ∀ j, (∀ i < j, byteAt x i + byteAt y i ≤ 255) →
    x % 2 ^ (8 * j) + y % 2 ^ (8 * j) < 2 ^ (8 * j)
  | 0, _ => by simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one]; decide
  | j + 1, h => by
    rw [mod_succ_bytes x j, mod_succ_bytes y j]
    have := low_add j (fun i hi => h i (by omega))
    have h2 := Nat.mul_le_mul_left (2 ^ (8 * j)) (h j (by omega))
    rw [show 8 * (j + 1) = 8 * j + 8 by omega, Nat.pow_add]
    rw [Nat.mul_add] at h2
    omega

theorem eq_of_bytes {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i < 8, byteAt x i = byteAt y i) :
    x = y := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [byteAt, Nat.mul_zero, Nat.mul_one, Nat.reducePow, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- The digit test of `eight_digits`, on numbers. -/
def edCheck (w : Nat) : Nat :=
  ((w ^^^ 0x3030303030303030) ||| (((w ^^^ 0x3030303030303030) + 0x0606060606060606) % 2 ^ 64)) &&&
    0xF0F0F0F0F0F0F0F0

def isDig (b : Nat) : Bool := decide (0x30 ≤ b ∧ b ≤ 0x39)

theorem ed_byte : ∀ b < 256, ((b ^^^ 0x30) ||| ((b ^^^ 0x30) + 6) % 256) &&& 0xF0 = 0 ↔ isDig b = true := by
  decide +kernel

theorem dig_small : ∀ b < 256, isDig b = true → (b ^^^ 0x30) + 6 ≤ 255 := by decide +kernel

theorem byteAt_edCheck {w : Nat} (hw : w < 2 ^ 64) {j : Nat} (hj : j < 8)
    (hpre : ∀ i < j, isDig (byteAt w i) = true) :
    byteAt (edCheck w) j = ((byteAt w j ^^^ 0x30) ||| ((byteAt w j ^^^ 0x30) + 6) % 256) &&& 0xF0 := by
  have hz : w ^^^ 0x3030303030303030 < 2 ^ 64 := Nat.xor_lt_two_pow hw (by decide)
  have hc : ¬ 2 ^ (8 * j) ≤ (w ^^^ 0x3030303030303030) % 2 ^ (8 * j) + 0x0606060606060606 % 2 ^ (8 * j) := by
    apply Nat.not_le.mpr
    apply low_add j
    intro i hi
    rw [show (0x0606060606060606 : Nat) = 0x0101010101010101 * 6 from rfl, byteAt_const 6 i (by omega) (by decide),
      show (0x3030303030303030 : Nat) = 0x0101010101010101 * 48 from rfl, byteAt_xor,
      byteAt_const 48 i (by omega) (by decide)]
    exact dig_small _ (byteAt_lt _ _) (hpre i hi)
  unfold edCheck
  rw [byteAt_land, byteAt_lor, byteAt_add _ _ _ hj hz (by decide), ite_cond_eq_false _ _ (eq_false hc), byteAt_xor,
    show (0x0606060606060606 : Nat) = 0x0101010101010101 * 6 from rfl, byteAt_const 6 j hj (by decide),
    show (0x3030303030303030 : Nat) = 0x0101010101010101 * 48 from rfl,
    byteAt_const 48 j hj (by decide),
    show (0xF0F0F0F0F0F0F0F0 : Nat) = 0x0101010101010101 * 240 from rfl, byteAt_const 240 j hj (by decide)]

theorem edCheck_iff {w : Nat} (hw : w < 2 ^ 64) : edCheck w = 0 ↔ ∀ i < 8, isDig (byteAt w i) = true := by
  constructor
  · intro h0
    have : ∀ j, j ≤ 8 → ∀ i < j, isDig (byteAt w i) = true := by
      intro j
      induction j with
      | zero => intro _ i hi; omega
      | succ j ih =>
        intro hj i hi
        have ih' := ih (by omega)
        by_cases hij : i < j
        · exact ih' i hij
        · have : i = j := by omega
          subst this
          have hb := byteAt_edCheck hw (by omega) ih'
          rw [h0, show byteAt 0 i = 0 by simp [byteAt]] at hb
          exact (ed_byte _ (byteAt_lt _ _)).mp (by rw [← hb])
    exact this 8 le_rfl
  · intro hall
    apply zero_of_bytes
    · unfold edCheck; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · intro i hi
      rw [byteAt_edCheck hw hi (fun j hj => hall j (by omega))]
      exact (ed_byte _ (byteAt_lt _ _)).mpr (hall i hi)

theorem recon {x : Nat} (hx : x < 2 ^ 64) :
    x = byteAt x 0 + 256 * byteAt x 1 + 65536 * byteAt x 2 + 16777216 * byteAt x 3 +
      4294967296 * byteAt x 4 + 1099511627776 * byteAt x 5 + 281474976710656 * byteAt x 6 +
      72057594037927936 * byteAt x 7 := by
  simp only [byteAt, Nat.mul_zero, Nat.mul_one, Nat.reducePow, Nat.reduceMul]
  omega

theorem land_bytes {x m : Nat} (hx : x < 2 ^ 64) (hm : m < 2 ^ 64) :
    x &&& m = (byteAt x 0 &&& byteAt m 0) + 256 * (byteAt x 1 &&& byteAt m 1) +
      65536 * (byteAt x 2 &&& byteAt m 2) + 16777216 * (byteAt x 3 &&& byteAt m 3) +
      4294967296 * (byteAt x 4 &&& byteAt m 4) + 1099511627776 * (byteAt x 5 &&& byteAt m 5) +
      281474976710656 * (byteAt x 6 &&& byteAt m 6) + 72057594037927936 * (byteAt x 7 &&& byteAt m 7) := by
  have h := recon (x := x &&& m) (Nat.lt_of_le_of_lt Nat.and_le_left hx)
  simp only [byteAt_land] at h
  exact h

theorem and255 (c : Nat) (hc : c < 256) : c &&& 255 = c := by
  have := Nat.and_two_pow_sub_one_eq_mod c 8
  simp only [Nat.reducePow, Nat.reduceSub] at this
  rw [this]; omega

/-- The number whose little-endian octets are `cs`. -/
def horner : List Nat → Nat
  | [] => 0
  | c :: cs => c + 256 * horner cs

theorem byteAt_horner_zero {c : Nat} (cs : List Nat) (hc : c < 256) : byteAt (horner (c :: cs)) 0 = c := by
  simp only [byteAt, horner, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

theorem byteAt_horner_succ {c : Nat} (cs : List Nat) (i : Nat) (hc : c < 256) :
    byteAt (horner (c :: cs)) (i + 1) = byteAt (horner cs) i := by
  simp only [byteAt, horner]
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  congr 2
  rw [show (2 : Nat) ^ 8 = 256 from rfl]
  omega

theorem byteAt_horner_nil (i : Nat) : byteAt (horner []) i = 0 := by simp [byteAt, horner]

theorem horner_lt8 {c0 c1 c2 c3 c4 c5 c6 c7 : Nat} (h0 : c0 < 256) (h1 : c1 < 256) (h2 : c2 < 256)
    (h3 : c3 < 256) (h4 : c4 < 256) (h5 : c5 < 256) (h6 : c6 < 256) (h7 : c7 < 256) :
    horner [c0, c1, c2, c3, c4, c5, c6, c7] < 2 ^ 64 := by
  simp only [horner]; omega

theorem land_horner8 {c0 c1 c2 c3 c4 c5 c6 c7 m0 m1 m2 m3 m4 m5 m6 m7 : Nat}
    (h0 : c0 < 256) (h1 : c1 < 256) (h2 : c2 < 256) (h3 : c3 < 256) (h4 : c4 < 256) (h5 : c5 < 256)
    (h6 : c6 < 256) (h7 : c7 < 256) (g0 : m0 < 256) (g1 : m1 < 256) (g2 : m2 < 256) (g3 : m3 < 256)
    (g4 : m4 < 256) (g5 : m5 < 256) (g6 : m6 < 256) (g7 : m7 < 256) :
    horner [c0, c1, c2, c3, c4, c5, c6, c7] &&& horner [m0, m1, m2, m3, m4, m5, m6, m7] =
      horner [c0 &&& m0, c1 &&& m1, c2 &&& m2, c3 &&& m3, c4 &&& m4, c5 &&& m5, c6 &&& m6, c7 &&& m7] := by
  have l : ∀ a b, a < 256 → a &&& b < 256 := fun a b ha => Nat.lt_of_le_of_lt Nat.and_le_left ha
  apply eq_of_bytes (Nat.lt_of_le_of_lt Nat.and_le_left (horner_lt8 h0 h1 h2 h3 h4 h5 h6 h7))
    (horner_lt8 (l _ _ h0) (l _ _ h1) (l _ _ h2) (l _ _ h3) (l _ _ h4) (l _ _ h5) (l _ _ h6) (l _ _ h7))
  intro i hi
  rw [byteAt_land]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp only [byteAt_horner_succ _ _ h0, byteAt_horner_succ _ _ h1, byteAt_horner_succ _ _ h2,
    byteAt_horner_succ _ _ h3, byteAt_horner_succ _ _ h4, byteAt_horner_succ _ _ h5,
    byteAt_horner_succ _ _ h6, byteAt_horner_succ _ _ g0, byteAt_horner_succ _ _ g1,
    byteAt_horner_succ _ _ g2, byteAt_horner_succ _ _ g3, byteAt_horner_succ _ _ g4,
    byteAt_horner_succ _ _ g5, byteAt_horner_succ _ _ g6,
    byteAt_horner_succ _ _ (l _ _ h0), byteAt_horner_succ _ _ (l _ _ h1), byteAt_horner_succ _ _ (l _ _ h2),
    byteAt_horner_succ _ _ (l _ _ h3), byteAt_horner_succ _ _ (l _ _ h4), byteAt_horner_succ _ _ (l _ _ h5),
    byteAt_horner_succ _ _ (l _ _ h6),
    byteAt_horner_zero _ h0, byteAt_horner_zero _ h1, byteAt_horner_zero _ h2, byteAt_horner_zero _ h3,
    byteAt_horner_zero _ h4, byteAt_horner_zero _ h5, byteAt_horner_zero _ h6, byteAt_horner_zero _ h7,
    byteAt_horner_zero _ g0, byteAt_horner_zero _ g1, byteAt_horner_zero _ g2, byteAt_horner_zero _ g3,
    byteAt_horner_zero _ g4, byteAt_horner_zero _ g5, byteAt_horner_zero _ g6, byteAt_horner_zero _ g7,
    byteAt_horner_zero _ (l _ _ h0), byteAt_horner_zero _ (l _ _ h1), byteAt_horner_zero _ (l _ _ h2),
    byteAt_horner_zero _ (l _ _ h3), byteAt_horner_zero _ (l _ _ h4), byteAt_horner_zero _ (l _ _ h5),
    byteAt_horner_zero _ (l _ _ h6), byteAt_horner_zero _ (l _ _ h7)]

/-- The digit arithmetic of `eight_digits`, on eight digits `d0`…`d7`, the first lowest. -/
theorem ed_value (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) (h0 : d0 ≤ 9) (h1 : d1 ≤ 9) (h2 : d2 ≤ 9) (h3 : d3 ≤ 9)
    (h4 : d4 ≤ 9) (h5 : d5 ≤ 9) (h6 : d6 ≤ 9) (h7 : d7 ≤ 9) (D : Nat)
    (hD : D = horner [d0, d1, d2, d3, d4, d5, d6, d7]) :
    D * 10 < 2 ^ 64 ∧ D * 10 + D / 256 < 2 ^ 64 ∧
    ((D * 10 + D / 256) &&& 71777214294589695) * 100 < 2 ^ 64 ∧
    ((D * 10 + D / 256) &&& 71777214294589695) * 100 + ((D * 10 + D / 256) &&& 71777214294589695) / 65536 < 2 ^ 64 ∧
    ((((D * 10 + D / 256) &&& 71777214294589695) * 100 + ((D * 10 + D / 256) &&& 71777214294589695) / 65536) &&&
      281470681808895) * 10000 < 2 ^ 64 ∧
    ((((D * 10 + D / 256) &&& 71777214294589695) * 100 + ((D * 10 + D / 256) &&& 71777214294589695) / 65536) &&&
      281470681808895) * 10000 +
    ((((D * 10 + D / 256) &&& 71777214294589695) * 100 + ((D * 10 + D / 256) &&& 71777214294589695) / 65536) &&&
      281470681808895) / 4294967296 < 2 ^ 64 ∧
    (((((D * 10 + D / 256) &&& 71777214294589695) * 100 + ((D * 10 + D / 256) &&& 71777214294589695) / 65536) &&&
      281470681808895) * 10000 +
    ((((D * 10 + D / 256) &&& 71777214294589695) * 100 + ((D * 10 + D / 256) &&& 71777214294589695) / 65536) &&&
      281470681808895) / 4294967296) &&& 4294967295 =
      ((((((d0 * 10 + d1) * 10 + d2) * 10 + d3) * 10 + d4) * 10 + d5) * 10 + d6) * 10 + d7 := by
  simp only [horner] at hD
  have hdiv : D / 256 = horner [d1, d2, d3, d4, d5, d6, d7] := by simp only [horner]; omega
  have hX1e : D * 10 + D / 256 =
      horner [10 * d0 + d1, 10 * d1 + d2, 10 * d2 + d3, 10 * d3 + d4, 10 * d4 + d5, 10 * d5 + d6,
        10 * d6 + d7, 10 * d7] := by
    rw [hdiv]; simp only [horner]; omega
  have hP : (D * 10 + D / 256) &&& 71777214294589695 =
      (10 * d0 + d1) + 65536 * (10 * d2 + d3) + 4294967296 * (10 * d4 + d5) + 281474976710656 * (10 * d6 + d7) := by
    rw [hX1e, show (71777214294589695 : Nat) = horner [255, 0, 255, 0, 255, 0, 255, 0] from rfl,
      land_horner8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      and255 _ (by omega), and255 _ (by omega), and255 _ (by omega), and255 _ (by omega)]
    simp only [Nat.and_zero, horner]
    omega
  rw [hP]
  generalize hp0 : 10 * d0 + d1 = p0
  generalize hp1 : 10 * d2 + d3 = p1
  generalize hp2 : 10 * d4 + d5 = p2
  generalize hp3 : 10 * d6 + d7 = p3
  have hq0 : p0 ≤ 99 := by omega
  have hq1 : p1 ≤ 99 := by omega
  have hq2 : p2 ≤ 99 := by omega
  have hq3 : p3 ≤ 99 := by omega
  have hd2 : (p0 + 65536 * p1 + 4294967296 * p2 + 281474976710656 * p3) / 65536 =
      p1 + 65536 * p2 + 4294967296 * p3 := by omega
  rw [hd2]
  have l0 := Nat.mod_add_div (100 * p0 + p1) 256
  have l1 := Nat.mod_add_div (100 * p1 + p2) 256
  have l2 := Nat.mod_add_div (100 * p2 + p3) 256
  have l3 := Nat.mod_add_div (100 * p3) 256
  have r0 := Nat.mod_lt (100 * p0 + p1) (by decide : 256 > 0)
  have r1 := Nat.mod_lt (100 * p1 + p2) (by decide : 256 > 0)
  have r2 := Nat.mod_lt (100 * p2 + p3) (by decide : 256 > 0)
  have r3 := Nat.mod_lt (100 * p3) (by decide : 256 > 0)
  generalize (100 * p0 + p1) % 256 = a0 at l0 r0
  generalize (100 * p1 + p2) % 256 = a1 at l1 r1
  generalize (100 * p2 + p3) % 256 = a2 at l2 r2
  generalize (100 * p3) % 256 = a3 at l3 r3
  generalize (100 * p0 + p1) / 256 = b0 at l0
  generalize (100 * p1 + p2) / 256 = b1 at l1
  generalize (100 * p2 + p3) / 256 = b2 at l2
  generalize (100 * p3) / 256 = b3 at l3
  have hb0 : b0 < 256 := by omega
  have hb1 : b1 < 256 := by omega
  have hb2 : b2 < 256 := by omega
  have hb3 : b3 < 256 := by omega
  have hX2e : (p0 + 65536 * p1 + 4294967296 * p2 + 281474976710656 * p3) * 100 +
      (p1 + 65536 * p2 + 4294967296 * p3) = horner [a0, b0, a1, b1, a2, b2, a3, b3] := by
    simp only [horner]; omega
  have hF : ((p0 + 65536 * p1 + 4294967296 * p2 + 281474976710656 * p3) * 100 +
      (p1 + 65536 * p2 + 4294967296 * p3)) &&& 281470681808895 =
      (100 * p0 + p1) + 4294967296 * (100 * p2 + p3) := by
    rw [hX2e, show (281470681808895 : Nat) = horner [255, 255, 0, 0, 255, 255, 0, 0] from rfl,
      land_horner8 r0 hb0 r1 hb1 r2 hb2 r3 hb3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      and255 _ r0, and255 _ hb0, and255 _ r2, and255 _ hb2]
    simp only [Nat.and_zero, horner]
    omega
  rw [hF]
  have hd : (100 * p0 + p1 + 4294967296 * (100 * p2 + p3)) / 4294967296 = 100 * p2 + p3 := by omega
  rw [hd]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have := Nat.and_two_pow_sub_one_eq_mod ((100 * p0 + p1 + 4294967296 * (100 * p2 + p3)) * 10000 +
    (100 * p2 + p3)) 32
  simp only [Nat.reducePow, Nat.reduceSub] at this
  rw [this]
  omega

theorem max255 : core.num.U64.MAX / 255#u64 = ok 72340172838076673#u64 := by rfl
theorem ez_eq : read.eight_digits.ZEROS = ok 3472328296227680304#u64 := by
  unfold read.eight_digits.ZEROS; rw [max255, bind_ok]; rfl
theorem eh_eq : read.eight_digits.HIGH_NIBBLES = ok 17361641481138401520#u64 := by
  unfold read.eight_digits.HIGH_NIBBLES; rw [max255, bind_ok]; rfl
theorem m6 : (72340172838076673#u64 : Std.U64) * 6#u64 = ok 434041037028460038#u64 := by rfl

theorem wordOctets_bytes (w : Nat) :
    json.wordOctets w = [byteAt w 0, byteAt w 1, byteAt w 2, byteAt w 3, byteAt w 4, byteAt w 5,
      byteAt w 6, byteAt w 7] := by
  rfl

theorem val_wadd64 (x y : Std.U64) :
    (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_add_val_eq]
  have : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
  rw [this]

theorem shr_ok (x : Std.U64) (s : Std.I32) (h0 : 0 ≤ s.val) (h1 : s.val < 64) :
    ∃ z, x >>> s = ok z ∧ z.val = x.val / 2 ^ s.toNat := by
  obtain ⟨z, hz, hv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec x s h0 (by simpa using h1))
  exact ⟨z, hz, by rw [hv, Nat.shiftRight_eq_div_pow]⟩

theorem dig_sub : ∀ b < 256, isDig b = true → b ^^^ 48 = b - 48 ∧ b - 48 ≤ 9 := by decide +kernel

theorem u64_mul {x y : Std.U64} (h : x.val * y.val < 2 ^ 64) : ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  obtain ⟨z, hz, hv⟩ := ok_of_spec (U64.mul_spec (x := x) (y := y) (by
    have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    rw [this]; omega))
  exact ⟨z, hz, hv⟩

theorem u64_add {x y : Std.U64} (h : x.val + y.val < 2 ^ 64) : ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := ok_of_spec (U64.add_spec (x := x) (y := y) (by
    have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    rw [this]; omega))
  exact ⟨z, hz, hv⟩

theorem all_bytes (w : Nat) :
    (json.wordOctets w).all (fun b => 0x30 ≤ b ∧ b ≤ 0x39) = true ↔ ∀ i < 8, isDig (byteAt w i) = true := by
  rw [wordOctets_bytes]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, isDig]
  constructor
  · intro h i hi
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals simp only [h, and_self]
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
    have h6 := h 6 (by decide); have h7 := h 7 (by decide)
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, and_self]

theorem edImpl_eq (word : Std.U64) : read.eight_digits word = read.eightDigitsSpec word := by
  have hw : word.val < 2 ^ 64 := word.hBounds
  unfold read.eight_digits read.eightDigitsSpec
  simp only [lift, bind_ok, ez_eq, eh_eq, max255, m6]
  have hi6 : ((word ^^^ 3472328296227680304#u64) |||
      core.num.U64.wrapping_add (word ^^^ 3472328296227680304#u64) 434041037028460038#u64) &&&
      17361641481138401520#u64 = ⟨BitVec.ofNat 64 (edCheck word.val)⟩ := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, UScalar.val_or, UScalar.val_xor, val_wadd64]
    show _ = (BitVec.ofNat 64 (edCheck word.val)).toNat
    rw [BitVec.toNat_ofNat]
    have : edCheck word.val < 2 ^ 64 := by unfold edCheck; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [Nat.mod_eq_of_lt this]; rfl
  rw [hi6]
  by_cases hall : ∀ i < 8, isDig (byteAt word.val i) = true
  · have h0 : edCheck word.val = 0 := (edCheck_iff hw).mpr hall
    rw [if_pos ((all_bytes _).mpr hall), h0]
    have hz : (⟨BitVec.ofNat 64 0⟩ : Std.U64) = 0#u64 := rfl
    simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    generalize hdg : word ^^^ 3472328296227680304#u64 = dg
    have hdv : dg.val = word.val ^^^ 3472328296227680304 := by rw [← hdg]; rfl
    have hbd : ∀ i < 8, byteAt dg.val i = byteAt word.val i - 48 ∧ byteAt word.val i - 48 ≤ 9 := by
      intro i hi
      rw [hdv, show (3472328296227680304 : Nat) = 0x0101010101010101 * 48 from rfl, byteAt_xor,
        byteAt_const 48 i hi (by decide)]
      exact dig_sub _ (byteAt_lt _ _) (hall i hi)
    have hD : dg.val = horner [byteAt word.val 0 - 48, byteAt word.val 1 - 48, byteAt word.val 2 - 48,
        byteAt word.val 3 - 48, byteAt word.val 4 - 48, byteAt word.val 5 - 48, byteAt word.val 6 - 48,
        byteAt word.val 7 - 48] := by
      rw [recon dg.hBounds, (hbd 0 (by decide)).1, (hbd 1 (by decide)).1, (hbd 2 (by decide)).1,
        (hbd 3 (by decide)).1, (hbd 4 (by decide)).1, (hbd 5 (by decide)).1, (hbd 6 (by decide)).1,
        (hbd 7 (by decide)).1]
      simp only [horner]; omega
    obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := ed_value _ _ _ _ _ _ _ _ (hbd 0 (by decide)).2 (hbd 1 (by decide)).2
      (hbd 2 (by decide)).2 (hbd 3 (by decide)).2 (hbd 4 (by decide)).2 (hbd 5 (by decide)).2
      (hbd 6 (by decide)).2 (hbd 7 (by decide)).2 dg.val hD
    obtain ⟨i7, h7, v7⟩ := u64_mul (x := dg) (y := 10#u64) (by simpa using A1)
    rw [h7, bind_ok]
    obtain ⟨i8, h8, v8⟩ := shr_ok dg 8#i32 (by decide) (by decide)
    rw [h8, bind_ok]
    have v8' : i8.val = dg.val / 256 := by rw [v8]; rfl
    obtain ⟨i9, h9, v9⟩ := u64_add (x := i7) (y := i8) (by rw [v7, v8']; simpa using A2)
    rw [h9, bind_ok]
    have vp : (i9 &&& 71777214294589695#u64).val = (dg.val * 10 + dg.val / 256) &&& 71777214294589695 := by
      rw [UScalar.val_and, v9, v7, v8']; rfl
    generalize i9 &&& 71777214294589695#u64 = pairs at vp
    obtain ⟨i10, h10, v10⟩ := u64_mul (x := pairs) (y := 100#u64) (by rw [vp]; simpa using A3)
    rw [h10, bind_ok]
    obtain ⟨i11, h11, v11⟩ := shr_ok pairs 16#i32 (by decide) (by decide)
    rw [h11, bind_ok]
    have v11' : i11.val = pairs.val / 65536 := by rw [v11]; rfl
    obtain ⟨i12, h12, v12⟩ := u64_add (x := i10) (y := i11) (by rw [v10, v11', vp]; simpa using A4)
    rw [h12, bind_ok]
    have vf : (i12 &&& 281470681808895#u64).val =
        (((dg.val * 10 + dg.val / 256) &&& 71777214294589695) * 100 +
          ((dg.val * 10 + dg.val / 256) &&& 71777214294589695) / 65536) &&& 281470681808895 := by
      rw [UScalar.val_and, v12, v10, v11', vp]; rfl
    generalize i12 &&& 281470681808895#u64 = fours at vf
    obtain ⟨i13, h13, v13⟩ := u64_mul (x := fours) (y := 10000#u64) (by rw [vf]; simpa using A5)
    rw [h13, bind_ok]
    obtain ⟨i14, h14, v14⟩ := shr_ok fours 32#i32 (by decide) (by decide)
    rw [h14, bind_ok]
    have v14' : i14.val = fours.val / 4294967296 := by rw [v14]; rfl
    obtain ⟨i15, h15, v15⟩ := u64_add (x := i13) (y := i14) (by rw [v13, v14', vf]; simpa using A6)
    rw [h15]
    simp only [bind_ok, Result.ok.injEq, Option.some.injEq]
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, v15, v13, v14', vf]
    show _ = (BitVec.ofNat 64 _).toNat
    rw [BitVec.toNat_ofNat]
    have e := A7
    try simp only [] at e
    rw [show (4294967295#u64 : Std.U64).val = 4294967295 from rfl, show (10000#u64 : Std.U64).val = 10000 from rfl, e]
    rw [wordOctets_bytes]
    simp only [json.eightValue, List.foldl_cons, List.foldl_nil]
    have := (hbd 0 (by decide)).2; have := (hbd 1 (by decide)).2; have := (hbd 2 (by decide)).2
    have := (hbd 3 (by decide)).2; have := (hbd 4 (by decide)).2; have := (hbd 5 (by decide)).2
    have := (hbd 6 (by decide)).2; have := (hbd 7 (by decide)).2
    omega
  · have h0 : edCheck word.val ≠ 0 := fun h => hall ((edCheck_iff hw).mp h)
    rw [if_neg (fun h => hall ((all_bytes _).mp h))]
    have : (⟨BitVec.ofNat 64 (edCheck word.val)⟩ : Std.U64) != 0#u64 := by
      rw [bne_iff_ne]; intro h
      have := congrArg UScalar.val h
      apply h0
      have hv : (⟨BitVec.ofNat 64 (edCheck word.val)⟩ : Std.U64).val = edCheck word.val := by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold edCheck; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
      rw [← hv, this]; rfl
    simp only [this, ↓reduceIte]

theorem add_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y; rw [h] at this; exact this.2.1

theorem sub_val {ty} {x y z : UScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have := UScalar.sub_equiv x y; rw [h] at this; have := this.2.1; omega

theorem add_fail {ty} {x y : UScalar ty} (h : 2 ^ ty.numBits ≤ x.val + y.val) : ∀ z, x + y ≠ ok z := by
  intro z hz; have := add_val hz; have := z.hBounds; omega

theorem byteAt_mod (w q i : Nat) : byteAt (w % 2 ^ (8 * q)) i = if i < q then byteAt w i else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [byteAt_testBit, Nat.testBit_mod_two_pow]
  split
  · rw [byteAt_testBit]
    by_cases hk : k < 8
    · simp only [hk, decide_true, Bool.true_and]
      have : 8 * i + k < 8 * q := by omega
      simp [this]
    · simp [hk]
  · simp only [Nat.zero_testBit]
    by_cases hk : k < 8
    · have : ¬ 8 * i + k < 8 * q := by omega
      simp [this]
    · simp [hk]

theorem bytes_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x = y ↔ ∀ i < 8, byteAt x i = byteAt y i :=
  ⟨fun h _ _ => h ▸ rfl, eq_of_bytes hx hy⟩

theorem masked_iff {w f q : Nat} (hw : w < 2 ^ 64) (hf : f < 2 ^ 64) :
    w % 2 ^ (8 * q) = f ↔ ∀ i < 8, if i < q then byteAt w i = byteAt f i else byteAt f i = 0 := by
  rw [bytes_iff (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hw) hf]
  apply forall_congr'; intro i; apply imp_congr_right; intro _
  rw [byteAt_mod]
  split
  · exact Iff.rfl
  · exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem getElem!_drop_take (l : List Std.U8) (a i : Nat) (hi : i < 8) (h : a + 8 ≤ l.length) :
    ((l.drop a).take 8)[i]! = l.getD (a + i) 0#u8 := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take, if_pos hi, List.getElem?_drop]
  rfl

/-- What `word_at` answers: the word of the eight octets at `a`, where there are eight. -/
theorem word_at_some {src : Slice Std.U8} {a : Std.Usize} {w : Std.U64}
    (h : read.word_at src a = ok (some w)) :
    a.val + 8 ≤ src.val.length ∧ ∀ i < 8, byteAt w.val i = (src.val.getD (a.val + i) 0#u8).val := by
  unfold read.word_at at h
  obtain ⟨j, hj, h⟩ := bind_ok_inv h
  have hjv : j.val = a.val + 8 := add_val hj
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at h
  split at h
  · rename_i hc
    have hle : j.val ≤ src.val.length := by have := hc.2; simpa [Slice.length] using this
    have hsl : (src.val.slice a.val j.val).length = 8 := by rw [List.slice_length]; omega
    simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift,
      Array.to_slice_mut, uncurry_apply_pair] at h
    generalize hch : (Slice.from (src.val.slice a.val j.val) _ : Slice Std.U8) = chunk at h
    have hcv : chunk.val = src.val.slice a.val j.val := by rw [← hch]; simp
    obtain ⟨_, hcopy, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 (Array.to_slice (Array.repeat 8#usize 0#u8)) chunk
      (by simp [Slice.length, hcv, hsl]))
    rw [hcopy, bind_ok] at h
    simp only [bind_ok, Result.ok.injEq, Option.some.injEq] at h
    subst h
    refine ⟨by omega, fun i hi => ?_⟩
    rw [byteAt_word _ i hi, Array.from_slice_val _ _ (by rw [hcv, hsl]; rfl), hcv]
    simp only [List.slice, hjv, Nat.add_sub_cancel_left]
    rw [getElem!_drop_take _ _ _ hi (by omega)]
  · simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      Result.ok.injEq, reduceCtorEq] at h

theorem word_at_none {src : Slice Std.U8} {a : Std.Usize} (h : read.word_at src a = ok none) :
    src.val.length < a.val + 8 := by
  unfold read.word_at at h
  obtain ⟨j, hj, h⟩ := bind_ok_inv h
  have hjv : j.val = a.val + 8 := add_val hj
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at h
  split at h
  · simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift,
      Array.to_slice_mut, uncurry_apply_pair] at h
    rw [core.slice.Slice.copy_from_slice] at h
    split at h
    · simp at h
    · simp at h
  · rename_i hc
    have : ¬ (a.val ≤ j.val ∧ j.val ≤ src.val.length) := fun h' => hc ⟨by
      show a.val ≤ j.val; exact h'.1, by simpa [Slice.length] using h'.2⟩
    omega

theorem mul_val {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  have hm : x * y = UScalar.mul x y := rfl
  rw [← hm, h] at this; exact this.2.1

theorem shr_val {ty ty'} {x : UScalar ty} {y : UScalar ty'} {z : UScalar ty} (h : x >>> y = ok z) :
    z.val = x.val / 2 ^ y.val := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
  split at h
  · rw [Result.ok.injEq] at h
    subst h
    show (x.bv.ushiftRight y.val).toNat = _
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  · simp at h

/-- The mask `word_hit` and `tail_hit` build for a key of `q` octets, 1 to 8. -/
theorem mask_val {q : Std.Usize} (hq1 : 1 ≤ q.val) (hq8 : q.val ≤ 8) {i1 i2 : Std.Usize} {m : Std.U64}
    (h1 : 8#usize * q = ok i1) (h2 : 64#usize - i1 = ok i2) (h3 : core.num.U64.MAX >>> i2 = ok m) :
    ∀ w : Std.U64, (w &&& m).val = w.val % 2 ^ (8 * q.val) := by
  have v1 := mul_val h1
  have v2 := sub_val h2
  have v3 := shr_val h3
  have hm : m.val = 2 ^ (8 * q.val) - 1 := by
    rw [v3, v2, v1]
    have : (8#usize : Std.Usize).val = 8 := rfl
    have h64 : (64#usize : Std.Usize).val = 64 := rfl
    have hmax : (core.num.U64.MAX : Std.U64).val = 2 ^ 64 - 1 := rfl
    rw [this, h64, hmax]
    obtain ⟨n, hn⟩ : ∃ n, q.val = n := ⟨_, rfl⟩
    rw [hn] at hq1 hq8 ⊢
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    all_goals rfl
  intro w
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]

/-- The text's octet at `k`, a missing one read as zero. -/
abbrev octet (src : Slice Std.U8) (k : Nat) : Nat := (src.val.getD k 0#u8).val

/-- A masked compare of the word at `start` against `f`, with `q` octets kept. -/
def MaskHit (src : Slice Std.U8) (start q f : Nat) : Prop :=
  ∀ i < 8, if i < q then octet src (start + i) = byteAt f i else byteAt f i = 0

instance (src : Slice Std.U8) (start q f : Nat) : Decidable (MaskHit src start q f) := by
  unfold MaskHit; infer_instance

theorem tail_word (t : List Std.U8) (ht : t.length ≤ 8) (i : Nat) (hi : i < 8) :
    ((List.replicate 8 0#u8).setSlice! 0 t)[i]! = t.getD i 0#u8 := by
  by_cases h : i < t.length
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨Nat.zero_le _, by omega, by simp; omega⟩]
    rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hi]
    rfl

/-- `tail_hit` is the masked compare of the text's last octets, zeros past its end. -/
theorem tail_hit_sound {src : Slice Std.U8} {start q : Std.Usize} {first : Std.U64} {b : Bool}
    (hq1 : 1 ≤ q.val) (hq8 : q.val ≤ 8) (hshort : src.val.length < start.val + 8)
    (h : read.tail_hit src start q first = ok b) :
    b = decide (start.val < src.val.length ∧ MaskHit src start.val q.val first.val) := by
  unfold read.tail_hit at h
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get] at h
  split at h
  · rename_i hs
    have hs : start.val ≤ src.val.length := by simpa [Slice.length] using hs
    simp only [bind_ok, core.slice.Slice.is_empty] at h
    split at h
    · rename_i he
      have he : src.val.length - start.val = 0 := by simpa [Slice.drop, Slice.length] using he
      simp only [Result.ok.injEq] at h
      subst h
      symm; rw [decide_eq_false_iff_not]; omega
    · rename_i he
      have he : ¬ src.val.length - start.val = 0 := by simpa [Slice.drop, Slice.length] using he
      split at h
      · rename_i hl
        have : 8 ≤ src.val.length - start.val := by
          have := hl; simp only [GE.ge, UScalar.le_equiv] at this; simpa [Slice.len, Slice.drop] using this
        omega
      · simp only [lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair,
          core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at h
        have htv : (src.drop start).val = src.val.drop start.val := by simp [Slice.drop]
        have htl : (src.drop start).len.val = src.val.length - start.val := by
          simp [Slice.len, Slice.drop]
        have hrl : (Array.repeat 8#usize 0#u8).to_slice.length = 8 := by simp [Slice.length]
        rw [if_pos (by rw [htl, hrl]; omega)] at h
        simp only [bind_ok] at h
        generalize hhd : (Slice.from (List.slice 0 ↑(src.drop start).len ↑(Array.repeat 8#usize 0#u8).to_slice) _ :
          Slice Std.U8) = hd at h
        have hdv : hd.val.length = src.val.length - start.val := by
          rw [← hhd]; simp [List.slice, htl]; omega
        obtain ⟨_, hcopy, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
          core.marker.CopyU8 hd (src.drop start) (by simp [Slice.length, hdv, htv]))
        simp only [uncurry_apply_pair] at h
        simp only [hcopy, bind_ok] at h
        rw [dif_pos (by simp [Slice.length, htl, htv])] at h
        obtain ⟨i3, h3, h⟩ := bind_ok_inv h
        obtain ⟨i4, h4, h⟩ := bind_ok_inv h
        obtain ⟨i5, h5, h⟩ := bind_ok_inv h
        rw [Result.ok.injEq] at h
        subst h
        have hm := mask_val hq1 hq8 h3 h4 h5
        generalize hW : core.num.U64.from_le_bytes _ = W
        have hWb : ∀ i < 8, byteAt W.val i = octet src (start.val + i) := by
          intro i hi
          rw [← hW, byteAt_word _ i hi, Array.from_slice_val _ _ (by simp)]
          simp only [Slice.from_val, Array.val_to_slice, Array.repeat_val]
          rw [show (8#usize : Std.Usize).val = 8 from rfl, tail_word _ (by rw [htv, List.length_drop]; omega) i hi, htv]
          simp only [octet, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [decide_eq_decide]
        rw [show (W &&& i5 = first) ↔ (W &&& i5).val = first.val from
          ⟨congrArg _, UScalar.eq_of_val_eq⟩, hm, masked_iff W.hBounds first.hBounds]
        unfold MaskHit
        constructor
        · intro hh
          refine ⟨by omega, fun i hi => ?_⟩
          have := hh i hi; rw [hWb i hi] at this; exact this
        · intro ⟨_, hh⟩ i hi
          have := hh i hi; rw [← hWb i hi] at this; exact this
  · simp only [bind_ok, Result.ok.injEq] at h
    subst h
    rename_i hs
    symm; rw [decide_eq_false_iff_not]
    intro ⟨h1, _⟩; apply hs; simp [Slice.length]; omega

theorem bang_getD (a : Array Std.U8 8#usize) (i : Nat) (hi : i < 8) : a.val[i]! = a.val.getD i 0#u8 := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl

theorem byteAt_le (a : Array Std.U8 8#usize) (i : Nat) (hi : i < 8) :
    byteAt (core.num.U64.from_le_bytes a).val i = (a.val.getD i 0#u8).val := by
  rw [byteAt_word _ i hi, bang_getD _ _ hi]

theorem u8_iff {a b : Std.U8} : a = b ↔ a.val = b.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
theorem u64_iff {a b : Std.U64} : a = b ↔ a.val = b.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩

theorem mask_spec_iff (src : Slice Std.U8) (s q : Nat) (f : Array Std.U8 8#usize) :
    MaskHit src s q (core.num.U64.from_le_bytes f).val ↔
      ∀ i < 8, if i < q then src.val.getD (s + i) 0#u8 = f.val.getD i 0#u8 else f.val.getD i 0#u8 = 0#u8 := by
  unfold MaskHit
  apply forall_congr'; intro i; apply forall_congr'; intro hi
  rw [byteAt_le f i hi]
  split
  · exact u8_iff.symm
  · rw [u8_iff]; rfl

theorem index_words (a : Array (Array Std.U8 8#usize) 2#usize) (k : Std.Usize) (hk : k.val < 2) :
    Array.index_usize a k = ok (a.val.getD k.val (Array.repeat 8#usize 0#u8)) := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec a k (by simp; omega))
  rw [hx, hxv]
  congr 1
  have hl : a.val.length = 2 := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem wsub_val (q : Std.Usize) : (core.num.Usize.wrapping_sub q 1#usize).val =
    if q.val = 0 then UScalar.size .Usize - 1 else q.val - 1 := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have hq := q.hBounds
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  rw [h1]
  have hS : 1 ≤ UScalar.size .Usize := by simp [UScalar.size_def]
  have hS' : UScalar.size .Usize = 2 ^ UScalarTy.Usize.numBits := by simp [UScalar.size_def]
  split
  · rename_i h0; rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show q.val + (UScalar.size .Usize - 1) = (q.val - 1) + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem size_big : 2 ^ 32 ≤ UScalar.size .Usize := by
  simp only [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

/-- **`word_hit` is its statement**, wherever its extraction answers. -/
theorem whSound {src : Slice Std.U8} {start : Std.Usize} {field : de.KeyField} {b : Bool}
    (h : read.word_hit src start field = ok b) :
    b = decide (json.wordHit src.val start.val field.len.val
      (field.words.val.getD 0 (Array.repeat 8#usize 0#u8)).val
      (field.words.val.getD 1 (Array.repeat 8#usize 0#u8)).val) := by
  unfold read.word_hit at h
  simp only [lift, bind_ok] at h
  have hl := core.convert.num.FromUsizeU8.from_val_eq field.len
  have hlb : field.len.val < 256 := field.len.hBounds
  generalize core.convert.num.FromUsizeU8.from field.len = q at h hl
  rw [← hl]
  have hS := size_big
  split at h
  · rename_i hge
    rw [Result.ok.injEq] at h; subst h
    have hge : 16 ≤ (core.num.Usize.wrapping_sub q 1#usize).val := by
      simpa [GE.ge, UScalar.le_equiv] using hge
    rw [wsub_val] at hge
    symm; rw [decide_eq_false_iff_not]
    intro hw; have := hw.1; have := hw.2.1
    split at hge <;> omega
  · rename_i hlt
    have hlt : (core.num.Usize.wrapping_sub q 1#usize).val < 16 := by
      simpa [GE.ge, UScalar.le_equiv] using hlt
    rw [wsub_val] at hlt
    have hq1 : 1 ≤ q.val := by split at hlt <;> omega
    have hq16 : q.val ≤ 16 := by split at hlt <;> omega
    rw [index_words _ 0#usize (by decide), bind_ok, index_words _ 1#usize (by decide), bind_ok] at h
    rw [show (0#usize : Std.Usize).val = 0 from rfl, show (1#usize : Std.Usize).val = 1 from rfl] at h
    generalize field.words.val.getD 0 (Array.repeat 8#usize 0#u8) = f0 at h ⊢
    generalize field.words.val.getD 1 (Array.repeat 8#usize 0#u8) = f1 at h ⊢
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none =>
      have hshort := word_at_none ho
      simp only at h
      split at h
      · rename_i hq8
        have hq8 : q.val ≤ 8 := by simpa [UScalar.le_equiv] using hq8
        rw [tail_hit_sound hq1 hq8 hshort h, decide_eq_decide]
        unfold json.wordHit
        rw [if_pos hq8, mask_spec_iff]
        exact ⟨fun ⟨a, c⟩ => ⟨hq1, hq16, a, c⟩, fun ⟨_, _, a, c⟩ => ⟨a, c⟩⟩
      · rename_i hq8
        have hq8 : ¬ q.val ≤ 8 := by simpa [UScalar.le_equiv] using hq8
        rw [Result.ok.injEq] at h; subst h
        symm; rw [decide_eq_false_iff_not]
        unfold json.wordHit; rw [if_neg hq8]
        intro ⟨_, _, _, hle, _⟩; omega
    | some w =>
      obtain ⟨hlong, hwb⟩ := word_at_some ho
      simp only at h
      split at h
      · rename_i hq8
        have hq8 : q.val ≤ 8 := by simpa [UScalar.le_equiv] using hq8
        obtain ⟨i1, h1, h⟩ := bind_ok_inv h
        obtain ⟨i2, h2, h⟩ := bind_ok_inv h
        obtain ⟨i3, h3, h⟩ := bind_ok_inv h
        rw [Result.ok.injEq] at h; subst h
        have hm := mask_val hq1 hq8 h1 h2 h3
        rw [decide_eq_decide, u64_iff, hm, masked_iff w.hBounds (core.num.U64.from_le_bytes f0).hBounds]
        unfold json.wordHit
        rw [if_pos hq8, ← mask_spec_iff]
        unfold MaskHit
        constructor
        · intro hh
          refine ⟨hq1, hq16, by omega, fun i hi => ?_⟩
          have := hh i hi; rw [hwb i hi] at this; exact this
        · intro ⟨_, _, _, hh⟩ i hi
          have := hh i hi; rw [hwb i hi]; exact this
      · rename_i hq8
        have hq8 : ¬ q.val ≤ 8 := by simpa [UScalar.le_equiv] using hq8
        have hfirst : w = core.num.U64.from_le_bytes f0 ↔
            ∀ i < 8, src.val.getD (start.val + i) 0#u8 = f0.val.getD i 0#u8 := by
          rw [u64_iff, bytes_iff w.hBounds (core.num.U64.from_le_bytes f0).hBounds]
          apply forall_congr'; intro i; apply forall_congr'; intro hi
          rw [hwb i hi, byteAt_le f0 i hi, u8_iff]
        split at h
        · rename_i heq
          obtain ⟨j1, hj1, h⟩ := bind_ok_inv h
          obtain ⟨j2, hj2, h⟩ := bind_ok_inv h
          obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
          have vj1 := add_val hj1
          have vj2 := sub_val hj2
          have h8 : (8#usize : Std.Usize).val = 8 := rfl
          rw [h8] at vj2
          cases o1 with
          | none =>
            have := word_at_none ho1
            simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, Result.ok.injEq] at h
            subst h
            symm; rw [decide_eq_false_iff_not]
            unfold json.wordHit; rw [if_neg hq8]
            intro ⟨_, _, _, hle, _⟩; omega
          | some w' =>
            obtain ⟨hlong', hwb'⟩ := word_at_some ho1
            simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU64,
              core.cmp.impls.PartialEqU64.eq, Result.ok.injEq] at h
            subst h
            rw [decide_eq_decide]
            unfold json.wordHit; rw [if_neg hq8]
            have hall := hfirst.mp heq
            rw [u64_iff, bytes_iff w'.hBounds (core.num.U64.from_le_bytes f1).hBounds]
            constructor
            · intro hh
              refine ⟨hq1, hq16, by omega, by omega, fun i hi => ⟨hall i hi, ?_⟩⟩
              have := hh i hi
              rw [hwb' i hi, byteAt_le f1 i hi, vj2, vj1] at this
              rw [u8_iff]; rw [show start.val + q.val - 8 + i = start.val + q.val - 8 + i from rfl]
              exact this
            · intro ⟨_, _, _, _, hh⟩ i hi
              rw [hwb' i hi, byteAt_le f1 i hi, vj2, vj1]
              exact congrArg _ (hh i hi).2
        · rename_i hne
          rw [Result.ok.injEq] at h; subst h
          symm; rw [decide_eq_false_iff_not]
          unfold json.wordHit; rw [if_neg hq8]
          intro ⟨_, _, _, _, hh⟩
          exact hne (hfirst.mpr fun i hi => (hh i hi).1)

end json.words

namespace json

/-- **`first_escape` is its statement**: the word arithmetic of `scan::first_escape` answers the
index of the word's first octet that stops a string. -/
theorem scan.first_escape_eq (word : Array Std.U8 8#usize) :
    scan.first_escape word = scan.firstEscapeSpec word :=
  words.feImpl_eq word

/-- **`eight_digits` is its statement**: the value of the word's eight digits, or `None` where one
isn't a digit. -/
theorem read.eight_digits_eq (word : Std.U64) : read.eight_digits word = read.eightDigitsSpec word :=
  words.edImpl_eq word

/-- **`word_hit` is its statement**, wherever it answers: its word compares are the octet compares
of `wordHit`. -/
theorem read.word_hit_sound {src : Slice Std.U8} {start : Std.Usize} {field : de.KeyField} {b : Bool}
    (h : read.word_hit src start field = ok b) :
    b = decide (wordHit src.val start.val field.len.val
      (field.words.val.getD 0 (Array.repeat 8#usize 0#u8)).val
      (field.words.val.getD 1 (Array.repeat 8#usize 0#u8)).val) :=
  words.whSound h

end json
