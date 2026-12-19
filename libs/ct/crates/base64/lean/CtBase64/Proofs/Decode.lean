/-
The decode loops (`src/kernel.rs`), proven on the extracted code: `decode_chunk` writes the 48
bytes of 64 symbols and `or`s their value words, `decode_whole` returns 1 when a symbol of its
whole chunks is outside the alphabet and otherwise writes their bytes, and `decode_last` does the
same for the fewer than 64 symbols after them, through a chunk buffer filled with `A`, and also
returns 1 for a lone symbol in the last block and for bits that no encoder sets.
-/
import CtBase64.Proofs.Spec

open Aeneas Aeneas.Std Result

namespace ct_base64

/-- Symbol `j` of `t` is in the alphabet. -/
def Valid (a : Alphabet) (t : List Std.U8) (j : Nat) : Prop := (valueOf a t[j]!.val).isSome = true

instance (a : Alphabet) (t : List Std.U8) (j : Nat) : Decidable (Valid a t j) := by
  unfold Valid; infer_instance

/-- The value of symbol `j` of `t`, or zero outside the alphabet. -/
def value (a : Alphabet) (t : List Std.U8) (j : Nat) : Nat := (valueOf a t[j]!.val).getD 0

/-- Every symbol of `t` before `n` is in the alphabet. -/
def AllValid (a : Alphabet) (t : List Std.U8) (n : Nat) : Prop := ∀ j < n, Valid a t j

theorem value_lt (a : Alphabet) (t : List Std.U8) (j : Nat) : value a t j < 64 := by
  unfold value
  have hb : t[j]!.val < 256 := by have := (t[j]! : Std.U8).hBounds; scalar_tac
  cases h : valueOf a t[j]!.val with
  | none => simp
  | some v => simpa using (sym_valueOf a _ hb v h).1

/-- `value_of`'s word for symbol `j`: its value, or all ones outside the alphabet. -/
theorem word_nat (a : Alphabet) (b : Nat) (hb : b < 256) :
    valNat b a.s62 a.s63 = match valueOf a b with | some v => v | none => 65535 := by
  have h := val_table a b hb
  unfold ValueWord at h
  split at h <;> rename_i hv <;> simp only [hv, h]

/-- `value_of`'s word for symbol `j`: its value, or all ones outside the alphabet. -/
theorem word_of (a : Alphabet) (t : List Std.U8) (j : Nat) :
    valNat t[j]!.val a.s62 a.s63 = if Valid a t j then value a t j else 65535 := by
  have hb : t[j]!.val < 256 := by have := (t[j]! : Std.U8).hBounds; scalar_tac
  rw [word_nat a _ hb]
  unfold Valid value
  split
  · rename_i v hv
    simp only [hv, Option.isSome_some, Option.getD_some, ↓reduceIte]
  · rename_i hv
    simp only [hv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

theorem or_ones (x : Nat) (hx : x < 65536) : x ||| 65535 = 65535 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 16
  · have : (65535 : Nat).testBit i = true := by
      rw [show (65535 : Nat) = 2 ^ 16 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simpa using hi
    simp [this]
  · have hp : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have h65 : (2 : Nat) ^ 16 = 65536 := rfl
    have h1 : x.testBit i = false := Nat.testBit_lt_two_pow (by omega)
    have h2 : (65535 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by omega)
    simp [h1, h2]

theorem ones_or (x : Nat) (hx : x < 65536) : 65535 ||| x = 65535 := by
  rw [Nat.or_comm]; exact or_ones x hx

theorem or_lt64 (x y : Nat) (hx : x < 64) (hy : y < 64) : x ||| y < 64 :=
  Nat.or_lt_two_pow (n := 6) hx hy

/-- Byte `k` that four symbols per block decode to. -/
def decByte (a : Alphabet) (t : List Std.U8) (k : Nat) : Nat :=
  let w := fun j => value a t (4 * (k / 3) + j)
  if k % 3 = 0 then w 0 * 4 + w 1 / 16
  else if k % 3 = 1 then w 1 % 16 * 16 + w 2 / 4
  else w 2 % 4 * 64 + w 3

theorem alphabet_bounds (a : Alphabet) : 1 ≤ a.s62 ∧ a.s62 < 255 ∧ 1 ≤ a.s63 ∧ a.s63 < 255 := by
  cases a <;> decide

@[step] theorem symbol_62_spec (a : Alphabet) : a.symbol_62 ⦃ r => r.val = a.s62 ⦄ := by
  cases a <;> simp [Alphabet.symbol_62, Alphabet.s62]

@[step] theorem symbol_63_spec (a : Alphabet) : a.symbol_63 ⦃ r => r.val = a.s63 ⦄ := by
  cases a <;> simp [Alphabet.symbol_63, Alphabet.s63]

@[step] theorem padded_spec (a : Alphabet) : a.padded ⦃ r => r = a.pad ⦄ := by
  cases a <;> simp [Alphabet.padded, Alphabet.pad]

/-- The word `value_of` returns for symbol `j`. -/
theorem value_word (a : Alphabet) (t : List Std.U8) (j : Nat) (s62 s63 : Std.U8)
    (h62 : s62.val = a.s62) (h63 : s63.val = a.s63) :
    kernel.value_of t[j]! s62 s63 ⦃ w => w.val = if Valid a t j then value a t j else 65535 ⦄ := by
  have hb := alphabet_bounds a
  apply WP.spec_mono (value_of_spec t[j]! s62 s63 (by omega) (by omega) (by omega) (by omega))
  intro w hw
  rw [hw, h62, h63, word_of]

theorem or_ones_of (x y : Nat) (hx : x < 65536) (hy : y < 65536) (h : x = 65535 ∨ y = 65535) :
    x ||| y = 65535 := by
  rcases h with rfl | rfl
  · exact ones_or y hy
  · exact or_ones x hx

theorem or_lt (x y : Nat) (hx : x < 65536) (hy : y < 65536) : x ||| y < 65536 :=
  Nat.or_lt_two_pow (n := 16) hx hy

/-- Three writes from position `j` on. -/
theorem get_set3 {α : Type} [Inhabited α] (l : List α) (j k : Nat) (x0 x1 x2 : α)
    (hj : j + 2 < l.length) :
    (((l.set j x0).set (j + 1) x1).set (j + 2) x2)[k]! =
      if k = j then x0 else if k = j + 1 then x1 else if k = j + 2 then x2 else l[k]! := by
  simp only [getElem!_def, List.getElem?_set, List.length_set]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A word `value_of` returns: a value below 64, or all ones. -/
def Word (w : Nat) : Prop := w < 64 ∨ w = 65535

theorem value_past (al : Alphabet) (t : List Std.U8) (j : Nat) (hj : t.length ≤ j) :
    value al t j = 0 := by
  unfold value
  rw [getElem!_neg t j (by omega)]
  cases al <;> rfl

/-- Byte `k` that the symbol values `w` give, four symbols to three bytes. -/
def decW (w : Nat → Nat) (k : Nat) : Nat :=
  if k % 3 = 0 then w (4 * (k / 3)) * 4 + w (4 * (k / 3) + 1) / 16
  else if k % 3 = 1 then w (4 * (k / 3) + 1) % 16 * 16 + w (4 * (k / 3) + 2) / 4
  else w (4 * (k / 3) + 2) % 4 * 64 + w (4 * (k / 3) + 3)

theorem decByte_eq (al : Alphabet) (t : List Std.U8) (k : Nat) :
    decByte al t k = decW (value al t) k := by
  unfold decByte decW; split_ifs <;> simp

theorem decW_at (w : Nat → Nat) (q p : Nat) (hp : p < 3) :
    decW w (3 * q + p) =
      if p = 0 then w (4 * q) * 4 + w (4 * q + 1) / 16
      else if p = 1 then w (4 * q + 1) % 16 * 16 + w (4 * q + 2) / 4
      else w (4 * q + 2) % 4 * 64 + w (4 * q + 3) := by
  unfold decW
  rw [show (3 * q + p) / 3 = q by omega, show (3 * q + p) % 3 = p by omega]

theorem decByte_past (al : Alphabet) (l : List Std.U8) (k : Nat) (hk : l.length ≤ 4 * (k / 3)) :
    decByte al l k = 0 := by
  rw [decByte_eq]
  unfold decW
  rw [value_past al l _ (by omega), value_past al l (4 * (k / 3) + 1) (by omega),
    value_past al l (4 * (k / 3) + 2) (by omega), value_past al l (4 * (k / 3) + 3) (by omega)]
  simp

/-- The four symbols of block `b` of `t` are in the alphabet. -/
def BlockValid (al : Alphabet) (t : List Std.U8) (b : Nat) : Prop := ∀ p < 4, Valid al t (4 * b + p)

/-- The `or` of the words of block `b`'s symbols: below 64 when the block is in the alphabet,
and all ones when it isn't. -/
def BlockWord (al : Alphabet) (t : List Std.U8) (w b : Nat) : Prop :=
  (BlockValid al t b → w < 64) ∧ (¬ BlockValid al t b → w = 65535)

theorem allValid_blocks (al : Alphabet) (t : List Std.U8) (n : Nat) :
    AllValid al t (4 * n) ↔ ∀ b < n, BlockValid al t b := by
  constructor
  · intro h b hb p hp; exact h _ (by omega)
  · intro h j hj
    have := h (j / 4) (by omega) (j % 4) (by omega)
    rwa [show 4 * (j / 4) + j % 4 = j by omega] at this

theorem word_bound (al : Alphabet) (t : List Std.U8) (j : Nat) :
    (if Valid al t j then value al t j else 65535) < 65536 := by
  split
  · have := value_lt al t j; omega
  · omega

theorem block_word (al : Alphabet) (t : List Std.U8) (b wa wb wc wd : Nat)
    (ha : wa = if Valid al t (4 * b) then value al t (4 * b) else 65535)
    (hb : wb = if Valid al t (4 * b + 1) then value al t (4 * b + 1) else 65535)
    (hc : wc = if Valid al t (4 * b + 2) then value al t (4 * b + 2) else 65535)
    (hd : wd = if Valid al t (4 * b + 3) then value al t (4 * b + 3) else 65535) :
    BlockWord al t (((wa ||| wb) ||| wc) ||| wd) b := by
  have ba : wa < 65536 := ha ▸ word_bound al t _
  have bb : wb < 65536 := hb ▸ word_bound al t _
  have bc : wc < 65536 := hc ▸ word_bound al t _
  have bd : wd < 65536 := hd ▸ word_bound al t _
  constructor
  · intro hv
    have v0 := hv 0 (by omega)
    have v1 := hv 1 (by omega)
    have v2 := hv 2 (by omega)
    have v3 := hv 3 (by omega)
    rw [Nat.add_zero] at v0
    rw [ha, hb, hc, hd]
    simp only [v0, v1, v2, v3, ↓reduceIte]
    exact or_lt64 _ _ (or_lt64 _ _ (or_lt64 _ _ (value_lt al t _) (value_lt al t _))
      (value_lt al t _)) (value_lt al t _)
  · intro hn
    by_cases v3 : Valid al t (4 * b + 3)
    · apply or_ones_of _ _ (or_lt _ _ (or_lt _ _ ba bb) bc) bd; left
      by_cases v2 : Valid al t (4 * b + 2)
      · apply or_ones_of _ _ (or_lt _ _ ba bb) bc; left
        by_cases v1 : Valid al t (4 * b + 1)
        · apply or_ones_of _ _ ba bb; left
          have v0 : ¬ Valid al t (4 * b) := fun h0 => hn (fun p hp => by
            rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
            · simpa using h0
            · exact v1
            · exact v2
            · exact v3)
          rw [ha]; simp [v0]
        · apply or_ones_of _ _ ba bb; right; rw [hb]; simp [v1]
      · apply or_ones_of _ _ (or_lt _ _ ba bb) bc; right; rw [hc]; simp [v2]
    · apply or_ones_of _ _ (or_lt _ _ (or_lt _ _ ba bb) bc) bd; right; rw [hd]; simp [v3]

theorem word_or (x y : Nat) (hx : Word x) (hy : Word y) :
    Word (x ||| y) ∧ (x ||| y = 65535 ↔ x = 65535 ∨ y = 65535) := by
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · have := or_lt64 x y hx hy; exact ⟨Or.inl this, by omega⟩
  · rw [or_ones x (by omega)]; exact ⟨Or.inr rfl, by simp⟩
  · rw [ones_or y (by omega)]; exact ⟨Or.inr rfl, by simp⟩
  · rw [ones_or _ (by omega)]; exact ⟨Or.inr rfl, by simp⟩

theorem decode_chunk_loop0_spec (symbols bytes : Slice Std.U8) (s62 s63 : Std.U8) (al : Alphabet)
    (h62 : s62.val = al.s62) (h63 : s63.val = al.s63) (words : Array Std.U16 16#usize)
    (block : Std.Usize) (hsy : symbols.length = 64) (hby : bytes.length = 48)
    (hb : block.val ≤ 16)
    (hw : ∀ b < block.val, BlockWord al symbols.val words.val[b]!.val b)
    (hk : ∀ b < block.val, BlockValid al symbols.val b →
      ∀ p < 3, bytes.val[3 * b + p]!.val = decByte al symbols.val (3 * b + p)) :
    kernel.decode_chunk_loop0 symbols bytes s62 s63 words block ⦃ r =>
      r.1.length = 48 ∧ (∀ b < 16, BlockWord al symbols.val r.2.val[b]!.val b) ∧
      (∀ b < 16, BlockValid al symbols.val b →
        ∀ p < 3, r.1.val[3 * b + p]!.val = decByte al symbols.val (3 * b + p)) ⦄ := by
  have hab := alphabet_bounds al
  have h62' : 1 ≤ s62.val ∧ s62.val < 255 := by omega
  have h63' : 1 ≤ s63.val ∧ s63.val < 255 := by omega
  unfold kernel.decode_chunk_loop0
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Array Std.U16 16#usize × Std.Usize) => 16 - p.2.2.val)
    (fun p => p.1.length = 48 ∧ p.2.2.val ≤ 16 ∧
      (∀ b < p.2.2.val, BlockWord al symbols.val p.2.1.val[b]!.val b) ∧
      (∀ b < p.2.2.val, BlockValid al symbols.val b →
        ∀ q < 3, p.1.val[3 * b + q]!.val = decByte al symbols.val (3 * b + q)))
  · rintro ⟨cur, ws, idx⟩ ⟨hl, hidx, hw', hk'⟩
    simp only at hl hidx hw' hk' ⊢
    unfold kernel.decode_chunk_loop0.body
    simp only [kernel.CHUNK_BLOCKS]
    split
    · rename_i hlt
      have hlt' : idx.val < 16 := by scalar_tac
      have hsl : symbols.val.length = 64 := hsy
      step*
      have e0 : i1 = symbols.val[4 * idx.val]! := by
        rw [i1_post, getElem!_pos symbols.val _ (by omega)]; simp [i_post]
      have e1 : i3 = symbols.val[4 * idx.val + 1]! := by
        rw [i3_post, getElem!_pos symbols.val _ (by omega)]; simp [i2_post, i_post]
      have e2 : i5 = symbols.val[4 * idx.val + 2]! := by
        rw [i5_post, getElem!_pos symbols.val _ (by omega)]; simp [i4_post, i_post]
      have e3 : i7 = symbols.val[4 * idx.val + 3]! := by
        rw [i7_post, getElem!_pos symbols.val _ (by omega)]; simp [i6_post, i_post]
      have wa : a.val = if Valid al symbols.val (4 * idx.val) then value al symbols.val (4 * idx.val)
          else 65535 := by rw [a_post, e0, h62, h63, word_of]
      have wb : b.val = if Valid al symbols.val (4 * idx.val + 1)
          then value al symbols.val (4 * idx.val + 1) else 65535 := by
        rw [b_post, e1, h62, h63, word_of]
      have wc : c.val = if Valid al symbols.val (4 * idx.val + 2)
          then value al symbols.val (4 * idx.val + 2) else 65535 := by
        rw [c_post, e2, h62, h63, word_of]
      have wd : d.val = if Valid al symbols.val (4 * idx.val + 3)
          then value al symbols.val (4 * idx.val + 3) else 65535 := by
        rw [d_post, e3, h62, h63, word_of]
      have hor : i10.val = ((a.val ||| b.val) ||| c.val) ||| d.val := by
        rw [i10_post, UScalar.val_or, i9_post, UScalar.val_or, i8_post, UScalar.val_or]
      have hbw : BlockWord al symbols.val i10.val idx.val := by
        rw [hor]; exact block_word al symbols.val idx.val _ _ _ _ wa wb wc wd
      have hcl : cur.val.length = 48 := hl
      have hsv : s.val = ((cur.val.set (3 * idx.val) i14).set (3 * idx.val + 1) i19).set
          (3 * idx.val + 2) i23 := by
        simp only [s_post, bytes2_post, bytes1_post, Slice.set_val_eq, i24_post, i20_post,
          i15_post]
      have hwv : a1.val = ws.val.set idx.val i10 := by simp [a1_post]
      refine ⟨by simp [s_post, bytes2_post, bytes1_post, hl], by omega, ?_, ?_, by omega⟩
      · intro bk hbk
        rw [hwv]
        by_cases he : bk = idx.val
        · subst he
          simp only [getElem!_def,
            List.getElem?_set_self (show idx.val < ws.val.length by simp; omega)]
          exact hbw
        · rw [getElem!_def, List.getElem?_set_ne (Ne.symm he), ← getElem!_def]
          exact hw' bk (by omega)
      · intro bk hbk hv q hq
        rw [hsv, get_set3 _ _ _ _ _ _ (by omega)]
        by_cases hbb : bk < idx.val
        · have n0 : 3 * bk + q ≠ 3 * idx.val := by omega
          have n1 : 3 * bk + q ≠ 3 * idx.val + 1 := by omega
          have n2 : 3 * bk + q ≠ 3 * idx.val + 2 := by omega
          simp only [n0, n1, n2, ↓reduceIte]
          exact hk' bk hbb hv q hq
        · have he : bk = idx.val := by omega
          subst he
          set bk := idx.val with hbk
          have v0 := hv 0 (by omega)
          have v1 := hv 1 (by omega)
          have v2 := hv 2 (by omega)
          have v3 := hv 3 (by omega)
          rw [Nat.add_zero] at v0
          simp only [v0, v1, v2, v3, ↓reduceIte] at wa wb wc wd
          have la := value_lt al symbols.val (4 * bk)
          have lb := value_lt al symbols.val (4 * bk + 1)
          have lc := value_lt al symbols.val (4 * bk + 2)
          have ld := value_lt al symbols.val (4 * bk + 3)
          rw [decByte_eq, decW_at _ _ _ hq]
          rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
          · simp only [↓reduceIte, Nat.add_zero]
            rw [i14_post, i13_post, UScalar.val_or, i11_post, i12_post, u16_size, wa, wb,
              dec0 _ _ la lb]
          · simp only [show 3 * bk + 1 ≠ 3 * bk by omega, ↓reduceIte,
              show (1 : Nat) ≠ 0 by omega]
            rw [i19_post, i18_post, UScalar.val_or, i16_post, i17_post, u16_size, wb, wc,
              dec1 _ _ lb lc]
          · simp only [show 3 * bk + 2 ≠ 3 * bk by omega,
              show 3 * bk + 2 ≠ 3 * bk + 1 by omega, ↓reduceIte,
              show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
            rw [i23_post, i22_post, UScalar.val_or, i21_post, u16_size, wc, wd,
              dec2 _ _ lc ld]
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = 16 := by scalar_tac
      rw [he] at hw' hk'
      exact ⟨hl, hw', hk'⟩
  · exact ⟨hby, hb, hw, hk⟩

theorem decode_chunk_loop1_spec (words : Array Std.U16 16#usize) (any : Std.U16) (block : Std.Usize)
    (hw : ∀ b < 16, Word words.val[b]!.val) (hb : block.val ≤ 16) (ha : Word any.val)
    (he : any.val = 65535 ↔ ∃ b < block.val, words.val[b]!.val = 65535) :
    kernel.decode_chunk_loop1 words any block ⦃ r =>
      Word r.val ∧ (r.val = 65535 ↔ ∃ b < 16, words.val[b]!.val = 65535) ⦄ := by
  unfold kernel.decode_chunk_loop1
  apply loop.spec_decr_nat
    (fun (p : Std.U16 × Std.Usize) => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ Word p.1.val ∧
      (p.1.val = 65535 ↔ ∃ b < p.2.val, words.val[b]!.val = 65535))
  · rintro ⟨an, idx⟩ ⟨hidx, ha', he'⟩
    simp only at hidx ha' he' ⊢
    unfold kernel.decode_chunk_loop1.body
    simp only [kernel.CHUNK_BLOCKS]
    split
    · rename_i hlt
      have hlt' : idx.val < 16 := by scalar_tac
      step*
      have hiv : i1.val = words.val[idx.val]!.val := by
        rw [i1_post, i_post, getElem!_pos words.val _ (by simp; omega)]
      have hor := word_or an.val i1.val ha' (hiv ▸ hw idx.val hlt')
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [any1_post, UScalar.val_or]; exact hor.1
      · rw [any1_post, UScalar.val_or, hor.2, he', hiv, block1_post]
        constructor
        · rintro (⟨b, hb', h⟩ | h)
          · exact ⟨b, by omega, h⟩
          · exact ⟨idx.val, by omega, h⟩
        · rintro ⟨b, hb', h⟩
          by_cases hbi : b < idx.val
          · exact Or.inl ⟨b, hbi, h⟩
          · right; rwa [show b = idx.val by omega] at h
    · rename_i hge
      rw [WP.spec_ok]
      have he2 : idx.val = 16 := by scalar_tac
      rw [he2] at he'
      exact ⟨ha', he'⟩
  · exact ⟨hb, ha, he⟩

/-- `decode_chunk`: the bytes of 64 symbols, and the `or` of their words, below 64 when every
symbol is in the alphabet and all ones when one isn't. -/
theorem decode_chunk_spec (symbols bytes : Slice Std.U8) (s62 s63 : Std.U8) (al : Alphabet)
    (h62 : s62.val = al.s62) (h63 : s63.val = al.s63)
    (hsy : symbols.length = 64) (hby : bytes.length = 48) :
    kernel.decode_chunk symbols bytes s62 s63 ⦃ r =>
      r.2.length = 48 ∧ Word r.1.val ∧
      (r.1.val = 65535 ↔ ¬ AllValid al symbols.val 64) ∧
      (AllValid al symbols.val 64 → ∀ k < 48, r.2.val[k]!.val = decByte al symbols.val k) ⦄ := by
  unfold kernel.decode_chunk
  simp only [kernel.CHUNK_BLOCKS]
  step*
  apply WP.spec_bind (decode_chunk_loop0_spec symbols bytes s62 s63 al h62 h63 _ 0#usize hsy hby
    (by simp) (fun b hb => by simp at hb) (fun b hb => by simp at hb))
  rintro ⟨bytes1, words1⟩ ⟨hl, hw, hk⟩
  simp only at hl hw hk
  have hword : ∀ b < 16, Word words1.val[b]!.val := by
    intro b hb
    by_cases hv : BlockValid al symbols.val b
    · exact Or.inl ((hw b hb).1 hv)
    · exact Or.inr ((hw b hb).2 hv)
  apply WP.spec_bind (decode_chunk_loop1_spec words1 0#u16 0#usize hword (by simp)
    (Or.inl (by simp)) (by simp))
  rintro any ⟨hwa, hea⟩
  rw [WP.spec_ok]
  have hall := allValid_blocks al symbols.val 16
  refine ⟨hl, hwa, ?_, ?_⟩
  · rw [hea, show (64 : Nat) = 4 * 16 by rfl, hall]
    constructor
    · rintro ⟨b, hb, h⟩ hv
      have := (hw b hb).1 (hv b hb); omega
    · intro hn
      have : ∃ b < 16, ¬ BlockValid al symbols.val b := by
        by_contra h; exact hn (fun b hb => by_contra fun hv => h ⟨b, hb, hv⟩)
      obtain ⟨b, hb, hv⟩ := this
      exact ⟨b, hb, (hw b hb).2 hv⟩
  · intro hv k hk'
    rw [show (64 : Nat) = 4 * 16 by rfl, hall] at hv
    have := hk (k / 3) (by omega) (hv (k / 3) (by omega)) (k % 3) (by omega)
    rwa [show 3 * (k / 3) + k % 3 = k by omega] at this

theorem valid_chunk (al : Alphabet) (l : List Std.U8) (c j : Nat) (hl : 64 * c + 64 ≤ l.length)
    (hj : j < 64) : Valid al (l.slice (64 * c) (64 * c + 64)) j ↔ Valid al l (64 * c + j) := by
  unfold Valid; rw [List.getElem!_slice _ _ _ _ ⟨hl, by omega⟩]

theorem value_chunk (al : Alphabet) (l : List Std.U8) (c j : Nat) (hl : 64 * c + 64 ≤ l.length)
    (hj : j < 64) : value al (l.slice (64 * c) (64 * c + 64)) j = value al l (64 * c + j) := by
  unfold value; rw [List.getElem!_slice _ _ _ _ ⟨hl, by omega⟩]

/-- The bytes of chunk `c`, symbols `64c` to `64c + 63`, are bytes `48c` on. -/
theorem decByte_chunk (al : Alphabet) (l : List Std.U8) (c k : Nat) (hl : 64 * c + 64 ≤ l.length)
    (hk : k < 48) :
    decByte al (l.slice (64 * c) (64 * c + 64)) k = decByte al l (48 * c + k) := by
  obtain ⟨q, p, hp, rfl⟩ : ∃ q p, p < 3 ∧ k = 3 * q + p := ⟨k / 3, k % 3, by omega, by omega⟩
  rw [decByte_eq, decByte_eq, show 48 * c + (3 * q + p) = 3 * (16 * c + q) + p by omega,
    decW_at _ _ _ hp, decW_at _ _ _ hp, value_chunk al l c (4 * q) hl (by omega),
    value_chunk al l c (4 * q + 1) hl (by omega), value_chunk al l c (4 * q + 2) hl (by omega),
    value_chunk al l c (4 * q + 3) hl (by omega), show 64 * c + 4 * q = 4 * (16 * c + q) by omega,
    show 64 * c + (4 * q + 1) = 4 * (16 * c + q) + 1 by omega,
    show 64 * c + (4 * q + 2) = 4 * (16 * c + q) + 2 by omega,
    show 64 * c + (4 * q + 3) = 4 * (16 * c + q) + 3 by omega]

theorem decode_whole_loop_spec (i i1 : Std.Usize) (symbols bytes : Slice Std.U8) (s62 s63 : Std.U8)
    (al : Alphabet) (h62 : s62.val = al.s62) (h63 : s63.val = al.s63)
    (chunks : Std.Usize) (any : Std.U16) (chunk : Std.Usize) (hi : i.val = 64) (hi1 : i1.val = 48)
    (hsy : symbols.length = 64 * chunks.val) (hby : bytes.length = 48 * chunks.val)
    (hc : chunk.val ≤ chunks.val) (ha : Word any.val)
    (he : any.val = 65535 ↔ ¬ AllValid al symbols.val (64 * chunk.val))
    (hk : AllValid al symbols.val (64 * chunk.val) →
      ∀ k < 48 * chunk.val, bytes.val[k]!.val = decByte al symbols.val k) :
    kernel.decode_whole_loop i i1 symbols bytes s62 s63 chunks any chunk ⦃ r =>
      r.1.length = 48 * chunks.val ∧ Word r.2.val ∧
      (r.2.val = 65535 ↔ ¬ AllValid al symbols.val (64 * chunks.val)) ∧
      (AllValid al symbols.val (64 * chunks.val) →
        ∀ k < 48 * chunks.val, r.1.val[k]!.val = decByte al symbols.val k) ⦄ := by
  unfold kernel.decode_whole_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U16 × Std.Usize) => chunks.val - p.2.2.val)
    (fun p => p.1.length = 48 * chunks.val ∧ p.2.2.val ≤ chunks.val ∧ Word p.2.1.val ∧
      (p.2.1.val = 65535 ↔ ¬ AllValid al symbols.val (64 * p.2.2.val)) ∧
      (AllValid al symbols.val (64 * p.2.2.val) →
        ∀ k < 48 * p.2.2.val, p.1.val[k]!.val = decByte al symbols.val k))
  · rintro ⟨cur, an, idx⟩ ⟨hl, hidx, ha', he', hk'⟩
    simp only at hl hidx ha' he' hk' ⊢
    unfold kernel.decode_whole_loop.body
    split
    · rename_i hlt
      have hlt' : idx.val < chunks.val := by scalar_tac
      have hcl : cur.val.length = 48 * chunks.val := hl
      have hsl : symbols.val.length = 64 * chunks.val := hsy
      step*
      have hsv : s.val = symbols.val.slice (64 * idx.val) (64 * idx.val + 64) := by
        rw [s_post, i2_post, i4_post, i3_post, hi]; ring_nf
      apply WP.spec_bind (decode_chunk_spec s s1 s62 s63 al h62 h63 (by scalar_tac)
        (by scalar_tac))
      rintro ⟨i7, s2⟩ ⟨hs2l, hw7, he7, hk7⟩
      simp only at hs2l hw7 he7 hk7
      step*
      have hs2l' : s2.val.length = 48 := hs2l
      have hset : (index_mut_back s2).val = cur.val.setSlice! (48 * idx.val) s2.val := by
        rw [s1_post2 s2, Slice.setSlice!_val, i5_post, hi1]
      have hi3 : i3.val = idx.val + 1 := i3_post
      have hsl64 : 64 * idx.val + 64 ≤ symbols.val.length := by rw [hsl]; omega
      have hvalid : AllValid al s.val 64 ↔ ∀ j < 64, Valid al symbols.val (64 * idx.val + j) := by
        rw [hsv]
        exact ⟨fun h j hj => (valid_chunk al _ _ _ hsl64 hj).mp (h j hj),
          fun h j hj => (valid_chunk al _ _ _ hsl64 hj).mpr (h j hj)⟩
      have hstep : AllValid al symbols.val (64 * (idx.val + 1)) ↔
          AllValid al symbols.val (64 * idx.val) ∧ AllValid al s.val 64 := by
        rw [hvalid]
        constructor
        · intro h; exact ⟨fun j hj => h j (by omega), fun j hj => h _ (by omega)⟩
        · rintro ⟨h1, h2⟩ j hj
          by_cases hj' : j < 64 * idx.val
          · exact h1 j hj'
          · have := h2 (j - 64 * idx.val) (by omega)
            rwa [show 64 * idx.val + (j - 64 * idx.val) = j by omega] at this
      have hor := word_or an.val i7.val ha' hw7
      have hany : any1.val = an.val ||| i7.val := by rw [any1_post, UScalar.val_or]
      refine ⟨by rw [Slice.length, hset, List.length_setSlice!]; exact hl, by omega,
        by rw [hany]; exact hor.1, ?_, ?_, by omega⟩
      · rw [hany, hor.2, he', he7, hi3, hstep, not_and_or]
      · rw [hi3, hstep]
        rintro ⟨h1, h2⟩ k hk
        rw [hset]
        by_cases hkk : k < 48 * idx.val
        · rw [List.getElem!_setSlice!_prefix _ _ _ _ hkk]; exact hk' h1 k hkk
        · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
            hk7 h2 _ (by omega), hsv, decByte_chunk al _ _ _ hsl64 (by omega),
            show 48 * idx.val + (k - 48 * idx.val) = k by omega]
    · rename_i hge
      rw [WP.spec_ok]
      have he2 : idx.val = chunks.val := by scalar_tac
      rw [he2] at he' hk'
      exact ⟨hl, ha', he', hk'⟩
  · exact ⟨hby, hc, ha, he, hk⟩

/-- `decode_whole`: 0 exactly when every symbol is in the alphabet, and then the bytes. -/
theorem decode_whole_spec (symbols bytes : Slice Std.U8) (s62 s63 : Std.U8) (al : Alphabet)
    (h62 : s62.val = al.s62) (h63 : s63.val = al.s63)
    (hsy : symbols.length = 64 * (symbols.length / 64))
    (hby : bytes.length = 48 * (symbols.length / 64)) :
    kernel.decode_whole symbols bytes s62 s63 ⦃ r =>
      r.2.length = bytes.length ∧
      (r.1.val = 0 ↔ AllValid al symbols.val symbols.length) ∧
      (AllValid al symbols.val symbols.length →
        ∀ k < bytes.length, r.2.val[k]!.val = decByte al symbols.val k) ⦄ := by
  unfold kernel.decode_whole
  simp only [kernel.CHUNK_BLOCKS]
  step*
  have hil : symbols.len.val = symbols.length := by simp
  have hi1 : i1.val = 64 := by rw [i1_post]
  have hi5 : i5.val = 48 := by rw [i5_post]
  have hc : chunks.val = symbols.length / 64 := by rw [chunks_post, hil, hi1]
  apply WP.spec_bind (decode_whole_loop_spec i1 i5 symbols bytes s62 s63 al h62 h63 chunks 0#u16
    0#usize hi1 hi5 (by rw [hc]; exact hsy) (by rw [hc]; exact hby) (by simp) (Or.inl (by simp))
    (by simp [AllValid]) (fun _ k hk => by simp at hk))
  rintro ⟨out, any⟩ ⟨hl, hw, he, hk⟩
  simp only at hl hw he hk
  have hn : 64 * chunks.val = symbols.length := by rw [hc]; exact hsy.symm
  rw [hn] at he hk
  step*
  refine ⟨by rw [hl, hc]; exact hby.symm, ?_, ?_⟩
  · rw [i8_post, UScalar.val_and, i7_post]
    by_cases h : AllValid al symbols.val symbols.length
    · have : any.val < 64 := by
        rcases hw with hw | hw
        · exact hw
        · exact absurd h (he.mp hw)
      simp only [h, iff_true]
      have h0 : any.val >>> 8 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
      rw [h0]; simp
    · rw [he.mpr h]
      simp only [h, iff_false]
      decide
  · intro h k hk'
    exact hk h k (by omega)

theorem decode_last_loop_spec (tail : Slice Std.U8) (chunk : Array Std.U8 48#usize)
    (last : Std.Usize) (extra : Std.U8) (index : Std.Usize) (hl : last.val + 3 ≤ 48)
    (hi : index.val ≤ 3)
    (he : extra.val = 0 ↔
      ∀ q < index.val, tail.length ≤ last.val + q → chunk.val[last.val + q]!.val = 0) :
    kernel.decode_last_loop tail chunk last extra index ⦃ r =>
      r.val = 0 ↔ ∀ q < 3, tail.length ≤ last.val + q → chunk.val[last.val + q]!.val = 0 ⦄ := by
  unfold kernel.decode_last_loop
  apply loop.spec_decr_nat
    (fun (p : Std.U8 × Std.Usize) => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ (p.1.val = 0 ↔
      ∀ q < p.2.val, tail.length ≤ last.val + q → chunk.val[last.val + q]!.val = 0))
  · rintro ⟨ex, idx⟩ ⟨hidx, he'⟩
    simp only at hidx he' ⊢
    unfold kernel.decode_last_loop.body
    split
    · rename_i hlt
      have hlt' : idx.val < 3 := by scalar_tac
      step*
      by_cases hge : i ≥ tail.len
      · simp only [hge, ↓reduceIte]
        have hit : tail.length ≤ last.val + idx.val := by scalar_tac
        step*
        have hx : x.val = chunk.val[last.val + idx.val]!.val := by
          rw [x_post, getElem!_pos chunk.val _ (by simp; omega)]; simp [i_post]
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [UScalar.val_or, Nat.or_eq_zero_iff, he', index1_post, hx]
        constructor
        · rintro ⟨h1, h2⟩ q hq hqt
          by_cases hqq : q = idx.val
          · subst hqq; exact h2
          · exact h1 q (by omega) hqt
        · intro h; exact ⟨fun q hq hqt => h q (by omega) hqt, h _ (by omega) hit⟩
      · simp only [hge, ↓reduceIte]
        have hit : last.val + idx.val < tail.length := by scalar_tac
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [he', index1_post]
        constructor
        · intro h q hq hqt
          exact h q (by omega) hqt
        · intro h q hq hqt; exact h q (by omega) hqt
    · rename_i hge
      rw [WP.spec_ok]
      have h3 : idx.val = 3 := by scalar_tac
      rw [h3] at he'
      exact he'
  · exact ⟨hi, he⟩

/-- The chunk buffer of `decode_last`: `rest`, then `A`, whose value is 0. -/
def fillA (rest : List Std.U8) : List Std.U8 := (List.replicate 64 65#u8).setSlice! 0 rest

theorem fillA_length (rest : List Std.U8) : (fillA rest).length = 64 := by simp [fillA]

theorem fillA_get (rest : List Std.U8) (j : Nat) (hj : j < 64) :
    (fillA rest)[j]! = if j < rest.length then rest[j]! else 65#u8 := by
  unfold fillA
  split_ifs with h
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]; simp
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega),
      getElem!_pos _ j (by rw [List.length_replicate]; omega), List.getElem_replicate]

theorem valid_fillA (al : Alphabet) (rest : List Std.U8) (j : Nat) (hj : j < 64) :
    Valid al (fillA rest) j ↔ (j < rest.length → Valid al rest j) := by
  unfold Valid
  rw [fillA_get rest j hj]
  split_ifs with h
  · simp [h]
  · simp only [h, false_implies, iff_true]
    cases al <;> decide

theorem value_fillA (al : Alphabet) (rest : List Std.U8) (j : Nat) (hj : j < 64) :
    value al (fillA rest) j = value al rest j := by
  unfold value
  rw [fillA_get rest j hj]
  split_ifs with h
  · rfl
  · rw [getElem!_neg rest j (by omega)]
    cases al <;> rfl

theorem allValid_fillA (al : Alphabet) (rest : List Std.U8) (hr : rest.length < 64) :
    AllValid al (fillA rest) 64 ↔ AllValid al rest rest.length := by
  constructor
  · intro h j hj; exact (valid_fillA al rest j (by omega)).mp (h j (by omega)) hj
  · intro h j hj; exact (valid_fillA al rest j hj).mpr (fun hj' => h j hj')

theorem decByte_fillA (al : Alphabet) (rest : List Std.U8) (k : Nat) (hk : k < 48) :
    decByte al (fillA rest) k = decByte al rest k := by
  obtain ⟨q, p, hp, rfl⟩ : ∃ q p, p < 3 ∧ k = 3 * q + p := ⟨k / 3, k % 3, by omega, by omega⟩
  rw [decByte_eq, decByte_eq, decW_at _ _ _ hp, decW_at _ _ _ hp,
    value_fillA al rest (4 * q) (by omega), value_fillA al rest (4 * q + 1) (by omega),
    value_fillA al rest (4 * q + 2) (by omega), value_fillA al rest (4 * q + 3) (by omega)]

/-- `decode_last`: the bytes of the fewer than 64 symbols after the last whole chunk, and 0
exactly when they are the encoding of some bytes. -/
theorem decode_last_spec (rest tail : Slice Std.U8) (s62 s63 : Std.U8) (al : Alphabet)
    (h62 : s62.val = al.s62) (h63 : s63.val = al.s63)
    (hr : rest.length < 64) (ht : tail.length = 3 * rest.length / 4) :
    kernel.decode_last rest tail s62 s63 ⦃ r =>
      r.2.length = tail.length ∧
      (r.1.val = 0 ↔ AllValid al rest.val rest.length ∧ rest.length % 4 ≠ 1 ∧
        ∀ k, tail.length ≤ k → decByte al rest.val k = 0) ∧
      (AllValid al rest.val rest.length →
        ∀ k < tail.length, r.2.val[k]!.val = decByte al rest.val k) ⦄ := by
  unfold kernel.decode_last
  simp only [kernel.CHUNK_BLOCKS]
  step*
  have hb1 : (index_mut_back s1).val = fillA rest.val := by rw [s_post2, s1_post]; rfl
  have hs2v : s2.val = fillA rest.val := by rw [s2_post, Array.val_to_slice, hb1]
  have hs2l : s2.length = 64 := by rw [Slice.length, hs2v, fillA_length]
  have hs3l : s3.length = 48 := by simp [Slice.length, s3_post]
  apply WP.spec_bind (decode_whole_spec s2 s3 s62 s63 al h62 h63 (by rw [hs2l])
    (by rw [hs3l, hs2l]))
  rintro ⟨invalid, s4⟩ ⟨hs4l, hinv, hs4⟩
  simp only at hs4l hinv hs4
  rw [hs2l, hs2v, allValid_fillA al rest.val hr] at hinv hs4
  have hs4l' : s4.val.length = 48 := by rw [← hs3l]; exact hs4l
  have hc1 : (to_slice_mut_back s4).val = s4.val := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [hs4l'])]
  step*
  have hrl : rest.len.val = rest.length := by simp
  have hlast : last.val = 3 * (rest.length / 4) := by rw [last_post, i9_post, hrl]
  apply WP.spec_bind (decode_last_loop_spec tail1 (to_slice_mut_back s4) last 0#u8 0#usize
    (by rw [hlast]; omega) (by simp) (by simp))
  rintro extra hext
  simp only [lift]
  step*
  have hfrom : ∀ x : Bool, (core.convert.num.FromU16Bool.from x).val = if x then 1 else 0 := by
    intro x; cases x <;> rfl
  have hv : ∀ x y : Bool, (invalid ||| core.convert.num.FromU16Bool.from x |||
      core.convert.num.FromU16Bool.from y).val = 0 ↔ invalid.val = 0 ∧ x = false ∧ y = false := by
    intro x y
    rw [UScalar.val_or, UScalar.val_or, hfrom, hfrom, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff]
    cases x <;> cases y <;> simp
  have hx : (extra != 0#u8) = false ↔ extra.val = 0 := by simp [UScalar.eq_equiv]
  have hy : decide (i13 = 1#usize) = false ↔ rest.length % 4 ≠ 1 := by
    simp [UScalar.eq_equiv, i13_post, hrl]
  have hrv : rest.val.length = rest.length := rfl
  have htl1 : tail1.length = tail.length := by rw [tail1_post, s5_post1]; simp
  have hs5 : ∀ k < tail.length, tail1.val[k]! = s4.val[k]! := by
    intro k hk
    have htv : tail.val.length = 3 * rest.length / 4 := ht
    have hkv : k < tail.val.length := hk
    have hlen : tail.len.val = tail.val.length := by simp
    rw [tail1_post, s5_post, Array.val_to_slice, hc1,
      List.getElem!_slice _ _ _ _ ⟨by rw [hlen, hs4l']; omega, by rw [hlen]; omega⟩, Nat.zero_add]
  have hdat : AllValid al rest.val rest.length →
      ∀ k < 48, s4.val[k]!.val = decByte al rest.val k := by
    intro h k hk
    rw [hs4 h k (by rw [hs3l]; exact hk), decByte_fillA al _ k hk]
  refine ⟨htl1, ?_, ?_⟩
  · rw [hv, hx, hy, hinv]
    by_cases hall : AllValid al rest.val rest.length
    · have hext' : extra.val = 0 ↔ ∀ k, tail.length ≤ k → decByte al rest.val k = 0 := by
        rw [hext, htl1, hc1, hlast]
        constructor
        · intro h k hk
          by_cases hk3 : k < 3 * (rest.length / 4) + 3
          · have := h (k - 3 * (rest.length / 4)) (by omega) (by omega)
            rwa [show 3 * (rest.length / 4) + (k - 3 * (rest.length / 4)) = k by omega,
              hdat hall k (by omega)] at this
          · exact decByte_past al rest.val k (by omega)
        · intro h q hq hqt
          rw [hdat hall _ (by omega)]; exact h _ hqt
      rw [hext']
      simp only [hall, true_and]
      tauto
    · simp only [hall, false_and]
  · intro hall k hk
    rw [hs5 k hk, hdat hall k (by omega)]

end ct_base64
