/-
The variable-time decoder (`src/vartime.rs`), proven on the extracted code. The two lookup tables
`STANDARD` and `URL` give every byte's value in its alphabet and `0xff` for any byte outside it,
checked by `decide +kernel` on all 256 bytes against `valueOf`. `decode_blocks` returns a flag
below 64 exactly when every symbol of its whole blocks is in the alphabet, and then their bytes,
written in place before the symbols it has yet to read; `decode_rest` does the same for the 0 to 3
symbols after them, and its flag is also 64 or more for a lone symbol and for bits that no encoder
sets.
-/
import CtBase64.Proofs.Decoding

open Aeneas Aeneas.Std Result

namespace ct_base64

/-- The lookup table of alphabet `al`. -/
def table (al : Alphabet) : Array Std.U8 256#usize :=
  match al with
  | .Standard => vartime.STANDARD
  | .UrlUnpadded => vartime.URL
  | .StandardUnpadded => vartime.STANDARD

/-- What the table holds for byte `b`: its value, or `0xff` outside the alphabet. -/
def TableEntry (al : Alphabet) (b w : Nat) : Prop :=
  match valueOf al b with
  | some v => w = v
  | none => w = 255

instance (al : Alphabet) (b w : Nat) : Decidable (TableEntry al b w) := by
  unfold TableEntry; split <;> infer_instance

/-- `STANDARD` and `URL`, written out in `src/vartime.rs`, agree with RFC 4648's alphabets. -/
theorem table_entry : ∀ al : Alphabet, ∀ b < 256, TableEntry al b (table al).val[b]!.val := by
  intro al; cases al <;> decide +kernel

/-- The table's entry for symbol `j` of `t`: its value, or `0xff` outside the alphabet. -/
theorem table_word (al : Alphabet) (t : List Std.U8) (j : Nat) :
    (table al).val[t[j]!.val]!.val = if Valid al t j then value al t j else 255 := by
  have hb : t[j]!.val < 256 := by have := (t[j]! : Std.U8).hBounds; scalar_tac
  have h := table_entry al _ hb
  unfold TableEntry at h
  unfold Valid value
  split at h <;> rename_i hv
  · simp only [hv, h, Option.isSome_some, Option.getD_some, ↓reduceIte]
  · simp only [hv, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- `usize::from` on a byte keeps its value. -/
@[step] theorem from_u8_spec (x : Std.U8) :
    lift (core.convert.num.FromUsizeU8.from x) ⦃ r => r.val = x.val ⦄ := by
  simp [lift, WP.spec_ok, core.convert.num.FromUsizeU8.from_val_eq]

/-- `u8::from` on a `bool`: 1 for `true`, 0 for `false`. -/
@[step] theorem from_bool_spec (x : Bool) :
    lift (core.convert.num.FromU8Bool.from x) ⦃ r => r.val = if x then 1 else 0 ⦄ := by
  cases x <;> simp [lift, WP.spec_ok] <;> rfl

/-- An `or` of bytes is below 64 exactly when both are. -/
theorem or_lt64_iff (x y : Nat) : x ||| y < 64 ↔ x < 64 ∧ y < 64 :=
  ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩,
    fun h => or_lt64 x y h.1 h.2⟩

/-- The byte shifts of `decode_blocks` and `decode_rest` on 6-bit values. -/
theorem vdec0 (a b : Nat) (ha : a < 64) (hb : b < 64) :
    ((a <<< 2) % 256 ||| b >>> 4) = a * 4 + b / 16 := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show a * 2 ^ 2 % 256 = a * 2 ^ 2 by omega,
    or_low _ _ _ (by omega)]
  omega

theorem vdec1 (b c : Nat) (hc : c < 64) :
    ((b <<< 4) % 256 ||| c >>> 2) = b % 16 * 16 + c / 4 := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show b * 2 ^ 4 % 256 = b % 16 * 2 ^ 4 by omega, or_low _ _ _ (by omega)]
  omega

theorem vdec2 (c d : Nat) (hd : d < 64) : ((c <<< 6) % 256 ||| d) = c % 4 * 64 + d := by
  rw [Nat.shiftLeft_eq, show c * 2 ^ 6 % 256 = c % 4 * 2 ^ 6 by omega, or_low _ _ _ (by omega)]
  rfl

/-- The table's entry for the symbol a loop reads at position `j`. -/
theorem table_at (al : Alphabet) (t : List Std.U8) (j : Nat) (x : Std.U8) (i : Std.Usize)
    (hx : x = t[j]!) (hi : i.val = x.val) (h : i.val < (table al).val.length) :
    ((table al).val[i.val]'h).val = if Valid al t j then value al t j else 255 := by
  rw [← table_word, ← getElem!_pos (table al).val i.val h, hi, hx]

/-- The loop of `decode_blocks`: block `block` on, with every byte from `3 * block` on still the
text's. -/
theorem decode_blocks_loop_spec (text : Slice Std.U8) (blocks : Std.Usize) (al : Alphabet)
    (cur : Slice Std.U8) (flags : Std.U8) (block : Std.Usize)
    (hb : 4 * blocks.val ≤ text.length) (hl : cur.length = text.length)
    (hblock : block.val ≤ blocks.val)
    (hf : flags.val < 64 ↔ AllValid al text.val (4 * block.val))
    (hk : ∀ b < block.val, BlockValid al text.val b →
      ∀ p < 3, cur.val[3 * b + p]!.val = decByte al text.val (3 * b + p))
    (hu : ∀ j, 3 * block.val ≤ j → cur.val[j]! = text.val[j]!) :
    vartime.decode_blocks_loop cur blocks (table al) flags block ⦃ r =>
      r.2.length = text.length ∧ (r.1.val < 64 ↔ AllValid al text.val (4 * blocks.val)) ∧
      (∀ b < blocks.val, BlockValid al text.val b →
        ∀ p < 3, r.2.val[3 * b + p]!.val = decByte al text.val (3 * b + p)) ∧
      (∀ j, 3 * blocks.val ≤ j → r.2.val[j]! = text.val[j]!) ⦄ := by
  unfold vartime.decode_blocks_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U8 × Std.Usize) => blocks.val - p.2.2.val)
    (fun p => p.1.length = text.length ∧ p.2.2.val ≤ blocks.val ∧
      (p.2.1.val < 64 ↔ AllValid al text.val (4 * p.2.2.val)) ∧
      (∀ b < p.2.2.val, BlockValid al text.val b →
        ∀ q < 3, p.1.val[3 * b + q]!.val = decByte al text.val (3 * b + q)) ∧
      (∀ j, 3 * p.2.2.val ≤ j → p.1.val[j]! = text.val[j]!))
  · rintro ⟨cur, fl, idx⟩ ⟨hl', hidx, hf', hk', hu'⟩
    simp only at hl' hidx hf' hk' hu' ⊢
    unfold vartime.decode_blocks_loop.body
    split
    · rename_i hlt
      have hlt' : idx.val < blocks.val := by scalar_tac
      step*
      have hcl : cur.val.length = text.length := hl'
      have htl : text.val.length = text.length := rfl
      have r0 : cur.val[4 * idx.val]! = text.val[4 * idx.val]! := hu' _ (by omega)
      have r1 : cur.val[4 * idx.val + 1]! = text.val[4 * idx.val + 1]! := hu' _ (by omega)
      have r2 : cur.val[4 * idx.val + 2]! = text.val[4 * idx.val + 2]! := hu' _ (by omega)
      have r3 : cur.val[4 * idx.val + 3]! = text.val[4 * idx.val + 3]! := hu' _ (by omega)
      have wa : a.val = if Valid al text.val (4 * idx.val) then value al text.val (4 * idx.val)
          else 255 := by
        rw [a_post]
        exact table_at al text.val _ i1 i2
          (by rw [← r0, i1_post, getElem!_pos cur.val _ (by omega)]; simp [i_post]) i2_post _
      have wb : b.val = if Valid al text.val (4 * idx.val + 1)
          then value al text.val (4 * idx.val + 1) else 255 := by
        rw [b_post]
        exact table_at al text.val _ i4 i5
          (by rw [← r1, i4_post, getElem!_pos cur.val _ (by omega)]; simp [i3_post, i_post])
          i5_post _
      have wc : c.val = if Valid al text.val (4 * idx.val + 2)
          then value al text.val (4 * idx.val + 2) else 255 := by
        rw [c_post]
        exact table_at al text.val _ i7 i8
          (by rw [← r2, i7_post, getElem!_pos cur.val _ (by omega)]; simp [i6_post, i_post])
          i8_post _
      have wd : d.val = if Valid al text.val (4 * idx.val + 3)
          then value al text.val (4 * idx.val + 3) else 255 := by
        rw [d_post]
        exact table_at al text.val _ i10 i11
          (by rw [← r3, i10_post, getElem!_pos cur.val _ (by omega)]; simp [i9_post, i_post])
          i11_post _
      have hw : ∀ (j : Nat) (w : Std.U8), w.val = (if Valid al text.val j then value al text.val j
          else 255) → (w.val < 64 ↔ Valid al text.val j) := by
        intro j w hw
        rw [hw]
        split
        · rename_i hv; exact ⟨fun _ => hv, fun _ => value_lt al text.val j⟩
        · rename_i hv; exact ⟨fun h => by omega, fun h => absurd h hv⟩
      have hblk : i14.val < 64 ↔ BlockValid al text.val idx.val := by
        rw [i14_post, UScalar.val_or, i13_post, UScalar.val_or, i12_post, UScalar.val_or,
          or_lt64_iff, or_lt64_iff, or_lt64_iff, hw _ a wa, hw _ b wb, hw _ c wc, hw _ d wd]
        constructor
        · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ p hp
          rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
          · simpa using h0
          · exact h1
          · exact h2
          · exact h3
        · intro h
          have := h 0 (by omega)
          rw [Nat.add_zero] at this
          exact ⟨⟨⟨this, h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩
      have hsv : s.val = ((cur.val.set (3 * idx.val) i18).set (3 * idx.val + 1) i22).set
          (3 * idx.val + 2) i25 := by
        simp only [s_post, text2_post, text1_post, Slice.set_val_eq, i24_post, i21_post,
          i17_post]
      refine ⟨by simp [s_post, text2_post, text1_post, hl'], by omega, ?_, ?_, ?_, by omega⟩
      · rw [flags1_post, UScalar.val_or, or_lt64_iff, hf', hblk, block1_post,
          show 4 * (idx.val + 1) = 4 * idx.val + 4 by ring, allValid_blocks,
          show 4 * idx.val + 4 = 4 * (idx.val + 1) by ring, allValid_blocks]
        constructor
        · rintro ⟨h1, h2⟩ b hb
          by_cases hbi : b < idx.val
          · exact h1 b hbi
          · rwa [show b = idx.val by omega]
        · intro h
          exact ⟨fun b hb => h b (by omega), h idx.val (by omega)⟩
      · intro bk hbk hv q hq
        rw [hsv, get_set3 _ _ _ _ _ _ (by omega)]
        rw [block1_post] at hbk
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
          have la := value_lt al text.val (4 * bk)
          have lb := value_lt al text.val (4 * bk + 1)
          have lc := value_lt al text.val (4 * bk + 2)
          have ld := value_lt al text.val (4 * bk + 3)
          rw [decByte_eq, decW_at _ _ _ hq]
          rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
          · simp only [↓reduceIte, Nat.add_zero]
            rw [i18_post, UScalar.val_or, i15_post, i16_post, u8_size, wa, wb, vdec0 _ _ la lb]
          · simp only [show 3 * bk + 1 ≠ 3 * bk by omega, ↓reduceIte,
              show (1 : Nat) ≠ 0 by omega]
            rw [i22_post, UScalar.val_or, i19_post, i20_post, u8_size, wb, wc, vdec1 _ _ lc]
          · simp only [show 3 * bk + 2 ≠ 3 * bk by omega,
              show 3 * bk + 2 ≠ 3 * bk + 1 by omega, ↓reduceIte,
              show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
            rw [i25_post, UScalar.val_or, i23_post, u8_size, wc, wd, vdec2 _ _ ld]
      · intro j hj
        rw [block1_post] at hj
        rw [hsv, get_set3 _ _ _ _ _ _ (by omega)]
        simp only [show j ≠ 3 * idx.val by omega, show j ≠ 3 * idx.val + 1 by omega,
          show j ≠ 3 * idx.val + 2 by omega, ↓reduceIte]
        exact hu' j (by omega)
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = blocks.val := by scalar_tac
      rw [he] at hf' hk' hu'
      exact ⟨hl', hf', hk', hu'⟩
  · exact ⟨hl, hblock, hf, hk, hu⟩

/-- `decode_blocks`: a flag below 64 exactly when every symbol of the whole blocks is in the
alphabet, and then their bytes, written in place over the text before the symbols still unread. -/
theorem decode_blocks_spec (text : Slice Std.U8) (blocks : Std.Usize) (al : Alphabet)
    (hb : 4 * blocks.val ≤ text.length) :
    vartime.decode_blocks text blocks (table al) ⦃ r =>
      r.2.length = text.length ∧ (r.1.val < 64 ↔ AllValid al text.val (4 * blocks.val)) ∧
      (AllValid al text.val (4 * blocks.val) →
        ∀ k < 3 * blocks.val, r.2.val[k]!.val = decByte al text.val k) ∧
      (∀ j, 3 * blocks.val ≤ j → r.2.val[j]! = text.val[j]!) ⦄ := by
  unfold vartime.decode_blocks
  step*
  apply WP.spec_mono (decode_blocks_loop_spec text blocks al text 0#u8 0#usize hb rfl (by simp)
    (by simp [AllValid]) (fun b hb => by simp at hb) (fun j _ => rfl))
  rintro ⟨fl, out⟩ ⟨hl, hf, hk, hu⟩
  refine ⟨hl, hf, fun hv k hk' => ?_, hu⟩
  have := hk (k / 3) (by omega)
    ((allValid_blocks al text.val blocks.val).mp hv (k / 3) (by omega)) (k % 3) (by omega)
  rwa [show 3 * (k / 3) + k % 3 = k by omega] at this

/-- The loop of `decode_rest`: 0 exactly when `extra` and every byte from `index` on are. -/
@[step] theorem decode_rest_loop_spec (bytes : Array Std.U8 3#usize) (extra : Std.U8)
    (index : Std.Usize) (hi : index.val ≤ 3) :
    vartime.decode_rest_loop bytes extra index ⦃ r =>
      r.val = 0 ↔ extra.val = 0 ∧ ∀ k, index.val ≤ k → k < 3 → bytes.val[k]!.val = 0 ⦄ := by
  unfold vartime.decode_rest_loop
  apply loop.spec_decr_nat
    (fun (p : Std.U8 × Std.Usize) => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧
      ((p.1.val = 0 ∧ ∀ k, p.2.val ≤ k → k < 3 → bytes.val[k]!.val = 0) ↔
        (extra.val = 0 ∧ ∀ k, index.val ≤ k → k < 3 → bytes.val[k]!.val = 0)))
  · rintro ⟨ex, idx⟩ ⟨hidx, he⟩
    simp only at hidx he ⊢
    unfold vartime.decode_rest_loop.body
    split
    · rename_i hlt
      have hlt' : idx.val < 3 := by scalar_tac
      step*
      have hiv : i.val = bytes.val[idx.val]!.val := by
        rw [i_post, getElem!_pos bytes.val _ (by simp; omega)]
      refine ⟨by omega, ?_, by omega⟩
      rw [← he, extra1_post, UScalar.val_or, Nat.or_eq_zero_iff, hiv, index1_post]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun k hk hk3 => ?_⟩
        by_cases hki : k = idx.val
        · rw [hki]; exact h2
        · exact h3 k (by omega) hk3
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 _ (by omega) hlt'⟩, fun k hk hk3 => h2 k (by omega) hk3⟩
    · rename_i hge
      rw [WP.spec_ok]
      have he3 : idx.val = 3 := by scalar_tac
      rw [← he, he3]
      constructor
      · intro h; exact ⟨h, fun k hk hk3 => by omega⟩
      · exact fun h => h.1
  · exact ⟨hi, Iff.rfl⟩

/-- The three bytes of a block, from its four symbol values. -/
theorem decByte_block (al : Alphabet) (t : List Std.U8) :
    decByte al t 0 = value al t 0 * 4 + value al t 1 / 16 ∧
      decByte al t 1 = value al t 1 % 16 * 16 + value al t 2 / 4 ∧
      decByte al t 2 = value al t 2 % 4 * 64 + value al t 3 := by
  simp [decByte]

/-- `decode_rest`: for the `rest` symbols after the whole blocks, a flag below 64 exactly when
they are in the alphabet, are not a lone symbol and set no bit past the last byte, as `Canon`
asks of them, and then their bytes, written after the blocks' bytes, which it leaves as they are. -/
theorem decode_rest_spec (text : Slice Std.U8) (blocks rest : Std.Usize) (al : Alphabet)
    (hr : rest.val < 4) (hb : 4 * blocks.val + rest.val ≤ text.length) :
    vartime.decode_rest text blocks rest (table al) ⦃ r =>
      r.2.length = text.length ∧ (∀ j < 3 * blocks.val, r.2.val[j]! = text.val[j]!) ∧
      (r.1.val < 64 ↔
        (AllValid al ((text.val.drop (4 * blocks.val)).take rest.val) rest.val ∧
          rest.val % 4 ≠ 1 ∧ ∀ k, 3 * rest.val / 4 ≤ k →
            decByte al ((text.val.drop (4 * blocks.val)).take rest.val) k = 0)) ∧
      (AllValid al ((text.val.drop (4 * blocks.val)).take rest.val) rest.val →
        ∀ k < 3 * rest.val / 4, r.2.val[3 * blocks.val + k]!.val =
          decByte al ((text.val.drop (4 * blocks.val)).take rest.val) k) ⦄ := by
  unfold vartime.decode_rest
  step*
  set rs := (text.val.drop (4 * blocks.val)).take rest.val with hrs_def
  have hlen : text.len.val = text.length := by simp
  have htl : text.val.length = text.length := rfl
  have hrsl : rs.length = rest.val := by simp [rs]; omega
  have hrs : ∀ j < rest.val, rs[j]! = text.val[4 * blocks.val + j]! := fun j hj => by
    rw [hrs_def, getElem!_take' _ _ _ hj, getElem!_drop']
  have hW : ∀ j, (if j < rest.val then (if Valid al rs j then value al rs j else 255) else 0) =
      (if Valid al rs j ∨ rest.val ≤ j then value al rs j else 255) := fun j => by
    split
    · rename_i hj; simp only [show ¬ rest.val ≤ j by omega, or_false]
    · rename_i hj
      simp only [show rest.val ≤ j by omega, or_true, ↓reduceIte]
      exact (value_past al rs j (by omega)).symm
  apply WP.spec_bind (Pₘ := fun (a : Std.U8) => a.val = if Valid al rs 0 ∨ rest.val ≤ 0
    then value al rs 0 else 255)
  · rw [← hW]
    split
    · rename_i h0
      have h0' : 0 < rest.val := by scalar_tac
      step*
      simp only [h0', ↓reduceIte]
      rw [a_post]
      exact table_at al rs 0 i5 i6
        (by rw [hrs 0 h0', i5_post, getElem!_pos text.val _ (by omega)]; simp [i3_post])
        i6_post _
    · rename_i h0
      have h0' : rest.val = 0 := by scalar_tac
      simp [WP.spec_ok, h0']
  intro a ha
  apply WP.spec_bind (Pₘ := fun (b : Std.U8) => b.val = if Valid al rs 1 ∨ rest.val ≤ 1
    then value al rs 1 else 255)
  · rw [← hW]
    split
    · rename_i h0
      have h0' : 1 < rest.val := by scalar_tac
      step*
      simp only [h0', ↓reduceIte]
      rw [b_post]
      exact table_at al rs 1 i6 i7
        (by rw [hrs 1 h0', i6_post, getElem!_pos text.val _ (by omega)]; simp [i5_post, i3_post])
        i7_post _
    · rename_i h0
      have h0' : rest.val ≤ 1 := by scalar_tac
      simp [WP.spec_ok, show ¬ 1 < rest.val by omega]
  intro b hb'
  apply WP.spec_bind (Pₘ := fun (c : Std.U8) => c.val = if Valid al rs 2 ∨ rest.val ≤ 2
    then value al rs 2 else 255)
  · rw [← hW]
    split
    · rename_i h0
      have h0' : 2 < rest.val := by scalar_tac
      step*
      simp only [h0', ↓reduceIte]
      rw [c_post]
      exact table_at al rs 2 i6 i7
        (by rw [hrs 2 h0', i6_post, getElem!_pos text.val _ (by omega)]; simp [i5_post, i3_post])
        i7_post _
    · rename_i h0
      have h0' : rest.val ≤ 2 := by scalar_tac
      simp [WP.spec_ok, show ¬ 2 < rest.val by omega]
  intro c hc
  step*
  · rw [s_post1, s1_post1, i13_post]; omega
  apply WP.spec_bind (Pₘ := fun (x : Std.U8) => x.val = if extra1.val = 0 then 0 else 255)
  · split
    · rename_i h
      simp [WP.spec_ok, h]
    · rename_i h
      have h' : extra1.val ≠ 0 := fun h' => h (UScalar.eq_of_val_eq (by simpa using h'))
      simp only [WP.spec_ok, h', ↓reduceIte, vartime.INVALID]
      rfl
  intro x hx
  step*
  have hw : ∀ (j : Nat) (w : Std.U8),
      w.val = (if Valid al rs j ∨ rest.val ≤ j then value al rs j else 255) →
        (w.val < 64 ↔ Valid al rs j ∨ rest.val ≤ j) := by
    intro j w hw
    rw [hw]
    split
    · rename_i hv; exact ⟨fun _ => hv, fun _ => value_lt al rs j⟩
    · rename_i hv; exact ⟨fun h => by omega, fun h => absurd h hv⟩
  have hvalid : AllValid al rs rest.val ↔ a.val < 64 ∧ b.val < 64 ∧ c.val < 64 := by
    rw [hw 0 a ha, hw 1 b hb', hw 2 c hc]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · by_cases h0 : 0 < rest.val
        · exact Or.inl (h 0 h0)
        · exact Or.inr (by omega)
      · by_cases h0 : 1 < rest.val
        · exact Or.inl (h 1 h0)
        · exact Or.inr (by omega)
      · by_cases h0 : 2 < rest.val
        · exact Or.inl (h 2 h0)
        · exact Or.inr (by omega)
    · rintro ⟨h0, h1, h2⟩ j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact h0.resolve_right (by omega)
      · exact h1.resolve_right (by omega)
      · exact h2.resolve_right (by omega)
  have hbyte : AllValid al rs rest.val →
      ∀ k < 3, ([i7, i10, i11] : List Std.U8)[k]!.val = decByte al rs k := by
    intro hv k hk
    obtain ⟨la, lb, lc⟩ := hvalid.mp hv
    have va : a.val = value al rs 0 := by
      rw [ha] at la ⊢
      split
      · rfl
      · rename_i h; simp only [h, ↓reduceIte] at la; omega
    have vb : b.val = value al rs 1 := by
      rw [hb'] at lb ⊢
      split
      · rfl
      · rename_i h; simp only [h, ↓reduceIte] at lb; omega
    have vc : c.val = value al rs 2 := by
      rw [hc] at lc ⊢
      split
      · rfl
      · rename_i h; simp only [h, ↓reduceIte] at lc; omega
    have v3 : value al rs 3 = 0 := value_past al rs 3 (by omega)
    obtain ⟨d0, d1, d2⟩ := decByte_block al rs
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp only [List.getElem!_cons_zero]
      rw [d0, i7_post, UScalar.val_or, i5_post, i6_post, u8_size, ← va, ← vb, vdec0 _ _ la lb]
    · simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
      rw [d1, i10_post, UScalar.val_or, i8_post, i9_post, u8_size, ← vb, ← vc, vdec1 _ _ lc]
    · simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
      rw [d2, i11_post, u8_size, ← vc, v3, Nat.add_zero, ← Nat.or_zero ((c.val <<< 6) % 256),
        vdec2 _ _ (by omega), Nat.add_zero]
  have hpast : ∀ k, 3 ≤ k → decByte al rs k = 0 := fun k hk => decByte_past al rs k (by omega)
  have hwr : written.val = 3 * rest.val / 4 := by rw [written_post, i12_post]
  have hback : index_mut_back s2 = text.setSlice! write.val s1.val := by rw [s_post2, s2_post]
  have hs1 : ∀ k < written.val, s1.val[k]! = ([i7, i10, i11] : List Std.U8)[k]! := by
    intro k hk
    rw [s1_post, List.slice_zero_j, getElem!_take' _ _ _ hk]
    simp [Array.to_slice]
  have hx' : x.val < 64 ↔ extra1.val = 0 := by
    rw [hx]; split <;> rename_i h <;> simp [h]
  have he : extra.val = 0 ↔ rest.val % 4 ≠ 1 := by
    rw [extra_post]
    by_cases h : rest = 1#usize
    · simp [h]
    · have h' : rest.val ≠ 1 := fun h' => h (UScalar.eq_of_val_eq (by simpa using h'))
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, true_iff]
      omega
  simp only [Array.make_val] at extra1_post
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hback, Slice.setSlice!_length]
  · intro j hj
    rw [hback]
    have := Slice.setSlice!_getElem!_prefix text s1.val write.val j (by omega)
    simpa [Slice.getElem!_Nat_eq] using this
  · rw [i17_post, UScalar.val_or, or_lt64_iff, i15_post, UScalar.val_or, or_lt64_iff, i14_post,
      UScalar.val_or, or_lt64_iff]
    constructor
    · rintro ⟨⟨⟨la, lb⟩, lc⟩, lx⟩
      have hv := hvalid.mpr ⟨la, lb, lc⟩
      obtain ⟨h1, h2⟩ := extra1_post.mp (hx'.mp lx)
      refine ⟨hv, he.mp h1, fun k hk => ?_⟩
      by_cases hk3 : k < 3
      · rw [← hbyte hv k hk3]; exact h2 k (by omega) hk3
      · exact hpast k (by omega)
    · rintro ⟨hv, h1, h2⟩
      obtain ⟨la, lb, lc⟩ := hvalid.mp hv
      refine ⟨⟨⟨la, lb⟩, lc⟩, hx'.mpr (extra1_post.mpr ⟨he.mpr h1, fun k hk hk3 => ?_⟩)⟩
      rw [hbyte hv k hk3]; exact h2 k (by omega)
  · intro hv k hk
    rw [hback]
    have hs1l : s1.val.length = written.val := s1_post1
    have := Slice.setSlice!_getElem!_middle text s1.val write.val (write.val + k)
      ⟨by omega, by omega, by omega⟩
    simp only [Slice.getElem!_Nat_eq, Slice.setSlice!_val] at this
    rw [show 3 * blocks.val + k = write.val + k by omega, Slice.setSlice!_val, this,
      show write.val + k - write.val = k by omega, hs1 k (by omega), hbyte hv k (by omega)]

/-- `Vec::truncate` keeps the first `len` elements (`FunsExternal.lean`). -/
@[step] theorem truncate_spec (v : alloc.vec.Vec Std.U8) (len : Std.Usize) :
    alloc.vec.Vec.truncate alloc.alloc.Global v len ⦃ r => r.val = v.val.take len.val ⦄ := by
  simp [alloc.vec.Vec.truncate, WP.spec_ok]

/-- Lists that agree from `n` on have the same `m` elements from `n`. -/
theorem take_ext (l1 l2 : List Std.U8) (n m : Nat) (hl : l1.length = l2.length)
    (h : ∀ j, n ≤ j → l1[j]! = l2[j]!) : (l1.drop n).take m = (l2.drop n).take m := by
  apply List.ext_getElem
  · simp [hl]
  · intro j h1 h2
    simp only [List.length_take, List.length_drop] at h1 h2
    rw [← getElem!_pos, ← getElem!_pos, getElem!_take' _ _ _ (by omega),
      getElem!_take' _ _ _ (by omega), getElem!_drop', getElem!_drop', h _ (by omega)]

/-- `vartime_decode_in_place`: the bytes whose encoding `text` is, and a refusal exactly when
there are none, the same as `decode_spec` states of `decode`. -/
theorem vartime_decode_in_place_spec (text : alloc.vec.Vec Std.U8) (al : Alphabet) :
    vartime_decode_in_place text al ⦃ r => Decodes al text.val r ⦄ := by
  unfold vartime_decode_in_place
  apply WP.spec_bind (Pₘ := fun t => t = table al)
  · cases al <;> simp [WP.spec_ok, table]
  rintro _ rfl
  apply WP.spec_bind (unpadded_spec (alloc.vec.Vec.deref text) al)
  rintro r hr
  have hdv : (alloc.vec.Vec.deref text).val = text.val := by simp [alloc.vec.Vec.deref]
  rw [hdv] at hr
  cases r with
  | Err e =>
    obtain ⟨rfl, hp, hbad⟩ := hr
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec _)
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, Decodes]
    refine ⟨trivial, fun v he => ?_⟩
    have := (encodes_canon al v text.val he).1
    unfold PadShape at this
    rw [hp] at this
    simp only [↓reduceIte] at this
    rcases hbad with h | ⟨h1, h2⟩
    · exact h this.1
    · exact h2 (this.2.1 h1)
  | Ok sy =>
    obtain ⟨hsy, hp⟩ := hr
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec _)
    rintro _ rfl
    simp only
    step as ⟨blocks, hbl⟩
    step as ⟨rest, hre⟩
    simp only [lift, alloc.vec.Vec.deref_mut]
    refine ok_bind _ ?_
    have hsyl : sy.len.val = sy.length := by simp
    have hle : sy.length ≤ text.val.length := by
      have := congrArg List.length hsy; simp at this; omega
    have htv : text.slice.val = text.val := rfl
    have htl : text.slice.length = text.val.length := rfl
    apply WP.spec_bind (decode_blocks_spec text.slice blocks al (by rw [htl]; omega))
    rintro ⟨i, s2⟩ ⟨hl2, hf2, hk2, hu2⟩
    simp only at hl2 hf2 hk2 hu2
    rw [htv] at hf2 hk2 hu2
    refine ok_bind _ ?_
    simp only
    apply WP.spec_bind (decode_rest_spec s2 blocks rest al (by omega) (by omega))
    rintro ⟨i1, s4⟩ ⟨hl4, hp4, hf4, hk4⟩
    simp only at hl4 hp4 hf4 hk4 ⊢
    refine ok_bind _ ?_
    have hLR : sy.val.length = 4 * blocks.val + rest.val := by change sy.length = _; omega
    have hs2l : s2.val.length = text.val.length := hl2
    have hsyv : sy.val = text.val.take (4 * blocks.val + rest.val) := by rw [hsy, ← hLR]
    have hwv : sy.val.take (4 * blocks.val) = text.val.take (4 * blocks.val) := by
      rw [hsyv, List.take_take, Nat.min_eq_left (by omega)]
    have hlv : sy.val.drop (4 * blocks.val) =
        (s2.val.drop (4 * blocks.val)).take rest.val := by
      rw [hsyv, List.drop_take,
        show 4 * blocks.val + rest.val - 4 * blocks.val = rest.val by omega,
        take_ext s2.val text.val _ _ hs2l (fun j hj => hu2 j (by omega))]
    have hallw : AllValid al text.val (4 * blocks.val) ↔
        AllValid al (sy.val.take (4 * blocks.val)) (4 * blocks.val) := by
      rw [hwv]
      exact ⟨fun h j hj => (valid_take al _ _ j hj).mpr (h j hj),
        fun h j hj => (valid_take al _ _ j hj).mp (h j hj)⟩
    have hcanon : Canon al sy.val ↔ i.val < 64 ∧ i1.val < 64 := by
      rw [canon_split al sy.val blocks.val rest.val hLR, hf2, hf4, ← hlv, hallw]
    have hor : (i ||| i1).val < 64 ↔ i.val < 64 ∧ i1.val < 64 := by
      rw [UScalar.val_or, or_lt64_iff]
    by_cases hne : (i ||| i1) > 63#u8
    · simp only [hne, ↓reduceIte, WP.spec_ok, Decodes, true_and]
      intro v he
      obtain ⟨hp', hc'⟩ := encodes_canon al v text.val he
      have hS : sy.length = symbolCount v.length := by
        unfold PadShape at hp hp'
        cases hpa : al.pad
        · simp only [hpa, Bool.false_eq_true, ↓reduceIte] at hp hp'; omega
        · simp only [hpa, ↓reduceIte] at hp hp'; omega
      have hsy' : sy.val = text.val.take (symbolCount v.length) := by rw [hsy, ← hS]
      rw [← hsy'] at hc'
      have h64 := hor.mpr (hcanon.mp hc')
      have : (i ||| i1).val > 63 := hne
      omega
    · simp only [hne, ↓reduceIte]
      have h64 : (i ||| i1).val < 64 := by
        have : ¬ (i ||| i1).val > 63 := hne
        omega
      have hc := hcanon.mpr (hor.mp h64)
      have hsplit := (canon_split al sy.val blocks.val rest.val hLR).mp hc
      rw [← hallw, hlv] at hsplit
      obtain ⟨hwa, hla, -, -⟩ := hsplit
      step*
      simp only [Decodes]
      have hvv : text3.val = s4.val.take (3 * blocks.val + 3 * rest.val / 4) := by
        rw [text3_post, i5_post, i2_post, i4_post, i3_post]; rfl
      have hs4l : s4.val.length = text.val.length := by rw [← hs2l]; exact hl4
      have hvl : text3.val.length = decLen sy.length := by
        rw [hvv, List.length_take, hs4l, show sy.length = 4 * blocks.val + rest.val from hLR]
        unfold decLen; omega
      apply canon_encodes al text.val sy.val text3.val hsy hc hvl _ hp
      intro k hk
      rw [hvl, show sy.length = 4 * blocks.val + rest.val from hLR] at hk
      unfold decLen at hk
      rw [hvv, getElem!_take' _ _ _ (by omega)]
      by_cases hkb : k < 3 * blocks.val
      · rw [hp4 k hkb, hk2 hwa k hkb, ← decByte_take al text.val blocks.val k hkb, ← hwv,
          decByte_take al sy.val blocks.val k hkb]
      · have := hk4 hla (k - 3 * blocks.val) (by omega)
        rw [show 3 * blocks.val + (k - 3 * blocks.val) = k by omega, ← hlv, decByte_drop,
          show 3 * blocks.val + (k - 3 * blocks.val) = k by omega] at this
        exact this

end ct_base64
