/-
The encode loops (`src/kernel.rs`), proven on the extracted code: `encode_chunk` writes the 64
symbols of 48 bytes, `encode_whole` those of every whole chunk, and `encode_last` those of the
fewer than 48 bytes after the last whole chunk, through a chunk buffer filled with zeros, then
`=` to the end of the tail.
-/
import CtBase64.Proofs.Spec

open Aeneas Aeneas.Std Result

namespace ct_base64

/-- The symbol `symbol_of` writes for a byte `v`, in alphabet `a`. -/
theorem symbol_of_sym (v s62 s63 : Std.U8) (a : Alphabet) (h62 : s62.val = a.s62)
    (h63 : s63.val = a.s63) :
    kernel.symbol_of v s62 s63 ⦃ r => r.val = sym a (v.val % 64) ⦄ := by
  apply WP.spec_mono (symbol_of_spec v s62 s63)
  intro r hr
  rw [hr, h62, h63, sym_table a _ (Nat.mod_lt _ (by omega))]

theorem byteAt_take (l : List Std.U8) (n j : Nat) (h : j < n) :
    byteAt (l.take n) j = byteAt l j := by
  unfold byteAt
  by_cases hj : j < l.length
  · simp only [show j < (l.take n).length by simp; omega, hj, ↓reduceIte]
    simp [List.getElem!_eq_getElem?_getD, h]
  · simp only [show ¬ j < (l.take n).length by simp; omega, hj, ↓reduceIte]

theorem byteAt_drop (l : List Std.U8) (n j : Nat) :
    byteAt (l.drop n) j = byteAt l (n + j) := by
  unfold byteAt
  by_cases hj : n + j < l.length
  · simp only [show j < (l.drop n).length by simp; omega, hj, ↓reduceIte]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  · simp only [show ¬ j < (l.drop n).length by simp; omega, hj, ↓reduceIte]

theorem group_take (l : List Std.U8) (b k : Nat) (hk : k < 4 * b) :
    group (l.take (3 * b)) k = group l k := by
  simp only [group, byteAt_take _ _ _ (show 3 * (k / 4) < 3 * b by omega),
    byteAt_take _ _ _ (show 3 * (k / 4) + 1 < 3 * b by omega),
    byteAt_take _ _ _ (show 3 * (k / 4) + 2 < 3 * b by omega)]

theorem group_drop (l : List Std.U8) (b i : Nat) :
    group (l.drop (3 * b)) i = group l (4 * b + i) := by
  have h1 : (4 * b + i) / 4 = b + i / 4 := by omega
  have h2 : (4 * b + i) % 4 = i % 4 := by omega
  simp only [group, byteAt_drop, h1, h2, Nat.mul_add, Nat.add_assoc]

/-- The groups of chunk `c`, bytes `48c` to `48c + 47`, are groups `64c` on. -/
theorem group_chunk (l : List Std.U8) (c k : Nat) (hk : k < 64) :
    group (l.slice (48 * c) (48 * c + 48)) k = group l (64 * c + k) := by
  rw [List.slice, show 48 * c + 48 - 48 * c = 3 * 16 by omega, group_take _ 16 _ (by omega),
    show 48 * c = 3 * (16 * c) by omega, group_drop, show 4 * (16 * c) = 64 * c by omega]

/-- The four groups of a whole block of three bytes. -/
theorem group_whole (bs : List Std.U8) (q p : Nat) (hq : 3 * q + 2 < bs.length) (hp : p < 4) :
    group bs (4 * q + p) =
      if p = 0 then bs[3 * q]!.val / 4
      else if p = 1 then bs[3 * q]!.val % 4 * 16 + bs[3 * q + 1]!.val / 16
      else if p = 2 then bs[3 * q + 1]!.val % 16 * 4 + bs[3 * q + 2]!.val / 64
      else bs[3 * q + 2]!.val % 64 := by
  have h1 : (4 * q + p) / 4 = q := by omega
  have h2 : (4 * q + p) % 4 = p := by omega
  have hA : 3 * q < bs.length := by omega
  have hB : 3 * q + 1 < bs.length := by omega
  simp only [group, byteAt, h1, h2, hA, hB, hq, ↓reduceIte]

/-- Four writes from position `j` on. -/
theorem get_set4 {α : Type} [Inhabited α] (l : List α) (j k : Nat) (x0 x1 x2 x3 : α)
    (hj : j + 3 < l.length) :
    ((((l.set j x0).set (j + 1) x1).set (j + 2) x2).set (j + 3) x3)[k]! =
      if k = j then x0 else if k = j + 1 then x1 else if k = j + 2 then x2
      else if k = j + 3 then x3 else l[k]! := by
  simp only [getElem!_def, List.getElem?_set, List.length_set]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem encode_chunk_loop_spec (input text : Slice Std.U8) (s62 s63 : Std.U8) (a : Alphabet)
    (h62 : s62.val = a.s62) (h63 : s63.val = a.s63) (block : Std.Usize)
    (hin : input.length = 48) (htx : text.length = 64) (hb : block.val ≤ 16)
    (hk : ∀ k < 4 * block.val, text.val[k]!.val = sym a (group input.val k)) :
    kernel.encode_chunk_loop input text s62 s63 block ⦃ r =>
      r.length = 64 ∧ ∀ k < 64, r.val[k]!.val = sym a (group input.val k) ⦄ := by
  unfold kernel.encode_chunk_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize) => 16 - p.2.val)
    (fun p => p.1.length = 64 ∧ p.2.val ≤ 16 ∧
      ∀ k < 4 * p.2.val, p.1.val[k]!.val = sym a (group input.val k))
  · rintro ⟨cur, idx⟩ ⟨hl, hidx, hk'⟩
    simp only at hl hidx hk' ⊢
    unfold kernel.encode_chunk_loop.body
    split
    · rename_i hlt
      have hq : 3 * idx.val + 2 < input.val.length := by
        have : idx.val < 16 := by simp only [kernel.CHUNK_BLOCKS] at hlt; scalar_tac
        have : input.val.length = input.length := rfl
        omega
      step*
      case hbound => simp_all; scalar_tac
      have hlt' : idx.val < 16 := by simp only [kernel.CHUNK_BLOCKS] at hlt; scalar_tac
      have ef : input.val[3 * idx.val]! = first := by
        rw [first_post, getElem!_pos input.val _ (by scalar_tac)]; simp [i_post]
      have es : input.val[3 * idx.val + 1]! = second := by
        rw [second_post, getElem!_pos input.val _ (by scalar_tac)]; simp [i1_post, i_post]
      have et : input.val[3 * idx.val + 2]! = third := by
        rw [third_post, getElem!_pos input.val _ (by scalar_tac)]; simp [i2_post, i_post]
      have hf : first.val < 256 := by scalar_tac
      have hs : second.val < 256 := by scalar_tac
      have ht : third.val < 256 := by scalar_tac
      have r0 : i4.val = sym a (group input.val (4 * idx.val + 0)) := by
        rw [group_whole _ _ _ hq (by omega), ef, i4_post, i3_post, enc0 _ hf, h62, h63,
          sym_table a _ (by omega)]; rfl
      have r1 : i9.val = sym a (group input.val (4 * idx.val + 1)) := by
        rw [group_whole _ _ _ hq (by omega), ef, es, i9_post, i8_post, UScalar.val_or, i6_post,
          i7_post, u8_size, enc1 _ _ hs, h62, h63, sym_table a _ (by omega)]; rfl
      have r2 : i14.val = sym a (group input.val (4 * idx.val + 2)) := by
        rw [group_whole _ _ _ hq (by omega), es, et, i14_post, i13_post, UScalar.val_or, i11_post,
          i12_post, u8_size, enc2 _ _ ht, h62, h63, sym_table a _ (by omega)]; rfl
      have r3 : i16.val = sym a (group input.val (4 * idx.val + 3)) := by
        rw [group_whole _ _ _ hq (by omega), et, i16_post, h62, h63, sym_table a _ (by omega)]; rfl
      have hcl : cur.val.length = 64 := hl
      refine ⟨by simp [s_post, text3_post, text2_post, text1_post, hl], by omega, ?_, by omega⟩
      intro k hk
      have hkl : k < cur.val.length := by omega
      have hsv : s.val = (((cur.val.set (4 * idx.val) i4).set (4 * idx.val + 1) i9).set
          (4 * idx.val + 2) i14).set (4 * idx.val + 3) i16 := by
        simp only [s_post, text3_post, text2_post, text1_post, Slice.set_val_eq, i17_post,
          i15_post, i10_post, i5_post]
      rw [hsv, get_set4 _ _ _ _ _ _ _ (by omega)]
      by_cases hkk : k < 4 * idx.val
      · have := hk' k hkk
        have n0 : k ≠ 4 * idx.val := by omega
        have n1 : k ≠ 4 * idx.val + 1 := by omega
        have n2 : k ≠ 4 * idx.val + 2 := by omega
        have n3 : k ≠ 4 * idx.val + 3 := by omega
        simp only [n0, n1, n2, n3, ↓reduceIte]
        exact this
      · obtain ⟨p, hp, rfl⟩ : ∃ p < 4, k = 4 * idx.val + p := ⟨k - 4 * idx.val, by omega, by omega⟩
        rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
        · simpa using r0
        · simpa using r1
        · simpa using r2
        · simpa using r3
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = 16 := by simp only [kernel.CHUNK_BLOCKS] at hge; scalar_tac
      exact ⟨hl, fun k hk => hk' k (by omega)⟩
  · exact ⟨htx, hb, hk⟩

/-- `encode_chunk`: the 64 symbols of 48 bytes. -/
theorem encode_chunk_spec (input text : Slice Std.U8) (s62 s63 : Std.U8) (a : Alphabet)
    (h62 : s62.val = a.s62) (h63 : s63.val = a.s63)
    (hin : input.length = 48) (htx : text.length = 64) :
    kernel.encode_chunk input text s62 s63 ⦃ r =>
      r.length = 64 ∧ ∀ k < 64, r.val[k]!.val = sym a (group input.val k) ⦄ := by
  unfold kernel.encode_chunk
  simp only [kernel.CHUNK_BLOCKS]
  step*
  exact encode_chunk_loop_spec input text s62 s63 a h62 h63 0#usize hin htx (by simp)
    (fun k hk => by simp at hk)

theorem encode_whole_loop_spec (i i1 : Std.Usize) (input text : Slice Std.U8) (s62 s63 : Std.U8)
    (a : Alphabet) (h62 : s62.val = a.s62) (h63 : s63.val = a.s63) (chunks chunk : Std.Usize)
    (hi : i.val = 48) (hi1 : i1.val = 64)
    (hin : input.length = 48 * chunks.val) (htx : text.length = 64 * chunks.val)
    (hc : chunk.val ≤ chunks.val)
    (hk : ∀ k < 64 * chunk.val, text.val[k]!.val = sym a (group input.val k)) :
    kernel.encode_whole_loop i i1 input text s62 s63 chunks chunk ⦃ r =>
      r.length = 64 * chunks.val ∧
      ∀ k < 64 * chunks.val, r.val[k]!.val = sym a (group input.val k) ⦄ := by
  unfold kernel.encode_whole_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize) => chunks.val - p.2.val)
    (fun p => p.1.length = 64 * chunks.val ∧ p.2.val ≤ chunks.val ∧
      ∀ k < 64 * p.2.val, p.1.val[k]!.val = sym a (group input.val k))
  · rintro ⟨cur, idx⟩ ⟨hl, hidx, hk'⟩
    simp only at hl hidx hk' ⊢
    unfold kernel.encode_whole_loop.body
    split
    · rename_i hlt
      have hlt' : idx.val < chunks.val := by scalar_tac
      have hcl : cur.val.length = 64 * chunks.val := hl
      have hil : input.val.length = 48 * chunks.val := hin
      step*
      apply WP.spec_bind (encode_chunk_spec s s1 s62 s63 a h62 h63 (by scalar_tac)
        (by scalar_tac))
      rintro s2 ⟨hs2l, hs2⟩
      rw [WP.spec_ok]
      have hs2l' : s2.val.length = 64 := hs2l
      have hset : (index_mut_back s2).val = cur.val.setSlice! (64 * idx.val) s2.val := by
        rw [s1_post2 s2, Slice.setSlice!_val, i5_post, hi1]
      refine ⟨by simp [Slice.length, hset, hl], by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [hset]
      by_cases hkk : k < 64 * idx.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ hkk]
        exact hk' k hkk
      · have hk3 : k < 64 * idx.val + 64 := by
          have : i3.val = idx.val + 1 := by scalar_tac
          rw [this] at hk; omega
        rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
          hs2 _ (by omega), s_post, i2_post, i4_post, i3_post, hi,
          show 48 * (idx.val + 1) = 48 * idx.val + 48 by ring, group_chunk _ _ _ (by omega),
          show 64 * idx.val + (k - 64 * idx.val) = k by omega]
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = chunks.val := by scalar_tac
      exact ⟨hl, fun k hk => hk' k (by omega)⟩
  · exact ⟨htx, hc, hk⟩

/-- `encode_whole`: the symbols of every whole chunk. -/
theorem encode_whole_spec (input text : Slice Std.U8) (s62 s63 : Std.U8) (a : Alphabet)
    (h62 : s62.val = a.s62) (h63 : s63.val = a.s63)
    (hin : input.length = 48 * (input.length / 48))
    (htx : text.length = 64 * (input.length / 48)) :
    kernel.encode_whole input text s62 s63 ⦃ r =>
      r.length = text.length ∧ ∀ k < r.length, r.val[k]!.val = sym a (group input.val k) ⦄ := by
  unfold kernel.encode_whole
  simp only [kernel.CHUNK_BLOCKS]
  step*
  have hil : input.len.val = input.length := by simp
  have hi1 : i1.val = 48 := by rw [i1_post]
  have hi5 : i5.val = 64 := by rw [i5_post]
  have hc : chunks.val = input.length / 48 := by rw [chunks_post, hil, hi1]
  apply WP.spec_mono (encode_whole_loop_spec i1 i5 input text s62 s63 a h62 h63 chunks 0#usize
    hi1 hi5 (by rw [hc]; exact hin) (by rw [hc]; exact htx) (by simp)
    (fun k hk => by simp at hk))
  rintro r ⟨hl, hk⟩
  rw [hc] at hl hk
  exact ⟨by rw [hl, htx], fun k hk' => hk k (by omega)⟩

/-- `div_ceil` by 3, as `symbolCount` writes it. -/
@[step] theorem div_ceil_3_spec (x : Std.Usize) :
    core.num.Usize.div_ceil x 3#usize ⦃ z => z.val = (x.val + 2) / 3 ⦄ := by
  apply WP.spec_mono (UScalar.div_ceil.spec_bounds x 3#usize (by simp))
  rintro z ⟨h1, h2⟩
  have h3 : (3#usize : Std.Usize).val = 3 := by simp
  rw [h3] at h1 h2
  omega

theorem encode_last_loop_spec (tail : Slice Std.U8) (start index : Std.Usize)
    (hs : start.val ≤ index.val) (ht : index.val ≤ tail.length)
    (hp : ∀ i, start.val ≤ i → i < index.val → tail.val[i]!.val = 61) :
    kernel.encode_last_loop tail index ⦃ r => r.length = tail.length ∧
      (∀ i < start.val, r.val[i]! = tail.val[i]!) ∧
      ∀ i, start.val ≤ i → i < r.length → r.val[i]!.val = 61 ⦄ := by
  unfold kernel.encode_last_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize) => tail.length - p.2.val)
    (fun p => p.1.length = tail.length ∧ start.val ≤ p.2.val ∧ p.2.val ≤ tail.length ∧
      (∀ i < start.val, p.1.val[i]! = tail.val[i]!) ∧
      ∀ i, start.val ≤ i → i < p.2.val → p.1.val[i]!.val = 61)
  · rintro ⟨cur, idx⟩ ⟨hl, hsi, hit, hpre, hpad⟩
    simp only at hl hsi hit hpre hpad ⊢
    unfold kernel.encode_last_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : idx.val < tail.length := by scalar_tac
      step*
      refine ⟨by simp [s_post, hl], by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro i hi
        have h := hpre i hi
        rw [getElem!_pos cur.val i (by scalar_tac), getElem!_pos tail.val i (by scalar_tac)] at h
        simp_lists [s_post]
        exact h
      · intro i hsi' hi
        by_cases hii : i = idx.val
        · subst hii
          simp_lists [s_post]
          simp [kernel.PAD]
        · have h := hpad i hsi' (by scalar_tac)
          rw [getElem!_pos cur.val i (by scalar_tac)] at h
          simp_lists [s_post]
          exact h
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = tail.length := by scalar_tac
      exact ⟨hl, hpre, fun i hsi' hi => hpad i hsi' (by rw [he]; exact hl ▸ hi)⟩
  · exact ⟨rfl, hs, ht, fun _ _ => rfl, hp⟩

/-- The chunk buffer of `encode_last`: `rest`, then zeros, reads as `rest`. -/
theorem byteAt_fill (rest : List Std.U8) (n j : Nat) (hj : j < n) :
    byteAt ((List.replicate n 0#u8).setSlice! 0 rest) j = byteAt rest j := by
  unfold byteAt
  rw [List.length_setSlice!, List.length_replicate]
  simp only [hj, ↓reduceIte]
  by_cases hjr : j < rest.length
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]
    simp [hjr]
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega),
      getElem!_pos _ j (by rw [List.length_replicate]; omega), List.getElem_replicate]
    simp [hjr]

theorem group_fill (rest : List Std.U8) (k : Nat) (hk : k < 64) :
    group ((List.replicate 48 0#u8).setSlice! 0 rest) k = group rest k := by
  simp only [group, byteAt_fill rest 48 (3 * (k / 4)) (by omega),
    byteAt_fill rest 48 (3 * (k / 4) + 1) (by omega),
    byteAt_fill rest 48 (3 * (k / 4) + 2) (by omega)]

/-- `encode_last`: the symbols of the fewer than 48 bytes after the last whole chunk, then `=`
to the end of the tail. -/
theorem encode_last_spec (rest tail : Slice Std.U8) (s62 s63 : Std.U8) (a : Alphabet)
    (h62 : s62.val = a.s62) (h63 : s63.val = a.s63) (hr : rest.length < 48)
    (ht : symbolCount rest.length ≤ tail.length) :
    kernel.encode_last rest tail s62 s63 ⦃ r => r.length = tail.length ∧
      ∀ i < r.length, r.val[i]!.val =
        if i < symbolCount rest.length then sym a (group rest.val i) else 61 ⦄ := by
  have ht' : (4 * rest.length + 2) / 3 ≤ tail.length := ht
  unfold kernel.encode_last
  simp only [kernel.CHUNK_BLOCKS]
  step*
  have hb1 : (index_mut_back s1).val = (List.replicate 48 0#u8).setSlice! 0 rest.val := by
    rw [s_post2, s1_post]; rfl
  have hs2v : s2.val = (List.replicate 48 0#u8).setSlice! 0 rest.val := by
    rw [s2_post, Array.val_to_slice, hb1]
  have hs2l : s2.length = 48 := by simp [Slice.length, hs2v]
  have hs3l : s3.length = 64 := by simp [Slice.length, s3_post]
  apply WP.spec_bind (encode_whole_spec s2 s3 s62 s63 a h62 h63 (by rw [hs2l]) (by rw [hs3l, hs2l]))
  rintro s4 ⟨hs4l, hs4⟩
  have hs4l' : s4.val.length = 64 := by rw [← hs3l]; exact hs4l
  have hc1 : (to_slice_mut_back s4).to_slice.val = s4.val := by
    rw [to_slice_mut_back_post, Array.val_to_slice, Array.from_slice_val _ _ (by simp [hs4l'])]
  have hc1l : (to_slice_mut_back s4).to_slice.length = 64 := by
    rw [Slice.length, hc1, hs4l']
  have hsy : symbols.val = symbolCount rest.length := by
    rw [symbols_post, i3_post]; simp [symbolCount]
  step*
  apply WP.spec_mono (encode_last_loop_spec (index_mut_back1 s7) symbols symbols (le_refl _)
    (by rw [Slice.length, s5_post2, List.length_setSlice!]; scalar_tac)
    (fun i h1 h2 => by omega))
  rintro r ⟨hl, hpre, hpad⟩
  have htl : (index_mut_back1 s7).length = tail.length := by
    rw [Slice.length, s5_post2, List.length_setSlice!]
  refine ⟨hl.trans htl, fun i hi => ?_⟩
  split_ifs with hic
  · have his : i < symbols.val := by rw [hsy]; exact hic
    have hsym : symbols.val ≤ 64 := by rw [hsy]; unfold symbolCount; omega
    have hs6l : s6.val.length = symbols.val := s6_post1
    have hit : i < tail.val.length := by
      have h1 : r.length = tail.length := hl.trans htl
      change i < tail.length; omega
    rw [hpre i his, s5_post2, s7_post,
      List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, hit⟩, s6_post,
      Nat.sub_zero, List.getElem!_slice _ _ _ _ ⟨by rw [hc1, hs4l']; exact hsym, by omega⟩, hc1,
      Nat.zero_add, hs4 i (by rw [hs4l, hs3l]; omega), hs2v,
      group_fill _ _ (by omega)]
  · exact hpad i (by rw [hsy]; omega) hi

end ct_base64
