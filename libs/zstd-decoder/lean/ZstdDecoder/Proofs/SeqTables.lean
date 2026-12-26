/-
The three code tables of src/lib.rs (`LITERAL_LENGTHS`, `MATCH_LENGTHS`, `OFFSETS`, built by the
`const fn`s `values` and `words` and the `OFFSET_VALUES` loop) against RFC 8878: their codes are
those of section 3.1.1.3.2.1.1, their counts the predefined distributions of section 3.1.1.3.2.2,
and each meets `CodesOk` and `DefaultOk`, the premises of `table_spec`.
-/
module
public import ZstdDecoder.Proofs.FseTables
public import ZstdDecoder.Spec.SeqCodes
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- Extra bits of code `c` of `values::<n>(least, extra)`: the last `extra.len()` codes take them in
order, the others none. -/
def vbits (n : Nat) (extra : List Nat) (c : Nat) : Nat :=
  if n - extra.length ≤ c then extra.getD (c - (n - extra.length)) 0 else 0

/-- Baseline of code `c`: `least` plus the span `2^bits` of each code before it. -/
def vbase (least n : Nat) (extra : List Nat) (c : Nat) : Nat :=
  least + ((List.range c).map fun i => 2 ^ vbits n extra i).sum

theorem vbase_succ (least n : Nat) (extra : List Nat) (c : Nat) :
    vbase least n extra (c + 1) = vbase least n extra c + 2 ^ vbits n extra c := by
  simp [vbase, List.range_succ, Nat.add_assoc]

theorem vbase_mono (least n : Nat) (extra : List Nat) (c d : Nat) (h : c ≤ d) :
    vbase least n extra c ≤ vbase least n extra d := by
  induction d with
  | zero => rw [Nat.le_zero.mp h]
  | succ d ih =>
    rcases Nat.lt_or_ge c (d + 1) with h' | h'
    · rw [vbase_succ]; exact le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [show c = d + 1 by omega]

theorem values_loop_spec {N : Std.Usize} (extra : Slice Std.U8) (hl : extra.length ≤ N.val)
    (hx : ∀ b ∈ extra.val, b.val < 32) (least : Nat)
    (hb : vbase least N.val (extra.val.map (·.val)) N.val < 2 ^ 32)
    (values : Std.Array (Std.U32 × Std.U8) N) (base : Std.U32) (code : Std.Usize)
    (hc : code.val ≤ N.val) (hbase : base.val = vbase least N.val (extra.val.map (·.val)) code.val)
    (hv : ∀ c < code.val, (values.val[c]!).1.val = vbase least N.val (extra.val.map (·.val)) c ∧
      (values.val[c]!).2.val = vbits N.val (extra.val.map (·.val)) c) :
    values_loop extra values base code ⦃ r => ∀ c < N.val,
      (r.val[c]!).1.val = vbase least N.val (extra.val.map (·.val)) c ∧
      (r.val[c]!).2.val = vbits N.val (extra.val.map (·.val)) c ⦄ := by
  have hNl : values.val.length = N.val := values.property
  unfold values_loop
  refine loop_run _ (fun x : Std.Array (Std.U32 × Std.U8) N × Std.U32 × Std.Usize => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val = vbase least N.val (extra.val.map (·.val)) x.2.2.val ∧
      ∀ c < x.2.2.val, (x.1.val[c]!).1.val = vbase least N.val (extra.val.map (·.val)) c ∧
        (x.1.val[c]!).2.val = vbits N.val (extra.val.map (·.val)) c)
    (fun _ (r : Std.Array (Std.U32 × Std.U8) N) => ∀ c < N.val, (r.val[c]!).1.val = vbase least N.val (extra.val.map (·.val)) c ∧
      (r.val[c]!).2.val = vbits N.val (extra.val.map (·.val)) c)
    ?_ (values, base, code) ⟨hc, hbase, hv⟩
  rintro ⟨va, bs, cd⟩ ⟨hcd, hbs, hva⟩
  dsimp only at hcd hbs hva ⊢
  unfold values_loop.body
  split
  · rename_i hlt
    have hlt' : cd.val < N.val := hlt
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    have hil : (Slice.len extra).val = extra.val.length := Slice.len_val _
    have hel : (extra.val.map (·.val)).length = extra.val.length := by simp
    have hl' : extra.val.length ≤ N.val := hl
    have hsl : extra.length = extra.val.length := rfl
    have hNK : N.val - extra.val.length + extra.val.length = N.val := Nat.sub_add_cancel hl'
    have hB : (match Usize.checked_sub cd i1 with
        | none => ok 0#u8
        | some i2 => Slice.index_usize extra i2) ⦃ b =>
          b.val = vbits N.val (extra.val.map (·.val)) cd.val ∧ b.val < 32 ⦄ := by
      have hcs := Usize.checked_sub_bv_spec cd i1
      revert hcs
      rcases h : Usize.checked_sub cd i1 with _ | z
      · intro hcs
        simp only at hcs
        simp only [WP.spec_ok]
        refine ⟨?_, by simp⟩
        unfold vbits; rw [if_neg (by rw [hel]; omega)]; rfl
      · intro hcs
        obtain ⟨hle, hz, -⟩ := hcs
        have hle' : i1.val ≤ cd.val := hle
        have hzl : z.val < extra.val.length := by rw [hz, hi1, hil]; omega
        step as ⟨b, hb⟩
        refine ⟨?_, ?_⟩
        · unfold vbits; rw [if_pos (by rw [hel]; omega), hb, hel, ← hil, ← hi1, ← hz]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · rw [hb]; exact hx _ (List.getElem_mem _)
    apply WP.spec_bind hB
    rintro bits ⟨hbv, hb32⟩
    have hcdN : cd.val < values.val.length := by omega
    step as ⟨a, ha⟩
    step as ⟨i2, hi2, _⟩
    have hi2v : i2.val = 2 ^ vbits N.val (extra.val.map (·.val)) cd.val := by
      rw [hi2, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by
        simp [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by norm_num) hb32), hbv]
    have hnext : vbase least N.val (extra.val.map (·.val)) (cd.val + 1) < 2 ^ 32 :=
      lt_of_le_of_lt (vbase_mono _ _ _ _ _ (by omega)) hb
    rw [vbase_succ] at hnext
    step as ⟨b1, hb1⟩
    step as ⟨c1, hc1⟩
    simp only [Steps, WP.spec_ok]
    refine ⟨⟨by omega, by rw [hb1, hbs, hi2v, hc1, vbase_succ], fun c hc' => ?_⟩, by omega,
      fun _ h => h⟩
    have hal : va.val.length = N.val := va.property
    rw [ha, Array.set_val_eq]
    by_cases hcc : c = cd.val
    · subst hcc
      rw [getElem!_set_eq_at _ _ _ (by omega)]
      exact ⟨hbs, hbv⟩
    · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm hcc)]
      exact hva c (by omega)
  · rename_i hge
    have : cd.val = N.val := by have : ¬ cd.val < N.val := hge; omega
    simp only [Steps, WP.spec_ok]
    intro c hc'; exact hva c (by omega)

/-- A code's word as `words` packs it: Baseline in the low 32 bits, Number_of_Bits in the top byte. -/
def packWord (p : Std.U32 × Std.U8) : Nat := p.1.val + 2 ^ 56 * p.2.val

theorem words_loop_spec (values : Slice (Std.U32 × Std.U8)) (hl : values.length ≤ 64)
    (words : Std.Array Std.U64 64#usize) (code : Std.Usize) (hc : code.val ≤ values.length)
    (hw : ∀ c < 64, (words.val[c]!).val = if c < code.val then packWord (values.val[c]!) else 0) :
    words_loop values words code ⦃ r => ∀ c < 64,
      (r.val[c]!).val = if c < values.length then packWord (values.val[c]!) else 0 ⦄ := by
  unfold words_loop
  refine loop_run _ (fun x : Std.Array Std.U64 64#usize × Std.Usize => values.length - x.2.val)
    (fun x => x.2.val ≤ values.length ∧ ∀ c < 64,
      (x.1.val[c]!).val = if c < x.2.val then packWord (values.val[c]!) else 0)
    (fun _ (r : Std.Array Std.U64 64#usize) => ∀ c < 64,
      (r.val[c]!).val = if c < values.length then packWord (values.val[c]!) else 0)
    ?_ (words, code) ⟨hc, hw⟩
  rintro ⟨wa, cd⟩ ⟨hcd, hwa⟩
  dsimp only at hcd hwa ⊢
  unfold words_loop.body
  have hlen : (Slice.len values).val = values.length := Slice.len_val _
  simp only []
  by_cases hlt : cd < Slice.len values
  · rw [if_pos hlt]
    have hlt' : cd.val < values.length := by rw [← hlen]; exact hlt
    step as ⟨p, hp⟩
    obtain ⟨base, extra⟩ := p
    simp only [lift, bind_ok]
    have hbv : base.val < 2 ^ 32 := by scalar_tac
    have hev : extra.val < 2 ^ 8 := by scalar_tac
    step as ⟨i3, hi3, _⟩
    have hi3v : i3.val = extra.val * 2 ^ 56 := by
      rw [hi3, UScalar.cast_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
        simp [U64.size, U64.numBits]; omega)]
      simp; omega
    have hwal : wa.val.length = 64 := wa.property
    step as ⟨a, ha⟩
    step as ⟨c1, hc1⟩
    simp only [Steps, WP.spec_ok]
    refine ⟨⟨by omega, fun c hc' => ?_⟩, by omega, fun _ h => h⟩
    rw [ha, Array.set_val_eq]
    by_cases hcc : c = cd.val
    · subst hcc
      rw [getElem!_set_eq_at _ _ _ (by omega), if_pos (by omega), UScalar.val_or, hi3v,
        UScalar.cast_val_eq, or_disjoint _ _ 56 (by simp; omega) (by simp)]
      rw [getElem!_pos values.val cd.val hlt', ← hp]
      simp [packWord]; omega
    · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm hcc), hwa c hc']
      by_cases h1 : c < cd.val
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  · rw [if_neg hlt]
    have : cd.val = values.length := by
      have : ¬ cd.val < values.length := by rw [← hlen]; exact hlt
      omega
    simp only [Steps, WP.spec_ok]
    intro c hc'; rw [hwa c hc', this]

theorem offset_values_loop_spec (values : Std.Array (Std.U32 × Std.U8) 32#usize) (code : Std.U8)
    (hc : code.val ≤ 32)
    (hv : ∀ c < code.val, (values.val[c]!).1.val = 2 ^ c ∧ (values.val[c]!).2.val = c) :
    OFFSET_VALUES_loop values code ⦃ r => ∀ c < 32,
      (r.val[c]!).1.val = 2 ^ c ∧ (r.val[c]!).2.val = c ⦄ := by
  unfold OFFSET_VALUES_loop
  refine loop_run _ (fun x : Std.Array (Std.U32 × Std.U8) 32#usize × Std.U8 => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ ∀ c < x.2.val, (x.1.val[c]!).1.val = 2 ^ c ∧ (x.1.val[c]!).2.val = c)
    (fun _ (r : Std.Array (Std.U32 × Std.U8) 32#usize) => ∀ c < 32,
      (r.val[c]!).1.val = 2 ^ c ∧ (r.val[c]!).2.val = c)
    ?_ (values, code) ⟨hc, hv⟩
  rintro ⟨va, cd⟩ ⟨hcd, hva⟩
  dsimp only at hcd hva ⊢
  unfold OFFSET_VALUES_loop.body
  split
  · rename_i hlt
    have hlt' : cd.val < 32 := hlt
    step as ⟨i, hi, _⟩
    have hiv : i.val = 2 ^ cd.val := by
      rw [hi, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by
        simp [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by norm_num) hlt')]
    simp only [lift, bind_ok]
    have hval : va.val.length = 32 := va.property
    have hcv : (UScalar.cast .Usize cd).val = cd.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_ge32; scalar_tac)
    step as ⟨a, ha⟩
    step as ⟨c1, hc1⟩
    simp only [Steps, WP.spec_ok]
    refine ⟨⟨by omega, fun c hc' => ?_⟩, by omega, fun _ h => h⟩
    rw [ha, Array.set_val_eq, hcv]
    by_cases hcc : c = cd.val
    · subst hcc
      rw [getElem!_set_eq_at _ _ _ (by omega)]
      exact ⟨hiv, rfl⟩
    · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm hcc)]
      exact hva c (by omega)
  · rename_i hge
    have : cd.val = 32 := by have : ¬ cd.val < 32 := hge; omega
    simp only [Steps, WP.spec_ok]
    intro c hc'; exact hva c (by omega)

theorem words_spec (values : Slice (Std.U32 × Std.U8)) (hl : values.length ≤ 64) :
    words values ⦃ r => ∀ c < 64,
      (r.val[c]!).val = if c < values.length then packWord (values.val[c]!) else 0 ⦄ := by
  unfold words
  apply words_loop_spec values hl _ 0#usize (by simp)
  intro c hc
  rw [if_neg (by simp), Array.repeat_val]
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; rfl

theorem codes_ok_of (c : Codes) (hl : c.values.length ≤ 64) (hm : c.max_log.val ≤ 9)
    (hw : ∀ i < 64, (c.words.val[i]!).val =
      if i < c.values.length then packWord (c.values.val[i]!) else 0) : CodesOk c := by
  refine ⟨hl, hm, fun i hi => ?_⟩
  rw [hw i hi]
  by_cases h : i < c.values.length
  · rw [if_pos h]; rfl
  · rw [if_neg h, getElem!_neg _ _ (by simp only [Slice.length] at h; omega)]; rfl

theorem offsets_spec : OFFSETS ⦃ c => CodesOk c ∧ DefaultOk c ∧
    c.values.val.map (fun p => (p.1.val, p.2.val)) = spec.offsetCodes ∧
    ints c.counts = spec.offsetDefault ∧ c.log.val = 5 ∧ c.max_log.val = 8 ⦄ := by
  unfold OFFSETS OFFSET_VALUES
  generalize hA : Array.repeat 32#usize (0#u32, 0#u8) = A
  apply WP.spec_bind (offset_values_loop_spec A 0#u8 (by simp) (by simp))
  intro a ha
  simp only [lift, bind_ok]
  have hts : a.to_slice.val = a.val := by simp [Array.to_slice]
  have hal : a.val.length = 32 := a.property
  apply WP.spec_bind (words_spec a.to_slice (by simp only [Slice.length, hts, hal]; omega))
  intro w hw
  simp only [WP.spec_ok]
  generalize hC : (Array.make 29#usize [1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 2#i16, 2#i16, 2#i16,
    1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16,
    1#i16, (-1)#i16, (-1)#i16, (-1)#i16, (-1)#i16, (-1)#i16] OFFSETS._proof_6).to_slice = C
  have hcnt : ints C = spec.offsetDefault := by rw [← hC]; decide +kernel
  have hCl : C.length = 29 := by
    have : (ints C).length = 29 := by rw [hcnt]; rfl
    simpa [ints, Slice.length] using this
  have hmap : a.to_slice.val.map (fun p => (p.1.val, p.2.val)) = spec.offsetCodes := by
    rw [hts]
    apply List.ext_getElem (by simp [hal, spec.offsetCodes])
    intro i h1 h2
    have hi : i < 32 := by simpa [hal] using h1
    obtain ⟨e1, e2⟩ := ha i hi
    rw [getElem!_pos a.val i (by omega)] at e1 e2
    simp [spec.offsetCodes, e1, e2]
  refine ⟨codes_ok_of _ (by simp [Slice.length, hts, hal]) (by show (8#u8 : Std.U8).val ≤ 9; decide) (by
      intro i hi; have := hw i hi; simpa [Slice.length, hts] using this),
    ⟨by show 4 ≤ (5#u8 : Std.U8).val; decide, by show (5#u8 : Std.U8).val ≤ 9; decide, by simp only [Slice.length] at hCl ⊢; rw [hCl, hts, hal]; omega,
      by rw [hcnt]; decide, by rw [hcnt]; show Fills 5 spec.offsetDefault; unfold Fills; decide +kernel⟩,
    hmap, hcnt, rfl, rfl⟩

theorem values_spec (N : Std.Usize) (least : Std.U32) (extra : Slice Std.U8)
    (hl : extra.length ≤ N.val) (hx : ∀ b ∈ extra.val, b.val < 32)
    (hb : vbase least.val N.val (extra.val.map (·.val)) N.val < 2 ^ 32) :
    values N least extra ⦃ r => ∀ c < N.val,
      (r.val[c]!).1.val = vbase least.val N.val (extra.val.map (·.val)) c ∧
      (r.val[c]!).2.val = vbits N.val (extra.val.map (·.val)) c ⦄ := by
  unfold values
  exact values_loop_spec extra hl hx least.val hb _ least 0#usize (by simp)
    (by simp [vbase]) (by simp)

theorem literal_lengths_spec : LITERAL_LENGTHS ⦃ c => CodesOk c ∧ DefaultOk c ∧
    c.values.val.map (fun p => (p.1.val, p.2.val)) = spec.literalLengthCodes ∧
    ints c.counts = spec.literalLengthDefault ∧ c.log.val = 6 ∧ c.max_log.val = 9 ⦄ := by
  unfold LITERAL_LENGTHS LITERAL_LENGTH_VALUES
  simp only [lift, bind_ok]
  generalize hE : (Array.make 20#usize [1#u8, 1#u8, 1#u8, 1#u8, 2#u8, 2#u8, 3#u8, 3#u8, 4#u8, 6#u8,
    7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8]
    ).to_slice = E
  have hEv : E.val.map (·.val) = [1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by
    rw [← hE]; decide +kernel
  have hEl : E.val.length = 20 := by
    have := congrArg List.length hEv; simpa using this
  apply WP.spec_bind (values_spec 36#usize 0#u32 E (by simp only [Slice.length, hEl]; decide)
    (by
      intro b hb
      have : b.val ∈ E.val.map (·.val) := List.mem_map_of_mem hb
      rw [hEv] at this; simp at this; omega)
    (by rw [hEv]; decide +kernel))
  intro a ha
  have hts : a.to_slice.val = a.val := by simp [Array.to_slice]
  have hal : a.val.length = 36 := a.property
  apply WP.spec_bind (words_spec a.to_slice (by simp only [Slice.length, hts, hal]; omega))
  intro w hw
  simp only [WP.spec_ok]
  generalize hC : (Array.make 36#usize [4#i16, 3#i16, 2#i16, 2#i16, 2#i16, 2#i16, 2#i16, 2#i16,
    2#i16, 2#i16, 2#i16, 2#i16, 2#i16, 1#i16, 1#i16, 1#i16, 2#i16, 2#i16, 2#i16, 2#i16, 2#i16, 2#i16,
    2#i16, 2#i16, 2#i16, 3#i16, 2#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, (-1)#i16, (-1)#i16,
    (-1)#i16, (-1)#i16]).to_slice = C
  have hcnt : ints C = spec.literalLengthDefault := by rw [← hC]; decide +kernel
  have hCl : C.length = 36 := by
    have : (ints C).length = 36 := by rw [hcnt]; rfl
    simpa [ints, Slice.length] using this
  have hmap : a.to_slice.val.map (fun p => (p.1.val, p.2.val)) = spec.literalLengthCodes := by
    rw [hts]
    have hspec : spec.literalLengthCodes = (List.range 36).map (fun c =>
        (vbase 0 36 [1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] c,
         vbits 36 [1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] c)) := by
      decide +kernel
    rw [hspec]
    apply List.ext_getElem (by simp [hal])
    intro i h1 h2
    have hi : i < 36 := by simpa [hal] using h1
    obtain ⟨e1, e2⟩ := ha i hi
    rw [getElem!_pos a.val i (by omega), hEv] at e1 e2
    simp [e1, e2]
  refine ⟨codes_ok_of _ (by simp [Slice.length, hts, hal]) (by show (9#u8 : Std.U8).val ≤ 9; decide) (by
      intro i hi; have := hw i hi; simpa [Slice.length, hts] using this),
    ⟨by show 4 ≤ (6#u8 : Std.U8).val; decide, by show (6#u8 : Std.U8).val ≤ 9; decide,
      by simp only [Slice.length] at hCl ⊢; rw [hCl, hts, hal],
      by rw [hcnt]; decide, by rw [hcnt]; show Fills 6 spec.literalLengthDefault; unfold Fills; decide +kernel⟩,
    hmap, hcnt, rfl, rfl⟩

theorem match_lengths_spec : MATCH_LENGTHS ⦃ c => CodesOk c ∧ DefaultOk c ∧
    c.values.val.map (fun p => (p.1.val, p.2.val)) = spec.matchLengthCodes ∧
    ints c.counts = spec.matchLengthDefault ∧ c.log.val = 6 ∧ c.max_log.val = 9 ⦄ := by
  unfold MATCH_LENGTHS MATCH_LENGTH_VALUES
  simp only [lift, bind_ok]
  generalize hE : (Array.make 21#usize [1#u8, 1#u8, 1#u8, 1#u8, 2#u8, 2#u8, 3#u8, 3#u8, 4#u8, 4#u8,
    5#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8]
    ).to_slice = E
  have hEv : E.val.map (·.val) = [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by
    rw [← hE]; decide +kernel
  have hEl : E.val.length = 21 := by
    have := congrArg List.length hEv; simpa using this
  apply WP.spec_bind (values_spec 53#usize 3#u32 E (by simp only [Slice.length, hEl]; decide)
    (by
      intro b hb
      have : b.val ∈ E.val.map (·.val) := List.mem_map_of_mem hb
      rw [hEv] at this; simp at this; omega)
    (by rw [hEv]; decide +kernel))
  intro a ha
  have hts : a.to_slice.val = a.val := by simp [Array.to_slice]
  have hal : a.val.length = 53 := a.property
  apply WP.spec_bind (words_spec a.to_slice (by simp only [Slice.length, hts, hal]; omega))
  intro w hw
  simp only [WP.spec_ok]
  generalize hC : (Array.make 53#usize [1#i16, 4#i16, 3#i16, 2#i16, 2#i16, 2#i16, 2#i16, 2#i16,
    2#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16,
    1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16,
    1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, 1#i16, (-1)#i16, (-1)#i16,
    (-1)#i16, (-1)#i16, (-1)#i16, (-1)#i16, (-1)#i16]).to_slice = C
  have hcnt : ints C = spec.matchLengthDefault := by rw [← hC]; decide +kernel
  have hCl : C.length = 53 := by
    have : (ints C).length = 53 := by rw [hcnt]; rfl
    simpa [ints, Slice.length] using this
  have hmap : a.to_slice.val.map (fun p => (p.1.val, p.2.val)) = spec.matchLengthCodes := by
    rw [hts]
    have hspec : spec.matchLengthCodes = (List.range 53).map (fun c =>
        (vbase 3 53 [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] c,
         vbits 53 [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] c)) := by
      decide +kernel
    rw [hspec]
    apply List.ext_getElem (by simp [hal])
    intro i h1 h2
    have hi : i < 53 := by simpa [hal] using h1
    obtain ⟨e1, e2⟩ := ha i hi
    rw [getElem!_pos a.val i (by omega), hEv] at e1 e2
    simp [e1, e2]
  refine ⟨codes_ok_of _ (by simp [Slice.length, hts, hal]) (by show (9#u8 : Std.U8).val ≤ 9; decide) (by
      intro i hi; have := hw i hi; simpa [Slice.length, hts] using this),
    ⟨by show 4 ≤ (6#u8 : Std.U8).val; decide, by show (6#u8 : Std.U8).val ≤ 9; decide,
      by simp only [Slice.length] at hCl ⊢; rw [hCl, hts, hal],
      by rw [hcnt]; decide, by rw [hcnt]; show Fills 6 spec.matchLengthDefault; unfold Fills; decide +kernel⟩,
    hmap, hcnt, rfl, rfl⟩

end zstd_decoder
