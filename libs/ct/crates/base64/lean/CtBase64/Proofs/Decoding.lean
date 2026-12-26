/-
`decode` (`src/lib.rs`), proven on the extracted code: it returns the bytes whose encoding the
text is, and refuses exactly the texts that encode no bytes.
-/
import CtBase64.Proofs.Roundtrip

open Aeneas Aeneas.Std Result

namespace ct_base64

/-- The text ends in `=`. -/
def LastPad (t : List Std.U8) : Prop := 1 ≤ t.length ∧ t[t.length - 1]!.val = 61

/-- The second-last octet of the text is `=`. -/
def SecondPad (t : List Std.U8) : Prop := 2 ≤ t.length ∧ t[t.length - 2]!.val = 61

instance (t : List Std.U8) : Decidable (LastPad t) := by unfold LastPad; infer_instance
instance (t : List Std.U8) : Decidable (SecondPad t) := by unfold SecondPad; infer_instance

/-- `L` symbols come before the padding of `text`: with a padded alphabet, a text of whole blocks
that ends in at most two `=`, and otherwise all of `text`. -/
def PadShape (al : Alphabet) (text : List Std.U8) (L : Nat) : Prop :=
  if al.pad then text.length % 4 = 0 ∧ (SecondPad text → LastPad text) ∧
    L = text.length - (if LastPad text then 1 else 0) - (if SecondPad text then 1 else 0)
  else L = text.length

/-- What `unpadded` returns: the symbols before the padding, or a refusal. -/
def Unpadded (al : Alphabet) (text : List Std.U8) :
    core.result.Result (Slice Std.U8) Error → Prop
  | .Ok s => s.val = text.take s.length ∧ PadShape al text s.length
  | .Err e => e = .InvalidEncoding ∧ al.pad = true ∧
      (text.length % 4 ≠ 0 ∨ (SecondPad text ∧ ¬ LastPad text))

theorem unpadded_spec (text : Slice Std.U8) (al : Alphabet) :
    unpadded text al ⦃ r => Unpadded al text.val r ⦄ := by
  unfold unpadded
  cases al
  · simp only [Alphabet.padded]
    refine ok_bind _ ?_
    simp only [↓reduceIte]
    step as ⟨q, hq⟩
    step as ⟨q4, hq4⟩
    split
    · rename_i hne
      simp only [WP.spec_ok, Unpadded, Alphabet.pad, true_and]
      left
      have : q4 ≠ text.len := by simpa using hne
      scalar_tac
    · rename_i heq
      have heq' : q4.val = text.val.length := by simpa using heq
      clear heq
      have hm : text.val.length % 4 = 0 := by
        have hlen : text.len.val = text.val.length := by simp
        omega
      apply WP.spec_bind (Pₘ := fun l => l = decide (LastPad text.val))
      · split
        · step*
          simp only [LastPad, kernel.PAD]
          have hlen : text.len.val = text.val.length := by simp
          have hi : i2.val = text.val.length - 1 := by omega
          have h61 : (61#u8).val = 61 := rfl
          rw [i3_post, decide_eq_decide, getElem!_pos _ _ (by omega), UScalar.eq_equiv, h61]
          simp only [hi]
          constructor
          · intro h; exact ⟨by omega, h⟩
          · intro h; exact h.2
        · rename_i hn
          rw [WP.spec_ok]; simp only [LastPad]
          have hn' : ¬ (1 ≤ text.len.val) := by simpa using hn
          have : ¬ (1 ≤ text.val.length) := by
            have : text.len.val = text.val.length := by simp
            omega
          exact (decide_eq_false fun h => this h.1).symm
      rintro _ rfl
      apply WP.spec_bind (Pₘ := fun l => l = decide (SecondPad text.val))
      · split
        · step*
          simp only [SecondPad, kernel.PAD]
          have hlen : text.len.val = text.val.length := by simp
          have hi : i2.val = text.val.length - 2 := by omega
          have h61 : (61#u8).val = 61 := rfl
          rw [i3_post, decide_eq_decide, getElem!_pos _ _ (by omega), UScalar.eq_equiv, h61]
          simp only [hi]
          constructor
          · intro h; exact ⟨by omega, h⟩
          · intro h; exact h.2
        · rename_i hn
          rw [WP.spec_ok]; simp only [SecondPad]
          have hn' : ¬ (2 ≤ text.len.val) := by simpa using hn
          have : ¬ (2 ≤ text.val.length) := by
            have : text.len.val = text.val.length := by simp
            omega
          exact (decide_eq_false fun h => this h.1).symm
      rintro _ rfl
      have hfrom : ∀ x : Bool, (core.convert.num.FromUsizeBool.from x).val = if x then 1 else 0 := by
        intro x; cases x <;> rfl
      have hok : (do
          let i2 ← lift (core.convert.num.FromUsizeBool.from (decide (LastPad text.val)))
          let i3 ← text.len - i2
          let i4 ← lift (core.convert.num.FromUsizeBool.from (decide (SecondPad text.val)))
          let i5 ← i3 - i4
          let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := i5 } text
          ok (core.result.Result.Ok s)) ⦃ r => Unpadded Alphabet.Standard text.val r ⦄ ∨
          (SecondPad text.val ∧ ¬ LastPad text.val) := by
        by_cases hc : SecondPad text.val ∧ ¬ LastPad text.val
        · exact .inr hc
        left
        simp only [lift]
        refine ok_bind _ ?_
        have hl1 : (if LastPad text.val then 1 else 0) ≤ text.val.length := by
          unfold LastPad; split_ifs <;> omega
        have hlen : text.len.val = text.val.length := by simp
        have hl2 : (if SecondPad text.val then 1 else 0) ≤
            text.val.length - (if LastPad text.val then 1 else 0) := by
          unfold SecondPad LastPad; split_ifs <;> omega
        step*
        · simp only [Unpadded, PadShape, Alphabet.pad, ↓reduceIte]
          have hsl : s.length = text.val.length - (if LastPad text.val then 1 else 0) -
              (if SecondPad text.val then 1 else 0) := by
            rw [s_post1, i5_post, i3_post, hfrom, hfrom, hlen]; simp
          refine ⟨?_, hm, fun h => by_contra fun hn => hc ⟨h, hn⟩, hsl⟩
          rw [s_post, s_post1]
          simp [List.slice]
      split
      · rename_i hs
        split
        · rename_i hl
          simp only [decide_eq_true_eq] at hs hl
          rcases hok with h | h
          · simpa [hs, hl] using h
          · exact absurd hl h.2
        · rename_i hl
          simp only [decide_eq_true_eq] at hs hl
          rw [WP.spec_ok]
          exact ⟨rfl, rfl, .inr ⟨hs, hl⟩⟩
      · rename_i hs
        simp only [decide_eq_true_eq] at hs
        rcases hok with h | h
        · exact h
        · exact absurd h.1 hs
  · simp only [Alphabet.padded, Bool.false_eq_true, ↓reduceIte, Unpadded, PadShape,
      Alphabet.pad]
    simp
  · simp only [Alphabet.padded, Bool.false_eq_true, ↓reduceIte, Unpadded, PadShape,
      Alphabet.pad]
    simp

/-- Symbols that are the encoding of some bytes, before padding: every symbol in the alphabet,
a length that leaves no lone symbol, and no bits set past the last byte. -/
def Canon (al : Alphabet) (sy : List Std.U8) : Prop :=
  AllValid al sy sy.length ∧ sy.length % 4 ≠ 1 ∧
    ∀ k, decLen sy.length ≤ k → decByte al sy k = 0

/-- `Canon` as the kernels check it: the whole chunks, then the symbols after them. -/
theorem canon_split (al : Alphabet) (sy : List Std.U8) (B R : Nat) (hL : sy.length = 4 * B + R) :
    Canon al sy ↔ AllValid al (sy.take (4 * B)) (4 * B) ∧
      (AllValid al (sy.drop (4 * B)) R ∧ R % 4 ≠ 1 ∧
        ∀ k, 3 * R / 4 ≤ k → decByte al (sy.drop (4 * B)) k = 0) := by
  unfold Canon AllValid
  constructor
  · rintro ⟨hv, hr, hx⟩
    refine ⟨fun j hj => (valid_take al sy _ j hj).mpr (hv j (by omega)),
      fun j hj => (valid_drop al sy _ j).mpr (hv _ (by omega)), by omega, fun k hkr => ?_⟩
    rw [decByte_drop al sy B k]
    exact hx _ (by unfold decLen; omega)
  · rintro ⟨hw, hl, hr, hx⟩
    refine ⟨fun j hj => ?_, by omega, fun k hk => ?_⟩
    · by_cases hjb : j < 4 * B
      · exact (valid_take al sy _ j hjb).mp (hw j hjb)
      · have := (valid_drop al sy (4 * B) (j - 4 * B)).mp (hl _ (by omega))
        rwa [show 4 * B + (j - 4 * B) = j by omega] at this
    · have hd : decLen sy.length = 3 * B + 3 * R / 4 := by unfold decLen; omega
      have := hx (k - 3 * B) (by omega)
      rwa [decByte_drop, show 3 * B + (k - 3 * B) = k by omega] at this

theorem sym_valid (al : Alphabet) (t : List Std.U8) (j : Nat) (hv : Valid al t j) :
    t[j]!.val = sym al (value al t j) := by
  have hb : t[j]!.val < 256 := by have := (t[j]! : Std.U8).hBounds; scalar_tac
  unfold Valid at hv
  unfold value
  cases h : valueOf al t[j]!.val with
  | none => rw [h] at hv; simp at hv
  | some w => exact ((sym_valueOf al _ hb w h).2).symm

/-- Symbols that pass the kernels' checks, padded as `unpadded` accepts, are the encoding of the
bytes the kernels write. -/
theorem canon_encodes (al : Alphabet) (text sy v : List Std.U8) (hsy : sy = text.take sy.length)
    (hc : Canon al sy) (hv : v.length = decLen sy.length)
    (hb : ∀ k < v.length, v[k]!.val = decByte al sy k) (hp : PadShape al text sy.length) :
    Encodes al v text := by
  obtain ⟨hall, hmod, hx⟩ := hc
  have hb' : ∀ k, byteAt v k = decW (value al sy) k := by
    intro k
    rw [← decByte_eq]
    unfold byteAt
    split
    · rename_i hk; exact hb k hk
    · rename_i hk; exact (hx k (by omega)).symm
  have hg := group_decW v _ (value_lt al sy) hb'
  have hS : symbolCount v.length = sy.length := by rw [hv]; exact symbolCount_decLen _ hmod
  have hle : sy.length ≤ text.length := by
    have := congrArg List.length hsy; simp at this; omega
  have htk : ∀ k < sy.length, text[k]! = sy[k]! := fun k hk => by
    have := getElem!_take' text sy.length k hk
    rw [← hsy] at this; exact this.symm
  have hlp : (if LastPad text then 1 else 0) ≤ 1 := by split <;> omega
  have hsp : (if SecondPad text then 1 else 0) ≤ 1 := by split <;> omega
  unfold Encodes textLength
  rw [hS]
  unfold PadShape at hp
  cases hpad : al.pad
  · simp only [hpad, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    refine ⟨by omega, fun k hk => ?_⟩
    have hk' : k < sy.length := by omega
    simp only [hk', ↓reduceIte]
    rw [hg, htk k hk']
    exact sym_valid al sy k (hall k (by omega))
  · simp only [hpad, ↓reduceIte] at hp ⊢
    obtain ⟨h4, hsl, hL⟩ := hp
    have hsl' : (if SecondPad text then 1 else 0) ≤ (if LastPad text then 1 else 0) := by
      by_cases h : SecondPad text
      · simp [h, hsl h]
      · simp [h]
    refine ⟨by rw [hv]; unfold decLen; omega, fun k hk => ?_⟩
    split
    · rename_i hkL
      rw [hg, htk k hkL]
      exact sym_valid al sy k (hall k hkL)
    · rename_i hkL
      by_cases hk1 : k = text.length - 1
      · have : LastPad text := by
          by_contra hn; simp only [hn, ↓reduceIte] at hsl' hL; omega
        rw [hk1]; exact this.2
      · have : SecondPad text := by
          by_contra hn; simp only [hn, ↓reduceIte] at hsl' hL; split at hL <;> omega
        rw [show k = text.length - 2 by split at hL <;> omega]; exact this.2

/-- The encoding of some bytes passes the kernels' checks. -/
theorem encodes_canon (al : Alphabet) (v text : List Std.U8) (he : Encodes al v text) :
    PadShape al text (symbolCount v.length) ∧
      Canon al (text.take (symbolCount v.length)) := by
  obtain ⟨hlen, hk⟩ := he
  have hS : symbolCount v.length ≤ text.length := by
    rw [hlen]; unfold textLength symbolCount; split <;> omega
  generalize hSd : symbolCount v.length = S at hS hk
  have hsym : ∀ k < S, text[k]!.val = sym al (group v k) := fun k h => by
    rw [hk k (by omega)]; simp only [h, ↓reduceIte]
  have hpad : ∀ k, S ≤ k → k < text.length → text[k]!.val = 61 := fun k h1 h2 => by
    have : ¬ k < S := by omega
    rw [hk k h2]; simp only [this, ↓reduceIte]
  have hne : ∀ k < S, text[k]!.val ≠ 61 := fun k h => by
    rw [hsym k h]; exact (sym_ascii al _ (group_lt v k)).1
  refine ⟨?_, ?_⟩
  · unfold PadShape
    unfold textLength at hlen
    cases hp : al.pad
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hlen ⊢; omega
    · simp only [hp, ↓reduceIte] at hlen ⊢
      have hLP : LastPad text ↔ S < text.length := by
        unfold LastPad
        constructor
        · rintro ⟨h1, h2⟩; by_contra h; exact hne _ (by omega) h2
        · intro h; exact ⟨by omega, hpad _ (by omega) (by omega)⟩
      have hSP : SecondPad text ↔ S + 2 ≤ text.length := by
        unfold SecondPad
        constructor
        · rintro ⟨h1, h2⟩; by_contra h; exact hne _ (by omega) h2
        · intro h; exact ⟨by omega, hpad _ (by omega) (by omega)⟩
      have h2 : text.length ≤ S + 2 := by rw [hlen, ← hSd]; unfold symbolCount; omega
      refine ⟨by omega, fun h => hLP.mpr (by have := hSP.mp h; omega), ?_⟩
      by_cases h1 : S < text.length
      · by_cases h2' : S + 2 ≤ text.length
        · simp only [hLP.mpr h1, hSP.mpr h2', ↓reduceIte]; omega
        · simp only [hLP.mpr h1, show ¬ SecondPad text from fun h => h2' (hSP.mp h), ↓reduceIte]
          omega
      · simp only [show ¬ LastPad text from fun h => h1 (hLP.mp h),
          show ¬ SecondPad text from fun h => h1 (by have := hSP.mp h; omega), ↓reduceIte]
        omega
  · have htl : (text.take S).length = S := by simp; omega
    have hval : ∀ j, value al (text.take S) j = if j < S then group v j else 0 := by
      intro j
      split
      · rename_i hj
        rw [value_take al text S j hj]
        unfold value
        rw [hsym j hj, valueOf_sym al _ (group_lt v j)]; rfl
      · rename_i hj
        exact value_past al _ j (by omega)
    unfold Canon
    rw [htl]
    refine ⟨fun j hj => ?_, by rw [← hSd]; exact symbolCount_mod _, fun k hk => ?_⟩
    · rw [valid_take al text S j hj]
      unfold Valid
      rw [hsym j hj, valueOf_sym al _ (group_lt v j)]; rfl
    · rw [decByte_eq, show value al (text.take S) = fun j => if j < S then group v j else 0 from
        funext hval, ← hSd, decW_group]
      rw [← hSd, decLen_symbolCount] at hk
      exact byteAt_past v k hk

/-- What `decode` returns: the bytes that `text` encodes, or a refusal when it encodes none. -/
def Decodes (al : Alphabet) (text : List Std.U8) :
    core.result.Result (alloc.vec.Vec Std.U8) Error → Prop
  | .Ok v => Encodes al v.val text
  | .Err e => e = .InvalidEncoding ∧ ∀ v, ¬ Encodes al v text

/-- `decode`: the bytes whose encoding `text` is, and a refusal exactly when there are none. -/
theorem decode_spec (text : Slice Std.U8) (al : Alphabet) :
    decode text al ⦃ r => Decodes al text.val r ⦄ := by
  unfold decode
  apply WP.spec_bind (unpadded_spec text al)
  rintro r hr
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
    simp only [kernel.CHUNK_BLOCKS]
    step*
    have hsyl : sy.len.val = sy.length := by simp
    have hi1 : i1.val = 64 := by rw [i1_post]
    have hch : chunks.val = sy.length / 64 := by rw [chunks_post, hsyl, hi1]
    simp only [lift]
    apply WP.spec_bind ((WP.spec_ok (p := (· = alloc.vec.Vec.deref_mut bytes)) _).mpr rfl)
    rintro _ rfl
    simp only [alloc.vec.Vec.deref_mut]
    have hbs : bytes.slice.length = i10.val := bytes_post1
    step as ⟨i11, i11_post⟩
    step as ⟨i12, i12_post⟩
    step as ⟨full, tail, back, hfl, htl, hfv, htv, hback⟩
    step
    step
    have hc64 : 64 * chunks.val ≤ sy.length := by rw [hch]; omega
    have hwl : whole.length = 4 * (16 * chunks.val) := by rw [whole_post, i2_post, hi1]; ring
    have hll : last.length = sy.length - 64 * chunks.val := by rw [whole_post1, i2_post, hi1]
    have hfl' : full.length = 48 * chunks.val := by rw [hfl, i12_post, i11_post]
    have htl' : tail.length = 3 * (sy.length - 64 * chunks.val) / 4 := by
      rw [htl, hbs, i10_post, i5_post, i4_post, i9_post, i8_post, i7_post, hsyl, i12_post,
        i11_post]
      omega
    apply WP.spec_bind (decode_whole_spec whole full s62 s63 al s62_post s63_post
      (by rw [hwl]; omega) (by rw [hfl', hwl]; omega))
    rintro ⟨i13, full1⟩ ⟨hw1, hw2, hw3⟩
    apply WP.spec_bind (decode_last_spec last tail s62 s63 al s62_post s63_post
      (by rw [hll, hch]; omega) (by rw [htl', hll]))
    rintro ⟨i14, tail1⟩ ⟨hl1, hl2, hl3⟩
    simp only at hw1 hw2 hw3 hl1 hl2 hl3
    have hwv : whole.val = sy.val.take (4 * (16 * chunks.val)) := by
      rw [whole_post2, i2_post, hi1]; ring_nf
    have hlv : last.val = sy.val.drop (4 * (16 * chunks.val)) := by
      rw [whole_post3, i2_post, hi1]; ring_nf
    have hLR : sy.val.length = 4 * (16 * chunks.val) + (sy.length - 64 * chunks.val) := by
      change sy.length = _; omega
    have hcanon : Canon al sy.val ↔ i13.val = 0 ∧ i14.val = 0 := by
      rw [hw2, hl2, canon_split al sy.val (16 * chunks.val) _ hLR, ← hwv, ← hlv, hwl, hll, htl']
    have hor : (i13 ||| i14).val = 0 ↔ i13.val = 0 ∧ i14.val = 0 := by
      rw [UScalar.val_or, Nat.or_eq_zero_iff]
    change (if (i13 ||| i14 != 0#u16) = true then ok (core.result.Result.Err Error.InvalidEncoding)
      else ok (core.result.Result.Ok { slice := back (full1, tail1) })) ⦃ r => Decodes al text.val r ⦄
    by_cases hne : (i13 ||| i14 != 0#u16) = true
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
      have h0 := hor.mpr (hcanon.mp hc')
      have hz : (i13 ||| i14) = 0#u16 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
      simp [hz] at hne
    · have hz : (i13 ||| i14).val = 0 := by
        have h := hne
        rw [Bool.not_eq_true, bne_eq_false_iff_eq] at h
        rw [h]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Decodes]
      have hc := hcanon.mpr (hor.mp hz)
      have hsplit := (canon_split al sy.val (16 * chunks.val) _ hLR).mp hc
      rw [← hwv, ← hlv] at hsplit
      obtain ⟨hwa, hla, -, -⟩ := hsplit
      have hf3 : full1.length = 48 * chunks.val := by omega
      have ht3 : tail1.length = 3 * (sy.length - 64 * chunks.val) / 4 := by omega
      obtain ⟨hv1, hv2⟩ := hback full1 tail1 (by omega) (by omega)
      have hvl : (back (full1, tail1)).val.length = decLen sy.length := by
        have : (back (full1, tail1)).val.length = (back (full1, tail1)).length := rfl
        rw [this, hv2, hbs, i10_post, i5_post, i4_post, i9_post, i8_post, i7_post, hsyl]
        unfold decLen; rfl
      apply canon_encodes al text.val sy.val _ hsy hc hvl _ hp
      intro k hk
      have hfl1 : full1.val.length = 48 * chunks.val := hf3
      rw [hvl] at hk; unfold decLen at hk
      rw [hv1, get_append]
      split
      · rename_i hk1
        have := hw3 (by rw [hwl]; exact hwa) k (by omega)
        rw [this, hwv, decByte_take al sy.val _ k (by omega)]
      · rename_i hk1
        have := hl3 (by rw [hll]; exact hla) (k - full1.val.length) (by omega)
        rw [this, hlv, decByte_drop al sy.val _ _]
        congr 1
        omega

/-- `text` is the standard alphabet's canonical encoding of `bytes`, padded or unpadded, as Tor's
directory documents carry keys and digests. -/
def EncodesEither (bytes text : List Std.U8) : Prop :=
  Encodes .Standard bytes text ∨ Encodes .StandardUnpadded bytes text

/-- What `decode_padding_optional` returns: the bytes that `text` encodes with or without padding,
or a refusal when it encodes none either way. -/
def DecodesEither (text : List Std.U8) :
    core.result.Result (alloc.vec.Vec Std.U8) Error → Prop
  | .Ok v => EncodesEither v.val text
  | .Err e => e = .InvalidEncoding ∧ ∀ v, ¬ EncodesEither v text

theorem sym_standard_unpadded : sym .StandardUnpadded = sym .Standard := by
  funext v; rfl

/-- A padded text has whole blocks. -/
theorem standard_whole (v text : List Std.U8) (he : Encodes .Standard v text) :
    text.length % 4 = 0 := by
  have hl := he.1
  simp only [textLength, Alphabet.pad, ↓reduceIte] at hl
  omega

/-- An unpadded text of whole blocks needs no padding, so it is the padded text too. -/
theorem unpadded_whole (v text : List Std.U8) (h4 : text.length % 4 = 0)
    (he : Encodes .StandardUnpadded v text) : Encodes .Standard v text := by
  obtain ⟨hl, hk⟩ := he
  simp only [textLength, Alphabet.pad, Bool.false_eq_true, ↓reduceIte] at hl
  refine ⟨?_, fun k hk' => ?_⟩
  · simp only [textLength, Alphabet.pad, ↓reduceIte]
    unfold symbolCount at hl
    omega
  · rw [hk k hk', sym_standard_unpadded]

/-- A text with a partial block is never padded. -/
theorem partial_unpadded (v text : List Std.U8) (h4 : text.length % 4 ≠ 0) :
    EncodesEither v text ↔ Encodes .StandardUnpadded v text :=
  ⟨fun h => h.elim (fun hs => absurd (standard_whole v text hs) h4) id, .inr⟩

theorem whole_standard (v text : List Std.U8) (h4 : text.length % 4 = 0) :
    EncodesEither v text ↔ Encodes .Standard v text :=
  ⟨fun h => h.elim id (unpadded_whole v text h4), .inl⟩

/-- `decode_padding_optional`: the bytes whose padded or unpadded standard encoding `text` is,
and a refusal exactly when there are none. -/
theorem decode_padding_optional_spec (text : Slice Std.U8) :
    decode_padding_optional text ⦃ r => DecodesEither text.val r ⦄ := by
  unfold decode_padding_optional
  step as ⟨q, hq⟩
  step as ⟨q4, hq4⟩
  have hlen : text.len.val = text.val.length := by simp
  by_cases h4 : text.val.length % 4 = 0
  · have heq : q4 = text.len := UScalar.eq_of_val_eq (by rw [hq4, hq, hlen]; omega)
    rw [ite_cond_eq_true _ _ (eq_true heq)]
    refine ok_bind _ ?_
    apply WP.spec_mono (decode_spec text .Standard)
    rintro r hr
    cases r with
    | Ok v => exact (whole_standard v.val text.val h4).mpr hr
    | Err e => exact ⟨hr.1, fun v hv => hr.2 v ((whole_standard v text.val h4).mp hv)⟩
  · have hne : q4 ≠ text.len := fun h => h4 (by
      have := congrArg UScalar.val h
      rw [hq4, hq, hlen] at this
      omega)
    rw [ite_cond_eq_false _ _ (eq_false hne)]
    refine ok_bind _ ?_
    apply WP.spec_mono (decode_spec text .StandardUnpadded)
    rintro r hr
    cases r with
    | Ok v => exact (partial_unpadded v.val text.val h4).mpr hr
    | Err e => exact ⟨hr.1, fun v hv => hr.2 v ((partial_unpadded v text.val h4).mp hv)⟩

end ct_base64
