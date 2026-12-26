/-
The public encode functions (`src/lib.rs`), proven on the extracted code: `text_len` is the
length of RFC 4648 text, and `encode_to_slice` and `encode` write it. The `Encoding` trait's
methods meet the same specifications with the type's alphabet; `Decoding.lean` proves `decode`,
and `Vartime.lean` the decoder `vartime_decode_in_place` builds on.
-/
import CtBase64.Proofs.Encode
import CtBase64.Proofs.Decoding
import CtBase64.Proofs.Vartime

open Aeneas Aeneas.Std Result

namespace ct_base64

/-- `text_len`: the length of the text of `n` bytes. `hfit` holds for every length a Rust slice
of bytes has. -/
@[step] theorem text_len_spec (n : Std.Usize) (a : Alphabet)
    (hfit : 4 * (n.val / 3) + 4 ≤ Usize.max) :
    text_len n a ⦃ r => r.val = textLength a n.val ⦄ := by
  unfold text_len
  step*
  have hm : Usize.max ≥ 4 := by omega
  split
  · rename_i h0
    have : rest.val = 0 := by simp [h0]
    step*
    simp only [textLength, symbolCount, Alphabet.pad]
    cases a <;> simp <;> omega
  · rename_i h0
    have : rest.val ≠ 0 := fun h => h0 (by scalar_tac)
    cases a
    · simp [Alphabet.padded]
      step*
      simp only [textLength, Alphabet.pad, ↓reduceIte]
      omega
    · simp [Alphabet.padded]
      step*
      simp only [textLength, Alphabet.pad, symbolCount, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp [Alphabet.padded]
      step*
      simp only [textLength, Alphabet.pad, symbolCount, Bool.false_eq_true, ↓reduceIte]
      omega

/-- What `encode_to_slice` returns: `InvalidLength` with the text left as it was for a text of
the wrong length, and otherwise the encoding of the input. -/
def EncodeResult (a : Alphabet) (input text : List Std.U8)
    (r : core.result.Result Unit Error) (out : List Std.U8) : Prop :=
  if text.length = textLength a input.length then r = .Ok () ∧ Encodes a input out
  else r = .Err .InvalidLength ∧ out = text

/-- `encode_to_slice`. `hfit` holds for every Rust slice of bytes. -/
theorem encode_to_slice_spec (input text : Slice Std.U8) (a : Alphabet)
    (hfit : 4 * (input.length / 3) + 4 ≤ Usize.max) :
    encode_to_slice input text a ⦃ r => EncodeResult a input.val text.val r.1 r.2.val ⦄ := by
  unfold encode_to_slice EncodeResult
  simp only [kernel.CHUNK_BLOCKS]
  have hlen : ∀ x y : Std.Usize, ¬ (x != y) = true → x.val = y.val := by
    intro x y h; simp at h; rw [h]
  step*
  · have := hlen _ _ ‹_›
    simp only [Slice.len_val] at this i2_post
    simp only [textLength, symbolCount] at i2_post
    have : (input.len.val) = input.length := by simp
    split_ifs at i2_post <;> scalar_tac
  · have htl : text.length = textLength a input.length := by
      have := hlen _ _ ‹¬ (text.len != i2) = true›; simp only [Slice.len_val] at this i2_post; rw [this, i2_post]
    have hn : input.len.val = input.length := by simp
    have hi4 : i4.val = 48 := by rw [i4_post]
    have hi6 : i6.val = 64 := by rw [i6_post]
    have hch : chunks.val = input.length / 48 := by rw [chunks_post, hn, hi4]
    have htx := htl
    simp only [Slice.length] at htl
    simp only [htl, ↓reduceIte]
    have hsc : symbolCount input.length = 64 * chunks.val + symbolCount (input.length % 48) := by
      unfold symbolCount; rw [hch]; omega
    have hT : textLength a input.length =
        64 * chunks.val + textLength a (input.length % 48) := by
      unfold textLength symbolCount; rw [hch]; split_ifs <;> omega
    have htv : text.val.length = textLength a input.val.length := htx
    have hsym : symbols.length = 64 * (whole.length / 48) := by
      rw [symbols_post, i7_post, hi6, whole_post, i5_post, hi4]; omega
    apply WP.spec_bind (encode_whole_spec whole symbols s62 s63 a s62_post s63_post
      (by rw [whole_post, i5_post, hi4]; omega) hsym)
    rintro symbols1 ⟨hl1, hk1⟩
    have hsl : symbols1.val.length = 64 * chunks.val := by
      have h1 : symbols1.length = symbols.length := hl1
      rw [symbols_post, i7_post, hi6] at h1; exact h1
    have hw : ∀ k < 64 * chunks.val, symbols1.val[k]!.val = sym a (group input.val k) := by
      intro k hk
      rw [hk1 k (by change k < symbols1.val.length; omega), whole_post2, i5_post, hi4,
        show 48 * chunks.val = 3 * (16 * chunks.val) by ring, group_take _ _ _ (by omega)]
    have htail : tail.val.length = text.val.length - 64 * chunks.val := by
      have := symbols_post1; rw [i7_post, hi6] at this; exact this
    have hrl : rest.val.length = input.length % 48 := by
      have := whole_post1; rw [i5_post, hi4] at this; change rest.val.length = _ at this
      rw [this, hch]; omega
    apply WP.spec_bind (core.slice.Slice.is_empty_spec rest)
    intro b hb
    split
    · rename_i hb'
      rw [hb'] at hb
      have hr0 : input.length % 48 = 0 := by
        have : rest.length = 0 := by simpa using hb.symm
        change rest.val.length = 0 at this; omega
      have hT0 : textLength a input.length = 64 * chunks.val := by
        rw [hT, hr0]; unfold textLength symbolCount; split_ifs <;> rfl
      have ⟨hv, hbl⟩ := symbols_post4 symbols1 tail (by rw [hl1, symbols_post])
        (by rw [symbols_post1])
      rw [WP.spec_ok]
      refine ⟨rfl, ?_, ?_⟩
      · show (split_at_mut_back (symbols1, tail)).val.length = _
        exact hbl.trans htx
      · intro k hk
        have hk' : k < 64 * chunks.val := by
          have : (split_at_mut_back (symbols1, tail)).val.length = text.val.length := hbl
          change k < (split_at_mut_back (symbols1, tail)).val.length at hk
          rw [htv] at this
          change _ = textLength a input.length at this
          omega
        change (split_at_mut_back (symbols1, tail)).val[k]!.val = _
        rw [hv, get_append, hsl]
        have hsc' : k < symbolCount input.length := by rw [hsc]; omega
        simp only [hk', hsc', ↓reduceIte]
        exact hw k hk'
    · rename_i hb'
      have hr : input.length % 48 ≠ 0 := by
        have : rest.length ≠ 0 := by intro h; apply hb'; rw [hb]; simp [h]
        change rest.val.length ≠ 0 at this; omega
      have htlT : tail.val.length = textLength a (input.length % 48) := by
        rw [htail, htv]; change textLength a input.length - _ = _; rw [hT]; omega
      have hscr : symbolCount rest.length ≤ tail.length := by
        change symbolCount rest.val.length ≤ tail.val.length
        rw [hrl, htlT]; unfold textLength symbolCount; split_ifs <;> omega
      apply WP.spec_bind (encode_last_spec rest tail s62 s63 a s62_post s63_post
        (by change rest.val.length < 48; rw [hrl]; omega) hscr)
      rintro tail1 ⟨hlt, hkt⟩
      have ⟨hv, hbl⟩ := symbols_post4 symbols1 tail1 (by rw [hl1, symbols_post])
        (by rw [hlt, symbols_post1])
      rw [WP.spec_ok]
      refine ⟨rfl, ?_, ?_⟩
      · show (split_at_mut_back (symbols1, tail1)).val.length = _
        exact hbl.trans htx
      · intro k hk
        change k < (split_at_mut_back (symbols1, tail1)).val.length at hk
        change (split_at_mut_back (symbols1, tail1)).val[k]!.val = _
        have hbl' : (split_at_mut_back (symbols1, tail1)).val.length = text.val.length := hbl
        rw [hv, get_append, hsl]
        by_cases hk' : k < 64 * chunks.val
        · have hsc' : k < symbolCount input.length := by rw [hsc]; omega
          simp only [hk', hsc', ↓reduceIte]
          exact hw k hk'
        · simp only [hk', ↓reduceIte]
          have hlt' : tail1.val.length = tail.val.length := hlt
          have hkb : k - 64 * chunks.val < tail1.length := by
            change _ < tail1.val.length; rw [hlt', htail]; omega
          rw [hkt _ hkb, whole_post3, i5_post, hi4,
            show 48 * chunks.val = 3 * (16 * chunks.val) by ring, group_drop,
            show 4 * (16 * chunks.val) + (k - 64 * chunks.val) = k by omega, hsc]
          change (if k - 64 * chunks.val < symbolCount rest.val.length then _ else _) = _
          rw [hrl]
          split_ifs <;> first | rfl | omega

/-- Every octet of Base64 text is ASCII. -/
theorem encodes_ascii (a : Alphabet) (bytes text : List Std.U8) (he : Encodes a bytes text) :
    ∀ b ∈ text, b.val < 128 := by
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have := he.2 j hj
  rw [getElem!_pos text j hj] at this
  rw [this]
  split_ifs
  · exact (sym_ascii a _ (group_lt bytes j)).2
  · omega

theorem octets_cons (b : Std.U8) (s : List Std.U8) :
    octets (b :: s) = octets [b] ++ octets s := by
  ext1
  simp [octets]

/-- One octet below 128 encodes the character of that code. -/
theorem ascii_octet (b : Std.U8) (h : b.val < 128) : (octets [b]).IsValidUTF8 := by
  have h8 : ∀ n < 128, (ByteArray.mk #[UInt8.ofBitVec (BitVec.ofNat 8 n)]).validateUTF8 = true := by
    decide +kernel
  have hb := h8 b.val h
  have : b.bv = BitVec.ofNat 8 b.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [← this] at hb
  exact ByteArray.validateUTF8_eq_true_iff.mp hb

/-- Octets below 128 are valid UTF-8. -/
theorem ascii_valid (s : List Std.U8) (h : ∀ b ∈ s, b.val < 128) : (octets s).IsValidUTF8 := by
  induction s with
  | nil => exact ByteArray.isValidUTF8_empty
  | cons b s ih =>
    rw [octets_cons]
    exact (ascii_octet b (h b (by simp))).append (ih fun c hc => h c (by simp [hc]))

/-- The octets of a string, as a list. -/
def textOctets (s : String) : List Std.U8 := s.toByteArray.data.toList.map fun b => ⟨b.toBitVec⟩

theorem textOctets_ofByteArray (v : List Std.U8) (h : (octets v).IsValidUTF8) :
    textOctets (.ofByteArray (octets v) h) = v := by
  simp [textOctets, octets, Function.comp_def]

/-- `encode`: a string whose octets are the Base64 text of the input. `hfit` holds for every Rust
slice of bytes. -/
theorem encode_spec (input : Slice Std.U8) (a : Alphabet)
    (hfit : 4 * (input.length / 3) + 4 ≤ Usize.max) :
    encode input a ⦃ s => Encodes a input.val (textOctets s) ⦄ := by
  unfold encode
  dsimp only
  step as ⟨n, hn⟩
  step as ⟨v, hv, hvl⟩
  apply WP.spec_bind ((WP.spec_ok (p := (· = alloc.vec.Vec.deref_mut v)) _).mpr rfl)
  rintro _ rfl
  have hlen : v.slice.val.length = textLength a input.val.length := by
    have : v.slice.val.length = n.val := hvl
    rw [this, hn]; simp
  apply WP.spec_bind (encode_to_slice_spec input v.slice a hfit)
  rintro ⟨w, o⟩ hr
  unfold EncodeResult at hr
  simp only [hlen, ↓reduceIte] at hr
  obtain ⟨rfl, he⟩ := hr
  dsimp only
  refine ok_bind true ?_
  apply WP.spec_bind (Pₘ := fun _ => True)
  · simp [massert, WP.spec_ok]
  rintro _ _
  have hvalid := ascii_valid o.val (encodes_ascii a input.val o.val he)
  have htext : alloc.string.String.from_utf8 { v with slice := o } =
      ok (.Ok (.ofByteArray (octets o.val) hvalid)) := by
    unfold alloc.string.String.from_utf8
    exact dite_eq_left (ByteArray.validateUTF8_eq_true_iff.mpr hvalid)
  apply WP.spec_bind (Pₘ := fun t => t = .Ok (.ofByteArray (octets o.val) hvalid))
  · exact htext ▸ (WP.spec_ok _).mpr rfl
  rintro _ rfl
  refine ok_bind true ?_
  apply WP.spec_bind (Pₘ := fun _ => True)
  · simp [massert, WP.spec_ok]
  rintro _ _
  refine (WP.spec_ok (String.ofByteArray (octets o.val) hvalid)).mpr ?_
  rw [textOctets_ofByteArray]
  exact he

/-! The `Encoding` trait's methods call the functions above with the type's alphabet. -/

theorem Encoding.encode_string.default_spec {Self : Type} (inst : Encoding Self) (a : Alphabet)
    (ha : inst.ALPHABET = ok a) (input : Slice Std.U8)
    (hfit : 4 * (input.length / 3) + 4 ≤ Usize.max) :
    Encoding.encode_string.default inst input ⦃ s => Encodes a input.val (textOctets s) ⦄ := by
  unfold Encoding.encode_string.default
  rw [ha]
  exact ok_bind a (encode_spec input a hfit)

theorem Encoding.encoded_len.default_spec {Self : Type} (inst : Encoding Self) (a : Alphabet)
    (ha : inst.ALPHABET = ok a) (n : Std.Usize) (hfit : 4 * (n.val / 3) + 4 ≤ Usize.max) :
    Encoding.encoded_len.default inst n ⦃ r => r.val = textLength a n.val ⦄ := by
  unfold Encoding.encoded_len.default
  rw [ha]
  exact ok_bind a (text_len_spec n a hfit)

theorem Encoding.encode_into.default_spec {Self : Type} (inst : Encoding Self) (a : Alphabet)
    (ha : inst.ALPHABET = ok a) (input text : Slice Std.U8)
    (hfit : 4 * (input.length / 3) + 4 ≤ Usize.max)
    (hlen : text.length = textLength a input.length) :
    Encoding.encode_into.default inst input text ⦃ out => Encodes a input.val out.val ⦄ := by
  unfold Encoding.encode_into.default
  rw [ha]
  refine ok_bind a ?_
  apply WP.spec_bind (encode_to_slice_spec input text a hfit)
  rintro ⟨w, o⟩ hr
  unfold EncodeResult at hr
  simp only [hlen, ↓reduceIte] at hr
  obtain ⟨rfl, he⟩ := hr
  step*

theorem Encoding.decode_vec.default_spec {Self : Type} (inst : Encoding Self) (a : Alphabet)
    (ha : inst.ALPHABET = ok a) (input : Str) :
    Encoding.decode_vec.default inst input ⦃ r => Decodes a input.val r ⦄ := by
  unfold Encoding.decode_vec.default core.str.Str.as_bytes
  rw [ha]
  exact ok_bind _ (ok_bind a (decode_spec input a))

end ct_base64
