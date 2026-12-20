/-
`src/pkcs1.rs` against RFC 8017 section 9.2: `emsa_pkcs1v15_matches` returns the encoding's error,
or whether `em` equals `EMSA-PKCS1-v1_5-ENCODE(M, emLen)`, and `emsa_pkcs1v15_unprefixed_matches`
the same for the encoding with the data in place of the DigestInfo.
-/
import RsaVerify.Proofs.Mgf1

open Aeneas Aeneas.Std Result
open rsa_verify

namespace RsaVerify

theorem slice_zero (l : List Std.U8) (n : Nat) : l.slice 0 n = l.take n := by
  simp [List.slice]

/-- Slice equality decides equality of the octets. -/
theorem slice_eq_spec (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (fun x y => by simp [WP.spec_ok]))
  intro r hr
  have : a = b ↔ a.val = b.val := ⟨congrArg _, Slice.ext a b⟩
  rw [this] at hr
  rw [Bool.eq_iff_iff, hr, decide_eq_true_eq]

/-- The encoded message's layout, read octet by octet as the crate compares it. -/
theorem layout_iff (em T : List Std.U8) (ps : Nat) (hl : em.length = 3 + ps + T.length) :
    em = [0#u8, 1#u8] ++ List.replicate ps 255#u8 ++ [0#u8] ++ T ↔
      ((em[0]! = 0#u8 ∧ em[1]! = 1#u8 ∧ em[2 + ps]! = 0#u8) ∧ (∀ i < ps, em[2 + i]! = 255#u8) ∧
        em.drop (3 + ps) = T) := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h, Sha2Hmac.Mgf1P.get_append, ite_eq_left (by simp; omega),
        Sha2Hmac.Mgf1P.get_append, ite_eq_right (by simp; omega)]
      have : 2 + ps - ([0#u8, 1#u8] ++ List.replicate ps 255#u8).length = 0 := by simp; omega
      rw [this]; rfl
    · intro i hi
      rw [h, Sha2Hmac.Mgf1P.get_append, ite_eq_left (by simp; omega),
        Sha2Hmac.Mgf1P.get_append, ite_eq_left (by simp; omega),
        Sha2Hmac.Mgf1P.get_append, ite_eq_right (by simp; omega)]
      rw [show 2 + i - [0#u8, 1#u8].length = i by simp, getElem!_pos _ _ (by simpa using hi)]
      simp
    · rw [h]
      apply List.drop_left'
      simp; omega
  · rintro ⟨⟨h0, h1, h2⟩, h3, h4⟩
    apply Sha2Hmac.Mgf1P.ext_get
    · rw [hl]; simp; omega
    · intro j hj
      rw [Sha2Hmac.Mgf1P.get_append]
      split
      · rename_i hj1
        rw [Sha2Hmac.Mgf1P.get_append]
        split
        · rename_i hj2
          rw [Sha2Hmac.Mgf1P.get_append]
          split
          · rename_i hj3
            have : j = 0 ∨ j = 1 := by simp at hj3; omega
            rcases this with rfl | rfl
            · rw [h0]; rfl
            · rw [h1]; rfl
          · rename_i hj3
            have hj2' : j < 2 + ps := by simp at hj2; omega
            have hj3' : 2 ≤ j := by simp at hj3; omega
            rw [show j = 2 + (j - 2) by omega, h3 _ (by omega)]
            rw [getElem!_pos _ _ (by simp; omega)]
            simp
        · rename_i hj2
          have hj' : j = 2 + ps := by simp at hj1 hj2; omega
          subst hj'
          have : 2 + ps - ([0#u8, 1#u8] ++ List.replicate ps 255#u8).length = 0 := by simp; omega
          rw [h2, this]; rfl
      · rename_i hj1
        have e : ([0#u8, 1#u8] ++ List.replicate ps 255#u8 ++ [0#u8]).length = 3 + ps := by
          simp; omega
        rw [e] at hj1 ⊢
        rw [← h4, List.getElem!_drop]
        congr 1
        omega

/-- The padding loop: whether the `ps_len` octets from position 2 are all `0xff`. -/
theorem padding_loop_spec (em : Slice Std.U8) (ps_len : Std.Usize)
    (hl : 2 + ps_len.val ≤ em.length) :
    pkcs1.emsa_pkcs1v15_matches_loop em ps_len true 0#usize ⦃ r =>
      r = true ↔ ∀ i < ps_len.val, em.val[2 + i]! = 255#u8 ⦄ := by
  have hl' : 2 + ps_len.val ≤ em.val.length := hl
  unfold pkcs1.emsa_pkcs1v15_matches_loop
  apply loop.spec_decr_nat (fun (x : Bool × Std.Usize) => ps_len.val - x.2.val)
    (fun x => x.2.val ≤ ps_len.val ∧ (x.1 = true ↔ ∀ i < x.2.val, em.val[2 + i]! = 255#u8))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    simp only at hi hb ⊢
    unfold pkcs1.emsa_pkcs1v15_matches_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < ps_len.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      step as ⟨i3, hi3⟩
      have hx' : x = em.val[2 + i.val]! := by
        rw [hx, getElem!_pos em.val _ (by omega)]; simp [hi1]
      refine ⟨by omega, ?_, by omega⟩
      simp only [Bool.and_eq_true, hb, decide_eq_true_eq, hi3, hx']
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h1 j h
        · rw [h]; exact h2
      · intro h
        exact ⟨fun j hj => h j (by omega), h _ (by omega)⟩
    · rename_i hge
      have hge' : i.val = ps_len.val := by scalar_tac
      rw [WP.spec_ok, ← hge']
      exact hb
  · exact ⟨by simp, by simp⟩

section
variable {H : Type} {inst : hash_id.Hashes H} {hashes : H}
  {hashOf : Rsa.Spec.HashId → Option Rsa.Spec.Hash}

/-- What `emsa_pkcs1v15_matches` returns against the specification's encoding. -/
def MatchesPost (h : Rsa.Spec.Hash) (message em : Slice Std.U8)
    (r : core.result.Result Bool pkcs1.EncodeError) : Prop :=
  match Rsa.Spec.emsaPkcs1v15Encode h (oct message.val) em.length with
  | .error .messageTooLong => r = .Err .MessageTooLong
  | .error .emLenTooShort => r = .Err .EmLenTooShort
  | .ok EM' => r = .Ok (decide (oct em.val = EM'))

/-- The specification's encoding as one nested conditional. -/
theorem encode_eq (h : Rsa.Spec.Hash) (M : ByteArray) (emLen : Nat) :
    Rsa.Spec.emsaPkcs1v15Encode h M emLen =
      if M.size > h.id.maxOctets then .error .messageTooLong
      else if emLen < (Rsa.Spec.digestInfo h.id (h.fn.hash M)).size + 11 then .error .emLenTooShort
      else .ok (⟨#[0x00, 0x01]⟩ ++ Sha2.Spec.repeatByte 0xff
        (emLen - (Rsa.Spec.digestInfo h.id (h.fn.hash M)).size - 3) ++ ⟨#[0x00]⟩ ++
        Rsa.Spec.digestInfo h.id (h.fn.hash M)) := by
  unfold Rsa.Spec.emsaPkcs1v15Encode
  by_cases h1 : M.size > h.id.maxOctets
  · simp only [h1, ite_true]; rfl
  simp only [h1, ite_false]
  by_cases h2 : emLen < (Rsa.Spec.digestInfo h.id (h.fn.hash M)).size + 11
  · simp only [h2, ite_true]; rfl
  · simp only [h2, ite_false]; rfl

theorem emsa_pkcs1v15_matches_spec (law : Lawful inst hashes hashOf) (id : hash_id.HashId)
    (h : Rsa.Spec.Hash) (hh : hashOf (idS id) = some h) (message em : Slice Std.U8) :
    pkcs1.emsa_pkcs1v15_matches inst hashes id message em ⦃ r => MatchesPost h message em r ⦄ := by
  have hid := law.id_eq _ _ hh
  obtain ⟨hL0, hL64⟩ := outLen_bounds (idS id)
  have hmax := usize_max_ge
  unfold pkcs1.emsa_pkcs1v15_matches MatchesPost
  rw [encode_eq, hid, size_oct]
  simp only [lift, bind_ok]
  step with too_long_spec id message.len as ⟨b, hb⟩
  have hml : message.len.val = message.val.length := by simp
  rw [hml] at hb
  by_cases hbig : message.val.length > (idS id).maxOctets
  · have : b = true := by rw [hb]; simpa using hbig
    simp [this, hbig, WP.spec_ok]
  have : b = false := by rw [hb]; simpa using hbig
  simp only [this, hbig, ite_false, Bool.false_eq_true]
  step with output_len_spec id as ⟨h_len, hhl⟩
  step as ⟨s2, back, hs2, hs2l, hback⟩
  step with digest_spec law id h hh message (Array.to_slice (Std.Array.empty Std.U8))
    (Array.to_slice (Std.Array.empty Std.U8)) s2 (by rw [hs2l, hhl])
    (by have := slice_len_lt message; simp only [Slice.length, empty_val, List.length_nil]; omega) as ⟨s3, hs3, hs3l⟩
  rw [empty_val, List.append_nil, List.append_nil] at hs3
  step with digest_info_prefix_spec id as ⟨p, hp, hpl⟩
  have hT : Rsa.Spec.digestInfo (idS id) (h.fn.hash (oct message.val)) = oct (p.val ++ s3.val) := by
    rw [Rsa.Spec.digestInfo, ← hp, ← hs3, oct_append]
  have hs3l' : s3.val.length = outLen (idS id) := hs3l
  have hpl' : p.val.length ≤ 19 := hpl
  rw [hT, size_oct, List.length_append]
  unfold pkcs1.MIN_OVERHEAD
  step as ⟨t_len, ht⟩
  step as ⟨i2, hi2⟩
  have ht' : t_len.val = p.val.length + s3.val.length := by rw [ht, hs3l', hhl]; simp
  split
  · rename_i hlt
    have : em.length < p.val.length + s3.val.length + 11 := by scalar_tac
    simp [this, WP.spec_ok]
  rename_i hge
  have hge' : ¬ em.length < p.val.length + s3.val.length + 11 := by scalar_tac
  have hel : em.length = em.val.length := rfl
  simp only [hge', ite_false]
  step as ⟨i3, hi3⟩
  step as ⟨ps_len, hps⟩
  have hps' : ps_len.val = em.val.length - (p.val.length + s3.val.length) - 3 := by
    rw [hps, hi3, ht']; simp
  step as ⟨x0, hx0⟩
  have get : ∀ (i : Std.Usize) (x : Std.U8) (hi : i.val < em.val.length),
      x = em.val[i.val] → x = em.val[i.val]! := by
    intro i x hi hx
    rw [hx, getElem!_pos em.val _ hi]
  apply WP.spec_bind (Pₘ := fun (r : Array Std.U8 64#usize × Bool) => r.1 = back s3 ∧
    (r.2 = true ↔ em.val[0]! = 0#u8 ∧ em.val[1]! = 1#u8 ∧ em.val[2 + ps_len.val]! = 0#u8))
  · have hx0' : x0 = em.val[0]! := get 0#usize x0 (by simp; omega) (by simpa using hx0)
    split
    · rename_i h0
      rw [hx0'] at h0
      step as ⟨x1, hx1⟩
      have hx1' : x1 = em.val[1]! := get 1#usize x1 (by simp; omega) (by simpa using hx1)
      split
      · rename_i h1
        rw [hx1'] at h1
        step as ⟨i6, hi6⟩
        step as ⟨x2, hx2⟩
        have hx2' : x2 = em.val[2 + ps_len.val]! := by
          rw [get i6 x2 (by omega) hx2, hi6]
        simp [h0, h1, hx2']
      · rename_i h1
        rw [hx1'] at h1
        rw [WP.spec_ok]
        exact ⟨rfl, fun h => absurd h (by simp), fun h => absurd h.2.1 h1⟩
    · rename_i h0
      rw [hx0'] at h0
      rw [WP.spec_ok]
      exact ⟨rfl, fun h => absurd h (by simp), fun h => absurd h.1 h0⟩
  rintro ⟨digest1, head⟩ ⟨hd1, hhead⟩
  simp only at hd1 hhead ⊢
  step with padding_loop_spec em ps_len (by omega) as ⟨padding, hpad⟩
  step as ⟨i5, hi5⟩
  step as ⟨t, hts, htl⟩
  have hts' : t.val = em.val.drop (3 + ps_len.val) := by rw [hts]; simp [hi5]
  have htl' : t.val.length = p.val.length + s3.val.length := by
    rw [hts', List.length_drop]; omega
  -- The specification's `EM'` on Rust octets.
  have hEM : (⟨#[0x00, 0x01]⟩ ++ Sha2.Spec.repeatByte 0xff
      (em.length - (p.val.length + s3.val.length) - 3) ++ ⟨#[0x00]⟩ ++ oct (p.val ++ s3.val) :
        ByteArray) = oct ([0#u8, 1#u8] ++ List.replicate ps_len.val 255#u8 ++ [0#u8] ++
          (p.val ++ s3.val)) := by
    have e1 : (⟨#[0x00, 0x01]⟩ : ByteArray) = oct [0#u8, 1#u8] := by decide
    have e2 : (⟨#[0x00]⟩ : ByteArray) = oct [0#u8] := by decide
    have e3 : Sha2.Spec.repeatByte 0xff (em.length - (p.val.length + s3.val.length) - 3) =
        oct (List.replicate ps_len.val 255#u8) := by
      rw [hel, ← hps']
      apply ByteArray.ext
      simp only [Sha2.Spec.repeatByte, oct_data, List.map_replicate, List.toArray_replicate]
      rfl
    rw [e1, e2, e3, oct_append, oct_append, oct_append]
  have hgoal : em.val = [0#u8, 1#u8] ++ List.replicate ps_len.val 255#u8 ++ [0#u8] ++
      (p.val ++ s3.val) ↔ head = true ∧ padding = true ∧ t.val = p.val ++ s3.val := by
    rw [layout_iff em.val (p.val ++ s3.val) ps_len.val (by rw [List.length_append]; omega),
      hhead, hpad, hts']
  simp only [hEM, oct_eq_iff, hgoal]
  cases head
  · simp [WP.spec_ok]
  cases padding
  · simp [WP.spec_ok]
  simp only [ite_true, true_and]
  step as ⟨s4, hs4, hs4l⟩
  step with slice_eq_spec s4 p as ⟨b1, hb1⟩
  have hs4' : s4.val = t.val.take p.val.length := by rw [hs4, slice_zero]; simp
  have hsplit : t.val = p.val ++ s3.val ↔
      t.val.take p.val.length = p.val ∧ t.val.drop p.val.length = s3.val := by
    constructor
    · intro h
      rw [h]
      exact ⟨List.take_left' rfl, List.drop_left' rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← List.take_append_drop p.val.length t.val, h1, h2]
  rw [hs4'] at hb1
  by_cases h1 : t.val.take p.val.length = p.val
  · have : b1 = true := by rw [hb1]; simpa using h1
    simp only [this, ite_true]
    step as ⟨s5, hs5, _⟩
    step as ⟨s6, hs6, _⟩
    step with slice_eq_spec s5 s6 as ⟨b2, hb2⟩
    have hs5' : s5.val = t.val.drop p.val.length := by rw [hs5]; simp
    have hs6' : s6.val = s3.val := by
      rw [hs6, slice_zero, Array.val_to_slice, hd1, hback, hhl, ← hs3l']
      exact take_setSlice _ _ (by rw [Array.repeat_val]; simp; omega)
    rw [hb2, hs5', hs6']
    simp only [hsplit, h1, true_and]
  · have : b1 = false := by rw [hb1]; simpa using h1
    simp only [this, hsplit, h1, false_and, decide_false, WP.spec_ok, Bool.false_eq_true, ite_false]

end

/-- The unprefixed encoding's padding loop, the same as `padding_loop_spec`'s. -/
theorem unprefixed_loop_spec (em : Slice Std.U8) (ps_len : Std.Usize)
    (hl : 2 + ps_len.val ≤ em.length) :
    pkcs1.emsa_pkcs1v15_unprefixed_matches_loop em ps_len true 0#usize ⦃ r =>
      r = true ↔ ∀ i < ps_len.val, em.val[2 + i]! = 255#u8 ⦄ := by
  have hl' : 2 + ps_len.val ≤ em.val.length := hl
  unfold pkcs1.emsa_pkcs1v15_unprefixed_matches_loop
  apply loop.spec_decr_nat (fun (x : Bool × Std.Usize) => ps_len.val - x.2.val)
    (fun x => x.2.val ≤ ps_len.val ∧ (x.1 = true ↔ ∀ i < x.2.val, em.val[2 + i]! = 255#u8))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    simp only at hi hb ⊢
    unfold pkcs1.emsa_pkcs1v15_unprefixed_matches_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < ps_len.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      step as ⟨i3, hi3⟩
      have hx' : x = em.val[2 + i.val]! := by
        rw [hx, getElem!_pos em.val _ (by omega)]; simp [hi1]
      refine ⟨by omega, ?_, by omega⟩
      simp only [Bool.and_eq_true, hb, decide_eq_true_eq, hi3, hx']
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h1 j h
        · rw [h]; exact h2
      · intro h
        exact ⟨fun j hj => h j (by omega), h _ (by omega)⟩
    · rename_i hge
      have hge' : i.val = ps_len.val := by scalar_tac
      rw [WP.spec_ok, ← hge']
      exact hb
  · exact ⟨by simp, by simp⟩

/-- What `emsa_pkcs1v15_unprefixed_matches` returns against the specification's encoding. -/
def UnprefixedPost (data em : Slice Std.U8) (r : core.result.Result Bool pkcs1.EncodeError) :
    Prop :=
  match Rsa.Spec.emsaPkcs1v15EncodeUnprefixed (oct data.val) em.length with
  | .error .messageTooLong => r = .Err .MessageTooLong
  | .error .emLenTooShort => r = .Err .EmLenTooShort
  | .ok EM' => r = .Ok (decide (oct em.val = EM'))

/-- The specification's unprefixed encoding as one conditional. -/
theorem encode_unprefixed_eq (D : ByteArray) (emLen : Nat) :
    Rsa.Spec.emsaPkcs1v15EncodeUnprefixed D emLen =
      if emLen < D.size + 11 then .error .emLenTooShort
      else .ok (⟨#[0x00, 0x01]⟩ ++ Sha2.Spec.repeatByte 0xff (emLen - D.size - 3) ++
        ⟨#[0x00]⟩ ++ D) := by
  unfold Rsa.Spec.emsaPkcs1v15EncodeUnprefixed
  by_cases h : emLen < D.size + 11
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; rfl

/-- The data is any slice Rust can build: its length is at most `isize::MAX`, so the bound on
`emLen` doesn't overflow. -/
theorem emsa_pkcs1v15_unprefixed_matches_spec (data em : Slice Std.U8)
    (hdata : data.length + 11 ≤ Usize.max) :
    pkcs1.emsa_pkcs1v15_unprefixed_matches data em ⦃ r => UnprefixedPost data em r ⦄ := by
  unfold pkcs1.emsa_pkcs1v15_unprefixed_matches UnprefixedPost
  rw [encode_unprefixed_eq, size_oct]
  unfold pkcs1.MIN_OVERHEAD
  have hdl : data.length = data.val.length := rfl
  step as ⟨i1, hi1⟩
  split
  · rename_i hlt
    have : em.length < data.val.length + 11 := by scalar_tac
    simp [this, WP.spec_ok]
  rename_i hge
  have hge' : ¬ em.length < data.val.length + 11 := by scalar_tac
  have hel : em.length = em.val.length := rfl
  simp only [hge', ite_false]
  step as ⟨i3, hi3⟩
  step as ⟨ps_len, hps⟩
  have hps' : ps_len.val = em.val.length - data.val.length - 3 := by
    rw [hps, hi3]; simp
  step as ⟨x0, hx0⟩
  have get : ∀ (i : Std.Usize) (x : Std.U8) (hi : i.val < em.val.length),
      x = em.val[i.val] → x = em.val[i.val]! := by
    intro i x hi hx
    rw [hx, getElem!_pos em.val _ hi]
  apply WP.spec_bind (Pₘ := fun (r : Bool) =>
    (r = true ↔ em.val[0]! = 0#u8 ∧ em.val[1]! = 1#u8 ∧ em.val[2 + ps_len.val]! = 0#u8))
  · have hx0' : x0 = em.val[0]! := get 0#usize x0 (by simp; omega) (by simpa using hx0)
    split
    · rename_i h0
      rw [hx0'] at h0
      step as ⟨x1, hx1⟩
      have hx1' : x1 = em.val[1]! := get 1#usize x1 (by simp; omega) (by simpa using hx1)
      split
      · rename_i h1
        rw [hx1'] at h1
        step as ⟨i6, hi6⟩
        step as ⟨x2, hx2⟩
        have hx2' : x2 = em.val[2 + ps_len.val]! := by
          rw [get i6 x2 (by omega) hx2, hi6]
        simp [h0, h1, hx2']
      · rename_i h1
        rw [hx1'] at h1
        rw [WP.spec_ok]
        exact ⟨fun h => absurd h (by simp), fun h => absurd h.2.1 h1⟩
    · rename_i h0
      rw [hx0'] at h0
      rw [WP.spec_ok]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 h0⟩
  intro head hhead
  step with unprefixed_loop_spec em ps_len (by omega) as ⟨padding, hpad⟩
  have hEM : (⟨#[0x00, 0x01]⟩ ++ Sha2.Spec.repeatByte 0xff (em.length - data.val.length - 3) ++
      ⟨#[0x00]⟩ ++ oct data.val : ByteArray) =
        oct ([0#u8, 1#u8] ++ List.replicate ps_len.val 255#u8 ++ [0#u8] ++ data.val) := by
    have e1 : (⟨#[0x00, 0x01]⟩ : ByteArray) = oct [0#u8, 1#u8] := by decide
    have e2 : (⟨#[0x00]⟩ : ByteArray) = oct [0#u8] := by decide
    have e3 : Sha2.Spec.repeatByte 0xff (em.length - data.val.length - 3) =
        oct (List.replicate ps_len.val 255#u8) := by
      rw [hel, ← hps']
      apply ByteArray.ext
      simp only [Sha2.Spec.repeatByte, oct_data, List.map_replicate, List.toArray_replicate]
      rfl
    rw [e1, e2, e3, oct_append, oct_append, oct_append]
  have hgoal : em.val = [0#u8, 1#u8] ++ List.replicate ps_len.val 255#u8 ++ [0#u8] ++ data.val ↔
      head = true ∧ padding = true ∧ em.val.drop (3 + ps_len.val) = data.val := by
    rw [layout_iff em.val data.val ps_len.val (by omega), hhead, hpad]
  simp only [hEM, oct_eq_iff, hgoal]
  cases head
  · simp [WP.spec_ok]
  cases padding
  · simp [WP.spec_ok]
  simp only [ite_true, true_and]
  step as ⟨i5, hi5⟩
  step as ⟨s, hs, hsl⟩
  step with slice_eq_spec s data as ⟨b, hb⟩
  have hs' : s.val = em.val.drop (3 + ps_len.val) := by rw [hs]; simp [hi5]
  rw [hb, hs']

end RsaVerify
