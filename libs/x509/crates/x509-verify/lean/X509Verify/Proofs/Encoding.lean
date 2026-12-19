import X509.Spec.Certificate

/-!
# Encodings read from a longer input

`readTlv` reads one encoding and leaves the rest. The encoding it returns reads back as the same
element in front of any other octets, so a list read once reads the same when it's read again, and
an element kept with its encoding stands for what was in the input.
-/

open X509.Spec X509.Spec.Der

namespace X509Verify

theorem highTagNumber_prefix : ∀ (f a : Nat) (i : Bytes) (n : Nat) (rest : Bytes),
    highTagNumber f a i = .ok (n, rest) →
    ∃ p, i = p ++ rest ∧ p ≠ [] ∧ ∀ u, highTagNumber f a (p ++ u) = .ok (n, u)
  | 0, _, _, _, _, h => by simp [highTagNumber] at h <;> cases h
  | _ + 1, _, [], _, _, h => by simp [highTagNumber] at h <;> cases h
  | f + 1, a, b :: i, n, rest, h => by
    simp only [highTagNumber] at h
    split at h
    · rename_i hb
      obtain ⟨p, hp, hne, hu⟩ := highTagNumber_prefix f _ i n rest h
      refine ⟨b :: p, by rw [hp]; rfl, by simp, fun u => ?_⟩
      simp only [List.cons_append, highTagNumber, ite_eq_left hb, hu]
    · rename_i hb
      cases h
      refine ⟨[b], rfl, by simp, fun u => ?_⟩
      simp only [List.cons_append, List.nil_append, highTagNumber, ite_eq_right hb]
      rfl

theorem decodeTag_prefix (i : Bytes) (t : Tag) (rest : Bytes) (h : decodeTag i = .ok (t, rest)) :
    ∃ p, i = p ++ rest ∧ p ≠ [] ∧ ∀ u, decodeTag (p ++ u) = .ok (t, u) := by
  match i, h with
  | [], h => simp [decodeTag] at h <;> cases h
  | b :: r, h =>
    simp only [decodeTag] at h
    split at h
    · rename_i hl
      cases h
      refine ⟨[b], rfl, by simp, fun u => ?_⟩
      simp only [List.cons_append, List.nil_append, decodeTag, ite_eq_left hl]
      rfl
    · rename_i hl
      match r, h with
      | [], h => cases h
      | first :: r, h =>
        simp only at h
        split at h
        · cases h
        rename_i hf
        cases hn : highTagNumber maxTagNumberOctets 0 (first :: r) with
        | error e => rw [hn] at h; cases h
        | ok x =>
          obtain ⟨n, r'⟩ := x
          rw [hn] at h
          obtain ⟨p, hp, hne, hu⟩ := highTagNumber_prefix _ _ _ _ _ hn
          by_cases h31 : n < 31
          · simp [bind, Except.bind, pure, Except.pure, h31] at h
          · simp [bind, Except.bind, pure, Except.pure, h31] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨b :: p, by rw [hp]; rfl, by simp, fun u => ?_⟩
            obtain ⟨c, p', rfl⟩ : ∃ c p', p = c :: p' := by
              cases p with
              | nil => exact absurd rfl hne
              | cons c p' => exact ⟨c, p', rfl⟩
            obtain ⟨rfl, _⟩ : first = c ∧ _ := by simpa using hp
            have := hu u
            simp only [List.cons_append] at this ⊢
            simp [decodeTag, hl, hf, this, bind, Except.bind, pure, Except.pure, h31]

theorem decodeLength_prefix (i : Bytes) (n : Nat) (rest : Bytes)
    (h : decodeLength i = .ok (n, rest)) :
    ∃ p, i = p ++ rest ∧ ∀ u, decodeLength (p ++ u) = .ok (n, u) := by
  match i, h with
  | [], h => simp [decodeLength] at h <;> cases h
  | b :: r, h =>
    simp only [decodeLength] at h
    split at h
    · rename_i hb
      cases h
      refine ⟨[b], rfl, fun u => ?_⟩
      simp only [List.cons_append, List.nil_append, decodeLength, ite_eq_left hb]
      rfl
    rename_i hb
    split at h
    · cases h
    rename_i h80
    split at h
    · cases h
    rename_i hff
    split at h
    · cases h
    rename_i hlen
    have hlen' : b.toNat - 128 ≤ r.length := by omega
    split at h
    · cases h
    rename_i hmin
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨b :: r.take (b.toNat - 128), by simp, fun u => ?_⟩
    have ht : (r.take (b.toNat - 128) ++ u).take (b.toNat - 128) = r.take (b.toNat - 128) := by
      rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
    have hd : (r.take (b.toNat - 128) ++ u).drop (b.toNat - 128) = u := by
      rw [List.drop_append_of_le_length (by simp; omega)]
      simp
    have hl : ¬ (r.take (b.toNat - 128) ++ u).length < b.toNat - 128 := by
      simp; omega
    simp only [List.cons_append, decodeLength, ite_eq_right hb, ite_eq_right h80, ite_eq_right hff, ite_eq_right hl, ht, hd,
      ite_eq_right hmin]
    rfl

/-- What `readTlv` reads is the element's encoding followed by the rest, and the encoding reads as
the same element in front of any octets. -/
theorem readTlv_prefix (i : Bytes) (t : Tlv) (rest : Bytes) (h : readTlv i = .ok (t, rest)) :
    i = t.encoding ++ rest ∧ (∃ hd, hd ≠ [] ∧ t.encoding = hd ++ t.contents) ∧
      ∀ u, readTlv (t.encoding ++ u) = .ok (t, u) := by
  simp only [readTlv] at h
  cases h1 : decodeTag i with
  | error e => rw [h1] at h; cases h
  | ok r1 =>
    obtain ⟨tg, r1⟩ := r1
    rw [h1] at h
    simp only [bind, Except.bind] at h
    cases h2 : decodeLength r1 with
    | error e => rw [h2] at h; cases h
    | ok r2 =>
      obtain ⟨len, r2⟩ := r2
      rw [h2] at h
      simp only at h
      split at h
      · cases h
      rename_i hlen
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ht, rfl⟩ := h
      obtain ⟨p, hp, hne, hpu⟩ := decodeTag_prefix _ _ _ h1
      obtain ⟨q, hq, hqu⟩ := decodeLength_prefix _ _ _ h2
      have hi : i = (p ++ q ++ r2.take len) ++ r2.drop len := by
        rw [List.append_assoc, List.take_append_drop, List.append_assoc, ← hq, ← hp]
      have henc : t.encoding = p ++ q ++ r2.take len := by
        rw [← ht]
        simp only
        rw [hi]
        simp only [List.length_append, Nat.add_sub_cancel]
        rw [← List.length_append, ← List.length_append, List.take_left]
      have hcon : t.contents = r2.take len := by rw [← ht]
      have htag : t.tag = tg := by rw [← ht]
      refine ⟨by rw [henc]; exact hi, ⟨p ++ q, by simp [hne], by rw [henc, hcon]⟩, fun u => ?_⟩
      have hl : (r2.take len).length = len := by simp; omega
      have hnl : ¬ (r2.take len ++ u).length < len := by simp; omega
      simp only [readTlv, henc, List.append_assoc, hpu, hqu, bind, Except.bind, pure, Except.pure,
        ite_eq_right hnl, List.take_left' hl, List.drop_left' hl]
      have : (p ++ (q ++ (r2.take len ++ u))).take
          ((p ++ (q ++ (r2.take len ++ u))).length - u.length) = t.encoding := by
        rw [henc]
        have e : p ++ (q ++ (r2.take len ++ u)) = (p ++ q ++ r2.take len) ++ u := by simp
        rw [e, List.length_append, Nat.add_sub_cancel, List.take_left]
      rw [this]
      simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
      rw [← htag, ← hcon]

theorem readTlv_self {i : Bytes} {t : Tlv} {rest : Bytes} (h : readTlv i = .ok (t, rest)) :
    readTlv t.encoding = .ok (t, []) := by
  have := (readTlv_prefix i t rest h).2.2 []
  rwa [List.append_nil] at this

end X509Verify
