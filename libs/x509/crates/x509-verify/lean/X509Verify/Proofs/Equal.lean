import X509Verify.Proofs.Fields

/-!
# Equal encodings

DER gives a value one encoding: two elements with the same tag, of a number below 31, and the same
contents octets have the same octets (X.690 §10.1 and §8.1.2).
-/

open X509.Spec X509.Spec.Der

namespace X509Verify

theorem octets_snoc (l : Bytes) (b : UInt8) :
    octetsToNat (l ++ [b]) = 256 * octetsToNat l + b.toNat := by
  simp [octetsToNat]

theorem octets_zero : ∀ l : Bytes, octetsToNat l = 0 → l.headD 0 = 0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton l b ih =>
    intro h
    rw [octets_snoc] at h
    cases l with
    | nil =>
      have hb : b.toNat = 0 := by omega
      simpa using UInt8.toNat_inj.mp hb
    | cons c l => simpa using ih (by omega)

theorem octets_injective : ∀ l m : Bytes, octetsToNat l = octetsToNat m →
    (l ≠ [] → l.headD 0 ≠ 0) → (m ≠ [] → m.headD 0 ≠ 0) → l = m := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro m h _ hm
    by_contra hne
    exact hm (Ne.symm hne) (octets_zero m h.symm)
  | append_singleton l b ih =>
    intro m h hl hm
    rcases List.eq_nil_or_concat m with rfl | ⟨m, c, rfl⟩
    · exact absurd (octets_zero _ h) (hl (by simp))
    · rw [List.concat_eq_append] at h hm ⊢
      rw [octets_snoc, octets_snoc] at h
      have hb := b.toNat_lt
      have hc := c.toNat_lt
      have h1 : octetsToNat l = octetsToNat m := by omega
      have h2 : b = c := UInt8.toNat_inj.mp (by omega)
      rw [ih m h1 ?_ ?_, h2]
      · intro hne; have := hl (by simp); cases l <;> simp_all
      · intro hne; have := hm (by simp); cases m <;> simp_all

theorem decodeLength_injective {i j r s : Bytes} {n : Nat} (hi : decodeLength i = .ok (n, r))
    (hj : decodeLength j = .ok (n, s)) : ∃ p, i = p ++ r ∧ j = p ++ s := by
  have key : ∀ {i r : Bytes}, decodeLength i = .ok (n, r) →
      (n < 128 ∧ i = [UInt8.ofNat n] ++ r) ∨
      (128 ≤ n ∧ ∃ o : Bytes, i = (UInt8.ofNat (128 + o.length) :: o) ++ r ∧ o.headD 0 ≠ 0 ∧
        octetsToNat o = n) := by
    intro i r h
    cases i with
    | nil => cases h
    | cons b t =>
      simp only [decodeLength] at h
      split at h
      · rename_i hb
        cases h
        exact .inl ⟨hb, by simp⟩
      rename_i hb
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      rename_i hlen
      split at h
      · cases h
      rename_i hmin
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [not_or] at hmin
      refine .inr ⟨by omega, t.take (b.toNat - 128), ?_, hmin.1, rfl⟩
      have : 128 + (t.take (b.toNat - 128)).length = b.toNat := by simp; omega
      rw [this]; simp
  rcases key hi with ⟨h1, h2⟩ | ⟨h1, o, h2, h3, h4⟩
  · rcases key hj with ⟨_, h5⟩ | ⟨h5, _⟩
    · exact ⟨_, h2, h5⟩
    · omega
  · rcases key hj with ⟨h5, _⟩ | ⟨_, o', h5, h6, h7⟩
    · omega
    · obtain rfl := octets_injective o o' (by rw [h4, h7]) (fun _ => h3) (fun _ => h6)
      exact ⟨_, h2, h5⟩

theorem decodeTag_injective {i j r s : Bytes} {t : Tag} (ht : t.number < 31)
    (hi : decodeTag i = .ok (t, r)) (hj : decodeTag j = .ok (t, s)) :
    ∃ p, i = p ++ r ∧ j = p ++ s := by
  have key : ∀ {i r : Bytes}, decodeTag i = .ok (t, r) → ∃ b : UInt8, i = [b] ++ r ∧
      classOf b = t.cls ∧ decide (b.toNat / 32 % 2 = 1) = t.constructed ∧ b.toNat % 32 = t.number := by
    intro i r h
    cases i with
    | nil => cases h
    | cons b l =>
      simp only [decodeTag] at h
      split at h
      · cases h; exact ⟨b, rfl, rfl, rfl, rfl⟩
      cases l with
      | nil => cases h
      | cons c l =>
        simp only at h
        split at h
        · cases h
        obtain ⟨⟨n, l'⟩, _, h⟩ := der_bind_inv h
        by_cases hn : n < 31
        · simp only [hn, ite_true] at h; cases h
        · simp only [hn, ite_false] at h; cases h; exact absurd ht hn
  obtain ⟨b, h1, h2, h3, h4⟩ := key hi
  obtain ⟨c, h5, h6, h7, h8⟩ := key hj
  have : b = c := by
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have h9 : classOf b = classOf c := by rw [h2, h6]
    have h10 := decide_eq_decide.mp (h3.trans h7.symm)
    apply UInt8.toNat_inj.mp
    have h11 : ∀ x < 4, ∀ y < 4, (match x with
        | 0 => TagClass.universal | 1 => .application | 2 => .contextSpecific | _ => .private) =
        (match y with
        | 0 => TagClass.universal | 1 => .application | 2 => .contextSpecific | _ => .private) →
        x = y := by decide
    have := h11 (b.toNat / 64) (by omega) (c.toNat / 64) (by omega) h9
    omega
  subst this
  exact ⟨[b], h1, h5⟩

/-- Two elements of one tag with the same contents octets have the same encoding. -/
theorem encoding_unique {i j r s : Bytes} {t u : Tlv} (ht : t.tag.number < 31)
    (hi : readTlv i = .ok (t, r)) (hj : readTlv j = .ok (u, s)) (h1 : t.tag = u.tag)
    (h2 : t.contents = u.contents) : t.encoding = u.encoding := by
  have hi := readTlv_self hi
  have hj := readTlv_self hj
  have key : ∀ {t : Tlv}, readTlv t.encoding = .ok (t, []) → ∃ a b, decodeTag t.encoding = .ok (t.tag, a) ∧
      decodeLength a = .ok (t.contents.length, b) ∧ b = t.contents := by
    intro t h
    rw [readTlv] at h
    obtain ⟨⟨g, a⟩, h1, h⟩ := der_bind_inv h
    obtain ⟨⟨n, b⟩, h2, h⟩ := der_bind_inv h
    simp only at h h2
    split at h
    · cases h
    rename_i hl
    have h3 := Except.ok.inj h
    have h4 : b.drop n = [] := congrArg Prod.snd h3
    have h5 : b.take n = t.contents := congrArg (fun x => x.1.contents) h3
    have h6 : g = t.tag := congrArg (fun x => x.1.tag) h3
    have h7 : b.length ≤ n := List.drop_eq_nil_iff.mp h4
    rw [List.take_of_length_le h7] at h5
    subst h6
    refine ⟨a, b, h1, ?_, h5⟩
    rw [h2, ← h5, show b.length = n by omega]
  obtain ⟨a, b, h3, h4, rfl⟩ := key hi
  obtain ⟨a', b', h5, h6, rfl⟩ := key hj
  rw [← h1] at h5
  obtain ⟨p, h7, h8⟩ := decodeTag_injective ht h3 h5
  rw [← h2] at h6
  obtain ⟨q, h9, h10⟩ := decodeLength_injective h4 h6
  rw [h7, h8, h9, h10, h2]

end X509Verify
