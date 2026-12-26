import X509Verify.Proofs.Walk
import X509Verify.Proofs.Encoding

/-!
# DER has one encoding (X.690 §10.1, §8.1)

An encoding that reads is the one `encodeTlv` writes, for the tag numbers one identifier octet
holds.
-/

open X509.Spec X509.Spec.Der

namespace X509Verify

theorem natToOctets_succ (x n : Nat) :
    natToOctets x (n + 1) = natToOctets (x / 256) n ++ [UInt8.ofNat (x % 256)] := by
  unfold natToOctets
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    rw [Nat.div_div_eq_div_mul, show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, Nat.pow_succ,
      Nat.mul_comm]
  · simp

theorem natToOctets_octetsToNat : ∀ (l : Bytes), natToOctets (octetsToNat l) l.length = l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    have hb := b.toNat_lt
    rw [List.length_append, List.length_singleton, natToOctets_succ, octetsToNat_append,
      show (256 * octetsToNat l + b.toNat) / 256 = octetsToNat l by omega, ih,
      show (256 * octetsToNat l + b.toNat) % 256 = b.toNat by omega]
    simp

theorem octets_above : ∀ {l : Bytes}, l.headD 0 ≠ 0 → 256 ^ (l.length - 1) ≤ octetsToNat l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton l b ih =>
    intro h
    rw [octetsToNat_append, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    cases l with
    | nil =>
      have : b.toNat ≠ 0 := fun h0 => h (by
        rw [← UInt8.toNat_inj]; simpa using h0)
      simp [octetsToNat]; omega
    | cons a l =>
      have := ih (by simpa using h)
      rw [List.length_cons, Nat.add_sub_cancel] at this
      rw [List.length_cons, Nat.pow_succ]
      omega

theorem octetLength_eq {x n : Nat} (h1 : 256 ^ n ≤ x) (h2 : x < 256 ^ (n + 1)) :
    octetLength x = n + 1 := by
  have h0 : x ≠ 0 := by have : 0 < 256 ^ n := Nat.pow_pos (by omega); omega
  unfold octetLength
  rw [if_neg h0]
  have e1 : 8 * n ≤ Nat.log2 x := (Nat.le_log2 h0).mpr (by rw [Nat.pow_mul]; exact h1)
  have e2 : Nat.log2 x < 8 * (n + 1) := (Nat.log2_lt h0).mpr (by rw [Nat.pow_mul]; exact h2)
  omega

theorem decodeLength_encode {i : Bytes} {n : Nat} {rest : Bytes}
    (h : decodeLength i = .ok (n, rest)) : i = encodeLength n ++ rest := by
  match i, h with
  | [], h => cases h
  | b :: r, h =>
    simp only [decodeLength] at h
    split at h
    · rename_i hb
      cases h
      rw [encodeLength, if_pos hb]; simp
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i h128 h80 hff
    have hb := b.toNat_lt
    have hb0 : b.toNat ≠ 128 := fun e => h80 (by rw [← UInt8.toNat_inj]; exact e)
    split at h
    · simp at h
    rename_i hlen
    split at h
    · simp at h
    rename_i hmin
    simp only [except_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hmin := not_or.mp hmin
    have hl : (r.take (b.toNat - 128)).length = b.toNat - 128 := by
      rw [List.length_take]; omega
    have e1 := octets_above hmin.1
    have e2 := octetsToNat_lt (r.take (b.toNat - 128))
    have e3 := natToOctets_octetsToNat (r.take (b.toNat - 128))
    rw [hl] at e1 e2 e3
    rw [encodeLength, if_neg hmin.2, octetLength_eq e1 (by
      rw [show b.toNat - 128 - 1 + 1 = b.toNat - 128 by omega]; exact e2)]
    simp only
    rw [show b.toNat - 128 - 1 + 1 = b.toNat - 128 by omega, e3,
      show 128 + (b.toNat - 128) = b.toNat by omega]
    simp

theorem low_tag : ∀ b : UInt8, b.toNat % 32 < 31 →
    encodeTag ⟨classOf b, b.toNat / 32 % 2 = 1, b.toNat % 32⟩ = [b] := by
  decide +kernel

theorem decodeTag_encode {i : Bytes} {t : Tag} {rest : Bytes} (h : decodeTag i = .ok (t, rest))
    (ht : t.number < 31) : i = encodeTag t ++ rest := by
  match i, h with
  | [], h => cases h
  | b :: r, h =>
    simp only [decodeTag] at h
    split at h
    · rename_i hb
      cases h
      rw [low_tag b hb]; rfl
    · match r, h with
      | [], h => cases h
      | first :: r', h =>
        simp only at h
        split at h
        · cases h
        · cases hh : highTagNumber maxTagNumberOctets 0 (first :: r') with
          | error e => rw [hh] at h; cases h
          | ok res =>
            obtain ⟨n, rest'⟩ := res
            rw [hh] at h
            simp only [except_ok_bind] at h
            split at h
            · cases h
            · rename_i hn
              cases h
              exact absurd ht hn

theorem readTlv_encode {i : Bytes} {t : Tlv} {rest : Bytes} (h : readTlv i = .ok (t, rest))
    (ht : t.tag.number < 31) : t.encoding = encodeTlv t.tag t.contents := by
  have hp := (readTlv_prefix _ _ _ h).1
  simp only [readTlv] at h
  cases h1 : decodeTag i with
  | error e => rw [h1] at h; cases h
  | ok r1 =>
    obtain ⟨tg, r1⟩ := r1
    rw [h1] at h
    simp only [except_ok_bind] at h
    cases h2 : decodeLength r1 with
    | error e => rw [h2] at h; cases h
    | ok r2 =>
      obtain ⟨len, r2⟩ := r2
      rw [h2] at h
      simp only [except_ok_bind] at h
      split at h
      · simp at h
      rename_i hlen
      simp only [except_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hte, rfl⟩ := h
      have e1 := decodeTag_encode h1 (by rw [← hte] at ht; exact ht)
      have e2 := decodeLength_encode h2
      apply List.append_cancel_right (bs := r2.drop len)
      rw [← hp, e1, e2, ← hte]
      unfold encodeTlv
      rw [show (r2.take len).length = len by rw [List.length_take]; omega]
      simp

end X509Verify
