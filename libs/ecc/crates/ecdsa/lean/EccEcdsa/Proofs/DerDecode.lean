/-
The length octets of `src/der.rs`'s decoder against the specification's
(`Ecc.Spec.Der.decodeLength?`, X.690 §8.1.3 with the restrictions of §10.1), and the octet-string
lemmas the DER proofs share. `decode_length` reads at most two length octets and the specification
any number, so an error leaves room for a length of 65,536 or more.
-/
import EccEcdsa.Funs
import EccField.Proofs.Bytes
import Ecc.Spec.Der

open Aeneas Aeneas.Std Result WP
open Ecc.Spec Ecc.Spec.Der

namespace ecc_ecdsa.Der

open _root_.ecc_field (toBytes)

/-! ## Octet strings -/

theorem octets_cons (b : UInt8) (l : Bytes) :
    octetsToInteger (b :: l) = b.toNat * 256 ^ l.length + octetsToInteger l := by
  have gen : ∀ (l : Bytes) (a : Nat), l.foldl (fun x m => 256 * x + m.toNat) a =
      a * 256 ^ l.length + l.foldl (fun x m => 256 * x + m.toNat) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons c l ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (256 * a + c.toNat), ih (256 * 0 + c.toNat), pow_succ]
      ring
  unfold octetsToInteger
  rw [List.foldl_cons, gen]
  simp

theorem octets_lt (l : Bytes) : octetsToInteger l < 256 ^ l.length := by
  induction l with
  | nil => simp [octetsToInteger]
  | cons b l ih =>
    rw [octets_cons, List.length_cons, pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    nlinarith [Nat.one_le_pow l.length 256 (by norm_num)]

theorem octets_ge (b : UInt8) (l : Bytes) (hb : b ≠ 0) :
    256 ^ l.length ≤ octetsToInteger (b :: l) := by
  rw [octets_cons]
  have : 1 ≤ b.toNat := by
    rw [Nat.one_le_iff_ne_zero]; intro h; exact hb (UInt8.toNat_inj.mp h)
  nlinarith [Nat.one_le_pow l.length 256 (by norm_num)]

theorem octets_zero_append (n : Nat) (l : Bytes) :
    octetsToInteger (List.replicate n 0 ++ l) = octetsToInteger l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, octets_cons, ih]; simp

theorem toBytes_len (s : Slice Std.U8) : (toBytes s).length = s.val.length := by simp [toBytes]

theorem toBytes_get (s : Slice Std.U8) (i : Nat) (hi : i < s.val.length) :
    (toBytes s)[i]'(by simpa [toBytes] using hi) = UInt8.ofNat (s.val[i]).val := by
  simp [toBytes]

theorem drop_cons (s : Slice Std.U8) (i : Nat) (hi : i < s.val.length) :
    (toBytes s).drop i = UInt8.ofNat (s.val[i]).val :: (toBytes s).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [toBytes] using hi), toBytes_get s i hi]

theorem ofNat_toNat (b : Std.U8) : (UInt8.ofNat b.val).toNat = b.val := by
  have : b.val < 256 := by scalar_tac
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt this]

theorem ofNat_lt (b : Std.U8) (k : Nat) (hk : k < 256) :
    (UInt8.ofNat b.val < UInt8.ofNat k) ↔ b.val < k := by
  rw [UInt8.lt_iff_toNat_lt, ofNat_toNat]
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]

theorem ofNat_eq (b : Std.U8) (k : Nat) (hk : k < 256) :
    (UInt8.ofNat b.val = UInt8.ofNat k) ↔ b.val = k := by
  rw [← UInt8.toNat_inj, ofNat_toNat]
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]

theorem lt128 (b : Std.U8) : UInt8.ofNat b.val < 0x80 ↔ b.val < 128 :=
  ofNat_lt b 128 (by norm_num)

theorem ge128 (b : Std.U8) : UInt8.ofNat b.val ≥ 0x80 ↔ 128 ≤ b.val := by
  rw [ge_iff_le, UInt8.le_iff_toNat_le, ofNat_toNat]; rfl

theorem eq128 (b : Std.U8) : UInt8.ofNat b.val = 0x80 ↔ b.val = 128 :=
  ofNat_eq b 128 (by norm_num)

theorem eq255 (b : Std.U8) : UInt8.ofNat b.val = 0xff ↔ b.val = 255 :=
  ofNat_eq b 255 (by norm_num)

theorem eq0 (b : Std.U8) : UInt8.ofNat b.val = 0 ↔ b.val = 0 :=
  ofNat_eq b 0 (by norm_num)

/-! ## Length octets -/

/-- `decodeLength?` on a non-empty input, with its `let`s written out. -/
theorem decodeLength_cons (b : UInt8) (rest : Bytes) :
    decodeLength? (b :: rest) =
      if b < 0x80 then some (b.toNat, rest)
      else if b = 0x80 ∨ b = 0xff then none
      else if rest.length < b.toNat - 0x80 then none
      else if (rest.take (b.toNat - 0x80)).headD 0 = 0 ∨
          octetsToInteger (rest.take (b.toNat - 0x80)) < 128 then none
      else some (octetsToInteger (rest.take (b.toNat - 0x80)), rest.drop (b.toNat - 0x80)) := rfl

/-- What a decoding step returns against the specification's: the index after the octets read, or
an error where the specification has none. A length the code refuses although the specification
takes it is above 65,535. -/
def LenRes (L : Bytes) (r : core.result.Result (Std.Usize × Std.Usize) der.DerError)
    (o : Option (Nat × Bytes)) : Prop :=
  match r with
  | .Ok (len, next) => o = some (len.val, L.drop next.val) ∧ next.val ≤ L.length
  | .Err e => e = .Malformed ∧ ∀ len rest, o = some (len, rest) → 65536 ≤ len

/-- The length loop over the one or two octets that `decode_length` lets through. -/
theorem decode_length_loop_spec (bytes : Slice Std.U8) (at' count : Std.Usize)
    (hc : count.val ≤ 2) (hend : at'.val + 1 + count.val ≤ bytes.val.length) :
    der.decode_length_loop bytes at' count 0#usize 0#usize ⦃ len =>
      len.val = octetsToInteger (((toBytes bytes).drop (at'.val + 1)).take count.val) ⦄ := by
  unfold der.decode_length_loop
  apply loop.spec_decr_nat (fun (y : Std.Usize × Std.Usize) => count.val - y.2.val)
    (fun y => y.2.val ≤ count.val ∧
      y.1.val = octetsToInteger (((toBytes bytes).drop (at'.val + 1)).take y.2.val))
  · rintro ⟨len, i⟩ ⟨hi, hlen⟩
    simp only at hi hlen ⊢
    unfold der.decode_length_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < count.val := by scalar_tac
      have hsmall : len.val < 256 := by
        rw [hlen]
        refine lt_of_lt_of_le (octets_lt _) ?_
        refine le_trans (Nat.pow_le_pow_right (by norm_num)
          (show _ ≤ 1 by simp only [List.length_take]; omega)) (by norm_num)
      have hlb : bytes.val.length ≤ Usize.max := bytes.property
      step as ⟨i1, hi1⟩
      · rcases System.Platform.numBits_eq with e | e <;> simp [e]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨l1, hl1⟩
      step as ⟨i6, hi6⟩
      refine ⟨by omega, ?_, by omega⟩
      have h4 : i4.val < 2 ^ 8 := by scalar_tac
      have h1 : i1.val = 2 ^ 8 * len.val := by
        rw [hi1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
        · norm_num [mul_comm]
        · have : 2 ^ 32 ≤ Usize.size := by
            rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
          norm_num at this ⊢; omega
      have h5 : i5.val = i4.val := by
        rw [hi5]; simp
      rw [hl1, UScalar.val_or, h1, h5, ← Nat.two_pow_add_eq_or_of_lt h4, hi6,
        _root_.ecc_field.octets_take_succ _ _ (by simp [toBytes]; omega), ← hlen,
        List.getElem_drop, toBytes_get _ _ (by omega), ofNat_toNat, hi4]
      simp only [hi3, hi2]
    · rename_i hge
      have : i.val = count.val := by scalar_tac
      rw [spec_ok, ← this]
      exact hlen
  · exact ⟨by scalar_tac, by simp [octetsToInteger]⟩

/-- **`decode_length` is X.690 §8.1.3 in DER form**, for lengths of at most two octets. -/
theorem decode_length_spec (bytes : Slice Std.U8) (at' : Std.Usize)
    (hat : at'.val ≤ bytes.val.length) :
    der.decode_length bytes at' ⦃ r =>
      LenRes (toBytes bytes) r (decodeLength? ((toBytes bytes).drop at'.val)) ∧
        ∀ len next, r = .Ok (len, next) → at'.val < next.val ⦄ := by
  unfold der.decode_length
  have hlb : bytes.val.length ≤ Usize.max := bytes.property
  have hL := toBytes_len bytes
  dsimp only
  split
  · rename_i h
    have h' : bytes.val.length ≤ at'.val := by simpa [Slice.len_val] using h
    rw [spec_ok, List.drop_eq_nil_of_le (by rw [hL]; exact h')]
    exact ⟨⟨rfl, by simp [decodeLength?]⟩, by simp⟩
  · rename_i h
    have h' : at'.val < bytes.val.length := by simpa [Slice.len_val] using h
    rw [drop_cons bytes _ h']
    step as ⟨first, hfirst⟩
    rw [← hfirst]
    have hf256 : first.val < 256 := by scalar_tac
    rw [decodeLength_cons]
    split
    · rename_i hs
      have hs' : first.val < 128 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [ite_eq_left ((lt128 first).mpr hs')]
      refine ⟨⟨?_, by omega⟩, fun len next h => by cases h; omega⟩
      rw [ofNat_toNat, hi2]
      simp [hi1]
    · rename_i hs
      have hs' : 128 ≤ first.val := by scalar_tac
      rw [ite_eq_right (fun h => absurd ((lt128 first).mp h) (by omega))]
      step as ⟨i1, hi1⟩
      step as ⟨count, hcount⟩
      have hc : count.val = first.val - 128 := by rw [hcount]; simp; omega
      split
      · rename_i h0
        have : first.val = 128 := by have : count.val = 0 := by simp [h0]
                                     omega
        rw [ite_eq_left (Or.inl ((eq128 first).mpr this)), spec_ok]
        exact ⟨⟨rfl, by simp⟩, by simp⟩
      · rename_i h0
        have hc0 : count.val ≠ 0 := by intro h; exact h0 (by scalar_tac)
        have hM : der.MAX_LENGTH_OCTETS.val = 2 := by simp [der.MAX_LENGTH_OCTETS]
        by_cases hff : first.val = 255
        · rw [ite_eq_left (show count > der.MAX_LENGTH_OCTETS by scalar_tac), spec_ok,
            ite_eq_left (Or.inr ((eq255 first).mpr hff))]
          exact ⟨⟨rfl, by simp⟩, by simp⟩
        rw [ite_eq_right (c := UInt8.ofNat first.val = 0x80 ∨ UInt8.ofNat first.val = 0xff) (by
          rintro (h | h)
          · have := (eq128 first).mp h; omega
          · exact hff ((eq255 first).mp h))]
        simp only [ofNat_toNat]
        rw [show first.val - 128 = count.val from hc.symm]
        generalize hrest : (toBytes bytes).drop (at'.val + 1) = rest
        have hrl : rest.length = bytes.val.length - (at'.val + 1) := by
          rw [← hrest, List.length_drop, hL]
        by_cases h2 : 2 < count.val
        · rw [ite_eq_left (show count > der.MAX_LENGTH_OCTETS by scalar_tac), spec_ok]
          refine ⟨⟨rfl, ?_⟩, by simp⟩
          intro len r' ho
          split_ifs at ho with h3 h4
          simp only [Option.some.injEq, Prod.mk.injEq] at ho
          rw [← ho.1]
          push Not at h4
          have hrne : rest ≠ [] := by intro h; rw [h] at h3; simp at h3; omega
          obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil hrne
          obtain ⟨k, hk⟩ : ∃ k, count.val = k + 1 := ⟨count.val - 1, by omega⟩
          rw [hk, hbt, List.take_succ_cons] at h4 ⊢
          refine le_trans ?_ (octets_ge b _ (by simpa using h4.1))
          have htl : t.length = rest.length - 1 := by rw [hbt]; simp
          rw [List.length_take, show (65536 : Nat) = 256 ^ 2 by norm_num]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [ite_eq_right (show ¬ count > der.MAX_LENGTH_OCTETS by scalar_tac)]
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        have hi3' : i3.val = bytes.val.length - i2.val := by rw [hi3]; simp
        by_cases h3 : i3.val < count.val
        · rw [ite_eq_left (show count > i3 by scalar_tac), spec_ok,
            ite_eq_left (show rest.length < count.val by omega)]
          exact ⟨⟨rfl, by simp⟩, by simp⟩
        rw [ite_eq_right (show ¬ count > i3 by scalar_tac),
          ite_eq_right (show ¬ rest.length < count.val by omega)]
        step as ⟨i5, hi5⟩
        have hhead : (rest.take count.val).headD 0 = UInt8.ofNat i5.val := by
          obtain ⟨k, hk⟩ : ∃ k, count.val = k + 1 := ⟨count.val - 1, by omega⟩
          rw [← hrest, drop_cons bytes _ (by omega), hk, List.take_succ_cons, hi5]
          simp [hi2]
        have hzero : (rest.take count.val).headD 0 = 0 ↔ i5.val = 0 := by
          rw [hhead]; exact eq0 i5
        by_cases h4 : i5.val = 0
        · rw [ite_eq_left (show i5 = 0#u8 by scalar_tac), spec_ok,
            ite_eq_left (Or.inl (hzero.mpr h4))]
          exact ⟨⟨rfl, by simp⟩, by simp⟩
        rw [ite_eq_right (show ¬ i5 = 0#u8 by scalar_tac)]
        step with decode_length_loop_spec bytes at' count (by omega) (by omega) as ⟨len, hlen⟩
        rw [hrest] at hlen
        by_cases h5 : len.val < 128
        · rw [ite_eq_left (show len < 128#usize by scalar_tac), spec_ok,
            ite_eq_left (Or.inr (by rw [← hlen]; exact h5))]
          exact ⟨⟨rfl, by simp⟩, by simp⟩
        rw [ite_eq_right (show ¬ len < 128#usize by scalar_tac),
          ite_eq_right (by rintro (h | h); exacts [h4 (hzero.mp h), h5 (hlen ▸ h)])]
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        refine ⟨⟨?_, by omega⟩, fun len next h => by cases h; omega⟩
        rw [hlen, ← hrest, List.drop_drop, hi7, hi6]

end ecc_ecdsa.Der
