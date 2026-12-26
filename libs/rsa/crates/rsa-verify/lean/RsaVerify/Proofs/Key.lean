/-
`src/public_key.rs` against RFC 8017 section 3.1: `PublicKey::new` makes exactly the
specification's checks on `(n, e)`, and `modulus_bits` and `modulus_len` are `modBits` and `k`.
-/
import RsaVerify.Proofs.Integer

open Aeneas Aeneas.Std Result
open rsa_verify

namespace RsaVerify

/-- The specification's error for a Rust key error. -/
def keyError : public_key.KeyError → Rsa.Spec.KeyError
  | .ModulusEven => .modulusEven
  | .ExponentTooSmall => .exponentTooSmall
  | .ExponentTooLarge => .exponentTooLarge
  | .ExponentEven => .exponentEven

/-- The specification's key for a Rust key: its octets as integers. -/
def keyOf (key : public_key.PublicKey) : Rsa.Spec.PublicKey := ⟨osn key.n.val, osn key.e.val⟩

/-- What `PublicKey::new` establishes: the octets have no leading zeros and the integers pass the
specification's checks. -/
structure ValidKey (key : public_key.PublicKey) : Prop where
  n_trimmed : Trimmed key.n.val
  e_trimmed : Trimmed key.e.val
  check : (keyOf key).check = .ok ()

/-- The specification's checks as one nested conditional. -/
theorem check_eq (K : Rsa.Spec.PublicKey) : K.check =
    if K.n % 2 = 0 then .error .modulusEven
    else if K.e < 3 then .error .exponentTooSmall
    else if K.e > K.n - 1 then .error .exponentTooLarge
    else if K.e % 2 = 0 then .error .exponentEven
    else .ok () := by
  unfold Rsa.Spec.PublicKey.check
  repeat' split
  all_goals rfl

theorem check_ok_iff (K : Rsa.Spec.PublicKey) :
    K.check = .ok () ↔ K.n % 2 = 1 ∧ 3 ≤ K.e ∧ K.e < K.n ∧ K.e % 2 = 1 := by
  rw [check_eq]
  repeat' split
  all_goals simp
  all_goals omega

theorem and_one (x : Std.U8) : (x &&& 1#u8) = 0#u8 ↔ x.val % 2 = 0 := by
  rw [getElem!_eq_zero_iff, UScalar.val_and, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod]

theorem trimmed_osn_ge {l : List Std.U8} (h : Trimmed l) (hl : 0 < l.length) :
    256 ^ (l.length - 1) ≤ osn l := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    have ha : a.val ≠ 0 := by simpa using h (by simp)
    have : 256 ^ t.length ≤ a.val * 256 ^ t.length := Nat.le_mul_of_pos_left _ (by omega)
    rw [osn]
    simp only [List.length_cons, Nat.add_sub_cancel]
    omega

theorem new_spec (n e : Slice Std.U8) :
    public_key.PublicKey.new n e ⦃ r => match r with
      | .Ok key => ValidKey key ∧ keyOf key = ⟨osn n.val, osn e.val⟩
      | .Err x => Rsa.Spec.PublicKey.check ⟨osn n.val, osn e.val⟩ = .error (keyError x) ⦄ := by
  unfold public_key.PublicKey.new
  step with strip_leading_zeros_spec n as ⟨n1, hn, hnt, hnl⟩
  step with strip_leading_zeros_spec e as ⟨e1, he, het, hel⟩
  rw [← hn, ← he]
  rw [check_eq]
  simp only
  step as ⟨b, hb⟩
  split
  · rename_i h
    have h0 : n1.val = [] := List.eq_nil_of_length_eq_zero (by simpa using hb.mp h)
    simp [WP.spec_ok, h0, osn, keyError]
  rename_i h
  have hnpos : 0 < n1.val.length := by
    rcases Nat.eq_zero_or_pos n1.val.length with h0 | h0
    · exact absurd (hb.mpr h0) h
    · exact h0
  step as ⟨i1, hi1⟩
  step as ⟨x, hx⟩
  have hxl : x = n1.val[n1.val.length - 1]! := by
    rw [hx, getElem!_pos n1.val _ (by omega)]
    simp [hi1]
  simp only [lift, bind_ok]
  simp only [and_one]
  have hnpar := osn_mod_two n1.val hnpos
  rw [← hxl] at hnpar
  split
  · rename_i h2
    simp [WP.spec_ok, hnpar, h2, keyError]
  rename_i h2
  have hodd : ¬ osn n1.val % 2 = 0 := by omega
  simp only [hodd, ite_false]
  -- The checks on an exponent of at least 3.
  have hexp : 3 ≤ osn e1.val → (do
      let b2 ← integer.less_than e1 n1
      if b2 = true then do
          let i7 ← Slice.len e1 - 1#usize
          let i8 ← Slice.index_usize e1 i7
          if i8.val % 2 = 0 then ok (core.result.Result.Err public_key.KeyError.ExponentEven)
            else ok (core.result.Result.Ok ({ n := n1, e := e1 } : public_key.PublicKey))
        else ok (core.result.Result.Err public_key.KeyError.ExponentTooLarge)) ⦃ r =>
        match r with
        | .Ok key => ValidKey key ∧ keyOf key = ⟨osn n1.val, osn e1.val⟩
        | .Err x => (if osn e1.val < 3 then Except.error .exponentTooSmall
            else if osn e1.val > osn n1.val - 1 then Except.error .exponentTooLarge
            else if osn e1.val % 2 = 0 then .error .exponentEven else .ok ()) =
              (Except.error (keyError x) : Except Rsa.Spec.KeyError Unit) ⦄ := by
    intro h3
    have h3' : ¬ osn e1.val < 3 := by omega
    simp only [h3', ite_false]
    have hepos : 0 < e1.val.length := by
      rcases Nat.eq_zero_or_pos e1.val.length with h0 | h0
      · rw [List.eq_nil_of_length_eq_zero h0] at h3; simp [osn] at h3
      · exact h0
    step with less_than_spec e1 n1 het hnt as ⟨c, hc⟩
    split
    · rename_i hcc
      rw [hc, decide_eq_true_eq] at hcc
      have hle : ¬ osn e1.val > osn n1.val - 1 := by omega
      simp only [hle, ite_false]
      step as ⟨i7, hi7⟩
      step as ⟨y, hy⟩
      have hyl : y = e1.val[e1.val.length - 1]! := by
        rw [hy, getElem!_pos e1.val _ (by omega)]
        simp [hi7]
      have hepar := osn_mod_two e1.val hepos
      rw [← hyl] at hepar
      split
      · rename_i h4
        have h4' : osn e1.val % 2 = 0 := by omega
        simp [WP.spec_ok, h4', keyError]
      · rename_i h4
        simp only [WP.spec_ok]
        refine ⟨⟨hnt, het, ?_⟩, rfl⟩
        rw [check_ok_iff]
        simp only [keyOf]
        omega
    · rename_i hcc
      rw [hc, decide_eq_true_eq] at hcc
      have hle : osn e1.val > osn n1.val - 1 := by omega
      simp [WP.spec_ok, hle, keyError]
  step as ⟨b1, hb1⟩
  split
  · rename_i h3
    have h0 : e1.val = [] := List.eq_nil_of_length_eq_zero (by simpa using hb1.mp h3)
    simp [WP.spec_ok, h0, osn, keyError]
  rename_i h3
  have hepos : 0 < e1.val.length := by
    rcases Nat.eq_zero_or_pos e1.val.length with h0 | h0
    · exact absurd (hb1.mpr h0) h3
    · exact h0
  have hlead := trimmed_osn_ge het hepos
  split
  · rename_i h1
    have h1' : e1.val.length = 1 := by simpa using congrArg UScalar.val h1
    step as ⟨y, hy⟩
    have hey : osn e1.val = y.val := by
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h1'
      simp only [hz] at hy ⊢
      rw [osn_singleton, hy]
      rfl
    split
    · rename_i h4
      have h4' : osn e1.val < 3 := by scalar_tac
      simp [WP.spec_ok, h4', keyError]
    · rename_i h4
      exact hexp (by scalar_tac)
  · rename_i h1
    have h1' : e1.val.length ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
    apply hexp
    have : 256 ^ 1 ≤ 256 ^ (e1.val.length - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ## Sizes -/

theorem bitLength_unique {x b : Nat} (h1 : 2 ^ b ≤ x) (h2 : x < 2 ^ (b + 1)) :
    Rsa.Spec.bitLength x = b + 1 := by
  have hx : x ≠ 0 := by have := Nat.two_pow_pos b; omega
  rw [Rsa.Spec.bitLength, ite_eq_right hx, (Nat.log2_eq_iff hx).mpr ⟨h1, h2⟩]

theorem leading_zeros_u8 (x : Std.U8) (hx : x.val ≠ 0) :
    (core.num.U8.leading_zeros x).val < 8 ∧
      2 ^ (7 - (core.num.U8.leading_zeros x).val) ≤ x.val ∧
      x.val < 2 ^ (7 - (core.num.U8.leading_zeros x).val + 1) := by
  have key : ∀ b : BitVec 8, b.toNat ≠ 0 → BitVec.leadingZeros b < 8 ∧
      2 ^ (7 - BitVec.leadingZeros b) ≤ b.toNat ∧
      b.toNat < 2 ^ (7 - BitVec.leadingZeros b + 1) := by decide
  have e : (core.num.U8.leading_zeros x).val = BitVec.leadingZeros x.bv := by
    have := (key x.bv hx).1
    change (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e]
  exact key x.bv hx

/-- A modulus's octet count and bit count: `k` and `modBits`. -/
theorem key_sizes (key : public_key.PublicKey) (hv : ValidKey key) :
    0 < key.n.val.length ∧ (keyOf key).k = key.n.val.length ∧
      (keyOf key).modBits = 8 * key.n.val.length -
        (core.num.U8.leading_zeros key.n.val[0]!).val := by
  obtain ⟨h1, h2, h3, _⟩ := (check_ok_iff _).mp hv.check
  have hpos : 0 < key.n.val.length := by
    rcases Nat.eq_zero_or_pos key.n.val.length with h0 | h0
    · simp only [keyOf, List.eq_nil_of_length_eq_zero h0, osn] at h1; omega
    · exact h0
  have h0 := hv.n_trimmed hpos
  obtain ⟨z1, z2, z3⟩ := leading_zeros_u8 _ h0
  set z := (core.num.U8.leading_zeros key.n.val[0]!).val
  have hbits : (keyOf key).modBits = 8 * key.n.val.length - z := by
    have e : 8 * key.n.val.length - z = 8 * (key.n.val.length - 1) + (7 - z) + 1 := by omega
    rw [Rsa.Spec.PublicKey.modBits, e]
    have hs : osn key.n.val = (key.n.val[0]!).val * 2 ^ (8 * (key.n.val.length - 1)) +
        osn (key.n.val.drop 1) := by
      have : key.n.val = key.n.val[0]! :: key.n.val.drop 1 := by
        rw [getElem!_pos key.n.val 0 hpos, ← List.drop_eq_getElem_cons hpos, List.drop_zero]
      conv_lhs => rw [this]
      rw [osn, List.length_drop, pow_mul]
      norm_num
    have hr := osn_lt (key.n.val.drop 1)
    rw [List.length_drop, show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul] at hr
    apply bitLength_unique
    · simp only [keyOf]
      rw [hs, Nat.add_comm (8 * _), pow_add]
      have := Nat.mul_le_mul_right (2 ^ (8 * (key.n.val.length - 1))) z2
      omega
    · simp only [keyOf]
      rw [hs, show 8 * (key.n.val.length - 1) + (7 - z) + 1 =
        (7 - z + 1) + 8 * (key.n.val.length - 1) by omega, pow_add]
      have := Nat.mul_le_mul_right (2 ^ (8 * (key.n.val.length - 1))) (Nat.succ_le_of_lt z3)
      rw [Nat.succ_mul] at this
      omega
  refine ⟨hpos, ?_, hbits⟩
  rw [Rsa.Spec.PublicKey.k, hbits]
  omega

/-- `modulus_bits` is `modBits`, for a modulus whose bit count fits `usize`. The crate calls it only
on a modulus of at most 8,192 bits. -/
theorem modulus_bits_spec (key : public_key.PublicKey) (hv : ValidKey key)
    (hlen : 8 * key.n.length ≤ Usize.max) :
    public_key.PublicKey.modulus_bits key ⦃ r => r.val = (keyOf key).modBits ⦄ := by
  obtain ⟨hpos, _, hbits⟩ := key_sizes key hv
  have z1 := (leading_zeros_u8 _ (hv.n_trimmed hpos)).1
  unfold public_key.PublicKey.modulus_bits
  simp only
  step as ⟨i1, hi1⟩
  step as ⟨x, hx⟩
  simp only [lift, bind_ok]
  have hx' : x = key.n.val[0]! := by rw [hx, getElem!_pos key.n.val _ hpos]
  have hc : (UScalar.cast .Usize (core.num.U8.leading_zeros x)).val =
      (core.num.U8.leading_zeros x).val := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [← hx'] at z1 hbits
  step as ⟨r, hr⟩
  rw [hr, hc, hi1, hbits]
  simp

/-- `modulus_len` is `k`. -/
theorem modulus_len_spec (key : public_key.PublicKey) (hv : ValidKey key) :
    public_key.PublicKey.modulus_len key ⦃ r => r.val = (keyOf key).k ⦄ := by
  rw [(key_sizes key hv).2.1]
  simp [public_key.PublicKey.modulus_len]

end RsaVerify
