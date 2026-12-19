/-
`src/primitive.rs` against RFC 8017 section 5.2.2: `rsavp1` is RSAVP1 for every valid key of at
most 8,192 bits, at each of its sixteen limb counts, from ecc-field's proof that `pow_public` is
`base ^ exponent mod p`.
-/
import RsaVerify.Proofs.Key

open Aeneas Aeneas.Std Result
open rsa_verify
open ecc_field (val)

namespace RsaVerify

theorem max_limbs_eq : integer.MAX_LIMBS = ok 128#usize := by
  unfold integer.MAX_LIMBS rsa_verify.ecc_field.public.MAX_PUBLIC_LIMBS
  rw [_root_.ecc_field.max_public_limbs_eq]

theorem max_octets_eq : integer.MAX_MODULUS_OCTETS = ok 1024#usize := by
  have := usize_max_ge
  unfold integer.MAX_MODULUS_OCTETS
  rw [max_limbs_eq]
  apply eq_ok
  simp only [bind_ok]
  step as ⟨r, hr⟩
  simp [hr]

theorem bucket_limbs_eq : primitive.BUCKET_LIMBS = 8#usize := by
  unfold primitive.BUCKET_LIMBS; rfl

theorem buckets_eq : primitive.BUCKETS = ok 16#usize := by
  unfold primitive.BUCKETS
  rw [max_limbs_eq, bucket_limbs_eq]
  apply eq_ok
  simp only [bind_ok]
  step as ⟨r, hr⟩
  simp [hr]

/-- The exponent has no more octets than the modulus. -/
theorem exponent_length (key : public_key.PublicKey) (hv : ValidKey key) :
    key.e.val.length ≤ key.n.val.length := by
  obtain ⟨_, _, h3, _⟩ := (check_ok_iff _).mp hv.check
  simp only [keyOf] at h3
  rcases Nat.eq_zero_or_pos key.e.val.length with h0 | h0
  · omega
  have h1 := trimmed_osn_ge hv.e_trimmed h0
  have h2 := osn_lt key.n.val
  have : 256 ^ (key.e.val.length - 1) < 256 ^ key.n.val.length := by omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  omega

theorem rsavp1_lt {K : Rsa.Spec.PublicKey} {s : Nat} (h : s < K.n) :
    Rsa.Spec.rsavp1 K s = some (s ^ K.e % K.n) := by
  rw [Rsa.Spec.rsavp1, ite_eq_left h, Rsa.Spec.powMod_eq]

theorem rsavp1_ge {K : Rsa.Spec.PublicKey} {s : Nat} (h : K.n ≤ s) :
    Rsa.Spec.rsavp1 K s = none := by
  rw [Rsa.Spec.rsavp1, ite_eq_right (by omega)]

/-- What a run of RSAVP1 leaves: its refusal, or its output as `k` octets. -/
def Rsavp1Post (key : public_key.PublicKey) (s : Slice Std.U8) (k : Nat)
    (r : core.result.Result Unit primitive.OutOfRange) (m : Slice Std.U8) : Prop :=
  match r with
  | .Err _ => Rsa.Spec.rsavp1 (keyOf key) (osn s.val) = none
  | .Ok _ => m.length = k ∧ Rsa.Spec.rsavp1 (keyOf key) (osn s.val) = some (osn m.val)

/-- RSAVP1 at `N` limbs, for a modulus that fits them. -/
theorem rsavp1_limbs_spec (N : Std.Usize) (key : public_key.PublicKey) (s m : Slice Std.U8)
    (hv : ValidKey key) (hN : N.val ≤ 128) (hk : key.n.length ≤ 8 * N.val)
    (hs : s.length = key.n.length) (hm : m.length = key.n.length) :
    primitive.rsavp1_limbs N key s m ⦃ r m' => Rsavp1Post key s m.length r m' ⦄ := by
  have hmax := usize_max_ge
  have hNm : 8 * N.val ≤ Usize.max := by omega
  obtain ⟨h1, h2, h3, h4⟩ := (check_ok_iff _).mp hv.check
  have hel := exponent_length key hv
  have hpos := (key_sizes key hv).1
  have hk' : key.n.val.length ≤ 8 * N.val := hk
  simp only [keyOf] at h1 h2 h3 h4
  unfold primitive.rsavp1_limbs public_key.PublicKey.modulus public_key.PublicKey.exponent
  simp only [bind_ok]
  step with os2ip_spec key.n hNm hk as ⟨n, hn⟩
  step with os2ip_spec key.e hNm (by simp only [Slice.length]; omega) as ⟨e, he⟩
  step with ecc_field.new_public_spec n (by omega) hN as ⟨o, ho⟩
  cases o with
  | none => exact absurd ⟨by omega, by omega⟩ ho
  | some modulus =>
    obtain ⟨hp, hvalid⟩ := ho
    simp only [core.option.Option.expect, ofOption, bind_ok]
    step with os2ip_spec s hNm (by omega) as ⟨x, hx⟩
    step with ecc_field.pow_public_spec modulus hvalid x e as ⟨o1, ho1⟩
    rw [hp, hn, hx] at ho1
    cases o1 with
    | none =>
      have h : Rsavp1Post key s m.length (.Err ()) m := rsavp1_ge (K := keyOf key) ho1
      simpa using h
    | some power =>
      obtain ⟨hlt, hpow⟩ := ho1
      simp only
      step with i2osp_spec power m hNm as ⟨fits, m1, hl, hosn, hfits⟩
      have hpl : val power < 256 ^ m.length := by
        have : val power < osn key.n.val := by rw [hpow]; exact Nat.mod_lt _ (by omega)
        have := osn_lt key.n.val
        rw [hm]
        simp only [Slice.length]
        omega
      have hf : fits = true := by rw [hfits]; simpa using hpl
      rw [hf]
      simp only [massert, ite_true, bind_ok]
      have h : Rsavp1Post key s m.length (.Ok ()) m1 := by
        refine ⟨hl, ?_⟩
        rw [rsavp1_lt (K := keyOf key) hlt, hosn, Nat.mod_eq_of_lt hpl, hpow, he]
        rfl
      simpa using h

/-- The sixteen limb counts, as one fact about the match on them. -/
theorem dispatch {α : Type} (f : Std.Usize → Result α) (p : α → Prop) (b : Nat) (hb : b ≤ 16)
    (h : ∀ N : Std.Usize, N.val ≤ 128 → 8 * b ≤ N.val → f N ⦃ r => p r ⦄) :
    (match b with
      | 1 => f 8#usize
      | 2 => f 16#usize
      | 3 => f 24#usize
      | 4 => f 32#usize
      | 5 => f 40#usize
      | 6 => f 48#usize
      | 7 => f 56#usize
      | 8 => f 64#usize
      | 9 => f 72#usize
      | 10 => f 80#usize
      | 11 => f 88#usize
      | 12 => f 96#usize
      | 13 => f 104#usize
      | 14 => f 112#usize
      | 15 => f 120#usize
      | _ => f 128#usize) ⦃ r => p r ⦄ := by
  split
  all_goals exact h _ (by simp) (by scalar_tac)

/-- `rsavp1` is RSAVP1 for every valid key of at most 1,024 octets. -/
theorem rsavp1_spec (key : public_key.PublicKey) (s m : Slice Std.U8) (hv : ValidKey key)
    (hk : key.n.length ≤ 1024) (hs : s.length = key.n.length) (hm : m.length = key.n.length) :
    primitive.rsavp1 key s m ⦃ r m' => Rsavp1Post key s m.length r m' ⦄ := by
  have hmax := usize_max_ge
  obtain ⟨hpos, hkk, hbits⟩ := key_sizes key hv
  have hz := (leading_zeros_u8 _ (hv.n_trimmed hpos)).1
  unfold primitive.rsavp1
  step with modulus_len_spec key hv as ⟨k, hkv⟩
  step
  step
  rw [max_octets_eq, buckets_eq, bucket_limbs_eq]
  simp only [bind_ok]
  step
  step with modulus_bits_spec key hv (by omega) as ⟨bits, hb⟩
  step as ⟨w, hw⟩
  step as ⟨bucket, hbucket⟩
  have hbk : bucket.val = (bits.val + 511) / 512 := by
    rw [hbucket, hw, Nat.ceilDiv_eq_add_pred_div]
    omega
  have hbits' : bits.val = 8 * key.n.val.length -
      (core.num.U8.leading_zeros key.n.val[0]!).val := by rw [hb, hbits]
  have hk' : key.n.val.length ≤ 1024 := hk
  have hne : (bucket != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h
    rw [h] at hbk
    simp at hbk
    omega
  have hle : bucket ≤ 16#usize := by
    rw [UScalar.le_equiv, hbk]
    simp
    omega
  simp only [hne, hle, massert, ite_true, bind_ok]
  have hgo : ∀ N : Std.Usize, N.val ≤ 128 → 8 * bucket.val ≤ N.val →
      primitive.rsavp1_limbs N key s m ⦃ r m' => Rsavp1Post key s m.length r m' ⦄ := by
    intro N hN hb
    apply rsavp1_limbs_spec N key s m hv hN _ hs hm
    simp only [Slice.length]
    omega
  exact dispatch (fun N => primitive.rsavp1_limbs N key s m) _ bucket.val
    (by simpa using hle) hgo

end RsaVerify
