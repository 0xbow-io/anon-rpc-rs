/-
`src/primitive.rs` against RFC 8017 section 5.2.2: `rsavp1` is RSAVP1 for every valid key of at
most 8,192 bits, at each of its seven limb counts, from ecc-field's proof that `pow_vartime` is
`base ^ exponent mod p`.
-/
import RsaVerify.Proofs.Key
import EccField.Proofs.WideVartime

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

/-- RSAVP1 at `N` limbs, a multiple of eight, with products of `W = 2N` limbs, for a modulus
that fits them. -/
theorem rsavp1_limbs_spec (N W : Std.Usize) (key : public_key.PublicKey) (s m : Slice Std.U8)
    (hv : ValidKey key) (hN : N.val ≤ 128) (h8 : N.val % 8 = 0) (hN8 : 8 ≤ N.val)
    (hW : W.val = 2 * N.val) (hk : key.n.length ≤ 8 * N.val)
    (hs : s.length = key.n.length) (hm : m.length = key.n.length) :
    primitive.rsavp1_limbs N W key s m ⦃ r m' => Rsavp1Post key s m.length r m' ⦄ := by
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
  step with os2ip_spec s hNm (by omega) as ⟨x, hx⟩
  step with ecc_field.wide_pow_vartime_spec W n x e h8 hN8 hN hW as ⟨o1, ho1⟩
  rw [hn, hx] at ho1
  cases o1 with
    | none =>
      have hge : osn key.n.val ≤ osn s.val := by
        by_contra hc
        exact ho1 ⟨by omega, by omega, by omega⟩
      have h : Rsavp1Post key s m.length (.Err ()) m := rsavp1_ge (K := keyOf key) hge
      simpa using h
    | some power =>
      obtain ⟨_, _, hlt, hpow⟩ := ho1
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

/-- The sixteen buckets of 512 bits and the seven limb counts they take, as one fact about the
match on them. -/
theorem dispatch {α : Type} (f : Std.Usize → Std.Usize → Result α) (p : α → Prop)
    (b : Std.Usize) (hb : b.val ≤ 16)
    (h : ∀ N W : Std.Usize, N.val ≤ 128 → N.val % 8 = 0 → 8 ≤ N.val → W.val = 2 * N.val →
      8 * b.val ≤ N.val → f N W ⦃ r => p r ⦄) :
    (match b.val with
      | 1 => f 8#usize 16#usize
      | 2 => f 16#usize 32#usize
      | 3 => f 32#usize 64#usize
      | 4 => f 32#usize 64#usize
      | 5 => f 48#usize 96#usize
      | 6 => f 48#usize 96#usize
      | 7 => f 64#usize 128#usize
      | 8 => f 64#usize 128#usize
      | _ =>
        if 9#usize <= b
        then
          if b <= 12#usize
          then f 96#usize 192#usize
          else f 128#usize 256#usize
        else f 128#usize 256#usize) ⦃ r => p r ⦄ := by
  split
  all_goals try split_ifs
  all_goals exact h _ _ (by simp) (by simp) (by simp) (by simp) (by scalar_tac)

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
  have hgo : ∀ N W : Std.Usize, N.val ≤ 128 → N.val % 8 = 0 → 8 ≤ N.val → W.val = 2 * N.val →
      8 * bucket.val ≤ N.val →
      primitive.rsavp1_limbs N W key s m ⦃ r m' => Rsavp1Post key s m.length r m' ⦄ := by
    intro N W hN h8 hN8 hW hb
    apply rsavp1_limbs_spec N W key s m hv hN h8 hN8 hW _ hs hm
    simp only [Slice.length]
    omega
  exact dispatch (fun N W => primitive.rsavp1_limbs N W key s m) _ bucket
    (by scalar_tac) hgo

end RsaVerify
