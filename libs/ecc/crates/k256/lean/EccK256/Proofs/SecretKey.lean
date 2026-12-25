/-
`src/keys.rs`'s secret keys against the specification. A `SecretKey` stands for a private
key `d` in `[1, n − 1]` with the public key `d G` (`KeyOf`), which every constructor establishes
and signing relies on.
-/
import EccK256.Proofs.Keys
import EccK256.Proofs.MulVar
import EccK256.Proofs.Scalar
import EccField.Proofs.Octets

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

theorem val_ne_zero {a : Secp256k1.Fn} : a ≠ 0 ↔ a.val ≠ 0 := by
  constructor
  · intro h h0; exact h (_root_.ecc_field.fp_ext h0)
  · rintro h rfl; exact h rfl

theorem ofNat_val {k : Nat} (h : k < Secp256k1.n) : (Fp.ofNat k : Secp256k1.Fn).val = k :=
  Nat.mod_eq_of_lt h

/-- The DIT guard changes no value. -/
theorem guard_set_spec : ecc_field.dit.dit_state.Guard.set ⦃ _ => True ⦄ := by
  unfold ecc_field.dit.dit_state.Guard.set
  exact (WP.spec_ok (p := fun _ => True) _).mpr trivial

/-! ## Keys -/

/-- A secret key of the code standing for the private key `d` in `[1, n − 1]`: its scalar is `d`
and its public key is `d G`. -/
structure KeyOf (key : keys.SecretKey) (d : Secp256k1.Fn) : Prop where
  ne_zero : d ≠ 0
  scalar : ReprS key.scalar d
  «public» : AffRepr key.public.point (Secp256k1.curve.smul d.val Secp256k1.curve.g)

/-! ## An encoded point decodes to itself -/

theorem toOctets_length (x : Secp256k1.curve.F) : (Fp.toOctets x).length = 32 := by
  rw [Fp.toOctets, byteLen_p]; simp [integerToOctets]

theorem octetsToInteger_toOctets (x : Secp256k1.curve.F) : octetsToInteger (Fp.toOctets x) = x.val := by
  have hx : x.val < Secp256k1.p := x.isLt
  rw [Fp.toOctets, byteLen_p]
  exact _root_.ecc_field.octetsToInteger_integerToOctets 32 x.val (lt_trans hx (by decide +kernel))

theorem decode_encode {x y : Secp256k1.curve.F} (h : OnC (.affine x y)) :
    Secp256k1.curve.decodePoint? (Secp256k1.curve.encodePoint false (.affine x y)) =
      some (.affine x y) := by
  have hl : (Fp.toOctets x ++ Fp.toOctets y).length = 64 := by
    rw [List.length_append, toOctets_length, toOctets_length]
  have he : Secp256k1.curve.encodePoint false (.affine x y) =
      0x04 :: (Fp.toOctets x ++ Fp.toOctets y) := rfl
  rw [he, decode_uncompressed _ _ hl, ite_eq_right (by simp),
    List.take_left' (toOctets_length x), List.drop_left' (toOctets_length x),
    octetsToInteger_toOctets, octetsToInteger_toOctets]
  exact partial_of_onCurve h

/-! ## The constructors -/

/-- The code's result for a private key: the key standing for `d`, or no key where there is none. -/
def SkRes (r : core.result.Result keys.SecretKey Error) (d : Nat) : Prop :=
  (d ≠ 0 ∧ d < Secp256k1.n → ∃ key e, r = .Ok key ∧ KeyOf key e ∧ e.val = d) ∧
    (¬ (d ≠ 0 ∧ d < Secp256k1.n) → r = .Err Error.InvalidScalar)

/-- **`with_public` pairs a nonzero scalar with `d G`**, and its fault checks reject nothing. -/
theorem with_public_spec (scalar : FeS) (d : Secp256k1.Fn) (hk : ReprS scalar d) (hd0 : d ≠ 0) :
    keys.SecretKey.with_public scalar ⦃ r => ∃ key, r = .Ok key ∧ KeyOf key d ⦄ := by
  unfold keys.SecretKey.with_public
  have hR := smul_ne_infinity onC_g EccK256.Order.g_ne_infinity
    (Nat.pos_of_ne_zero (val_ne_zero.mp hd0)) d.isLt
  have hon := onC_smul onC_g d.val
  step with mul_base_spec scalar d hk as ⟨first, hfirst⟩
  step with wipeS
  unfold sec1.ProjectivePoint.to_point
  cases hP : Secp256k1.curve.smul d.val Secp256k1.curve.g with
  | infinity => exact absurd hP hR
  | affine x y =>
  rw [hP] at hfirst hon
  apply spec_bind (Pₘ := fun p => ∃ ap, p = sec1.Point.Affine ap ∧ ReprB ap.x x ∧ ReprB ap.y y)
  · apply spec_bind (to_affine_spec hfirst)
    rintro ⟨x1, y1, idm⟩ ⟨_, h0, hx, hy⟩
    simp only at h0 hx hy ⊢
    step with to_bool_spec' idm as ⟨b, hb⟩
    rw [ite_eq_right (by rw [hb]; simpa using h0)]
    unfold sec1.AffinePoint.from_coordinates_unchecked
    simp only [bind_ok]
    exact (WP.spec_ok _).mpr ⟨_, rfl, hx, hy⟩
  rintro p ⟨ap, rfl, hx, hy⟩
  simp only
  step with to_uncompressed_spec ap x y hx hy as ⟨encoded, henc⟩
  step as ⟨s, hs⟩
  apply spec_bind (public_key_from_sec1_spec s)
  intro res hres
  have hbytes : _root_.ecc_field.toBytes s = Secp256k1.curve.encodePoint false (.affine x y) := by
    rw [hs, toBytes_to_slice]; exact henc
  rw [hbytes, decode_encode hon, Option.bind_some, partial_of_onCurve hon] at hres
  obtain ⟨pk, rfl, hpk⟩ := hres
  simp only
  unfold sec1.AffinePoint.projective
  step with from_affine_spec hpk.1 hpk.2 as ⟨pp, hpp⟩
  step with ct_eq_spec hpp hfirst as ⟨c, hc, hci⟩
  step with to_bool_spec' c as ⟨b, hb⟩
  rw [ite_eq_left (by rw [hb]; simpa using hci), WP.spec_ok]
  exact ⟨_, rfl, hd0, hk, by rw [hP]; exact hpk⟩

/-- **`SecretKey::from_bytes` accepts exactly the integers in `[1, n − 1]`.** -/
theorem secret_key_from_bytes_spec (bytes : Array Std.U8 32#usize) :
    keys.SecretKey.from_bytes bytes ⦃ r => SkRes r (octetsToInteger (octs bytes)) ⦄ := by
  unfold keys.SecretKey.from_bytes
  apply spec_bind guard_set_spec
  intro _ _
  step as ⟨s, hs⟩
  step with from_be_bytesS s (by rw [hs]; simp [Array.to_slice]) as ⟨scalar, below, hbm, hbi, hk⟩
  rw [hs, toBytes_to_slice] at hbi hk
  generalize octetsToInteger (octs bytes) = v at hbi hk ⊢
  step with is_zeroS scalar _ hk as ⟨c, hc, hci⟩
  step with _root_.ecc_field.choice_complement_spec c hc as ⟨c1, hc1, hc1i⟩
  step with _root_.ecc_field.choice_and_spec below c1 hbm hc1 as ⟨c2, hc2, hc2i⟩
  step with to_bool_spec' c2 as ⟨b, hb⟩
  have hnz : c1.val ≠ 0 ↔ c.val = 0 := by rw [← not_iff_not, not_not, hc1i]
  have hiff : c2.val ≠ 0 ↔ v ≠ 0 ∧ v < Secp256k1.n := by
    rw [hc2i, hbi, hnz, and_comm, and_congr_left_iff]
    intro hlt
    rw [ite_eq_left hlt] at hci
    rw [← not_iff_not, ← Ne, hci, not_not]
    constructor
    · intro h; have := ofNat_val hlt; rw [h] at this; exact this.symm
    · intro h; rw [h]; rfl
  by_cases h : v ≠ 0 ∧ v < Secp256k1.n
  · rw [ite_eq_left (by rw [hb]; simpa using hiff.mpr h)]
    rw [ite_eq_left h.2] at hk
    apply spec_mono (with_public_spec scalar _ hk
      (val_ne_zero.mpr (by rw [ofNat_val h.2]; exact h.1)))
    rintro r ⟨key, rfl, hkey⟩
    exact ⟨fun _ => ⟨key, _, rfl, hkey, ofNat_val h.2⟩, fun h' => absurd h h'⟩
  · rw [ite_eq_right (by rw [hb]; simpa using fun hc => h (hiff.mp hc)), WP.spec_ok]
    exact ⟨fun h' => absurd h' h, fun _ => rfl⟩

/-- **`SecretKey::from_scalar` accepts exactly the nonzero scalars.** -/
theorem from_scalar_spec (scalar : FeS) (d : Secp256k1.Fn) (hk : ReprS scalar d) :
    keys.SecretKey.from_scalar scalar ⦃ r => SkRes r d.val ⦄ := by
  unfold keys.SecretKey.from_scalar
  apply spec_bind guard_set_spec
  intro _ _
  step with is_zeroS scalar d hk as ⟨c, hc, hci⟩
  step with to_bool_spec' c as ⟨b, hb⟩
  by_cases h : d = 0
  · rw [ite_eq_left (by rw [hb]; simpa using hci.mpr h), WP.spec_ok]
    exact ⟨fun h' => absurd h (val_ne_zero.mpr h'.1), fun _ => rfl⟩
  · rw [ite_eq_right (by rw [hb]; simpa using fun hc => h (hci.mp hc))]
    apply spec_mono (with_public_spec scalar d hk h)
    rintro r ⟨key, rfl, hkey⟩
    exact ⟨fun _ => ⟨key, d, rfl, hkey, rfl⟩,
      fun h' => absurd ⟨val_ne_zero.mp h, d.isLt⟩ h'⟩

/-- **`reduce_scalar` is the integer of 32 octets modulo `n`.** -/
theorem reduce_scalar_spec (bytes : Array Std.U8 32#usize) :
    keys.reduce_scalar bytes ⦃ r => ReprS r (Fp.ofNat (octetsToInteger (octs bytes))) ⦄ :=
  scalar_reduced_spec bytes

end ecc_k256
