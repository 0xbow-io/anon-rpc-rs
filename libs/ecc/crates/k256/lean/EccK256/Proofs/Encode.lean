/-
The remaining public operations of `ecc-k256`: the octet forms of signatures, private keys and
coordinates, the conversions between points and their affine form, and the scalar multiplications
as callers reach them.
-/
import EccK256.Proofs.SecretKey
import EccK256.Proofs.Verify

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

/-- **`Signature::to_bytes` is the fixed-length form `r ∥ s`** (SEC 1 v2.0 §4.1.3 step 7). -/
theorem signature_to_bytes_spec (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (h : SigOf sig σ) :
    ecdsa.Signature.to_bytes sig ⦃ out => octs out = Ecdsa.encodeFixed Secp256k1.curve σ ⦄ := by
  obtain ⟨r, s, hr, hs, _, _, rfl⟩ := h
  unfold ecdsa.Signature.to_bytes
  rw [field_bytes_eq]
  step as ⟨sl, back, hsl, hback⟩
  have hl : sl.length = 64 := by simp [Slice.length, hsl]
  step with core.slice.Slice.split_at_mut.spec sl 32#usize (by rw [hl]; scalar_tac)
    as ⟨xs, ys, bk, h1, h2, h3, h4, h5⟩
  step with write_be_bytesS sig.r r hr xs (by simpa [Slice.length] using h1) as ⟨r1, hr1⟩
  step with write_be_bytesS sig.s s hs ys
    (by have := h2; rw [hl] at this; simpa [Slice.length] using this) as ⟨s1, hs1⟩
  obtain ⟨e1, l1⟩ := h5 r1 s1 (toBytes_length hr1)
    (by rw [toBytes_length hs1, hl])
  rw [hback, octs, Array.from_slice_val _ _ (by rw [← Slice.length, l1, hl]; rfl), e1,
    List.map_append]
  unfold Ecdsa.encodeFixed
  simp only [octetLen_n]
  exact congrArg₂ _ hr1 hs1

/-- **A signature's fixed-length form decodes to the signature.** -/
theorem decodeFixed_encodeFixed {σ : Ecdsa.Signature} {sig : ecdsa.Signature} (h : SigOf sig σ) :
    Ecdsa.decodeFixed? Secp256k1.curve (Ecdsa.encodeFixed Secp256k1.curve σ) = some σ := by
  obtain ⟨r, s, _, _, _, _, rfl⟩ := h
  have hlt : ∀ a : Secp256k1.Fn, a.val < 256 ^ 32 := fun a =>
    lt_trans a.isLt (by decide +kernel)
  have hl : ∀ a : Secp256k1.Fn, (integerToOctets a.val 32).length = 32 := fun a => by
    simp [integerToOctets]
  unfold Ecdsa.decodeFixed? Ecdsa.encodeFixed
  simp only [octetLen_n]
  rw [ite_eq_left (by rw [List.length_append, hl, hl]), List.take_left' (hl r),
    List.drop_left' (hl r), _root_.ecc_field.octetsToInteger_integerToOctets 32 _ (hlt r),
    _root_.ecc_field.octetsToInteger_integerToOctets 32 _ (hlt s)]

/-- **`SecretKey::to_bytes` is the private key as 32 octets.** -/
theorem secret_key_to_bytes_spec (key : keys.SecretKey) (d : Secp256k1.Fn) (hkey : KeyOf key d) :
    keys.SecretKey.to_bytes key ⦃ out => octs out = integerToOctets d.val 32 ⦄ := by
  unfold keys.SecretKey.to_bytes
  step as ⟨s, back, hs, hback⟩
  step with write_be_bytesS key.scalar d hkey.scalar s (by rw [hs]; simp) as ⟨s1, hs1⟩
  have hlen := toBytes_length hs1
  rw [hback, octs, Array.from_slice_val _ _ (by simpa [Slice.length] using hlen)]
  exact hs1

/-- **`AffinePoint::x_bytes` is the `x` coordinate as 32 octets** (SEC 1 v2.0 §2.3.5). -/
theorem x_bytes_spec (ap : sec1.AffinePoint) (x : Secp256k1.curve.F) (hx : ReprB ap.x x) :
    sec1.AffinePoint.x_bytes ap ⦃ o => octs o = Fp.toOctets x ⦄ := by
  unfold sec1.AffinePoint.x_bytes
  step as ⟨s, back, hs, hback⟩
  step with write_be_bytesB ap.x x hx s (by rw [hs]; simp) as ⟨s1, hs1⟩
  have hlen := toBytes_length hs1
  rw [hback, octs, Array.from_slice_val _ _ (by simpa [Slice.length] using hlen)]
  show _root_.ecc_field.toBytes s1 = _
  rw [hs1, Fp.toOctets, byteLen_p]

/-- **`AffinePoint::GENERATOR` is the base point `G`.** -/
theorem affine_generator_spec :
    sec1.AffinePoint.GENERATOR ⦃ r => AffRepr r Secp256k1.curve.g ⦄ := by
  unfold sec1.AffinePoint.GENERATOR
  step with GX_spec as ⟨x, hx⟩
  step with GY_spec as ⟨y, hy⟩
  exact ⟨hx, hy⟩

/-- `AffinePoint::y_bytes` is the `y` coordinate as 32 octets. -/
theorem y_bytes_spec (ap : sec1.AffinePoint) (y : Secp256k1.curve.F) (hy : ReprB ap.y y) :
    sec1.AffinePoint.y_bytes ap ⦃ o => octs o = Fp.toOctets y ⦄ := by
  unfold sec1.AffinePoint.y_bytes
  step as ⟨s, back, hs, hback⟩
  step with write_be_bytesB ap.y y hy s (by rw [hs]; simp) as ⟨s1, hs1⟩
  have hlen := toBytes_length hs1
  rw [hback, octs, Array.from_slice_val _ _ (by simpa [Slice.length] using hlen)]
  show _root_.ecc_field.toBytes s1 = _
  rw [hs1, Fp.toOctets, byteLen_p]

/-- **`ProjectivePoint::mul` is `k P`** for every scalar and every point of the curve. -/
theorem point_mul_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F} (hp : PointRepr p P)
    (hP : OnC P) (k : FeS) (a : Secp256k1.Fn) (hk : ReprS k a) :
    keys.ProjectivePoint.mul p k ⦃ r => PointRepr r (Secp256k1.curve.smul a.val P) ⦄ := by
  unfold keys.ProjectivePoint.mul
  apply spec_bind guard_set_spec
  intro _ _
  exact mul_variable_spec hp hP k a hk

/-- **`ProjectivePoint::mul_base` is `k G`** for every scalar. -/
theorem point_mul_base_spec (k : FeS) (a : Secp256k1.Fn) (hk : ReprS k a) :
    keys.ProjectivePoint.mul_base k ⦃ r => PointRepr r (Secp256k1.curve.smul a.val Secp256k1.curve.g) ⦄ := by
  unfold keys.ProjectivePoint.mul_base
  apply spec_bind guard_set_spec
  intro _ _
  exact mul_base_spec k a hk

/-- **`ProjectivePoint::to_point` is the same point**, with `O` as `Identity`. -/
theorem to_point_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F} (hp : PointRepr p P) :
    sec1.ProjectivePoint.to_point p ⦃ r => PointOf r P ⦄ := by
  unfold sec1.ProjectivePoint.to_point
  apply spec_bind (to_affine_spec hp)
  rintro ⟨x1, y1, idm⟩ ⟨_, hm⟩
  cases P with
  | infinity =>
    simp only at hm ⊢
    step with to_bool_spec' idm as ⟨b, hb⟩
    rw [ite_eq_left (by rw [hb]; simpa using hm), WP.spec_ok]
    rfl
  | affine x y =>
    obtain ⟨h0, hx, hy⟩ := hm
    simp only at h0 hx hy ⊢
    step with to_bool_spec' idm as ⟨b, hb⟩
    rw [ite_eq_right (by rw [hb]; simpa using h0)]
    unfold sec1.AffinePoint.from_coordinates_unchecked
    simp only [bind_ok]
    exact (WP.spec_ok _).mpr ⟨hx, hy⟩

/-- **`Point::projective` is the same point.** -/
theorem point_projective_spec {q : sec1.Point} {P : Point Secp256k1.curve.F} (hq : PointOf q P) :
    sec1.Point.projective q ⦃ r => PointRepr r P ⦄ := by
  unfold sec1.Point.projective
  cases q with
  | Identity => obtain rfl := hq; exact (WP.spec_ok _).mpr identity_spec
  | Affine ap =>
    cases P with
    | infinity => exact absurd hq (by simp [PointOf, AffRepr])
    | affine x y => exact from_affine_spec hq.1 hq.2

end ecc_k256
