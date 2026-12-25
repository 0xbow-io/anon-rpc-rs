/-
The remaining public operations of `ecc-p384`: `src/ecdh.rs`'s private keys and public keys, its
order check, and the octet forms of signatures and coordinates.
-/
import EccP384.Proofs.Hybrid
import EccP384.Proofs.Verify

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384

/-! ## Private keys -/

/-- The code's result for a private key: the key standing for `d`, or no key where there is none. -/
def SkRes (r : core.result.Result ecdh.SecretKey Error) (d : Nat) : Prop :=
  (d ≠ 0 ∧ d < P384.n → ∃ key e, r = .Ok key ∧ ReprS key.scalar e ∧ e.val = d) ∧
    (¬ (d ≠ 0 ∧ d < P384.n) → r = .Err Error.InvalidScalar)

/-- **`SecretKey::from_bytes` accepts exactly the integers in `[1, n − 1]`.** -/
theorem secret_key_from_bytes_spec (bytes : Array Std.U8 48#usize) :
    ecdh.SecretKey.from_bytes bytes ⦃ r => SkRes r (octetsToInteger (octs bytes)) ⦄ := by
  unfold ecdh.SecretKey.from_bytes
  step with guard_set_spec as ⟨g⟩
  step as ⟨s, hs⟩
  step with from_be_bytesS s (by rw [hs]; simp [Array.to_slice]) as ⟨scalar, below, hbm, hbi, hk⟩
  rw [hs, toBytes_to_slice] at hbi hk
  generalize octetsToInteger (octs bytes) = v at hbi hk ⊢
  step with is_zeroS scalar _ hk as ⟨c, hc, hci⟩
  step with _root_.ecc_field.choice_complement_spec c hc as ⟨c1, hc1, hc1i⟩
  step with _root_.ecc_field.choice_and_spec below c1 hbm hc1 as ⟨c2, hc2, hc2i⟩
  step with to_bool_spec' c2 as ⟨b, hb⟩
  have hnz : c1.val ≠ 0 ↔ c.val = 0 := by rw [← not_iff_not, not_not, hc1i]
  have hiff : c2.val ≠ 0 ↔ v ≠ 0 ∧ v < P384.n := by
    rw [hc2i, hbi, hnz, and_comm, and_congr_left_iff]
    intro hlt
    rw [ite_eq_left hlt] at hci
    rw [← not_iff_not, ← Ne, hci, not_not]
    constructor
    · intro h; have := ofNat_val hlt; rw [h] at this; exact this.symm
    · intro h; rw [h]; rfl
  by_cases h : v ≠ 0 ∧ v < P384.n
  · rw [ite_eq_left (by rw [hb]; simpa using hiff.mpr h), WP.spec_ok]
    rw [ite_eq_left h.2] at hk
    exact ⟨fun _ => ⟨_, _, rfl, hk, ofNat_val h.2⟩, fun h' => absurd h h'⟩
  · rw [ite_eq_right (by rw [hb]; simpa using fun hc => h (hiff.mp hc)), WP.spec_ok]
    exact ⟨fun h' => absurd h' h, fun _ => rfl⟩

/-- **`SecretKey::to_bytes` is the private key as 48 octets.** -/
theorem secret_key_to_bytes_spec (key : ecdh.SecretKey) (d : P384.Fn) (hk : ReprS key.scalar d) :
    ecdh.SecretKey.to_bytes key ⦃ out => octs out = integerToOctets d.val 48 ⦄ := by
  unfold ecdh.SecretKey.to_bytes
  step as ⟨s, back, hs, hback⟩
  step with write_be_bytesS key.scalar d hk s (by rw [hs]; simp) as ⟨s1, hs1⟩
  have hlen := toBytes_length hs1
  rw [hback, octs, Array.from_slice_val _ _ (by simpa [Slice.length] using hlen)]
  exact hs1

/-- **`SecretKey::public_key` is `d G`** for every private key `d`, and its assertion that `d G` is
not the identity holds. -/
theorem public_key_spec (key : ecdh.SecretKey) (d : P384.Fn) (hk : ReprS key.scalar d)
    (hd0 : d ≠ 0) :
    ecdh.SecretKey.public_key key ⦃ pk => ∃ x y,
      P384.curve.smul d.val P384.curve.g = .affine x y ∧
        ReprB pk.point.x x ∧ ReprB pk.point.y y ⦄ := by
  unfold ecdh.SecretKey.public_key
  have hR := smul_ne_infinity onC_g EccP384.Order.g_ne_infinity
    (Nat.pos_of_ne_zero (val_ne_zero.mp hd0)) d.isLt
  step with guard_set_spec as ⟨g⟩
  step with mul_base_spec key.scalar d hk as ⟨pp, hpp⟩
  cases hP : P384.curve.smul d.val P384.curve.g with
  | infinity => exact absurd hP hR
  | affine x y =>
  rw [hP] at hpp
  apply spec_bind (to_affine_spec hpp)
  rintro ⟨x1, y1, idm⟩ ⟨_, h0, hx, hy⟩
  simp only at h0 hx hy ⊢
  step with to_bool_spec' idm as ⟨b, hb⟩
  have hbf : b = false := by rw [hb, h0]; rfl
  subst hbf
  simp only [massert, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, bind_ok,
    sec1.AffinePoint.from_coordinates_unchecked]
  exact (WP.spec_ok _).mpr ⟨x, y, rfl, hx, hy⟩

/-! ## The order check -/

/-- **`PublicKey::check_order` accepts every point of the curve**, because the curve has prime
order `n`: `(n − 1) Q + Q` is the identity. -/
theorem check_order_spec (pk : ecdh.PublicKey) (x y : P384.curve.F) (hx : ReprB pk.point.x x)
    (hy : ReprB pk.point.y y) (hQ : OnC (.affine x y)) :
    ecdh.PublicKey.check_order pk ⦃ r => r = .Ok () ⦄ := by
  unfold ecdh.PublicKey.check_order field.order sec1.AffinePoint.projective
  simp only [bind_ok]
  step as ⟨i, hi⟩
  have hi1 : i = 17072048233947408755#u64 := by rw [hi]; simp [field.N]
  subst hi1
  step as ⟨i1, hi1⟩
  have hi2 : i1 = 17072048233947408754#u64 := UScalar.eq_of_val_eq (by rw [hi1]; rfl)
  subst hi2
  step as ⟨m, hm⟩
  have hmv : _root_.ecc_field.val m = P384.n - 1 := by
    rw [hm]; unfold field.N; decide +kernel
  have hlt : P384.n - 1 < P384.n := by decide +kernel
  step with from_canonicalS m as ⟨k, below, hbm, hbi, hk⟩
  rw [hmv] at hbi hk
  rw [ite_eq_left hlt] at hk
  step with to_bool_spec' below as ⟨b, hb⟩
  have hbt : b = true := by rw [hb]; simpa using hbi.mpr hlt
  subst hbt
  simp only [massert, ↓reduceIte, bind_ok]
  step with from_affine_spec hx hy as ⟨q, hq⟩
  step with mul_variable_spec q _ hq hQ k _ hk as ⟨pp, hpp⟩
  rw [ofNat_val hlt] at hpp
  step with add_spec hpp hq (onC_smul hQ _) hQ as ⟨pp1, hpp1⟩
  have hinf : P384.curve.add (P384.curve.smul (P384.n - 1) (.affine x y)) (.affine x y) =
      .infinity := by
    apply ι_inj (onCurve_add (onC_smul hQ _) hQ) onC_inf
    rw [ι_add (onC_smul hQ _) hQ, ι_smul hQ, ι_inf, ← succ_nsmul,
      show P384.n - 1 + 1 = P384.n by decide +kernel, ← card_E]
    exact card_nsmul_eq_zero'
  rw [hinf] at hpp1
  step with is_identity_spec hpp1 as ⟨c, _, hci⟩
  step with to_bool_spec' c as ⟨b1, hb1⟩
  rw [ite_eq_left (by rw [hb1]; simpa using hci), WP.spec_ok]

/-! ## Octet forms -/

/-- **`Signature::to_bytes` is the fixed-length form `r ∥ s`** (SEC 1 v2.0 §4.1.3 step 7). -/
theorem signature_to_bytes_spec (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (h : SigOf sig σ) :
    ecdsa.Signature.to_bytes sig ⦃ out => octs out = Ecdsa.encodeFixed P384.curve σ ⦄ := by
  obtain ⟨r, s, hr, hs, _, _, rfl⟩ := h
  unfold ecdsa.Signature.to_bytes
  rw [field_bytes_eq]
  step as ⟨sl, back, hsl, hback⟩
  have hl : sl.length = 96 := by simp [Slice.length, hsl]
  step with core.slice.Slice.split_at_mut.spec sl 48#usize (by rw [hl]; scalar_tac)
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

/-- **`AffinePoint::y_bytes` is the `y` coordinate as 48 octets** (SEC 1 v2.0 §2.3.5). -/
theorem y_bytes_spec (ap : sec1.AffinePoint) (y : P384.curve.F) (hy : ReprB ap.y y) :
    sec1.AffinePoint.y_bytes ap ⦃ o => octs o = Fp.toOctets y ⦄ := by
  unfold sec1.AffinePoint.y_bytes
  step as ⟨s, back, hs, hback⟩
  step with write_be_bytesB ap.y y hy s (by rw [hs]; simp) as ⟨s1, hs1⟩
  have hlen := toBytes_length hs1
  rw [hback, octs, Array.from_slice_val _ _ (by simpa [Slice.length] using hlen)]
  show _root_.ecc_field.toBytes s1 = _
  rw [hs1, Fp.toOctets, byteLen_p]

end ecc_p384
