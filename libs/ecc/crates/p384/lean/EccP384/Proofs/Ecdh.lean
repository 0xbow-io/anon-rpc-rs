/-
`src/ecdh.rs`'s `diffie_hellman` against the specification's ECC CDH primitive (`Curve.cdh?`,
SP 800-56A Rev. 3 §5.7.1.2): for a public key that stands for a point on the curve, the shared
secret is `x(d Q)` as 48 octets, and the identity error is exactly the primitive's error.
-/
import EccP384.Proofs.MulVar

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384

theorem guard_set_spec : ecc_field.dit.dit_state.Guard.set ⦃ _ => True ⦄ := by
  unfold ecc_field.dit.dit_state.Guard.set; exact (WP.spec_ok (p := fun _ => True) _).mpr trivial

theorem to_bool_spec' (c : _root_.ct_choice.choice.Choice) :
    _root_.ct_choice.choice.Choice.to_bool c ⦃ b => b = decide (c.val ≠ 0) ⦄ := by
  rw [to_bool_spec, WP.spec_ok]

theorem write_be_bytesB (x : FeB) (a : P384.Fp) (hx : ReprB x a) (out : Slice Std.U8)
    (hlen : out.val.length = 48) :
    ecc_field.element.Fe.write_be_bytes field.BaseField.Insts.Ecc_fieldElementFieldParams6 x out
      ⦃ s => _root_.ecc_field.toBytes s = integerToOctets a.val 48 ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact write_be_bytes_q _ m hm hv hp x a hx out hlen

theorem cofactor_eq : P384.curve.h = 1 := rfl

theorem byteLen_p : Fp.byteLen P384.curve.p = 48 := by decide +kernel

/-- **`SecretKey::diffie_hellman` is the ECC CDH primitive** with the secret scalar `d` and a peer
key standing for a point `Q` on the curve: the error where `d Q = O`, and otherwise the shared
secret's octets are `Fp.toOctets (x(d Q))`. -/
theorem diffie_hellman_spec (sk : ecdh.SecretKey) (pk : ecdh.PublicKey) (d : P384.Fn)
    (hk : ReprS sk.scalar d) (x y : P384.curve.F) (hx : ReprB pk.point.x x)
    (hy : ReprB pk.point.y y) (hQ : OnC (.affine x y)) :
    ecdh.SecretKey.diffie_hellman sk pk ⦃ r =>
      match P384.curve.cdh? d.val (.affine x y) with
      | none => r = .Err ecc_p384.Error.Identity
      | some z => ∃ ss, r = .Ok ss ∧ ss.bytes.val.map (fun b => UInt8.ofNat b.val) = z ⦄ := by
  unfold ecdh.SecretKey.diffie_hellman sec1.AffinePoint.projective
  step with guard_set_spec as ⟨g⟩
  step with from_affine_spec hx hy as ⟨pp, hpp⟩
  step with mul_variable_spec pp _ hpp hQ sk.scalar d hk as ⟨pp1, hpp1⟩
  unfold Curve.cdh?
  rw [cofactor_eq, one_mul]
  cases hS : P384.curve.smul d.val (.affine x y) with
  | infinity =>
    rw [hS] at hpp1
    step with to_affine_spec hpp1 as ⟨ax, ay, idm, hidm, hmatch⟩
    step with to_bool_spec' idm as ⟨b, hb⟩
    rw [if_pos (by rw [hb]; simpa using hmatch), WP.spec_ok]
  | affine sx sy =>
    rw [hS] at hpp1
    step with to_affine_spec hpp1 as ⟨ax, ay, idm, hidm, hmatch⟩
    obtain ⟨h0, hax, hay⟩ := hmatch
    step with to_bool_spec' idm as ⟨b, hb⟩
    rw [if_neg (by rw [hb]; simpa using h0)]
    step as ⟨s, back, hs, hback⟩
    step with write_be_bytesB ax sx hax s (by rw [hs]; simp) as ⟨s1, hs1⟩
    refine ⟨_, rfl, ?_⟩
    have hlen : s1.val.length = 48 := by
      have := congrArg List.length hs1
      simpa [_root_.ecc_field.toBytes, integerToOctets] using this
    rw [hback, Array.from_slice_val _ _ (by simpa using hlen)]
    show _root_.ecc_field.toBytes s1 = _
    rw [hs1, Fp.toOctets, byteLen_p]

end ecc_p384
