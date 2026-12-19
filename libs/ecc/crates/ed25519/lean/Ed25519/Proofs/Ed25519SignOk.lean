/-
`sign` returns RFC 8032's signature: with no fault injected, neither of its checks fails. The
nonce it derives again equals the one it used, and `verifies` accepts the signature, because
`[S]B = R + [k]A` holds for `S = (r + k s) mod L` once `[L]B = O` (`EdwardsOrder.lean`), and
strict decoding of `R`'s encoding returns `R` (`EdwardsRoundtrip.lean`).
-/
import Ed25519.Proofs.Ed25519Sign
import Ed25519.Proofs.EdwardsRoundtrip

open Aeneas Aeneas.Std Result

namespace ed25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec Ecc25519.BaseData

/-- `[n]B` depends only on `n mod L`. -/
theorem smulB_mod (n : Nat) : smulE n Bpt = smulE (n % Ed25519.L) Bpt := by
  have h := mod_addOrderOf_nsmul (x := Bord) (n := n)
  rw [Bc_order] at h
  have e := congrArg Subtype.val h
  rw [CPt.nsmul_val, CPt.nsmul_val] at e
  exact e.symm

/-- `[(r + k s) mod L]B = [r mod L]B + [k mod L]([s]B)`. -/
theorem sig_eq (r k s : Nat) :
    smulE ((r + k * s) % Ed25519.L) Bpt =
      addE dE (smulE (r % Ed25519.L) Bpt) (smulE (k % Ed25519.L) (smulE s Bpt)) := by
  rw [← smul_mul onE_B, ← smul_add onE_B, smulB_mod (r % Ed25519.L + k % Ed25519.L * s)]
  congr 1
  exact ((Nat.mod_modEq r _).add ((Nat.mod_modEq k _).mul_right s)).symm

theorem toPt_smul_g (n : Nat) : toPt (Ed25519.curve.smul n Ed25519.curve.g) = smulE n Bpt := by
  rw [smul_spec _ onE_g, ← Bpt_eq]

theorem onCurve_smul_g (n : Nat) : Ed25519.curve.onCurve (Ed25519.curve.smul n Ed25519.curve.g) = true :=
  (onCurve_iff _).mpr (by rw [toPt_smul_g]; exact onE_smul onE_B n)

theorem SRepr_ct_eq_same {x y : _root_.ecc_field.element.Fe scalar.Order 4#usize} {a : Nat}
    (hx : scalar.SRepr x a) (hy : scalar.SRepr y a) :
    ecc_field.element.Fe.ct_eq ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 x y ⦃ c =>
      Ch c True ⦄ := by
  unfold ecc_field.element.Fe.ct_eq
  apply WP.spec_mono (_root_.ecc_field.fe_ct_eq_spec scalar.orderInst scalar.orderM
    scalar.orderM_spec.2.2 x y _ _ hx hy)
  intro c hc
  exact ⟨hc.1, hc.2.trans (iff_of_true rfl trivial)⟩

/-- `verifies` accepts RFC 8032's signature under the key that made it. -/
theorem verifies_true_spec (key : ed25519.SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) (sig : Array Std.U8 64#usize)
    (hsig : octets sig = Ed25519.sign sha512L sk (sOctets message)) :
    ed25519.SigningKey.verifies key message sig ⦃ b => b = true ⦄ := by
  obtain ⟨hpub, -, -, hpt⟩ := hk
  generalize hsd : Ed25519.secretScalar (sha512L sk) = s at hpub hpt hsig
  generalize hrd : Ed25519.leInteger (sha512L ((sha512L sk).drop Ed25519.octets ++
    sOctets message)) = r
  generalize hRd : Ed25519.curve.smul (r % Ed25519.L) Ed25519.curve.g = Rp
  generalize hkd : Ed25519.leInteger (sha512L (Ed25519.encodePoint Rp ++ octets key.public ++
    sOctets message)) = k
  have hsig' : octets sig =
      Ed25519.encodePoint Rp ++ Ed25519.leOctets ((r + k * s) % Ed25519.L) Ed25519.octets := by
    rw [hsig, ← hkd, hpub, ← hRd, ← hrd, ← hsd]
    rfl
  have hRc : Ed25519.curve.onCurve Rp = true := hRd ▸ onCurve_smul_g _
  have hel : (Ed25519.encodePoint Rp).length = 32 := encode_length Rp
  unfold ed25519.SigningKey.verifies
  simp only [lift, bind_ok, Array.to_slice_mut, FB]
  have hlen : sig.val.length = 64 := sig.property
  step as ⟨s1, hs1v, hs1l⟩
  step as ⟨s2, hs2⟩
  step as ⟨s4, hs4v, hs4l⟩
  step as ⟨s5, hs5⟩
  have hR : octets ((Array.repeat 32#usize 0#u8).from_slice s2) = Ed25519.encodePoint Rp := by
    rw [octets_from_slice _ _ (by rw [hs2, hs1v]; simp [hlen]), hs2, hs1v]
    have e : (octets sig).take 32 = Ed25519.encodePoint Rp := by
      rw [hsig']; exact List.take_left' hel
    rw [← e]
    simp [octets, List.map_take]
  have hSb : octets ((Array.repeat 32#usize 0#u8).from_slice s5) =
      Ed25519.leOctets ((r + k * s) % Ed25519.L) Ed25519.octets := by
    rw [octets_from_slice _ _ (by rw [hs5, hs4v]; simp [hlen]), hs5, hs4v]
    have e : (octets sig).drop 32 = Ed25519.leOctets ((r + k * s) % Ed25519.L) Ed25519.octets := by
      rw [hsig']; exact List.drop_left' hel
    rw [← e]
    simp [octets, List.map_drop]
  have hLlt : Ed25519.L < 256 ^ Ed25519.octets := by unfold Ed25519.L Ed25519.octets; norm_num
  have hSv : leNat ((Array.repeat 32#usize 0#u8).from_slice s5) = (r + k * s) % Ed25519.L := by
    rw [← leInteger_octets', hSb, leInteger_leOctets,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by unfold Ed25519.L; norm_num)) hLlt)]
  step with decompress_strict_spec as ⟨o, hon, hos⟩
  obtain ⟨q, hq, hRq⟩ := hos Rp (by rw [hR, decode_encode_strict Rp hRc])
  cases hq
  simp only
  step with scalar.from_canonical_bytes_spec as ⟨sc, can, hc, _⟩
  have hb : (Array.to_slice ((Array.repeat 32#usize 0#u8).from_slice s2)).length +
      (Array.to_slice key.public).length + message.length < 2 ^ 64 := by
    simp only [Slice.length, Array.to_slice] at hm ⊢; simp; omega
  step with hash_to_encoding_spec _ _ message hb as ⟨kk, hkk⟩
  rw [sOctets_to_slice, sOctets_to_slice, hR, hkd] at hkk
  step with mul_base_spec as ⟨left, hleft⟩
  step with mul_curve_spec hpt kk as ⟨ep, hep⟩
  step with add_spec hRq hep as ⟨right, hright⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl
  step with pt_ct_eq_spec hleft.proj hright.proj as ⟨c, hcc⟩
  step with ch_and_spec hc hcc as ⟨c1, hc1⟩
  step with ch_to_bool_spec hc1 as ⟨b, hbt⟩
  refine hbt.mpr ⟨by rw [hSv]; exact Nat.mod_lt _ (by unfold Ed25519.L; norm_num), ?_⟩
  rw [hSv, hkk, toPt_smul_g, smul_spec _ ((onCurve_iff _).mp (onCurve_smul_g s)), toPt_smul_g,
    ← hRd, toPt_smul_g]
  exact sig_eq r k s

/-- `sign` returns RFC 8032 §5.1.6's signature. -/
theorem sign_ok_spec (key : ed25519.SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    ed25519.SigningKey.sign key message ⦃ r =>
      ∃ out, r = .Ok out ∧ octets out = Ed25519.sign sha512L sk (sOctets message) ⦄ := by
  unfold ed25519.SigningKey.sign
  step with guard_set_spec
  step with fe_zero_spec as ⟨r0⟩
  step with sign_unchecked_spec key sk hk message hm r0 as ⟨out, r1, hout, hr1⟩
  simp only [lift, bind_ok]
  have hb1 : (Array.to_slice key.prefix).length + (Array.to_slice (Std.Array.empty Std.U8)).length +
      message.length < 2 ^ 64 := by
    simp only [Slice.length, Array.to_slice, Std.Array.empty] at hm ⊢; simp; omega
  step with hash_to_scalar_spec _ _ message hb1 as ⟨again, hag⟩
  rw [sOctets_to_slice, sOctets_empty, List.append_nil, hk.2.1] at hag
  step with SRepr_ct_eq_same hag hr1 as ⟨c, hc⟩
  step with ch_to_bool_spec hc as ⟨same, hsame⟩
  step with fe_wipe_spec
  step with fe_wipe_spec
  have hst : same = true := hsame.mpr trivial
  split
  · step with verifies_true_spec key sk hk message hm out hout as ⟨b, hbt⟩
    split
    · rw [WP.spec_ok]
      exact ⟨out, rfl, hout⟩
    · rename_i hbf
      exact absurd hbt hbf
  · rename_i hsf
    exact absurd hst hsf

end ed25519
