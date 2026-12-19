/-
`verify_strict_secret` of `src/lib.rs` against the specification's `Ed25519.verifyStellar`.
It compares the encoding of `[S]B − [k]A` with `R`'s octets instead of decoding `R`, so the
theorem takes the fact that decoding a point's encoding gives the point back.
-/
import Ed25519.Proofs.Ed25519Sign
import Ed25519.Proofs.Ed25519Strict

open Aeneas Aeneas.Std Result

namespace ed25519

open _root_.ecc_25519

open Ecc25519 Ecc.Spec Ecc25519.Edwards Ecc25519.BaseData

theorem pt_wipe_spec' (a : edwards.EdwardsPoint) : wipe.EdwardsPoint.wipe a ⦃ _ => True ⦄ :=
  pt_wipe_spec a

/-- `[S]B + [k](−A) = [S]B − [k]A`. -/
theorem secret_point (A : Ed25519.Point) (hA : OnE dE (toPt A)) (k S : Nat) :
    Ed25519.curve.add (Ed25519.curve.smul S Ed25519.curve.g)
        (Ed25519.curve.smul k (Ed25519.curve.neg A)) =
      Ed25519.curve.add (Ed25519.curve.smul S Ed25519.curve.g)
        (Ed25519.curve.neg (Ed25519.curve.smul k A)) := by
  rw [← stellar_point A hA k S]
  apply toPt_injective
  rw [toPt_add, toPt_add]
  exact addE_comm _ _ _

/-- `verify_strict_secret` accepts exactly when `verifyStellar` does. -/
theorem verify_strict_secret_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    ed25519.verify_strict_secret pub message sig ⦃ r =>
      (r = .Ok () ↔
        Ed25519.verifyStellar sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ := by
  unfold ed25519.verify_strict_secret
  step with decompress_lenient_spec pub as ⟨oA, hAn, hAs⟩
  unfold Ed25519.verifyStellar
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [octets_length64]; simp))]
  simp only
  generalize hDA : Ed25519.decodePointLenient? (octets pub) = DA at hAn hAs
  cases DA with
  | none =>
    rw [hAn rfl]
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
  | some A =>
  obtain ⟨q, rfl, hq⟩ := hAs A rfl
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with is_small_order_curve_spec hq as ⟨c0, hc0⟩
  step with ch_to_bool_spec hc0 as ⟨b0, hb0⟩
  split
  · rename_i hbt
    rw [WP.spec_ok]
    have hsA := hb0.mp hbt
    simp only [reduceCtorEq, false_iff]
    intro h
    split_ifs at h with hS
    split at h
    · exact absurd h (by simp)
    · split_ifs at h with hsm
      exact hsm (Or.inr hsA)
  · rename_i hbf
    have hsA : ¬ Ed25519.curve.isSmallOrder A = true := fun h => hbf (hb0.mpr h)
    step with guard_set_spec
    simp only [lift, bind_ok, Array.to_slice_mut, FB]
    have hlen : sig.val.length = 64 := sig.property
    step as ⟨s1, hs1v, hs1l⟩
    step as ⟨s2, hs2⟩
    step as ⟨s4, hs4v, hs4l⟩
    step as ⟨s5, hs5⟩
    have hS : leNat ((Array.repeat 32#usize 0#u8).from_slice s5) =
        Ed25519.leInteger ((octets sig).drop 32) := by
      rw [← leInteger_octets', octets_from_slice _ _ (by rw [hs5, hs4v]; simp [hlen]), hs5, hs4v]
      simp [octets, List.map_drop]
    have hR : octets ((Array.repeat 32#usize 0#u8).from_slice s2) = (octets sig).take 32 := by
      rw [octets_from_slice _ _ (by rw [hs2, hs1v]; simp [hlen]), hs2, hs1v]
      simp [octets, List.map_take]
    step with scalar.from_canonical_bytes_spec as ⟨sc, can, hcan, _⟩
    have hb : (Array.to_slice ((Array.repeat 32#usize 0#u8).from_slice s2)).length +
        (Array.to_slice pub).length + message.length < 2 ^ 64 := by
      simp only [Slice.length, Array.to_slice] at hm ⊢; simp; omega
    step with hash_spec _ _ message hb as ⟨digest, hdig⟩
    step with scalar.reduce_wide_bytes_spec digest as ⟨k, hk⟩
    step with mul_base_spec as ⟨left, hleft⟩
    step with neg_spec hq as ⟨na, hna⟩
    rw [← toPt_neg] at hna
    step with mul_curve_spec hna k as ⟨right, hright⟩
    step with add_spec hleft hright as ⟨X, hX⟩
    rw [← toPt_add, secret_point A hq.1] at hX
    step with compress_encode hX.proj as ⟨enc, henc⟩
    step with octets_ct_difference_spec enc ((Array.repeat 32#usize 0#u8).from_slice s2)
      as ⟨d1, hd1⟩
    step with ch_from_eq_spec d1 0#u64 as ⟨c1, hc0⟩
    have hc1 : Ch c1 (enc = (Array.repeat 32#usize 0#u8).from_slice s2) :=
      ⟨hc0.1, hc0.2.trans hd1⟩
    step with ch_and_spec hcan hc1 as ⟨c2, hc2⟩
    step with is_small_order_curve_spec hX as ⟨c3, hc3⟩
    step with ch_complement_spec hc3 as ⟨c4, hc4⟩
    step with ch_and_spec hc2 hc4 as ⟨acc, hacc⟩
    step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl
    step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl
    step with fe_wipe_spec
    step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl
    step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl
    step with pt_wipe_spec'
    step with pt_wipe_spec'
    step with pt_wipe_spec'
    step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl
    step with ch_to_bool_spec hacc as ⟨b1, hb1⟩
    rw [hS, hk, ← leInteger_octets' digest, hdig, sOctets_to_slice, sOctets_to_slice] at hb1
    rw [hS, hk, ← leInteger_octets' digest, hdig, sOctets_to_slice, sOctets_to_slice] at henc
    rw [hS, hk, ← leInteger_octets' digest, hdig, sOctets_to_slice, sOctets_to_slice] at hX
    simp only [Ed25519.octets]
    rw [← hR]
    have hXc := (onCurve_iff _).mpr hX.1
    generalize hRb : (Array.repeat 32#usize 0#u8).from_slice s2 = Rb at hb1 henc hR hXc
    generalize Ed25519.curve.add _ _ = X at hb1 henc hXc
    split
    · rename_i hb1t
      rw [WP.spec_ok]
      obtain ⟨hSL, rfl, hsX⟩ := hb1.mp hb1t
      simp only [true_iff]
      rw [henc, decode_encode X hXc]
      simp only [Bool.not_eq_true] at hsA hsX
      simp [show ¬ Ed25519.L ≤ Ed25519.leInteger (List.drop 32 (octets sig)) by omega, hsA, hsX]
    · rename_i hb1f
      rw [WP.spec_ok]
      simp only [reduceCtorEq, false_iff]
      intro h
      apply hb1f
      apply hb1.mpr
      generalize hD : Ed25519.decodePointLenient? (octets Rb) = D at h
      cases D with
      | none => simp at h
      | some R =>
        simp at h
        obtain ⟨hSL, hsR, -, he⟩ := h
        have heR : enc = Rb := octets_inj (henc.trans he)
        rw [← he, decode_encode X hXc] at hD
        cases hD
        exact ⟨by omega, heR, by simp [hsR]⟩

end ed25519
