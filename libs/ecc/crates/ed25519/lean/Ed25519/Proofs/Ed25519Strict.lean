/-
`verify_strict` of `src/lib.rs` against the specification's `Ed25519.verifyStellar`. It
compares the encoding of `[S]B − [k]A` with `R`'s octets before it decodes `R`, so the theorem
takes the fact that decoding a point's encoding gives the point back.
-/
import Ed25519.Proofs.EdwardsRoundtrip

open Aeneas Aeneas.Std Result

namespace ed25519

open _root_.ecc_25519

open Ecc25519 Ecc.Spec

/-- `verify_strict` accepts exactly when `verifyStellar` does. -/
theorem verify_strict_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    ed25519.verify_strict pub message sig ⦃ r =>
      (r = .Ok () ↔
        Ed25519.verifyStellar sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ := by
  unfold ed25519.verify_strict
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
  step with split_spec sig as ⟨r1, hS1, hS2⟩
  by_cases hSL : Ed25519.leInteger ((octets sig).drop 32) < Ed25519.L
  · obtain ⟨rb, sc, rfl, hrb, hsc⟩ := hS1 hSL
    simp only [bind_ok]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [Ed25519.octets] using hSL))]
    simp only [Ed25519.octets, ← hrb]
    simp only [lift, bind_ok]
    have hlen : (Array.to_slice rb).length + (Array.to_slice pub).length + message.length < 2 ^ 64 := by
      simp only [Slice.length, Array.to_slice] at hm ⊢; simp; omega
    step with hash_to_encoding_spec _ _ message hlen as ⟨k, hk⟩
    step with neg_spec hq as ⟨ep, hep⟩
    rw [← toPt_neg] at hep
    step with scalar.to_bytes_spec sc _ hsc as ⟨a, ha⟩
    have hkL : leNat k < 2 ^ 255 := by
      rw [hk]; exact lt_of_lt_of_le (Nat.mod_lt _ (by unfold Ed25519.L; norm_num)) (by unfold Ed25519.L; norm_num)
    have haL : leNat a < 2 ^ 255 := by
      rw [ha]; exact lt_of_lt_of_le (Nat.mod_lt _ (by unfold Ed25519.L; norm_num)) (by unfold Ed25519.L; norm_num)
    step with mul_base_double_vartime_spec k a hkL haL hep as ⟨X, hX⟩
    step with compress_encode hX.proj as ⟨a1, ha1⟩
    step with arr_eq_spec a1 rb as ⟨same, hsame⟩
    rw [ha, Nat.mod_eq_of_lt hSL, hk, sOctets_to_slice, sOctets_to_slice, stellar_point A hq.1]
      at ha1 hX
    have hXc := (onCurve_iff _).mpr hX.1
    generalize Ed25519.curve.add _ _ = Y at ha1 hX hXc ⊢
    split
    · rename_i hb1t
      have e := hsame.mp hb1t
      subst e
      rw [ha1, decode_encode Y hXc]
      step with is_small_order_curve_spec hX as ⟨c, hc⟩
      step with is_small_order_curve_spec hq as ⟨c1, hc1⟩
      step with ch_or_spec hc hc1 as ⟨c2, hc2⟩
      step with ch_to_bool_spec hc2 as ⟨b, hb⟩
      split
      · rename_i hbt
        simp [WP.spec_ok, hb.mp hbt]
      · rename_i hbf
        simp [WP.spec_ok, show ¬ _ from fun h => hbf (hb.mpr h)]
    · rename_i hb1f
      have hne : ¬ Ed25519.encodePoint Y = octets rb := fun h =>
        hb1f (hsame.mpr (octets_inj (ha1.trans h)))
      step with decompress_lenient_spec rb as ⟨oR, hRn, hRs⟩
      generalize hDR : Ed25519.decodePointLenient? (octets rb) = DR at hRn hRs
      cases DR with
      | none =>
        rw [hRn rfl]
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          WP.spec_ok]
      | some R =>
        obtain ⟨q2, rfl, hq2⟩ := hRs R rfl
        simp only [bind_ok]
        step with is_small_order_curve_spec hq2 as ⟨c, hc⟩
        step with is_small_order_curve_spec hq as ⟨c1, hc1⟩
        step with ch_or_spec hc hc1 as ⟨c2, hc2⟩
        step with ch_to_bool_spec hc2 as ⟨b, hb⟩
        split <;> simp [WP.spec_ok, hne]
  · rw [hS2 hSL]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [Ed25519.octets] using hSL))]
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]

end ed25519
