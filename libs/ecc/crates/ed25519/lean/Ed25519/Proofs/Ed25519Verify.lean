/-
`verify` of `src/lib.rs` against the specification, with `split`, `hash_to_encoding` and the
array comparison that both verifications run on. `Ed25519Strict.lean` has `verify_strict`.
-/
import Ed25519.Proofs.Ed25519Hash
import Ecc25519.Proofs.EdwardsDecodeSpec
import Ecc25519.Proofs.EdwardsOrder

open Aeneas Aeneas.Std Result

namespace ed25519

open _root_.ecc_25519

open Ecc25519 Ecc.Spec Ecc25519.Edwards Ecc25519.BaseData

theorem FB : ecc_25519.field.FIELD_BYTES = 32#usize := by unfold ecc_25519.field.FIELD_BYTES; rfl

theorem leInteger_octets' {n : Std.Usize} (b : Array Std.U8 n) :
    Ed25519.leInteger (octets b) = leNat b := by
  show leU (b.val.map w8) = _
  rw [leU_map, leNat_eq]

/-- An array filled from a slice holds the slice's octets. -/
theorem octets_from_slice (a : Array Std.U8 32#usize) (s : Slice Std.U8) (h : s.val.length = 32) :
    octets (a.from_slice s) = s.val.map w8 := by
  unfold octets
  rw [Array.from_slice_val _ _ (by simpa using h)]

theorem hash_to_encoding_spec (first second message : Slice Std.U8)
    (hb : first.length + second.length + message.length < 2 ^ 64) :
    ed25519.hash_to_encoding first second message ⦃ out =>
      leNat out = Ed25519.leInteger (sha512L (sOctets first ++ sOctets second ++ sOctets message)) %
        Ed25519.L ⦄ := by
  unfold ed25519.hash_to_encoding
  step with hash_spec first second message hb as ⟨d, hd⟩
  apply WP.spec_mono (scalar.reduce_wide_bytes_spec d)
  intro out hout
  rw [hout, ← leInteger_octets', hd]

theorem arr_eq_spec (a b : Array Std.U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.to_slice b.to_slice
    (by intro x y; simp [liftFun2])
  have e : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq
    simp [Array.to_slice]
  rw [e]
  apply WP.spec_mono h
  intro r hr
  rw [hr]
  constructor
  · intro hs
    apply Aeneas.Std.Array.ext
    have := congrArg (fun s : Slice Std.U8 => s.val) hs
    simpa [Array.to_slice] using this
  · intro hab; rw [hab]

/-- `split`: `R`'s octets and `S`, or `InvalidSignature` when `S ≥ L`. -/
theorem split_spec (sig : Array Std.U8 64#usize) :
    ed25519.split sig ⦃ r =>
      (Ed25519.leInteger ((octets sig).drop 32) < Ed25519.L →
        ∃ rb s, r = .Ok (rb, s) ∧ octets rb = (octets sig).take 32 ∧
          scalar.SRepr s (Ed25519.leInteger ((octets sig).drop 32))) ∧
      (¬ Ed25519.leInteger ((octets sig).drop 32) < Ed25519.L →
        r = .Err Error.InvalidSignature) ⦄ := by
  unfold ed25519.split
  simp only [lift, bind_ok, Array.to_slice_mut, FB]
  have hlen : sig.val.length = 64 := sig.property
  step as ⟨s1, hs1v, hs1l⟩
  step as ⟨s2, hs2⟩
  step as ⟨s5, hs5v, hs5l⟩
  step as ⟨s6, hs6⟩
  have hS : leNat ((Array.repeat 32#usize 0#u8).from_slice s6) =
      Ed25519.leInteger ((octets sig).drop 32) := by
    rw [← leInteger_octets', octets_from_slice _ _ (by rw [hs6, hs5v]; simp [hlen]), hs6, hs5v]
    simp [octets, List.map_drop]
  step with scalar.from_canonical_bytes_spec as ⟨sc, can, hc, hr⟩
  step with ch_to_bool_spec hc as ⟨b, hb⟩
  rw [hS] at hb hr
  split
  · rename_i hbt
    rw [WP.spec_ok]
    have hlt := hb.mp hbt
    refine ⟨fun _ => ⟨_, _, rfl, ?_, hr hlt⟩, fun h => absurd hlt h⟩
    rw [octets_from_slice _ _ (by rw [hs2, hs1v]; simp [hlen]), hs2, hs1v]
    simp [octets, List.map_take]
  · rename_i hbf
    rw [WP.spec_ok]
    have hge : ¬ _ := fun h => hbf (hb.mpr h)
    exact ⟨fun h => absurd h hge, fun _ => rfl⟩

theorem onE_g : OnE dE (toPt Ed25519.curve.g) := Bpt_eq ▸ onE_B

/-- `[k](−A) + [S]B = [S]B − [k]A`. -/
theorem stellar_point (A : Ed25519.Point) (hA : OnE dE (toPt A)) (k S : Nat) :
    Ed25519.curve.add (Ed25519.curve.smul k (Ed25519.curve.neg A)) (Ed25519.curve.smul S Ed25519.curve.g) =
      Ed25519.curve.add (Ed25519.curve.smul S Ed25519.curve.g)
        (Ed25519.curve.neg (Ed25519.curve.smul k A)) := by
  apply toPt_injective
  have hnA : OnE dE (toPt (Ed25519.curve.neg A)) := by rw [toPt_neg]; exact onE_neg hA
  rw [toPt_add, toPt_add, toPt_neg, smul_spec _ hnA, smul_spec _ onE_g, smul_spec _ hA, toPt_neg]
  let ac : CPt := ⟨toPt A, hA⟩
  let gc : CPt := ⟨toPt Ed25519.curve.g, onE_g⟩
  have e : (k • (-ac) + S • gc : CPt) = S • gc + -(k • ac) := by rw [smul_neg]; abel
  have := congrArg Subtype.val e
  simpa only [CPt.add_val, CPt.nsmul_val, CPt.neg_val] using this

theorem w8_inj {x y : Std.U8} (h : w8 x = w8 y) : x = y := by
  apply UScalar.eq_of_val_eq
  rw [← w8_toNat, ← w8_toNat, h]

theorem octets_inj {n : Std.Usize} {a b : Array Std.U8 n} (h : octets a = octets b) : a = b :=
  Aeneas.Std.Array.ext _ _ (List.map_injective_iff.mpr (fun _ _ => w8_inj) h)

theorem sOctets_to_slice {n : Std.Usize} (a : Array Std.U8 n) : sOctets a.to_slice = octets a := by
  simp [sOctets, octets, Array.to_slice]

theorem octets_length64 (b : Array Std.U8 64#usize) : (octets b).length = 2 * Ed25519.octets := by
  simp [octets, Ed25519.octets]

/-! ## Cofactored verification -/

/-- The specification's curve equation is `OnE` on the point's image. -/
theorem onCurve_iff (P : Ed25519.Point) : Ed25519.curve.onCurve P = true ↔ OnE dE (toPt P) := by
  unfold EdwardsCurve.onCurve OnE toPt
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg Ecc25519.toZ h
    simp only [toZ_add, toZ_mul, toZ_one, aF_eq, dF_eq] at this
    linear_combination this
  · intro h
    apply (show ∀ a b : Ed25519.curve.F, Ecc25519.toZ a = Ecc25519.toZ b → a = b from
      fun a b e => Ladder.zOf_injective (p := p) e)
    simp only [toZ_add, toZ_mul, toZ_one, aF_eq, dF_eq]
    linear_combination h

theorem onE_cadd {P Q : Ed25519.Point} (hP : OnE dE (toPt P)) (hQ : OnE dE (toPt Q)) :
    OnE dE (toPt (Ed25519.curve.add P Q)) := by rw [toPt_add]; exact onE_add' hP hQ

theorem onE_cneg {P : Ed25519.Point} (hP : OnE dE (toPt P)) :
    OnE dE (toPt (Ed25519.curve.neg P)) := by rw [toPt_neg]; exact onE_neg hP

theorem onE_csmul {P : Ed25519.Point} (hP : OnE dE (toPt P)) (k : Nat) :
    OnE dE (toPt (Ed25519.curve.smul k P)) := by rw [smul_spec _ hP]; exact onE_smul hP k

/-- With `[8L]A` the identity, `[8]([k mod L](−A) + [S]B − R)` is the identity exactly when
`[8][S]B = [8](R + [k]A)`. -/
theorem cofactor_point (A R : Ed25519.Point) (hA : OnE dE (toPt A)) (hR : OnE dE (toPt R))
    (h8L : Ed25519.curve.smul (8 * Ed25519.L) A = Ed25519.curve.identity) (k S : Nat) :
    Ed25519.curve.isSmallOrder (Ed25519.curve.add
        (Ed25519.curve.add (Ed25519.curve.smul (k % Ed25519.L) (Ed25519.curve.neg A))
          (Ed25519.curve.smul S Ed25519.curve.g)) (Ed25519.curve.neg R)) = true ↔
      (Ed25519.curve.smul 8 (Ed25519.curve.smul S Ed25519.curve.g) ==
        Ed25519.curve.smul 8 (Ed25519.curve.add R (Ed25519.curve.smul k A))) = true := by
  have h8 : Ed25519.curve.h = 8 := rfl
  rw [EdwardsCurve.isSmallOrder, h8, decide_eq_true_iff, beq_iff_eq]
  let a : CPt := ⟨toPt A, hA⟩
  let r : CPt := ⟨toPt R, hR⟩
  let gc : CPt := ⟨toPt Ed25519.curve.g, onE_g⟩
  have hnA := onE_cneg hA
  have hX := onE_cadd (onE_cadd (onE_csmul hnA (k % Ed25519.L)) (onE_csmul onE_g S)) (onE_cneg hR)
  have eX : toPt (Ed25519.curve.add
      (Ed25519.curve.add (Ed25519.curve.smul (k % Ed25519.L) (Ed25519.curve.neg A))
        (Ed25519.curve.smul S Ed25519.curve.g)) (Ed25519.curve.neg R)) =
      ((k % Ed25519.L) • -a + S • gc + -r : CPt).1 := by
    rw [toPt_add, toPt_add, toPt_neg, smul_spec _ hnA, smul_spec _ onE_g, toPt_neg]
    simp only [CPt.add_val, CPt.nsmul_val, CPt.neg_val]
    rfl
  have eL : toPt (Ed25519.curve.smul 8 (Ed25519.curve.smul S Ed25519.curve.g)) =
      ((8 : Nat) • (S • gc) : CPt).1 := by
    rw [smul_spec _ (onE_csmul onE_g S), smul_spec _ onE_g]
    simp only [CPt.nsmul_val]
    rfl
  have hY := onE_cadd hR (onE_csmul hA k)
  have eR : toPt (Ed25519.curve.smul 8 (Ed25519.curve.add R (Ed25519.curve.smul k A))) =
      ((8 : Nat) • (r + k • a) : CPt).1 := by
    rw [smul_spec _ hY, toPt_add, smul_spec _ hA]
    simp only [CPt.add_val, CPt.nsmul_val]
    rfl
  have e8L : ((8 * Ed25519.L : Nat) • a : CPt) = 0 := by
    apply Subtype.ext
    rw [CPt.nsmul_val, CPt.zero_val, ← smul_spec _ hA, h8L, toPt_identity]; rfl
  have hk : (8 : Nat) • ((k : Nat) • a) = (8 : Nat) • ((k % Ed25519.L) • a) := by
    rw [smul_smul, smul_smul]
    conv_lhs => rw [← Nat.mod_add_div k Ed25519.L]
    rw [mul_add, add_smul, show 8 * (Ed25519.L * (k / Ed25519.L)) = (k / Ed25519.L) * (8 * Ed25519.L) by ring,
      ← smul_smul (k / Ed25519.L) (8 * Ed25519.L) a, e8L, smul_zero, add_zero]
  have alg : ((8 : Nat) • ((k % Ed25519.L) • -a + S • gc + -r) : CPt) =
      (8 : Nat) • (S • gc) - (8 : Nat) • (r + k • a) := by
    rw [_root_.smul_add (8 : Nat) r, hk]
    simp only [_root_.smul_add, smul_neg]
    abel
  constructor
  · intro h
    have h1 : toPt (Ed25519.curve.smul 8 _) = toPt Ed25519.curve.identity := congrArg toPt h
    rw [smul_spec _ hX, eX, ← CPt.nsmul_val, toPt_identity] at h1
    have h2 : ((8 : Nat) • ((k % Ed25519.L) • -a + S • gc + -r) : CPt) = 0 := Subtype.ext h1
    rw [alg, sub_eq_zero] at h2
    apply toPt_injective
    rw [eL, eR, h2]
  · intro h
    apply toPt_injective
    have h1 := congrArg toPt h
    rw [eL, eR] at h1
    have h2 : ((8 : Nat) • (S • gc) : CPt) = (8 : Nat) • (r + k • a) := Subtype.ext h1
    rw [smul_spec _ hX, eX, ← CPt.nsmul_val, toPt_identity, alg, h2, sub_self]
    rfl

/-- `[8L]P` is the identity for every point on the curve, because the group has `8 L` points. -/
theorem curve_smul_8L (P : Ed25519.Point) (h : Ed25519.curve.onCurve P = true) :
    Ed25519.curve.smul (8 * Ed25519.L) P = Ed25519.curve.identity := by
  have hP := (onCurve_iff P).mp h
  apply toPt_injective
  rw [smul_spec P hP, smul_8L hP, toPt_identity]
  rfl

/-- `verify` is RFC 8032's cofactored verification. The code multiplies by `k mod L` where the
specification multiplies by `k`, and `[8L]P = O` (`curve_smul_8L`) equates the two. -/
theorem verify_spec (pub : Array Std.U8 32#usize) (message : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : message.length + 64 < 2 ^ 64) :
    ed25519.verify pub message sig ⦃ r =>
      (r = .Ok () ↔ Ed25519.verify sha512L (octets pub) (sOctets message) (octets sig) = true) ⦄ := by
  unfold ed25519.verify
  step with split_spec sig as ⟨r1, hS1, hS2⟩
  unfold Ed25519.verify
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [octets_length64]; simp))]
  simp only
  by_cases hSL : Ed25519.leInteger ((octets sig).drop 32) < Ed25519.L
  · obtain ⟨rb, sc, rfl, hrb, hsc⟩ := hS1 hSL
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Ed25519.octets, ← hrb]
    step with decompress_strict_spec pub as ⟨oA, hAn, hAs⟩
    generalize hDA : Ed25519.decodePoint? (octets pub) = DA at hAn hAs
    cases DA with
    | none =>
      rw [hAn rfl]
      generalize Ed25519.decodePoint? (octets rb) = DR
      cases DR <;>
      simp [core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | some A =>
    obtain ⟨q, rfl, hq⟩ := hAs A rfl
    simp only [core.option.Option.ok_or, bind_ok]
    step with decompress_strict_spec rb as ⟨oR, hRn, hRs⟩
    generalize hDR : Ed25519.decodePoint? (octets rb) = DR at hRn hRs
    cases DR with
    | none =>
      rw [hRn rfl]
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | some R =>
    obtain ⟨q2, rfl, hq2⟩ := hRs R rfl
    simp only [bind_ok, lift]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hSL))]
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
    step with sub_curve_spec hX hq2 as ⟨Y, hY⟩
    step with is_small_order_curve_spec hY as ⟨c, hc⟩
    step with ch_to_bool_spec hc as ⟨b, hb⟩
    rw [ha, Nat.mod_eq_of_lt hSL, hk, sOctets_to_slice, sOctets_to_slice,
      cofactor_point A R hq.1 hq2.1 (curve_smul_8L A ((onCurve_iff A).mpr hq.1))] at hb
    split
    · rename_i hbt
      rw [WP.spec_ok]
      exact ⟨fun _ => hb.mp hbt, fun _ => rfl⟩
    · rename_i hbf
      rw [WP.spec_ok]
      exact ⟨nofun, fun h => absurd (hb.mpr h) hbf⟩
  · rw [hS2 hSL]
    generalize Ed25519.decodePoint? (List.take Ed25519.octets (octets sig)) = DR
    generalize Ed25519.decodePoint? (octets pub) = DA
    cases DR <;> cases DA <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok,
      Ed25519.octets, hSL]

end ed25519
