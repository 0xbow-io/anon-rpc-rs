/-
`VerifyingKey::verify` and `VerifyingKey::verify_prehash` (`src/verify.rs`) against FIPS 204
Algorithm 3 ML-DSA.Verify and Algorithm 5 HashML-DSA.Verify, for every input.
-/
import MlDsaVerify.Proofs.VerifySpec

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- What a result of the crate says about Algorithm 8 under `Bounds.profile`. The crate tests
`‖z‖∞` before it samples, so where `z` is out of range it refuses even if the specification's
sampling, which comes first, reaches its limit. -/
def Outcome (r : core.result.Result Unit error.Refusal) (s : MlDsa.Spec.Sampled Bool) : Prop :=
  match r with
  | .Ok _ => s = pure true
  | .Err .SamplingBound => s = throw .reached
  | .Err .ZTooLarge => s = pure false ∨ s = throw .reached
  | .Err .ContextTooLong => False
  | .Err _ => s = pure false

theorem slice_take {α : Type} (l : List α) (n : Nat) : l.slice 0 n = l.take n := by
  simp [List.slice]

theorem residual_bound (x : sample.SamplingBound) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      error.Refusal.Insts.CoreConvertFromSamplingBound (.Err x) = ok (.Err .SamplingBound) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    error.Refusal.Insts.CoreConvertFromSamplingBound.from]

theorem residual_same (x : error.Refusal) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame error.Refusal) (.Err x) = ok (.Err x) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem zero_rows (r : Nat) (hr : r < 8) (n : Nat) (hn : n < 256) :
    (((Array.repeat 8#usize (Array.repeat 256#usize 0#i32)).val[r]!).val[n]!).val = 0 := by
  rw [Array.repeat_val, List.getElem!_replicate _ (show r < (8#usize : Std.Usize).val from hr),
    Array.repeat_val, List.getElem!_replicate _ (show n < (256#usize : Std.Usize).val from hn)]
  rfl

theorem yArr_bytes (y : Slice Std.U8) : ((bytesOf y.val).map UInt8.toNat).toArray = yArr y := by
  simp [yArr, bytesOf]

theorem bytes_drop (l : List Std.U8) (n : Nat) : bytesOf (l.drop n) = (bytesOf l).drop n := by
  simp [bytesOf, List.map_drop]

theorem bytes_take (l : List Std.U8) (n : Nat) : bytesOf (l.take n) = (bytesOf l).take n := by
  simp [bytesOf, List.map_take]

theorem slice_take_of_le (L : Bytes) (n a b : Nat) (h : b ≤ n) :
    slice (L.take n) a b = slice L a b := by
  simp only [slice, List.drop_take, List.take_take]
  congr 1; omega

theorem verify_mu_spec (P : ParamSet) (pk : Bytes) (key : verify.VerifyingKey) (hK : KeyOf P pk key)
    (mu : Array Std.U8 64#usize) (signature : Slice Std.U8) :
    verify.VerifyingKey.verify_mu key mu signature ⦃ r =>
      Outcome r (muVerify Bounds.profile P pk (bytesOf mu.val) (bytesOf signature.val)) ⦄ := by
  have hg : Good (prm key.set) P := by rw [← hK.set]; exact good key.set
  generalize hp : prm key.set = p at hg
  have hQ : Q = 8380417 := rfl
  obtain ⟨hk, hl, hτ, hct, hgl, hg1, hγ, hω, hβ⟩ := hg.m
  have hk8 := hg.k8
  have hl7 := hg.l7
  have hct64 := hg.ct64
  have hom := hg.om
  have hg19 : p.gamma1_log2.val ≤ 19 := by omega
  have hsl := hg.sig
  unfold verify.VerifyingKey.verify_mu
  rw [params_eq, hp, bind_ok]
  step with signature_bytes_spec p hg19 hl7 hk8 hct64 hom as ⟨i1, hi1⟩
  have hln : (Slice.len signature).val = signature.val.length := by simp [Slice.len]
  split
  · rename_i hne
    simp only [bne_iff_ne, ne_eq] at hne
    rw [WP.spec_ok]
    show muVerify _ _ _ _ _ = pure false
    have : (bytesOf signature.val).length ≠ P.sigLen := fun h => hne (UScalar.eq_of_val_eq (by
      rw [hln, hi1, ← hsl, ← h, bytesOf_length]))
    simp only [muVerify, this, ne_eq, not_false_eq_true, or_true, ite_true]
  · rename_i heq
    simp only [bne_iff_ne, ne_eq, not_not] at heq
    have hlen : signature.val.length = P.sigLen := by
      have := congrArg UScalar.val heq
      rw [hln, hi1, ← hsl] at this; exact this
    have hmul : p.l.val * (32 * (p.gamma1_log2.val + 1)) ≤ 7 * 640 := by
      apply Nat.mul_le_mul hl7; omega
    step as ⟨ct, rest, hct1, hrest⟩
    step with z_poly_bytes_spec p hg19 as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rename_i hctv hrestv
    have hrl : rest.val.length = signature.val.length - p.c_tilde_bytes.val := hrest
    have hi3' : i3.val = p.l.val * (32 * (p.gamma1_log2.val + 1)) := by rw [hi3, hi2]
    step as ⟨zb, hint, hzb, hhl, hzv, hhv⟩
    have hzl : zb.val.length = p.l.val * (32 * (p.gamma1_log2.val + 1)) := by
      rw [← hi3']; exact hzb
    have hhl' : hint.val.length = p.omega.val + p.k.val := by
      have : hint.val.length = rest.val.length - i3.val := hhl
      omega
    -- The decoded signature.
    set σ := bytesOf signature.val with hσdef
    obtain ⟨z, hzdef⟩ : ∃ z : IntPolyVec, z = (sigDecode P σ).2.1 := ⟨_, rfl⟩
    have hzget : ∀ i < p.l.val, BitUnpack (slice (bytesOf zb.val)
        (i * (32 * (p.gamma1_log2.val + 1))) ((i + 1) * (32 * (p.gamma1_log2.val + 1))))
        (P.γ₁ - 1) P.γ₁ = z[i]! := by
      intro i hi
      have hm : (i + 1) * (32 * (p.gamma1_log2.val + 1)) ≤ i3.val := by
        rw [hi3']; exact Nat.mul_le_mul_right _ hi
      have hi' : i < P.ℓ := by omega
      rw [hzdef]
      simp only [sigDecode, hg.xb]
      rw [getElem!_pos _ i (by simp [hi']), hzv, bytes_take, slice_take_of_le _ _ _ _ hm, hrestv,
        bytes_drop, slice_drop, hct]
      simp [hσdef]
    have hsd : sigDecode P σ = (bytesOf ct.val, z, HintBitUnpack P (bytesOf hint.val)) := by
      refine Prod.ext ?_ (Prod.ext hzdef.symm ?_)
      · show slice σ 0 (P.lam / 4) = _
        rw [hctv, bytes_take, hct]; simp [slice, hσdef]
      · show HintBitUnpack P (slice σ (P.lam / 4 + P.ℓ * (32 * (1 + bitlen (P.γ₁ - 1)))) _) = _
        congr 1
        rw [hhv, hrestv, bytes_drop, bytes_drop, hg.xb, ← hct, ← hl, ← hi3', List.drop_drop, slice]
        apply List.take_of_length_le
        rw [List.length_drop, bytesOf_length, ← hω, ← hk]
        omega
    have hhb := hintBitUnpack_spec P (bytesOf hint.val)
    rw [yArr_bytes, ← hω, ← hk] at hhb
    rw [muVerify_eq _ P pk _ σ _ _ z hK.len (by rw [bytesOf_length, hlen]) hsd, hhb]
    step with hint_is_valid_spec p hint hom hk8 hhl' as ⟨b, hb⟩
    split
    · rename_i hbt
      have hv : hintValid (yArr hint) p.omega.val p.k.val := by
        rw [hb] at hbt; simpa using hbt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
      dsimp only
      have hn : z.norm < P.γ₁ - P.β ↔ ∀ i < p.l.val, ∀ j < 256,
          (((z[i]!) : IntPoly)[j]!).natAbs < P.γ₁ - P.β := by
        have h17 : (2 : Nat) ^ 17 ≤ P.γ₁ := by
          rw [hg1]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hbB := hg.betaB
        rw [hl, vec_norm_lt z _ (by omega)]
        have : z.size = P.ℓ := by simp [hzdef, sigDecode]
        rw [this]
      step with decode_z_ntt_spec p P hg zb _ (fun i => z[i]!) hzl hzget as ⟨rz, z_hat, hz⟩
      cases rz with
      | Err e =>
        obtain ⟨rfl, i, hi, j, hj, hbad⟩ := hz
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_same, WP.spec_ok]
        have hnot : ¬ z.norm < P.γ₁ - P.β := fun h => hbad (hn.mp h i hi j hj)
        rcases expandA_or P (slice pk 0 32) with ⟨A, hA⟩ | hA
        · rcases ball_or P ct.val (by rw [← hτ]; exact hg.tau64) with ⟨V, hV, _⟩ | hV
          · left; rw [hA, hV]
            simp only [pure_bind, hnot, decide_false, Bool.false_and]
            rfl
          · right; rw [hA, hV]; rfl
        · right; rw [hA]; rfl
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hzn : z.norm < P.γ₁ - P.β := hn.mpr fun i hi => (hz i hi).1
        step with sample_in_ball_correct P ct p.tau hτ.symm hg.tau0 hg.tau64 _ as ⟨rb, cb, hball⟩
        cases rb with
        | Err e =>
          simp only [bind_ok, residual_bound, WP.spec_ok]
          have hV := except_ext (y := throw SamplingBound.reached) hball
          rw [hV]
          rcases expandA_or P (slice pk 0 32) with ⟨A, hA⟩ | hA <;> rw [hA] <;> rfl
        | Ok u =>
          simp only [bind_ok]
          obtain ⟨V, hV, hcb⟩ := hball
          have hV' := except_ext (y := pure V) hV
          have hVb : ∀ x < 256, (-2 : Int) < V[x]! ∧ V[x]! < (2 : Int) := by
            rcases ball_or P ct.val (by rw [← hτ]; exact hg.tau64) with ⟨V2, hV2, hb2⟩ | hV2
            · rw [hV'] at hV2
              have : V = V2 := by simpa using congrArg ExceptT.run hV2
              rw [this]; exact hb2
            · rw [hV'] at hV2
              exact absurd (congrArg ExceptT.run hV2) (by simp [throw, throwThe, MonadExceptOf.throw])
          step with ntt_spec cb 2 (by rw [hQ]; norm_num)
            (fun i hi => by rw [hcb i hi]; exact hVb i hi) as ⟨ch, hch⟩
          have hpc : polyOf cb = V.toPoly := by
            apply Vector.ext
            intro x hx
            rw [← getElem!_pos, ← getElem!_pos, polyOf_get _ _ hx, hcb x hx]
            simp [IntPoly.toPoly, hx]
          rw [hpc] at hch
          step with accumulate_az_spec p P hg key.rho z_hat
            (Array.repeat 8#usize (Array.repeat 256#usize 0#i32)) (NTTVec z.toPolyVec)
            (fun s hs n hn => by
              have hzs : z.size = P.ℓ := by simp [hzdef, sigDecode]
              rw [(hz s (by omega)).2 n hn]
              dsimp only
              rw [getElem!_pos (NTTVec z.toPolyVec) s (by
                simp [NTTVec, IntPolyVec.toPolyVec, hzs, hs]), getElem!_pos z s (by omega)]
              simp [NTTVec, IntPolyVec.toPolyVec])
            (fun r hr n hn => zero_rows r (by omega) n hn) as ⟨ra, w1, haz⟩
          rw [hK.rho] at haz
          cases ra with
          | Err e =>
            simp only [bind_ok, residual_bound, WP.spec_ok]
            rw [show ExpandAWith Bounds.profile P (slice pk 0 32) = throw .reached from haz]
            rfl
          | Ok u =>
            obtain ⟨A, hA, hW⟩ := haz
            simp only [bind_ok]
            rw [hA, hV']
            simp only [pure_bind]
            rw [w1Encode_rows P pk _ A _ _ (by rw [← hk]; exact (hintVal_get _ _ _ hv.1).1)]
            step with h_new as ⟨h0, hh0⟩
            step as ⟨s, hs⟩
            step with h_update h0 _ hh0 s as ⟨h1, hh1⟩
            step with verify_mu_loop_spec p P hg key.t1_hat hint ch w1 h1 _ (NTT V.toPoly)
              (fun i => NTT (t1Row P pk i)) (fun i => (MatrixVectorNTT P.k P.ℓ A
                (NTTVec z.toPolyVec))[i]!) hh1 hhl' hv hch hK.t1 hW as ⟨h2, hh2⟩
            step with h_finalize h2 _ hh2 as ⟨q, hq⟩
            simp only [List.nil_append] at hq
            have es : bytesOf s.val = bytesOf mu.val := by rw [hs, Array.val_to_slice]
            rw [es] at hq
            generalize bytesOf mu.val ++ catTo _ _ = input at hq ⊢
            step as ⟨s2, back, hs2, hs2l, hback⟩
            have hs2l' : s2.val.length = p.c_tilde_bytes.val := hs2l
            step with h_squeeze q input hq s2 as ⟨q', s3, hs3l, hs3⟩
            have h64 : (Array.repeat 64#usize 0#u8).val.length = 64 :=
              (Array.repeat 64#usize 0#u8).property
            have hbkl : (back s3).val.length = 64 := (back s3).property
            step as ⟨s4, hs4, hs4l⟩
            have e4 : s4.val = s3.val := by
              rw [hs4, Array.val_to_slice, hback, slice_take, ← hs2l', ← hs3l]
              exact take_setSlice _ _ (by rw [h64, hs3l, hs2l']; exact hct64)
            step with core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s4 ct
              (fun x y => by simp [WP.spec_ok]) as ⟨b1, hb1⟩
            have hH : H input (P.lam / 4) = bytesOf s4.val := by rw [e4, hs3, hs2l', hct]
            rw [hH]
            split
            · rename_i ht
              have e : s4 = ct := hb1.mp ht
              rw [WP.spec_ok, e]
              show (ExceptT.pure _ : MlDsa.Spec.Sampled Bool) = ExceptT.pure true
              rw [decide_eq_true hzn, beq_self_eq_true]; rfl
            · rename_i hf
              have e : ¬ s4 = ct := fun h => hf (hb1.mpr h)
              have hne : (bytesOf ct.val == bytesOf s4.val) = false := by
                rw [beq_eq_false_iff_ne]
                exact fun h => e ((Slice.eq_iff s4 ct).mpr (bytesOf_inj _ _ h).symm)
              rw [WP.spec_ok, hne, Bool.and_false]
              rfl
    · rename_i hbf
      have hv : ¬ hintValid (yArr hint) p.omega.val p.k.val := by
        rw [hb] at hbf; simpa using hbf
      rw [ite_eq_right_of_eq_false _ _ (eq_false hv), WP.spec_ok]
      rfl

/-! ## `μ` and the formatted message -/

theorem squeeze_mu_spec (h : keccak_kmac.fips202.Shake256) (B : Bytes) (hh : HAbs h B) :
    verify.squeeze_mu h ⦃ mu => bytesOf mu.val = H B 64 ⦄ := by
  unfold verify.squeeze_mu
  step with h_finalize h B hh as ⟨q, hq⟩
  step as ⟨s, back, hs, hback⟩
  have hsl : s.val.length = 64 := by rw [hs]; rfl
  step with h_squeeze q B hq s as ⟨q', s2, hs2l, hs2⟩
  rw [hback, Array.from_slice_val _ _ (by rw [hs2l, hsl]; rfl), hs2, hsl]

theorem mu_absorber_spec (key : verify.VerifyingKey) :
    verify.VerifyingKey.mu_absorber key ⦃ h => HAbs h (bytesOf key.tr.val) ⦄ := by
  unfold verify.VerifyingKey.mu_absorber
  step with h_new as ⟨h, hh⟩
  step as ⟨s, hs⟩
  apply WP.spec_mono (h_update h [] hh s)
  intro h' hh'
  rwa [List.nil_append, hs, Array.val_to_slice] at hh'

theorem context_len_spec (ctx : Slice Std.U8) :
    verify.context_len ctx ⦃ r => if ctx.val.length > 255 then r = .Err .ContextTooLong
      else ∃ n : Std.U8, r = .Ok n ∧ n.val = ctx.val.length ⦄ := by
  have hln : (Slice.len ctx).val = ctx.val.length := by simp [Slice.len]
  unfold verify.context_len
  simp only [params.CONTEXT_MAX_BYTES]
  split
  · rename_i h
    have h' : 255 < (Slice.len ctx).val := h
    rw [WP.spec_ok, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · rename_i h
    have h' : ¬ 255 < (Slice.len ctx).val := h
    have hm : (Slice.len ctx).val ≤ UScalar.max .U8 := by
      have : UScalar.max .U8 = 255 := by scalar_tac
      omega
    simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
      hm, ite_true, bind_ok, core.result.Result.map_err, WP.spec_ok]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      show (Slice.len ctx).val < 2 ^ 8; omega), hln]

/-- The two bytes before the context: the domain separator and the context's length. -/
theorem prefix_bytes (x : Nat) (b n : Std.U8) (hb : b.val = x) (hx : x < 256) (L : Nat)
    (hn : n.val = L) :
    bytesOf (Array.to_slice (Array.make 2#usize [b, n])).val =
      IntegerToBytes x 1 ++ IntegerToBytes L 1 := by
  have hL : L < 256 := by rw [← hn]; have := n.hBounds; simpa using this
  rw [Array.val_to_slice, integerToBytes_one, integerToBytes_one, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hL, ← hb, ← hn]
  rfl

/-- `VerifyingKey::verify` is FIPS 204 Algorithm 3 ML-DSA.Verify under `Bounds.profile`, for every
key, message, context and signature. -/
theorem verify_outcome (P : ParamSet) (pk : Bytes) (key : verify.VerifyingKey)
    (hK : KeyOf P pk key) (message context signature : Slice Std.U8) :
    verify.VerifyingKey.verify key message context signature ⦃ r =>
      if context.val.length > 255 then r = .Err .ContextTooLong
      else Outcome r (VerifyWith Bounds.profile P pk (bytesOf message.val) (bytesOf signature.val)
        (bytesOf context.val)) ⦄ := by
  unfold verify.VerifyingKey.verify
  step with context_len_spec context as ⟨r, hr⟩
  by_cases hc : context.val.length > 255
  · simp only [hc, ite_true] at hr ⊢
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_same, WP.spec_ok]
  · simp only [hc, ite_false] at hr ⊢
    obtain ⟨n, rfl, hn⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with mu_absorber_spec key as ⟨h, hh⟩
    step as ⟨s, hs⟩
    step with h_update h _ hh s as ⟨h1, hh1⟩
    step with h_update h1 _ hh1 context as ⟨h2, hh2⟩
    step with h_update h2 _ hh2 message as ⟨h3, hh3⟩
    step with squeeze_mu_spec h3 _ hh3 as ⟨mu, hmu⟩
    apply WP.spec_mono (verify_mu_spec P pk key hK mu signature)
    intro r hr
    have hcb : ¬ (bytesOf context.val).length > 255 := by rw [bytesOf_length]; exact hc
    rw [VerifyWith, ite_eq_right_of_eq_false _ _ (eq_false hcb), verify_internal_mu]
    rw [hmu, hs, prefix_bytes 0 0#u8 n rfl (by decide) _ hn, hK.tr] at hr
    simpa only [formatPure, bytesOf_length, List.append_assoc] using hr

/-- `VerifyingKey::verify_prehash` is FIPS 204 Algorithm 5 HashML-DSA.Verify under
`Bounds.profile`, for every key, pre-hash function, message, context and signature. -/
theorem verify_prehash_outcome (P : ParamSet) (pk : Bytes) (key : verify.VerifyingKey)
    (hK : KeyOf P pk key) (ph : prehash.PreHash) (message context signature : Slice Std.U8) :
    verify.VerifyingKey.verify_prehash key ph message context signature ⦃ r =>
      if context.val.length > 255 then r = .Err .ContextTooLong
      else Outcome r (HashVerifyWith Bounds.profile P pk (bytesOf message.val)
        (bytesOf signature.val) (bytesOf context.val) (phSpec ph)) ⦄ := by
  unfold verify.VerifyingKey.verify_prehash
  step with context_len_spec context as ⟨r, hr⟩
  by_cases hc : context.val.length > 255
  · simp only [hc, ite_true] at hr ⊢
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_same, WP.spec_ok]
  · simp only [hc, ite_false] at hr ⊢
    obtain ⟨n, rfl, hn⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with prehash_digest_spec ph message as ⟨dg, len, hlen, hl64, hdg⟩
    step with mu_absorber_spec key as ⟨h, hh⟩
    step as ⟨s, hs⟩
    step with h_update h _ hh s as ⟨h1, hh1⟩
    step with h_update h1 _ hh1 context as ⟨h2, hh2⟩
    obtain ⟨oid, hoid, hoidb⟩ := prehash_oid_spec ph
    rw [hoid, bind_ok]
    step as ⟨s1, hs1⟩
    step with h_update h2 _ hh2 s1 as ⟨h3, hh3⟩
    rw [hlen, bind_ok]
    have hdl : dg.val.length = 64 := dg.property
    step as ⟨s2, hs2, hs2l⟩
    step with h_update h3 _ hh3 s2 as ⟨h4, hh4⟩
    step with squeeze_mu_spec h4 _ hh4 as ⟨mu, hmu⟩
    apply WP.spec_mono (verify_mu_spec P pk key hK mu signature)
    intro r hr
    have hcb : ¬ (bytesOf context.val).length > 255 := by rw [bytesOf_length]; exact hc
    rw [HashVerifyWith, ite_eq_right_of_eq_false _ _ (eq_false hcb), verify_internal_mu]
    rw [hmu, hs, prefix_bytes 1 1#u8 n rfl (by decide) _ hn, hK.tr, hs1, Array.val_to_slice, hoidb,
      hs2, Array.val_to_slice, slice_take, hdg] at hr
    simpa only [formatPreHash, bytesOf_length, List.append_assoc] using hr

end MlDsaVerify
