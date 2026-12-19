/-
The parameter sets' public API: ML-KEM-768 (`mlkem768`) and ML-KEM-1024 (`mlkem1024`) wrap the
generic implementation in types of their own, and each method here is the generic theorem at
that parameter set. `EncapsulationKey::from_bytes` is FIPS 203 §7.2's check and expansion,
`encapsulate_derand` is ML-KEM.Encaps_internal, `DecapsulationKey::from_seed` is
ML-KEM.KeyGen_internal, `from_bytes` is §7.3's hash check and expansion, `to_bytes` writes the key
back and `decapsulate` is ML-KEM.Decaps_internal. The theorems that expand Â assume `Fills`: the
code panics when a SampleNTT run needs more than its 280 passes.
-/
import MlKemCrate.Proofs.KeyBytes

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate

/-- The wrapper of `ML-KEM-768`'s encapsulation key. -/
abbrev W768 := mlkem768.EncapsulationKey.Insts.Ml_kemMlkemWrapperEncapsulationKey311841088

theorem mlkem768_params : Params 3#usize 1184#usize 1088#usize := Or.inl ⟨rfl, rfl, rfl⟩

/-- `SharedSecret::new` keeps the bytes it is given: the hybrids return their combiners' hashes
in it. -/
@[step]
theorem shared_secret_new_spec (bytes : Std.Array Std.U8 32#usize) :
    mlkem.SharedSecret.new bytes ⦃ s => s = bytes ⦄ := by
  unfold mlkem.SharedSecret.new
  simp

theorem mlkem768_wrap (e : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize) :
    ∃ w, W768.wrap e = ok w ∧ W768.inner w = ok e := ⟨e, rfl, rfl⟩

/-- `ML-KEM-768`'s `EncapsulationKey::from_bytes`: FIPS 203 §7.2's check, then expansion. -/
theorem mlkem768_ek_from_bytes_spec (bytes : Std.Array Std.U8 1184#usize)
    (hF : Fills (ekRho 3 (specBytes bytes.val)) 3) :
    mlkem768.EncapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok e => encapsKeyCheck MLKEM768 (specBytes bytes.val) = true ∧
          (e : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize).bytes = bytes ∧ EkOk e
      | .Err _ => encapsKeyCheck MLKEM768 (specBytes bytes.val) = false ⦄ := by
  unfold mlkem768.EncapsulationKey.from_bytes
  step with check_spec mlkem768_params bytes MLKEM768 rfl as ⟨r, hr⟩
  rcases r with ⟨⟩ | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with expand_spec 3#usize 1088#usize mlkem768_params bytes hF as ⟨e, he1, he2⟩
    exact ⟨hr.1 rfl, he1, he2⟩
  · cases h : encapsKeyCheck MLKEM768 (specBytes bytes.val)
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
    · exact absurd (hr.2 h) (by simp)

/-- `ML-KEM-768`'s `encapsulate_derand`: ML-KEM.Encaps_internal. -/
theorem mlkem768_encapsulate_derand_spec (self : mlkem768.EncapsulationKey)
    (hE : EkOk (self : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize))
    (m : Std.Array Std.U8 32#usize) :
    mlkem768.EncapsulationKey.encapsulate_derand self m ⦃ r =>
      Encaps_internal MLKEM768
        (specBytes (self : mlkem.EncapsulationKey 3#usize 1184#usize 1088#usize).bytes.val) (specBytes m.val) =
        some (specBytes r.2.val, specBytes r.1.val) ⦄ := by
  unfold mlkem768.EncapsulationKey.encapsulate_derand
  exact encapsulate_derand_spec mlkem768_params self hE m MLKEM768 rfl
    (by simp [du, MLKEM768]) (by simp [dv, MLKEM768]) rfl rfl

/-- `ML-KEM-768`'s `DecapsulationKey::from_seed`: ML-KEM.KeyGen_internal from `d ‖ z`. -/
theorem mlkem768_dk_from_seed_spec (seed : Std.Array Std.U8 64#usize)
    (hF : Fills (G (slice (specBytes seed.val) 0 32 ++ [byte 3])).1 3) :
    mlkem768.DecapsulationKey.from_seed seed ⦃ dk =>
      ∃ ek dkB, KeyGen_internal MLKEM768 (slice (specBytes seed.val) 0 32)
          (slice (specBytes seed.val) 32 64) = some (ek, dkB) ∧
        DkOk W768 dk dkB ∧ ∃ e, W768.inner dk.ek = ok e ∧ specBytes e.bytes.val = ek ⦄ := by
  unfold mlkem768.DecapsulationKey.from_seed
  apply WP.spec_bind (from_seed_spec mlkem768_params (DK := 2400#usize) (by simp) W768
    mlkem768_wrap seed MLKEM768 rfl rfl hF)
  intro dk hdk
  rw [WP.spec_ok]
  obtain ⟨ek, dkB, h1, h2, -, h3⟩ := hdk
  exact ⟨ek, dkB, h1, h2, h3⟩

/-- `ML-KEM-768`'s `DecapsulationKey::from_bytes`: FIPS 203 §7.3's hash check, then expansion. -/
theorem mlkem768_dk_from_bytes_spec (bytes : Std.Array Std.U8 2400#usize)
    (hF : Fills (ekRho 3 (slice (specBytes bytes.val) (384 * 3) (768 * 3 + 32))) 3) :
    mlkem768.DecapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok dk => decapsKeyCheck MLKEM768 (specBytes bytes.val) = true ∧
          DkOk W768 dk (specBytes bytes.val)
      | .Err _ => decapsKeyCheck MLKEM768 (specBytes bytes.val) = false ⦄ := by
  unfold mlkem768.DecapsulationKey.from_bytes
  step with from_bytes_spec mlkem768_params (by simp) W768 mlkem768_wrap
    bytes MLKEM768 rfl hF as ⟨r, hr⟩
  rcases r with dk | err
  · simp only [core.result.Result.map_Ok, mlkem768.DecapsulationKey.constructor, bind_ok,
      WP.spec_ok,
      P.Insts.CoreOpsFunctionFnOnceTupleDecapsulationKeyEncapsulationKey3118410882400DecapsulationKey,
      P.Insts.CoreOpsFunctionFnOnceTupleDecapsulationKeyEncapsulationKey3118410882400DecapsulationKey.call_once]
    simp only [bind_tc_ok, bind_ok, WP.spec_ok]
    exact hr
  · simp only [core.result.Result.map_Err, WP.spec_ok]
    exact hr.1

/-- `ML-KEM-768`'s `to_bytes`: `dk_PKE ‖ ek ‖ H(ek) ‖ z`, with ŝ reduced. -/
theorem mlkem768_to_bytes_spec (self : mlkem768.DecapsulationKey) (dk : Bytes)
    (hdk : dk.length = 768 * 3 + 96) (hD : DkOk W768 self dk) :
    mlkem768.DecapsulationKey.to_bytes self ⦃ out =>
      specBytes out.val = ByteEncode12Vec (ByteDecode12Vec 3 (slice dk 0 (384 * 3))) ++
        slice dk (384 * 3) (768 * 3 + 96) ⦄ := by
  unfold mlkem768.DecapsulationKey.to_bytes
  exact to_bytes_spec mlkem768_params (by simp) W768 self dk hdk hD

/-- `ML-KEM-768`'s `decapsulate`: ML-KEM.Decaps_internal with implicit rejection. -/
theorem mlkem768_decapsulate_spec (self : mlkem768.DecapsulationKey) (dk : Bytes)
    (hD : DkOk W768 self dk) (ct : Std.Array Std.U8 1088#usize) :
    mlkem768.DecapsulationKey.decapsulate self ct ⦃ r =>
      Decaps_internal MLKEM768 dk (specBytes ct.val) = some (specBytes r.val) ⦄ := by
  unfold mlkem768.DecapsulationKey.decapsulate
  exact decapsulate_spec mlkem768_params W768 self dk hD ct MLKEM768 rfl
    (by simp [du, MLKEM768]) (by simp [dv, MLKEM768]) rfl rfl

/-- The wrapper of `ML-KEM-1024`'s encapsulation key. -/
abbrev W1024 := mlkem1024.EncapsulationKey.Insts.Ml_kemMlkemWrapperEncapsulationKey415681568

theorem mlkem1024_params : Params 4#usize 1568#usize 1568#usize := Or.inr ⟨rfl, rfl, rfl⟩

theorem mlkem1024_wrap (e : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize) :
    ∃ w, W1024.wrap e = ok w ∧ W1024.inner w = ok e := ⟨e, rfl, rfl⟩

/-- `ML-KEM-1024`'s `EncapsulationKey::from_bytes`: FIPS 203 §7.2's check, then expansion. -/
theorem mlkem1024_ek_from_bytes_spec (bytes : Std.Array Std.U8 1568#usize)
    (hF : Fills (ekRho 4 (specBytes bytes.val)) 4) :
    mlkem1024.EncapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok e => encapsKeyCheck MLKEM1024 (specBytes bytes.val) = true ∧
          (e : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes = bytes ∧ EkOk e
      | .Err _ => encapsKeyCheck MLKEM1024 (specBytes bytes.val) = false ⦄ := by
  unfold mlkem1024.EncapsulationKey.from_bytes
  step with check_spec mlkem1024_params bytes MLKEM1024 rfl as ⟨r, hr⟩
  rcases r with ⟨⟩ | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with expand_spec 4#usize 1568#usize mlkem1024_params bytes hF as ⟨e, he1, he2⟩
    exact ⟨hr.1 rfl, he1, he2⟩
  · cases h : encapsKeyCheck MLKEM1024 (specBytes bytes.val)
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
    · exact absurd (hr.2 h) (by simp)

/-- `ML-KEM-1024`'s `encapsulate_derand`: ML-KEM.Encaps_internal. -/
theorem mlkem1024_encapsulate_derand_spec (self : mlkem1024.EncapsulationKey)
    (hE : EkOk (self : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize))
    (m : Std.Array Std.U8 32#usize) :
    mlkem1024.EncapsulationKey.encapsulate_derand self m ⦃ r =>
      Encaps_internal MLKEM1024
        (specBytes (self : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes.val) (specBytes m.val) =
        some (specBytes r.2.val, specBytes r.1.val) ⦄ := by
  unfold mlkem1024.EncapsulationKey.encapsulate_derand
  exact encapsulate_derand_spec mlkem1024_params self hE m MLKEM1024 rfl
    (by simp [du, MLKEM1024]) (by simp [dv, MLKEM1024]) rfl rfl

/-- `ML-KEM-1024`'s `DecapsulationKey::from_seed`: ML-KEM.KeyGen_internal from `d ‖ z`. -/
theorem mlkem1024_dk_from_seed_spec (seed : Std.Array Std.U8 64#usize)
    (hF : Fills (G (slice (specBytes seed.val) 0 32 ++ [byte 4])).1 4) :
    mlkem1024.DecapsulationKey.from_seed seed ⦃ dk =>
      ∃ ek dkB, KeyGen_internal MLKEM1024 (slice (specBytes seed.val) 0 32)
          (slice (specBytes seed.val) 32 64) = some (ek, dkB) ∧
        DkOk W1024 dk dkB ∧ dkB.length = 3168 ∧
        ∃ e, W1024.inner dk.ek = ok e ∧ specBytes e.bytes.val = ek ⦄ := by
  unfold mlkem1024.DecapsulationKey.from_seed
  apply WP.spec_bind (from_seed_spec mlkem1024_params (DK := 3168#usize) (by simp) W1024
    mlkem1024_wrap seed MLKEM1024 rfl rfl hF)
  intro dk hdk
  rw [WP.spec_ok]
  exact hdk

/-- `ML-KEM-1024`'s `DecapsulationKey::from_bytes`: FIPS 203 §7.3's hash check, then expansion. -/
theorem mlkem1024_dk_from_bytes_spec (bytes : Std.Array Std.U8 3168#usize)
    (hF : Fills (ekRho 4 (slice (specBytes bytes.val) (384 * 4) (768 * 4 + 32))) 4) :
    mlkem1024.DecapsulationKey.from_bytes bytes ⦃ r => match r with
      | .Ok dk => decapsKeyCheck MLKEM1024 (specBytes bytes.val) = true ∧
          DkOk W1024 dk (specBytes bytes.val)
      | .Err _ => decapsKeyCheck MLKEM1024 (specBytes bytes.val) = false ⦄ := by
  unfold mlkem1024.DecapsulationKey.from_bytes
  step with from_bytes_spec mlkem1024_params (by simp) W1024 mlkem1024_wrap
    bytes MLKEM1024 rfl hF as ⟨r, hr⟩
  rcases r with dk | err
  · simp only [core.result.Result.map_Ok, mlkem1024.DecapsulationKey.constructor, bind_ok,
      WP.spec_ok,
      P.Insts.CoreOpsFunctionFnOnceTupleDecapsulationKeyEncapsulationKey4156815683168DecapsulationKey,
      P.Insts.CoreOpsFunctionFnOnceTupleDecapsulationKeyEncapsulationKey4156815683168DecapsulationKey.call_once]
    simp only [bind_tc_ok, bind_ok, WP.spec_ok]
    exact hr
  · simp only [core.result.Result.map_Err, WP.spec_ok]
    exact hr.1

/-- `ML-KEM-1024`'s `to_bytes`: `dk_PKE ‖ ek ‖ H(ek) ‖ z`, with ŝ reduced. -/
theorem mlkem1024_to_bytes_spec (self : mlkem1024.DecapsulationKey) (dk : Bytes)
    (hdk : dk.length = 768 * 4 + 96) (hD : DkOk W1024 self dk) :
    mlkem1024.DecapsulationKey.to_bytes self ⦃ out =>
      specBytes out.val = ByteEncode12Vec (ByteDecode12Vec 4 (slice dk 0 (384 * 4))) ++
        slice dk (384 * 4) (768 * 4 + 96) ⦄ := by
  unfold mlkem1024.DecapsulationKey.to_bytes
  exact to_bytes_spec mlkem1024_params (by simp) W1024 self dk hdk hD

/-- `ML-KEM-1024`'s `decapsulate`: ML-KEM.Decaps_internal with implicit rejection. -/
theorem mlkem1024_decapsulate_spec (self : mlkem1024.DecapsulationKey)
    (dk : Bytes)
    (hD : DkOk W1024 self dk) (ct : Std.Array Std.U8 1568#usize) :
    mlkem1024.DecapsulationKey.decapsulate self ct ⦃ r =>
      Decaps_internal MLKEM1024 dk (specBytes ct.val) = some (specBytes r.val) ⦄ := by
  unfold mlkem1024.DecapsulationKey.decapsulate
  exact decapsulate_spec mlkem1024_params W1024 self dk hD ct MLKEM1024 rfl
    (by simp [du, MLKEM1024]) (by simp [dv, MLKEM1024]) rfl rfl

end MlKemCrate
