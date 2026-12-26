import TlsClientFloor.Proofs.Ecdh
import MlKemCrate.Proofs.MlKemApi

/-!
# Ephemeral ML-KEM

Key generation and decapsulation are FIPS 203's `ML-KEM.KeyGen_internal` and `ML-KEM.Decaps` on the
64-octet seed drawn, by ml-kem's theorems. Those theorems need `Fills`: the code gives
SampleNTT 280 passes and panics past them (`sample_ntt_bound`), so the law assumes that the seeds
the entropy source returns stay within the bound.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor

namespace TlsClientFloor

open TlsClient TlsClient.CodecP TlsClient.MessageP TlsClient.SessionP TlsClient.AgreeP
open XwingMlkem.Spec XwingMlkem.Spec.MlKem MlKemCrate

/-- SampleNTT fills every polynomial of both parameter sets' matrices for this seed within its
280 passes. -/
def Samples (seed : List Std.U8) : Prop :=
  Fills (G (slice (specBytes seed) 0 32 ++ [byte 3])).1 3 ∧
    Fills (G (slice (specBytes seed) 0 32 ++ [byte 4])).1 4

/-- What the proofs assume of the entropy source: it returns, it leaves the buffer's length alone,
and the 64-octet seeds it gives stay within SampleNTT's bound. -/
structure EntropyLaw {E : Type} (e : Entropy E) (x : E) : Prop where
  fill : Fill e x
  samples : ∀ s : Slice Std.U8, s.length = 64 →
    e.fill x s ⦃ r => r.1 = true → Samples r.2.val ⦄

theorem both {α : Type} {m : Result α} {p q : α → Prop} (h : m ⦃ p ⦄) (h' : m ⦃ q ⦄) :
    m ⦃ r => p r ∧ q r ⦄ := by
  obtain ⟨a, rfl, ha⟩ := TlsClient.ChecksP.ok_of_spec h
  rw [WP.spec_ok] at h' ⊢
  exact ⟨ha, h'⟩

theorem draw_seed {E : Type} {e : Entropy E} {x : E} (h : EntropyLaw e x) (s : Slice Std.U8)
    (hs : s.length = 64) :
    draw e x s ⦃ r => r.2.length = 64 ∧ match r.1 with
      | .Ok _ => Samples r.2.val
      | .Err _ => True ⦄ := by
  unfold draw
  apply WP.spec_bind (both (h.fill s) (h.samples s hs))
  rintro ⟨b, s1⟩ ⟨h1, h2⟩
  cases b
  · simp only [uncurry_apply_pair, Bool.false_eq_true, if_false, WP.spec_ok]
    exact ⟨h1.trans hs, trivial⟩
  · simp only [uncurry_apply_pair, if_true, WP.spec_ok]
    exact ⟨h1.trans hs, h2 rfl⟩

theorem extract_toList (b : ByteArray) (i j : Nat) :
    (b.extract i j).toList = slice b.toList i j := by
  rw [toList_eq, toList_eq, slice]
  simp [ByteArray.data_extract, List.take_drop]

/-- The specification's key generation on an array of 64 octets. -/
theorem keyGen_eq (P : ParamSet) (seed : Array Std.U8 64#usize) (ek dk : Bytes)
    (h : KeyGen_internal P (slice (specBytes seed.val) 0 32) (slice (specBytes seed.val) 32 64) =
      some (ek, dk)) :
    Tls.Spec.mlkemKeyGen P (bs seed.val) = some (Tls.Spec.ofList ek, Tls.Spec.ofList dk) := by
  unfold Tls.Spec.mlkemKeyGen
  have hs : (bs seed.val).size = 64 := by rw [bs_size]; simp
  rw [extract_toList, extract_toList, bs_toList]
  change _ = _ at h
  simp only [hs, ne_eq, not_true_eq_false, if_false]
  have hw : seed.val.map w8 = specBytes seed.val := rfl
  rw [hw, h]; rfl

/-- A key that generation expanded passes FIPS 203 section 7.3's hash check. -/
theorem generated_check {E : Type} {K EK CT DK : Std.Usize}
    {W : ml_kem.mlkem.Wrapper E (ml_kem.mlkem.EncapsulationKey K EK CT)}
    {self : ml_kem.mlkem.DecapsulationKey E K EK CT DK} {dk : Bytes} (hD : DkOk W self dk)
    (P : ParamSet) (hP : P.k = K.val) (hl : dk.length = 768 * K.val + 96) :
    decapsKeyCheck P dk = true := by
  obtain ⟨e, -, hE, hb, hh, -⟩ := hD
  unfold decapsKeyCheck
  simp only [ParamSet.dkLen, hP, hl, beq_self_eq_true, Bool.true_and]
  rw [← hb, ← hh, hE.2.2]
  simp

abbrev kemInst {E : Type} (e : Entropy E) := (floor e).KemSecretInst

/-- `Decaps` on a generated key and a ciphertext of the set's length is `Decaps_internal`. -/
theorem decaps_eq (P : ParamSet) (dk : Bytes) (ct : List Std.U8) (z : Bytes)
    (hk : decapsKeyCheck P dk = true) (hc : ct.length = P.ctLen)
    (h : Decaps_internal P dk (specBytes ct) = some z) :
    Decaps P (Tls.Spec.ofList dk).toList (bs ct).toList = some z := by
  have hd : (Tls.Spec.ofList dk).toList = dk := by rw [toList_eq]; simp [Tls.Spec.ofList]
  rw [hd, bs_toList]
  unfold Decaps decapsInputCheck
  have hw : ct.map w8 = specBytes ct := rfl
  rw [hw, hk]
  simp [specBytes_length, hc, h]

/-- The parts of a generated key that decapsulation needs, for either set. -/
structure Expanded (m : _root_.tls_client.group.MlKem) (seed : Array Std.U8 64#usize)
    (k : kex.KemKey) (ek : Bytes) : Prop where
  rep : ∃ dk, KeyGen_internal (specKem m) (slice (specBytes seed.val) 0 32)
      (slice (specBytes seed.val) 32 64) = some (ek, dk) ∧
    decapsKeyCheck (specKem m) dk = true ∧ match m, k with
      | .MlKem768, .MlKem768 k => DkOk W768 k dk
      | .MlKem1024, .MlKem1024 k => DkOk W1024 k dk
      | _, _ => False
  key : kex.KemKey.encapsulation_key k ⦃ s => s.length = ekLen m ∧ specBytes s.val = ek ⦄

theorem from_seed_expanded (m : _root_.tls_client.group.MlKem) (seed : Array Std.U8 64#usize)
    (h : Samples seed.val) :
    kex.KemKey.from_seed m seed ⦃ k => ∃ ek, Expanded m seed k ek ⦄ := by
  unfold kex.KemKey.from_seed
  cases m <;> simp only
  · unfold _root_.ml_kem.mlkem768.DecapsulationKey.from_seed
    step with from_seed_spec mlkem768_params (DK := 2400#usize) (by simp) W768 mlkem768_wrap seed
      MLKEM768 rfl rfl h.1 as ⟨dk, ek, dkB, h1, h2, h3, x, h4, h5⟩
    refine ⟨ek, ⟨dkB, h1, generated_check h2 MLKEM768 rfl h3, h2⟩, ?_⟩
    obtain rfl := Result.ok_injective (show (ok dk.ek : Result _) = ok x from h4)
    simp only [kex.KemKey.encapsulation_key,
      _root_.ml_kem.mlkem768.DecapsulationKey.encapsulation_key,
      _root_.ml_kem.mlkem.DecapsulationKey.encapsulation_key,
      _root_.ml_kem.mlkem768.EncapsulationKey.as_bytes,
      _root_.ml_kem.mlkem.EncapsulationKey.as_bytes, bind_tc_ok, bind_ok, uncurry_apply_pair,
        WP.spec_ok]
    exact ⟨by simp [Slice.length, ekLen], by rw [Array.val_to_slice]; exact h5⟩
  · unfold _root_.ml_kem.mlkem1024.DecapsulationKey.from_seed
    step with from_seed_spec mlkem1024_params (DK := 3168#usize) (by simp) W1024 mlkem1024_wrap seed
      MLKEM1024 rfl rfl h.2 as ⟨dk, ek, dkB, h1, h2, h3, x, h4, h5⟩
    refine ⟨ek, ⟨dkB, h1, generated_check h2 MLKEM1024 rfl h3, h2⟩, ?_⟩
    obtain rfl := Result.ok_injective (show (ok dk.ek : Result _) = ok x from h4)
    simp only [kex.KemKey.encapsulation_key,
      _root_.ml_kem.mlkem1024.DecapsulationKey.encapsulation_key,
      _root_.ml_kem.mlkem.DecapsulationKey.encapsulation_key,
      _root_.ml_kem.mlkem1024.EncapsulationKey.as_bytes,
      _root_.ml_kem.mlkem.EncapsulationKey.as_bytes, bind_tc_ok, bind_ok, uncurry_apply_pair,
        WP.spec_ok]
    exact ⟨by simp [Slice.length, ekLen], by rw [Array.val_to_slice]; exact h5⟩

/-- A generated key is FIPS 203's decapsulation key for its seed. -/
theorem expanded_rep {E : Type} (e : Entropy E) {m : _root_.tls_client.group.MlKem}
    {seed : Array Std.U8 64#usize} {k : kex.KemKey} {ek : Bytes} (h : Expanded m seed k ek) :
    KemRep (kemInst e) m (bs seed.val) k := by
  obtain ⟨⟨dk, h1, h2, h3⟩, -⟩ := h
  refine ⟨⟨_, _, keyGen_eq _ seed ek dk h1, fun ct out hct => ?_⟩⟩
  change kex.KemKey.Insts.Tls_clientProviderKemSecret.decapsulate k ct out ⦃ _ ⦄
  unfold kex.KemKey.Insts.Tls_clientProviderKemSecret.decapsulate
  have hc : ct.val.length = (specKem m).ctLen := by
    cases m <;> simpa [ctLen, specKem, ParamSet.ctLen, MLKEM768, MLKEM1024] using hct
  cases m <;> cases k <;> simp only at h3
  · obtain ⟨a, ha, hav⟩ := try_from_ok 1088#usize ct (by simpa [ctLen] using hct)
    simp only [ha, bind_tc_ok, bind_ok, uncurry_apply_pair, map_err_ok, branch_ok]
    step with mlkem768_decapsulate_spec _ dk h3 a as ⟨ss, hss⟩
    step as ⟨s, back, hs, hback⟩
    simp only [_root_.ml_kem.mlkem.SharedSecret.as_bytes, bind_tc_ok, bind_ok,
      uncurry_apply_pair]
    step as ⟨s1, hs1⟩
    step with core.slice.Slice.copy_from_slice.step_spec as ⟨s2, hs2⟩
    refine ⟨_, decaps_eq _ dk ct.val _ h2 hc (by rw [← hav]; exact hss), ?_⟩
    have hl : s2.val.length = (32#usize).val := by rw [hs2, hs1]; simp
    rw [hback, Array.from_slice_val _ _ hl, hs2, hs1, Array.val_to_slice]
    rfl
  · obtain ⟨a, ha, hav⟩ := try_from_ok 1568#usize ct (by simpa [ctLen] using hct)
    simp only [ha, bind_tc_ok, bind_ok, uncurry_apply_pair, map_err_ok, branch_ok]
    step with mlkem1024_decapsulate_spec _ dk h3 a as ⟨ss, hss⟩
    step as ⟨s, back, hs, hback⟩
    simp only [_root_.ml_kem.mlkem.SharedSecret.as_bytes, bind_tc_ok, bind_ok,
      uncurry_apply_pair]
    step as ⟨s1, hs1⟩
    step with core.slice.Slice.copy_from_slice.step_spec as ⟨s2, hs2⟩
    refine ⟨_, decaps_eq _ dk ct.val _ h2 hc (by rw [← hav]; exact hss), ?_⟩
    have hl : s2.val.length = (32#usize).val := by rw [hs2, hs1]; simp
    rw [hback, Array.from_slice_val _ _ hl, hs2, hs1, Array.val_to_slice]
    rfl

theorem kem_law {E : Type} (e : Entropy E) (p : Floor E) (hf : EntropyLaw e p.entropy) (m)
    (out : Slice Std.U8) (ho : out.length = ekLen m) :
    (floor e).kem_generate p m out ⦃ x => x.2.length = out.length ∧ match x.1 with
      | .Ok k => ∃ seed dk, KemRep (kemInst e) m seed k ∧
          Tls.Spec.mlkemKeyGen (specKem m) seed = some (bs x.2.val, dk)
      | .Err _ => True ⦄ := by
  change kex.KemKey.generate e m p.entropy out ⦃ _ ⦄
  unfold kex.KemKey.generate
  step as ⟨s, back, hs, hback⟩
  step with draw_seed hf s (by rw [Slice.length, hs]; simp) as ⟨r, s1, h1, h2⟩
  cases r with
  | Err x =>
    simp only [core.result.Result.map, bind_tc_ok, bind_ok, uncurry_apply_pair]
    step with wipe_ok
    simp only [branch_err, residual_err, bind_tc_ok, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨trivial, trivial⟩
  | Ok u =>
    have hv : (back s1).val = s1.val := by rw [hback, Array.from_slice_val _ _ (by simpa using h1)]
    simp only [core.result.Result.map,
      kex.KemKey.generate.closure.Insts.CoreOpsFunctionFnOnceTupleTupleKemKey.call_once,
      bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
    step with from_seed_expanded m (back s1) (by rw [hv]; exact h2) as ⟨k, ek, hk⟩
    step with wipe_ok
    simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
    refine WP.spec_bind hk.key ?_
    rintro t ⟨ht, htb⟩
    have : t.len = out.len := by scalar_tac
    simp only [this, bne_self_eq_false, Bool.false_eq_true, if_false]
    step with core.slice.Slice.copy_from_slice.step_spec as ⟨o, ho1⟩
    subst ho1
    obtain ⟨dk, hg, -⟩ := hk.rep
    refine ⟨by omega, _, Tls.Spec.ofList dk, expanded_rep e hk, ?_⟩
    rw [keyGen_eq _ _ ek dk hg, ← htb]
    rfl

/-- `Floor<E>` generates the specification's key shares. -/
theorem gen_law {E : Type} (e : Entropy E) (p : Floor E) (hf : EntropyLaw e p.entropy) :
    GenLaw (floor e) p where
  ecdh g out ho := by
    refine WP.spec_mono (ecdh_law e p hf.fill g out ho) ?_
    rintro ⟨r, o⟩ ⟨h1, h2⟩
    exact ⟨h1, by cases r <;> exact h2⟩
  kem m out ho := by
    refine WP.spec_mono (kem_law e p hf m out ho) ?_
    rintro ⟨r, o⟩ ⟨h1, h2⟩
    exact ⟨h1, by cases r <;> exact h2⟩
  random out := by
    change draw e p.entropy out ⦃ _ ⦄
    step with draw_spec hf.fill out as ⟨r, h1, h2⟩
    exact h1

end TlsClientFloor
