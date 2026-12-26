/-
ML-KEM.Encaps_internal and ML-KEM.Decaps_internal (FIPS 203 Algorithms 17 and 18) as
`EncapsulationKey::encapsulate_derand` and `DecapsulationKey::decapsulate` compute them, with the
expanded keys that `expand_spec` and the key theorems give.
-/
import MlKemCrate.Proofs.KPkeEncrypt
import MlKemCrate.Proofs.WordDiff

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate
open Sample

theorem specBytes_take (l : List Std.U8) (n : Nat) : specBytes (l.take n) = (specBytes l).take n := by
  simp [specBytes, List.map_take]

theorem specBytes_drop (l : List Std.U8) (n : Nat) : specBytes (l.drop n) = (specBytes l).drop n := by
  simp [specBytes, List.map_drop]

/-- ML-KEM.Encaps_internal (FIPS 203 Algorithm 17) for the parameter set `P` of rank `K`. -/
theorem encapsulate_derand_spec {K EK CT : Std.Usize} (hP : Params K EK CT)
    (self : mlkem.EncapsulationKey K EK CT) (hE : EkOk self) (m : Std.Array Std.U8 32#usize)
    (P : ParamSet) (hPk : P.k = K.val) (hPdu : P.du = du K) (hPdv : P.dv = dv K)
    (hη₁ : P.η₁ = 2) (hη₂ : P.η₂ = 2) :
    mlkem.EncapsulationKey.encapsulate_derand self m ⦃ r =>
      Encaps_internal P (specBytes self.bytes.val) (specBytes m.val) =
        some (specBytes r.2.val, specBytes r.1.val) ⦄ := by
  unfold mlkem.EncapsulationKey.encapsulate_derand
  step*
  step with encrypt_spec hP false self hE m coins _ P hPk hPdu hPdv hη₁ hη₂ as ⟨ct1, hct1⟩
  step*
  have hkc : specBytes key_and_coins.val = SHA3_512 (specBytes m.val ++ H (specBytes self.bytes.val)) := by
    rw [key_and_coins_post, s_post, s1_post, ← hE.2.2]
    simp [specBytes, Array.to_slice]
  have hG : G (specBytes m.val ++ H (specBytes self.bytes.val)) =
      (specBytes key.val, specBytes coins.val) := by
    rw [key_post, key_post1, specBytes_take, specBytes_drop, hkc]
    rfl
  simp only [Encaps_internal, hG]
  rw [← hct1]
  rfl

theorem mapM_ok_map {α β : Type} (f : α → Result β) (g : α → β) (h : ∀ x, f x = ok (g x)) :
    ∀ l : List α, l.mapM f = ok (l.map g)
  | [] => rfl
  | x :: l => by
    rw [List.mapM_cons, h x, mapM_ok_map f g h l]
    simp only [bind_tc_ok]
    rfl

theorem zip_select (f t : List Std.U8) (b : Bool) (hl : f.length = t.length) :
    (f.zip t).map (fun p => if b then p.2 else p.1) = if b then t else f := by
  cases b
  · show List.map Prod.fst _ = _; exact List.map_fst_zip (by omega)
  · show List.map Prod.snd _ = _; exact List.map_snd_zip (by omega)

/-- The byte-array selection of `ct_assign`: `other` when the choice is true. -/
@[step]
theorem u8_array_ct_assign_spec {N : Std.Usize} (f t : Std.Array Std.U8 N) (c : Std.U64) (x : Bool)
    (hc : ct_choice.IsChoice c x) :
    ml_kem.ct_choice.traits.CtSelect.ct_assign.default
      (Array.Insts.Ct_choiceTraitsCtSelect N U8.Insts.Ct_choiceTraitsCtSelect) f t c ⦃ r =>
      r = if x then t else f ⦄ := by
  have he : ∀ p : Std.U8 × Std.U8,
      U8.Insts.Ct_choiceTraitsCtSelect.ct_select p.1 p.2 c = ok (if x then p.2 else p.1) := by
    intro p
    obtain ⟨y, hy, hy2⟩ := ok_of_spec (ct_choice.u8_ct_select_spec p.1 p.2 c x hc)
    simp only [U8.Insts.Ct_choiceTraitsCtSelect.ct_select]
    rw [hy, hy2]
  have hlf : f.val.length = N.val := f.property
  have hlt : t.val.length = N.val := t.property
  simp only [ml_kem.ct_choice.traits.CtSelect.ct_assign.default,
    Array.Insts.Ct_choiceTraitsCtSelect.ct_select]
  rw [mapM_ok_map _ (fun p => if x then p.2 else p.1) (fun p => he p)]
  have hz : ((f.val.zip t.val).map (fun p => if x then p.2 else p.1)).length = N.val := by
    simp [hlf, hlt]
  simp only [bind_ok, hz, _root_.dite_true, WP.spec_ok]
  apply Std.Array.ext
  rw [Std.Array.from_val, zip_select _ _ _ (by rw [hlf, hlt])]
  cases x <;> rfl

/-- A decapsulation key whose parts are those of the FIPS 203 decapsulation key `dk` of rank `k`:
ŝ decodes from `dkPKE`, the wrapped encapsulation key is `ekPKE` expanded, `h` is its hash
field and `z` the rejection seed. -/
def DkOk {E : Type} {K EK CT DK : Std.Usize} (W : mlkem.Wrapper E (mlkem.EncapsulationKey K EK CT))
    (self : mlkem.DecapsulationKey E K EK CT DK) (dk : Bytes) : Prop :=
  ∃ e, W.inner self.ek = ok e ∧ EkOk e ∧
    specBytes e.bytes.val = slice dk (384 * K.val) (768 * K.val + 32) ∧
    specBytes e.h.val = slice dk (768 * K.val + 32) (768 * K.val + 64) ∧
    specBytes self.z.val = slice dk (768 * K.val + 64) (768 * K.val + 96) ∧
    (∀ t < K.val, polyOf (self.s_hat.val[t]!) = (ByteDecode12Vec K.val (slice dk 0 (384 * K.val)))[t]!) ∧
    (∀ t < K.val, Bounded (self.s_hat.val[t]!) 4096)

theorem specBytes_inj (a b : List Std.U8) (h : specBytes a = specBytes b) : a = b := by
  rw [← rustBytes_specBytes a, h, rustBytes_specBytes]

/-- ML-KEM.Decaps_internal (FIPS 203 Algorithm 18), implicit rejection included, for the parameter
set `P` of rank `K`. -/
theorem decapsulate_spec {E : Type} {K EK CT DK : Std.Usize}
    (hP : Params K EK CT) (W : mlkem.Wrapper E (mlkem.EncapsulationKey K EK CT))
    (self : mlkem.DecapsulationKey E K EK CT DK) (dk : Bytes) (hD : DkOk W self dk)
    (ct : Std.Array Std.U8 CT) (P : ParamSet) (hPk : P.k = K.val) (hPdu : P.du = du K)
    (hPdv : P.dv = dv K) (hη₁ : P.η₁ = 2) (hη₂ : P.η₂ = 2) :
    mlkem.DecapsulationKey.decapsulate W self ct ⦃ r =>
      Decaps_internal P dk (specBytes ct.val) = some (specBytes r.val) ⦄ := by
  obtain ⟨e, hW, hE, hb, hh, hz, hs, hsb⟩ := hD
  have hK4 := hP.k
  have hC := hP.ct
  unfold mlkem.DecapsulationKey.decapsulate
  simp only [hW]
  step with decrypt_spec W self ct P hPk hPdu hPdv hK4.2 (by rw [hC, ParamSet.ctLen, hPdu, hPk, hPdv])
    (slice dk 0 (384 * K.val)) (by rw [hPk]; exact hs) hsb as ⟨msg, hmsg⟩
  step*
  step with encrypt_spec hP true e hE msg coins _ P hPk hPdu hPdv hη₁ hη₂ as ⟨re, hre⟩
  step with word_difference_spec re ct (by rw [hC]; omega) as ⟨i, hi⟩
  step as ⟨eq, heq⟩
  step with u8_array_ct_assign_spec _ _ _ _ heq as ⟨sh, hsh⟩
  step*
  have hkc : specBytes key_and_coins.val =
      SHA3_512 (specBytes msg.val ++ slice dk (768 * K.val + 32) (768 * K.val + 64)) := by
    rw [key_and_coins_post, s_post, s1_post, ← hh]
    simp [specBytes, Array.to_slice]
  have hG : G (specBytes msg.val ++ slice dk (768 * K.val + 32) (768 * K.val + 64)) =
      (specBytes key.val, specBytes coins.val) := by
    rw [key_post, key_post1, specBytes_take, specBytes_drop, hkc]
    rfl
  have hJ : J (slice dk (768 * K.val + 64) (768 * K.val + 96) ++ specBytes ct.val) =
      specBytes (to_slice_mut_back s6).val := by
    have hl : s6.length = 32 := by
      rw [Slice.length, __post, keccakSponge_length _ (by decide)]; scalar_tac
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by scalar_tac), __post, s2_post,
      s3_post, Std.Array.val_to_slice, Std.Array.val_to_slice]
    have h32 : s5.length = 32 := by simp [Slice.length, s5_post]
    rw [h32, sponge_shake256, specBytes_rustBytes, J, ← hz]
    simp [specBytes]
  have hEnc : KPKE.Encrypt P (slice dk (384 * K.val) (768 * K.val + 32)) (specBytes msg.val)
      (specBytes coins.val) = some (specBytes re.val) := by
    rw [← hb]; exact hre.symm
  simp only [Decaps_internal, hPk]
  rw [← hmsg, hG]
  simp only [hJ, hEnc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hsh]
  by_cases hrc : re = ct
  · have hi0 : (i.val == 0) = true := by simp [hi.2 hrc]
    simp [hi0, hrc]
  · have hi0 : (i.val == 0) = false := by simp; exact fun h => hrc (hi.1 h)
    have hne : (specBytes ct.val != specBytes re.val) = true := by
      simp only [bne_iff_ne, ne_eq]
      exact fun h => hrc (Std.Array.ext _ _ (specBytes_inj _ _ h).symm)
    simp [hi0, hne]
