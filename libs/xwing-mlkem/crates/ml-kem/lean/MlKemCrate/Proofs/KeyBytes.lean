/-
The encoded decapsulation key: `DecapsulationKey::from_bytes` runs FIPS 203 §7.3's hash check
(`decapsKeyCheck`) and, on a key that passes, returns the key `decapsulate_spec` takes;
`to_bytes` writes `dk_PKE ‖ ek ‖ H(ek) ‖ z` back. §7.3 checks no coefficient of `dk_PKE`, and
`decapsulate` reads ŝ through ByteDecode₁₂, which reduces modulo q, so `to_bytes` writes ŝ
reduced: the bytes are those of the key unless `dk_PKE` held a coefficient of q or more.
-/
import MlKemCrate.Proofs.FromSeed

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate
open Sample

theorem allM_eq_u8 (f : Std.U8 × Std.U8 → Result Bool)
    (hf : ∀ x, f x = ok (decide (x.1 = x.2))) :
    ∀ (la lb : List Std.U8), la.length = lb.length →
      List.allM f (la.zip lb) = ok (decide (la = lb))
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | a :: la, b :: lb, h => by
    have ih := allM_eq_u8 f hf la lb (by simpa using h)
    simp only [List.zip_cons_cons, List.allM_cons, hf, ih]
    by_cases e : a = b <;> simp [e, pure]

/-- `!=` on byte arrays. -/
@[step]
theorem u8_array_ne_spec {N : Std.Usize} (a b : Std.Array Std.U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ e => e = true ↔ a ≠ b ⦄ := by
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq
  have hla : a.val.length = N.val := a.property
  have hlb : b.val.length = N.val := b.property
  simp only [Std.Array.length, hla, hlb, ↓reduceIte]
  rw [allM_eq_u8 _ (fun x => by simp [liftFun2, UScalar.eq_equiv]) a.val b.val (by rw [hla, hlb])]
  simp [Std.Array.eq_iff]

theorem from_bytes_loop_spec {K L : Std.Usize} (bytes : Std.Array Std.U8 L)
    (t : Std.Array mlkem.poly.Poly K) (i : Std.Usize) (hL : 384 * K.val ≤ L.val) (hi : i.val ≤ K.val)
    (hinv : ∀ j < i.val, Decoded12 t bytes j) :
    mlkem.DecapsulationKey.from_bytes_loop bytes t i ⦃ r => ∀ j < K.val, Decoded12 r bytes j ⦄ := by
  unfold mlkem.DecapsulationKey.from_bytes_loop
  apply loop.spec_decr_nat (fun (x : Std.Array mlkem.poly.Poly K × Std.Usize) => K.val - x.2.val)
    (fun x => x.2.val ≤ K.val ∧ ∀ j < x.2.val, Decoded12 x.1 bytes j)
  · rintro ⟨t, i⟩ ⟨hi, ho⟩
    simp only at hi ho ⊢
    unfold mlkem.DecapsulationKey.from_bytes_loop.body
    have hP : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
    split
    · rename_i hlt
      have hlt' : i.val < K.val := hlt
      have hle : 384 * (i.val + 1) ≤ 384 * K.val := Nat.mul_le_mul_left _ (by omega)
      step as ⟨o, ho1⟩
      have ho' : o.val = 384 * i.val := by rw [ho1, hP, Nat.mul_comm]
      step with Encode.decode12_at_spec bytes o (by omega) as ⟨p, hp1, hp2⟩
      step as ⟨t', ht'⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      have hs := decoded12_set bytes t i o hlt' ho' p hp1 hp2 j (by omega)
      rw [ht']
      by_cases e : j = i.val
      · exact hs.1 e
      · unfold Decoded12; rw [hs.2 e]; exact ho j (by omega)
    · rename_i hnot
      have : ¬ i.val < K.val := hnot
      simp only [WP.spec_ok]
      intro j hj
      exact ho j (by omega)
  · exact ⟨hi, hinv⟩

theorem specBytes_length (l : List Std.U8) : (specBytes l).length = l.length := by
  simp [specBytes]

/-- `DecapsulationKey::from_bytes` is FIPS 203 §7.3's decapsulation key check (`decapsKeyCheck`)
followed by key expansion: a key that passes gives `DkOk` of its bytes, and a key that fails
gives `InvalidDecapsulationKey`. -/
theorem from_bytes_spec {E : Type} {K EK CT DK : Std.Usize}
    (hP : Params K EK CT) (hDK : DK.val = 768 * K.val + 96)
    (W : mlkem.Wrapper E (mlkem.EncapsulationKey K EK CT))
    (hW : ∀ e, ∃ w, W.wrap e = ok w ∧ W.inner w = ok e)
    (bytes : Std.Array Std.U8 DK) (P : ParamSet) (hPk : P.k = K.val)
    (hF : Fills (ekRho K.val (slice (specBytes bytes.val) (384 * K.val) (768 * K.val + 32))) K.val) :
    mlkem.DecapsulationKey.from_bytes W bytes ⦃ r => match r with
      | .Ok dk => decapsKeyCheck P (specBytes bytes.val) = true ∧ DkOk W dk (specBytes bytes.val)
      | .Err e => decapsKeyCheck P (specBytes bytes.val) = false ∧
          e = mlkem.Error.InvalidDecapsulationKey ⦄ := by
  have hK4 := hP.k
  have hE := hP.ek
  have hl : bytes.val.length = DK.val := bytes.property
  have hP3 : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
  have hcheck : decapsKeyCheck P (specBytes bytes.val) =
      (H (slice (specBytes bytes.val) (384 * K.val) (768 * K.val + 32)) ==
        slice (specBytes bytes.val) (768 * K.val + 32) (768 * K.val + 64)) := by
    simp [decapsKeyCheck, specBytes_length, hl, hDK, ParamSet.dkLen, hPk]
  unfold mlkem.DecapsulationKey.from_bytes
  step with dk_assert_parameters_spec DK W hP hDK
  have hm : mlkem.encode.POLY_BYTES.val * K.val ≤ 384 * 4 := by
    rw [hP3]; exact Nat.mul_le_mul_left _ hK4.2
  step as ⟨ek_at, hek_at⟩
  have eat : ek_at.val = 384 * K.val := by rw [hek_at, hP3]
  step with sub_spec EK bytes ek_at (by rw [eat, hE, hDK]; omega) as ⟨ek, hek⟩
  step as ⟨i, hi⟩
  step with sub_spec 32#usize bytes i (by rw [hi, eat, hE, hDK]; simp; omega) as ⟨h, hh⟩
  step as ⟨s, hs⟩
  step with sha3_256_spec s as ⟨a, ha⟩
  step with u8_array_ne_spec a h as ⟨b, hb⟩
  have eek : specBytes ek.val = slice (specBytes bytes.val) (384 * K.val) (768 * K.val + 32) := by
    rw [hek, eat, hE]; ring_nf
  have ehh : specBytes h.val = slice (specBytes bytes.val) (768 * K.val + 32) (768 * K.val + 64) := by
    rw [hh, hi, eat, hE]; ring_nf
  have eha : specBytes a.val = H (slice (specBytes bytes.val) (384 * K.val) (768 * K.val + 32)) := by
    rw [ha, hs, Std.Array.val_to_slice, eek]
  have hLK : 384 * K.val ≤ DK.val := by rw [hDK]; omega
  split
  · rename_i hbt
    simp only [WP.spec_ok]
    refine ⟨?_, by trivial⟩
    rw [hcheck, ← eha, ← ehh]
    have hne : a ≠ h := hb.1 hbt
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun e => hne (Std.Array.ext _ _ (specBytes_inj _ _ e))
  · rename_i hbf
    have hah : a = h := by
      by_contra hne; exact hbf (hb.2 hne)
    step with from_bytes_loop_spec bytes _ 0#usize hLK (by simp) (by simp)
      as ⟨s_hat, hs_hat⟩
    step with sub_spec EK bytes ek_at (by rw [eat, hE, hDK]; omega) as ⟨ek1, hek1⟩
    have eek1 : specBytes ek1.val = slice (specBytes bytes.val) (384 * K.val) (768 * K.val + 32) := by
      rw [hek1, eat, hE]; ring_nf
    have hrho : ekRho K.val (specBytes ek1.val) =
        ekRho K.val (slice (specBytes bytes.val) (384 * K.val) (768 * K.val + 32)) := by rw [eek1]
    step with expand_spec K CT hP ek1 (by rw [hrho]; exact hF) as ⟨e, he1, he2⟩
    obtain ⟨w, hw1, hw2⟩ := hW e
    simp only [hw1, bind_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with sub_spec 32#usize bytes i2 (by rw [hi2, hi1, eat, hE, hDK]; simp; omega) as ⟨z, hz⟩
    try simp only [WP.spec_ok]
    refine ⟨?_, e, hw2, he2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcheck, ← eha, ← ehh, hah]; exact beq_self_eq_true _
    · rw [he1, eek1]
    · rw [he2.2.2, he1, eek1, ← eha, hah, ehh]
    · rw [hz, hi2, hi1, eat, hE]; ring_nf
    · intro t ht
      rw [(hs_hat t ht).1, byteDecode12Vec_get! _ _ _ ht,
        slice_slice _ _ _ _ (by omega) (by omega)]
    · intro t ht k hk
      dsimp only
      have := (hs_hat t ht).2 k hk
      omega

@[step]
theorem copy_into_spec {L M : Std.Usize} (out : Std.Array Std.U8 L) (o : Std.Usize)
    (src : Std.Array Std.U8 M) (h : o.val + M.val ≤ L.val) :
    mlkem.copy_into out o src ⦃ r => r.val = out.val.setSlice! o.val src.val ⦄ := by
  unfold mlkem.copy_into
  step as ⟨e, he⟩
  step as ⟨s, back, hs1, hs2, hback⟩
  step as ⟨s1, hs1'⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by
    rw [hs2, hs1', he]; simp [Slice.length, Array.to_slice]) as ⟨s2, hs2'⟩
  rw [hback, hs2', hs1']
  simp [Array.to_slice]

/-- The rows of ŝ below `n` are written, each ByteEncode₁₂ of the coefficients reduced, and from
`384 n` the bytes are `out0`'s. -/
def SRows {K L : Std.Usize} (s_hat : Std.Array mlkem.poly.Poly K) (out0 out : Std.Array Std.U8 L)
    (n : Nat) : Prop :=
  (∀ r < n, specBytes (Encode.window out.val (384 * r) 384) =
    ByteEncode 12 (polyOf (s_hat.val[r]!))) ∧
  (∀ k, 384 * n ≤ k → out.val[k]! = out0.val[k]!)

theorem to_bytes_loop_spec {K L : Std.Usize} (hK4 : K.val ≤ 4) (s_hat : Std.Array mlkem.poly.Poly K)
    (out0 out : Std.Array Std.U8 L) (i : Std.Usize) (hL : 384 * K.val ≤ L.val) (hi : i.val ≤ K.val)
    (hinv : SRows s_hat out0 out i.val) :
    mlkem.DecapsulationKey.to_bytes_loop s_hat out i ⦃ r => SRows s_hat out0 r K.val ⦄ := by
  have hP3 : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
  unfold mlkem.DecapsulationKey.to_bytes_loop
  apply loop.spec_decr_nat (fun (x : Std.Array Std.U8 L × Std.Usize) => K.val - x.2.val)
    (fun x => x.2.val ≤ K.val ∧ SRows s_hat out0 x.1 x.2.val)
  · rintro ⟨out, i⟩ ⟨hi, h1, h2⟩
    simp only at hi h1 h2 ⊢
    unfold mlkem.DecapsulationKey.to_bytes_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < K.val := hlt
      step with Array.index_usize_spec s_hat i (by simp; omega) as ⟨p, hp⟩
      step with reduce_spec p as ⟨p1, hr1, hr2⟩
      have hmul : i.val * mlkem.encode.POLY_BYTES.val ≤ 4 * 384 := by
        rw [hP3]; exact Nat.mul_le_mul (by omega) (le_refl _)
      step as ⟨o, ho⟩
      have eo : o.val = 384 * i.val := by rw [ho, hP3, Nat.mul_comm]
      have hle : 384 * (i.val + 1) ≤ 384 * K.val := Nat.mul_le_mul_left _ (by omega)
      step with Encode.encode12_at_spec p1 (fun k hk => by have := hr2 k hk; omega) out o
        (by rw [eo]; omega) as ⟨out1, he1, he2⟩
      step*
      have hl : out.val.length = L.val := out.property
      have hl1 : out1.val.length = L.val := out1.property
      refine ⟨by omega, ⟨fun r hr => ?_, fun k hk => ?_⟩, by omega⟩
      · by_cases e : r = i.val
        · rw [e, ← eo, he1, hr1, hp, arr_get_eq _ _ hlt']
        · rw [window_congr out.val out1.val (384 * r) 384 (by rw [hl]; omega)
            (by rw [hl1]; omega) (fun k hk1 hk2 => he2 k (by rw [eo]; omega))]
          exact h1 r (by omega)
      · rw [he2 k (by rw [eo]; omega)]
        exact h2 k (by omega)
    · rename_i hnot
      have : i.val = K.val := by have : ¬ i.val < K.val := hnot; omega
      simp only [WP.spec_ok]
      rw [this] at h1 h2
      exact ⟨h1, h2⟩
  · exact ⟨hi, hinv⟩

theorem take_rows (K : Nat) (l : List Std.U8) (hl : 384 * K ≤ l.length) (enc : Nat → Bytes)
    (h : ∀ r < K, specBytes (Encode.window l (384 * r) 384) = enc r) :
    specBytes (l.take (384 * K)) = (List.range K).flatMap enc := by
  have := slice_chunks (specBytes l) 384 K (by rw [specBytes_length]; omega)
  simp only [slice, List.drop_zero, Nat.sub_zero] at this
  rw [specBytes_take, this]
  apply flatMap_range_congr
  intro i hi
  rw [← h i hi, specBytes_window]
  simp [slice, Nat.mul_succ]

theorem slice_split (B : Bytes) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    slice B a c = slice B a b ++ slice B b c := by
  simp only [slice]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

/-- `to_bytes` writes ŝ reduced, then the encapsulation key, its hash and z: the key's bytes
`dk`, with `dk_PKE` through ByteDecode₁₂ and back, so `dk` itself when its coefficients are
below q. -/
theorem to_bytes_spec {E : Type} {K EK CT DK : Std.Usize} (hP : Params K EK CT)
    (hDK : DK.val = 768 * K.val + 96) (W : mlkem.Wrapper E (mlkem.EncapsulationKey K EK CT))
    (self : mlkem.DecapsulationKey E K EK CT DK) (dk : Bytes) (hdk : dk.length = 768 * K.val + 96)
    (hD : DkOk W self dk) :
    mlkem.DecapsulationKey.to_bytes W self ⦃ out =>
      specBytes out.val = ByteEncode12Vec (ByteDecode12Vec K.val (slice dk 0 (384 * K.val))) ++
        slice dk (384 * K.val) (768 * K.val + 96) ⦄ := by
  obtain ⟨e, hW, hE, hb, hh, hz, hs, -⟩ := hD
  have hK4 := hP.k
  have hEK := hP.ek
  have hP3 : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
  unfold mlkem.DecapsulationKey.to_bytes
  simp only [hW, bind_ok]
  step with to_bytes_loop_spec hK4.2 self.s_hat (Array.repeat DK 0#u8) _ 0#usize (by omega) (by simp)
    ⟨fun r hr => absurd hr (by simp), fun _ _ => rfl⟩ as ⟨out1, hS1⟩
  obtain ⟨h1, -⟩ := hS1
  have hm : mlkem.encode.POLY_BYTES.val * K.val ≤ 384 * 4 := by
    rw [hP3]; exact Nat.mul_le_mul_left _ hK4.2
  step as ⟨i, hi⟩
  have ei : i.val = 384 * K.val := by rw [hi, hP3]
  step with copy_into_spec out1 i e.bytes (by rw [ei, hEK, hDK]; omega) as ⟨out2, ho2⟩
  step as ⟨i1, hi1⟩
  step with copy_into_spec out2 i1 e.h (by rw [hi1, ei, hEK, hDK]; simp; omega) as ⟨out3, ho3⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with copy_into_spec out3 i3 self.z (by rw [hi3, hi2, ei, hEK, hDK]; simp; omega)
    as ⟨out4, ho4⟩
  have hl1 : out1.val.length = DK.val := out1.property
  have hbl : e.bytes.val.length = EK.val := e.bytes.property
  have hhl : e.h.val.length = 32 := e.h.property
  have hzl : self.z.val.length = 32 := self.z.property
  set pre := out1.val.take (384 * K.val) with hpre
  set rest := out1.val.drop (384 * K.val) with hrest
  have hprel : pre.length = 384 * K.val := by rw [hpre, List.length_take, hl1, hDK]; omega
  have hrestl : rest.length = 384 * K.val + 96 := by rw [hrest, List.length_drop, hl1, hDK]; omega
  have e2 : out2.val = pre ++ e.bytes.val ++ rest.drop EK.val := by
    rw [ho2, ei, ← hprel, ← List.take_append_drop (384 * K.val) out1.val, ← hpre, ← hrest,
      setSlice_append _ _ _ (by omega), hbl]
  have e3 : out3.val = pre ++ e.bytes.val ++ e.h.val ++ (rest.drop EK.val).drop 32 := by
    rw [ho3, e2, hi1, ei, show 384 * K.val + EK.val = (pre ++ e.bytes.val).length by simp [hprel, hbl],
      setSlice_append _ _ _ (by simp; omega), hhl]
  have e4 : out4.val = pre ++ e.bytes.val ++ e.h.val ++ self.z.val := by
    rw [ho4, e3, hi3, hi2, ei,
      show 384 * K.val + EK.val + 32 = (pre ++ e.bytes.val ++ e.h.val).length by
        simp [hprel, hbl, hhl]; omega, setSlice_append _ _ _ (by simp; omega), hzl,
      List.drop_eq_nil_of_le (by simp; omega)]
    simp
  have hpreS : specBytes pre = ByteEncode12Vec (ByteDecode12Vec K.val (slice dk 0 (384 * K.val))) := by
    rw [hpre, take_rows K.val out1.val (by rw [hl1, hDK]; omega) _ h1]
    unfold ByteEncode12Vec
    rw [toList_eq_range_map _ K.val (fun r => polyOf (self.s_hat.val[r]!)) (by simp [ByteDecode12Vec])
      (fun t ht => (hs t ht).symm), List.flatMap_map]
  rw [e4, specBytes_append, specBytes_append, specBytes_append, hpreS, hb, hh, hz,
    slice_split dk (384 * K.val) (768 * K.val + 64) (768 * K.val + 96) (by omega) (by omega),
    slice_split dk (384 * K.val) (768 * K.val + 32) (768 * K.val + 64) (by omega) (by omega)]
  simp only [List.append_assoc]

end MlKemCrate
