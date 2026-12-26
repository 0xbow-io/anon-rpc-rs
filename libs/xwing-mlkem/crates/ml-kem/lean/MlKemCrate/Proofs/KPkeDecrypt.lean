/-
K-PKE.Decrypt (FIPS 203 Algorithm 15) as `DecapsulationKey::decrypt` computes it. The key's
`s_hat` is ŝ, in the NTT domain and below 4096 in magnitude; the key-expansion theorems supply
both. The factor `R⁻¹` that base multiplication leaves is cancelled by the factor `R` of
`invntt_tomont`, through `NTTInv_scale`.
-/
import MlKemCrate.Proofs.Ntt
import MlKemCrate.Proofs.NttLinear
import MlKemCrate.Proofs.Encode

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate

/-- The `M` bytes of `a` from `at`, as the specification's `slice`. -/
@[step]
theorem sub_spec {L : Std.Usize} (M : Std.Usize) (a : Std.Array Std.U8 L) (off : Std.Usize)
    (h : off.val + M.val ≤ L.val) :
    mlkem.sub M a off ⦃ r => specBytes r.val = slice (specBytes a.val) off.val (off.val + M.val) ⦄ := by
  unfold mlkem.sub
  step*
  simp only [core.array.TryFromSharedArraySlice.try_from]
  have hlen : s.len = M := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, s_post1, i_post]
    omega
  simp only [hlen, _root_.dite_true, core.result.Result.expect]
  simp [s_post, i_post, Array.val_to_slice, specBytes, slice, List.slice, List.map_take,
    List.map_drop]

/-- `d_u` of the parameter set with rank `K`: 11 for ML-KEM-1024, 10 for ML-KEM-768. -/
def du (K : Std.Usize) : Nat := if K.val = 4 then 11 else 10

/-- `d_v` of the parameter set with rank `K`: 5 for ML-KEM-1024, 4 for ML-KEM-768. -/
def dv (K : Std.Usize) : Nat := if K.val = 4 then 5 else 4

theorem usize_eq_four (K : Std.Usize) : K = 4#usize ↔ K.val = 4 := by
  constructor
  · rintro rfl; rfl
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-- One polynomial of the ciphertext's first part, `Decompress_du(ByteDecode_du(·))`. -/
@[step]
theorem decompress_du_spec (K : Std.Usize) {L : Std.Usize} (ct : Std.Array Std.U8 L)
    (off : Std.Usize) (h : off.val + 32 * du K ≤ L.val) :
    mlkem.decompress_du K ct off ⦃ r =>
      polyOf r = (ByteDecode (du K) (slice (specBytes ct.val) off.val (off.val + 32 * du K))).map
        (Decompress (du K)) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.decompress_du
  split
  · have hK : K.val = 4 := (usize_eq_four K).1 (by assumption)
    have hd : du K = 11 := by simp [du, hK]
    rw [hd] at h ⊢
    step with sub_spec 352#usize ct off (by simpa using h) as ⟨a, ha⟩
    step with Encode.decompress11_spec a as ⟨r, hr1, hr2⟩
    rw [ha] at hr1
    exact ⟨hr1, hr2⟩
  · have hK : K.val ≠ 4 := fun e => by simp_all [usize_eq_four]
    have hd : du K = 10 := by simp [du, hK]
    rw [hd] at h ⊢
    step with sub_spec 320#usize ct off (by simpa using h) as ⟨a, ha⟩
    step with Encode.decompress10_spec a as ⟨r, hr1, hr2⟩
    rw [ha] at hr1
    exact ⟨hr1, hr2⟩

/-- The ciphertext's second part, `Decompress_dv(ByteDecode_dv(·))`. -/
@[step]
theorem decompress_dv_spec (K : Std.Usize) {L : Std.Usize} (ct : Std.Array Std.U8 L)
    (off : Std.Usize) (h : off.val + 32 * dv K ≤ L.val) :
    mlkem.decompress_dv K ct off ⦃ r =>
      polyOf r = (ByteDecode (dv K) (slice (specBytes ct.val) off.val (off.val + 32 * dv K))).map
        (Decompress (dv K)) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.decompress_dv
  split
  · have hK : K.val = 4 := (usize_eq_four K).1 (by assumption)
    have hd : dv K = 5 := by simp [dv, hK]
    rw [hd] at h ⊢
    step with sub_spec 160#usize ct off (by simpa using h) as ⟨a, ha⟩
    step with Encode.decompress5_spec a as ⟨r, hr1, hr2⟩
    rw [ha] at hr1
    exact ⟨hr1, hr2⟩
  · have hK : K.val ≠ 4 := fun e => by simp_all [usize_eq_four]
    have hd : dv K = 4 := by simp [dv, hK]
    rw [hd] at h ⊢
    step with sub_spec 128#usize ct off (by simpa using h) as ⟨a, ha⟩
    step with Encode.decompress4_spec a as ⟨r, hr1, hr2⟩
    rw [ha] at hr1
    exact ⟨hr1, hr2⟩

@[step]
theorem poly_bytes_du_spec (K : Std.Usize) :
    mlkem.poly_bytes_du K ⦃ r => r.val = 32 * du K ⦄ := by
  unfold mlkem.poly_bytes_du
  split
  · have hK : K.val = 4 := (usize_eq_four K).1 (by assumption)
    simp [du, hK, mlkem.encode.POLY_BYTES_11]
  · have hK : K.val ≠ 4 := fun e => by simp_all [usize_eq_four]
    simp [du, hK, mlkem.encode.POLY_BYTES_10]

theorem du_le (K : Std.Usize) : du K ≤ 11 := by unfold du; split <;> omega

/-- Polynomial `j` of the ciphertext's first part, decoded and decompressed. -/
def uPoly (K : Std.Usize) {L : Std.Usize} (ct : Std.Array Std.U8 L) (j : Nat) : Poly :=
  (ByteDecode (du K) (slice (specBytes ct.val) (32 * du K * j) (32 * du K * (j + 1)))).map
    (Decompress (du K))

theorem polys_set_get! {K : Std.Usize} (u : Std.Array mlkem.poly.Poly K) (g : Std.Usize)
    (x : mlkem.poly.Poly) (j : Nat) (hj : j < K.val) :
    (u.set g x).val[j]! = if j = g.val then x else u.val[j]! := by
  have hl : u.val.length = K.val := u.property
  simp only [Std.Array.set_val_eq]
  rw [getElem!_pos _ _ (by simp [hl, hj]), getElem!_pos _ _ (by simp [hl, hj]),
    List.getElem_set]
  by_cases h : j = g.val
  · subst h; simp
  · simp [h, Ne.symm h]

theorem polys_set_get_self {K : Std.Usize} (u : Std.Array mlkem.poly.Poly K) (g : Std.Usize)
    (x : mlkem.poly.Poly) (h : g.val < (u.set g x).val.length) :
    (u.set g x).val[g.val]'h = x := by
  simp only [Std.Array.set_val_eq, List.getElem_set_self]

theorem decrypt_loop_spec {K CT : Std.Usize} (ct : Std.Array Std.U8 CT)
    (u_hat : Std.Array mlkem.poly.Poly K) (i : Std.Usize) (hK : K.val ≤ 4)
    (hCT : K.val * (32 * du K) ≤ CT.val) (hi : i.val ≤ K.val)
    (hinv : ∀ j < i.val, polyOf (u_hat.val[j]!) = NTT (uPoly K ct j) ∧
      Bounded (u_hat.val[j]!) 1665) :
    mlkem.DecapsulationKey.decrypt_loop ct u_hat i ⦃ r => ∀ j < K.val,
      polyOf (r.val[j]!) = NTT (uPoly K ct j) ∧ Bounded (r.val[j]!) 1665 ⦄ := by
  unfold mlkem.DecapsulationKey.decrypt_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array mlkem.poly.Poly K × Std.Usize) => K.val - x.2.val)
    (fun x => x.2.val ≤ K.val ∧ ∀ j < x.2.val, polyOf (x.1.val[j]!) = NTT (uPoly K ct j) ∧
      Bounded (x.1.val[j]!) 1665)
  · rintro ⟨u, g⟩ ⟨hg, ho⟩
    simp only at hg ho ⊢
    unfold mlkem.DecapsulationKey.decrypt_loop.body
    split
    · have hgK : g.val < K.val := by scalar_tac
      have hdu := du_le K
      step as ⟨d, hd⟩
      have hmul : g.val * d.val ≤ 4 * 352 :=
        Nat.mul_le_mul (by omega) (by rw [hd]; omega)
      step as ⟨o, ho1⟩
      have hle : (g.val + 1) * (32 * du K) ≤ K.val * (32 * du K) :=
        Nat.mul_le_mul_right _ (by omega)
      have e1 : o.val = 32 * du K * g.val := by rw [ho1, hd]; ring
      have e2 : o.val + 32 * du K = 32 * du K * (g.val + 1) := by rw [e1]; ring
      have hoff : o.val + 32 * du K ≤ CT.val := by
        rw [e2]; rw [Nat.mul_comm] at hle; exact le_trans hle hCT
      step with decompress_du_spec K ct o hoff as ⟨p, hp1, hp2⟩
      have hpu : polyOf p = uPoly K ct g.val := by rw [hp1, e2, e1]; rfl
      have hpb : Bounded p 3329 := fun t ht => by have := hp2 t ht; omega
      step as ⟨u1, hu1⟩
      step as ⟨p1, back, hp1', hback⟩
      have hpp : p1 = p := by rw [hp1', hu1]; exact polys_set_get_self _ _ _ _
      rw [hpp]
      step with ntt_spec p hpb as ⟨p2, hn1, hn2⟩
      step as ⟨p3, back1, hp3, hback1⟩
      have hq : p3 = p2 := by rw [hp3, hback]; exact polys_set_get_self _ _ _ _
      step with reduce_spec p3 as ⟨p4, hr1, hr2⟩
      step as ⟨g1, hg1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      have hjK : j < K.val := by have := hg1; omega
      rw [hback1, hback]
      by_cases hjg : j = g.val
      · rw [polys_set_get! _ _ _ _ hjK]
        simp only [hjg, ↓reduceIte]
        exact ⟨by rw [hr1, hq, hn1, hpu], fun t ht => by have := hr2 t ht; omega⟩
      · rw [polys_set_get! _ _ _ _ hjK, polys_set_get! _ _ _ _ hjK, hu1,
          polys_set_get! _ _ _ _ hjK]
        simp only [hjg, ↓reduceIte]
        exact ho j (by have := hg1; omega)
    · rename_i hnot
      rw [WP.spec_ok]
      intro j hj
      have h2 : ¬ g.val < K.val := hnot
      exact ho j (by omega)
  · exact ⟨hi, hinv⟩

theorem dot_congr (k : Nat) (a a' b b' : PolyVec) (ha : ∀ t < k, a[t]! = a'[t]!)
    (hb : ∀ t < k, b[t]! = b'[t]!) : dot k a b = dot k a' b' := by
  unfold dot
  have key : ∀ l : List Nat, (∀ t ∈ l, t < k) → ∀ init : Poly,
      l.foldl (fun acc j => polyAdd acc (MultiplyNTTs a[j]! b[j]!)) init =
        l.foldl (fun acc j => polyAdd acc (MultiplyNTTs a'[j]! b'[j]!)) init := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x l ih =>
      intro hl init
      simp only [List.foldl_cons]
      rw [ha x (hl x (by simp)), hb x (hl x (by simp))]
      exact ih (fun t ht => hl t (by simp [ht])) _
  exact key _ (fun t ht => List.mem_range.mp ht) _

/-- The factor `R⁻¹` that base multiplication leaves and the factor `R` of `invntt_tomont`
cancel. -/
theorem zq_cancel (x : Zq) : x * montInv * toZq 65536 = x := by
  have hm : toZq 65536 * montInv = 1 := by decide
  have e : x * montInv * toZq 65536 = x * (toZq 65536 * montInv) := by
    have : NeZero q := ⟨by decide⟩
    let _ : CommRing Zq := Fin.instCommRing q
    ring
  rw [e, hm, Fin.mul_one]

theorem invntt_cancel (D : Poly) :
    (NTTInv (D.map (· * montInv))).map (· * toZq 65536) = NTTInv D := by
  rw [NTTInv_scale, Vector.map_map]
  have hf : ((· * toZq 65536) ∘ (· * montInv) : Zq → Zq) = id := by
    funext x
    exact zq_cancel x
  rw [hf, Vector.map_id]

theorem slice_slice (B : Bytes) (n a b : Nat) (hab : a ≤ b) (hb : b ≤ n) :
    slice (slice B 0 n) a b = slice B a b := by
  simp only [slice, List.drop_zero, Nat.sub_zero, List.drop_take, List.take_take]
  congr 1
  omega

theorem range_map_get! (k : Nat) (f : Nat → Poly) (t : Nat) (ht : t < k) :
    (((Array.range k).map f).map NTT)[t]! = NTT (f t) := by
  rw [getElem!_pos _ _ (by simp [ht])]
  simp

/-- K-PKE.Decrypt (FIPS 203 Algorithm 15) for the parameter set `P` of rank `K`, whose ŝ decodes
from `dk`. -/
theorem decrypt_spec {E : Type} {K EK CT DK : Std.Usize}
    (W : mlkem.Wrapper E (mlkem.EncapsulationKey K EK CT))
    (self : mlkem.DecapsulationKey E K EK CT DK) (ct : Std.Array Std.U8 CT) (P : ParamSet)
    (hPk : P.k = K.val) (hPdu : P.du = du K) (hPdv : P.dv = dv K) (hK : K.val ≤ 4)
    (hCT : CT.val = P.ctLen) (dk : Bytes)
    (hs : ∀ t < K.val, polyOf (self.s_hat.val[t]!) = (ByteDecode12Vec P.k dk)[t]!)
    (hsb : ∀ t < K.val, Bounded (self.s_hat.val[t]!) 4096) :
    mlkem.DecapsulationKey.decrypt W self ct ⦃ m =>
      specBytes m.val = KPKE.Decrypt P dk (specBytes ct.val) ⦄ := by
  have hdu := du_le K
  have hdv : dv K ≤ 5 := by unfold dv; split <;> omega
  have hCT' : K.val * (32 * du K) ≤ CT.val := by
    rw [hCT, ParamSet.ctLen, hPk, hPdu]; ring_nf; omega
  unfold mlkem.DecapsulationKey.decrypt
  step with decrypt_loop_spec ct _ 0#usize hK hCT' (by simp) (by simp) as ⟨u, hu⟩
  step with basemul_acc_spec mlkem.poly.Poly.ZERO self.s_hat u hK hsb
    (fun t ht => (hu t ht).2) as ⟨w, hw1, hw2⟩
  step with invntt_tomont_spec w hw1 as ⟨w1, hw3, hw4⟩
  step as ⟨d, hd⟩
  have hmul : K.val * d.val ≤ 4 * 352 := Nat.mul_le_mul hK (by rw [hd]; omega)
  step as ⟨off, hoff⟩
  have e1 : off.val = 32 * du K * K.val := by rw [hoff, hd]; ring
  have hoffv : off.val + 32 * dv K ≤ CT.val := by
    rw [e1, hCT, ParamSet.ctLen, hPk, hPdu, hPdv]; ring_nf; omega
  step with decompress_dv_spec K ct off hoffv as ⟨v, hv1, hv2⟩
  have hvb : Bounded v 3329 := fun t ht => by have := hv2 t ht; omega
  step with sub_from_spec w1 v 3329 3329 hw4 hvb (by norm_num) as ⟨w2, hs1, hs2⟩
  step with reduce_spec w2 as ⟨w3, hr1, hr2⟩
  have hwb : Bounded w3 3329 := fun t ht => by have := hr2 t ht; omega
  step with Encode.compress1_spec w3 hwb _ as ⟨m, hm⟩
  have hwipe : mlkem.poly.Poly.Insts.Ct_wipeWipeWipe.wipe w3 ⦃ _ => True ⦄ := by
    unfold mlkem.poly.Poly.Insts.Ct_wipeWipeWipe.wipe
    step with Encode.enc_wipe_ok (ct_wipe.wipe.Wipe.Blanket I16.Insts.Ct_wipeWipePlain)
      (fun _ => ⟨_, rfl⟩) w3
  step with hwipe
  have hww : polyOf w1 = NTTInv (dot P.k (ByteDecode12Vec P.k dk)
      (((Array.range P.k).map fun i => (ByteDecode P.du (slice (slice (specBytes ct.val) 0
        (32 * P.du * P.k)) (32 * P.du * i) (32 * P.du * (i + 1)))).map
        (Decompress P.du)).map NTT)) := by
    rw [hw3, hw2, invntt_cancel]
    apply congrArg NTTInv
    rw [hPk]
    apply dot_congr
    · intro t ht
      rw [vecOf_getElem! _ _ ht, hs t ht, hPk]
    · intro t ht
      rw [vecOf_getElem! _ _ ht, (hu t ht).1, range_map_get! _ _ _ ht, hPdu,
        slice_slice _ _ _ _ (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul_left _ (by omega))]
      rfl
  have hvv : polyOf v = (ByteDecode P.dv (slice (specBytes ct.val) (32 * P.du * P.k)
      (32 * (P.du * P.k + P.dv)))).map (Decompress P.dv) := by
    rw [hv1, hPdv, hPdu, hPk, e1]
    congr 3
    ring
  rw [hm, hr1, hs1, hvv, hww]
  rfl

end MlKemCrate
