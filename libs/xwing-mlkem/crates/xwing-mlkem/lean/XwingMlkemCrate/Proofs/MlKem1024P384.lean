/-
MLKEM1024-P384 (`draft-irtf-cfrg-concrete-hybrid-kems-04` §4.3). `decapsulate` combines ML-KEM-1024's
Decaps_internal and the x-coordinate of `dk_T · ct_T` with §5.1.3's C2PRICombiner, and rejects a
`ct_T` that ecc-p384's `exp` rejects; `decapsulate_batch` returns, for each ciphertext, what
`decapsulate` returns for it, because ecc-p384's `exp_batch` returns what `exp` returns for each
element (`ecc_p384.exp_batch_spec`). `MlKem1024P384Cg.lean` states these against the CG framework.
-/
import XwingMlkemCrate.Proofs.XWing
import EccP384.Proofs.HybridBatch

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open xwing_mlkem ml_kem
open MlKemCrate

namespace XwingMlkemCrate

/-- The PQ part of a hybrid ciphertext. -/
def ctPQ (c : Std.Array Std.U8 1665#usize) : Std.Array Std.U8 1568#usize :=
  Std.Array.from (c.val.take 1568) (by simp [c.property])

/-- The P-384 part of a hybrid ciphertext. -/
def ctT (c : Std.Array Std.U8 1665#usize) : Std.Array Std.U8 97#usize :=
  Std.Array.from (c.val.drop 1568) (by simp [c.property])

@[step]
theorem split_ciphertext_spec (c : Std.Array Std.U8 1665#usize) :
    mlkem1024_p384.split_ciphertext c ⦃ pq t => pq = ctPQ c ∧ t = ctT c ⦄ := by
  unfold mlkem1024_p384.split_ciphertext
  step*
  rw [o_post]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  have hsv : s.val = c.val := by rw [s_post]; simp
  have hbl : b.length = 97 := by simp [Slice.length, o_post2, hsv]
  step with try_from_shared_spec 97#usize b hbl as ⟨r, t, hr, ht⟩
  rw [hr]
  simp only [core.result.Result.expect, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨Std.Array.ext _ _ ?_, Std.Array.ext _ _ ?_⟩
  · rw [o_post1, hsv]; simp [ctPQ]
  · rw [ht, o_post2, hsv]; simp [ctT]

/-- §3.1.1's ElementToSharedSecret on an uncompressed element: its 48-byte x-coordinate. -/
@[step]
theorem x_coordinate_spec (q : Std.Array Std.U8 97#usize) :
    mlkem1024_p384.x_coordinate q ⦃ x => x.val = (q.val.drop 1).take 48 ⦄ := by
  unfold mlkem1024_p384.x_coordinate
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, core.slice.Slice.first_chunk,
    core.option.Option.expect, Result.ofOption, q.property]

/-- What `decapsulate` returns for `c`, given ecc-p384's `exp` returns `p` for `ct_T`. -/
def SingleOk (self : mlkem1024_p384.DecapsulationKey) (dk : Bytes) (c : Std.Array Std.U8 1665#usize)
    (p : core.result.Result (Std.Array Std.U8 97#usize) ecc_p384.Error)
    (r : core.result.Result mlkem.SharedSecret mlkem1024_p384.Error) : Prop :=
  match p with
  | .Ok q => ∃ ss : mlkem.SharedSecret, ∃ sp, r = .Ok ss ∧
      Decaps_internal MLKEM1024 dk (specBytes (ctPQ c).val) = some sp ∧
      specBytes ss.val = Hybrid.MLKEM1024_P384.C2PRICombiner sp
        (specBytes ((q.val.drop 1).take 48)) (specBytes (ctT c).val) (specBytes self.ek_t.val)
        Hybrid.MLKEM1024_P384.Label
  | .Err _ => r = .Err mlkem1024_p384.Error.InvalidCiphertext

theorem singleOk_unique {self : mlkem1024_p384.DecapsulationKey} {dk : Bytes}
    {c : Std.Array Std.U8 1665#usize} {p} {r1 r2} (h1 : SingleOk self dk c p r1)
    (h2 : SingleOk self dk c p r2) : r1 = r2 := by
  unfold SingleOk at h1 h2
  split at h1
  · obtain ⟨s1, sp1, rfl, hd1, hs1⟩ := h1
    obtain ⟨s2, sp2, rfl, hd2, hs2⟩ := h2
    rw [hd1] at hd2
    cases hd2
    rw [← hs2] at hs1
    rw [Std.Array.ext _ _ (specBytes_inj _ _ hs1)]
  · rw [h1, h2]

theorem decapsulate_single (self : mlkem1024_p384.DecapsulationKey) (dk : Bytes)
    (hD : DkOk W1024 self.pq dk) (c : Std.Array Std.U8 1665#usize) (p)
    (hp : ecc_p384.hybrid.exp (ctT c).to_slice self.dk_t = ok p) :
    mlkem1024_p384.DecapsulationKey.decapsulate self c ⦃ r => SingleOk self dk c p r ⦄ := by
  unfold mlkem1024_p384.DecapsulationKey.decapsulate mlkem1024_p384.shared_point
  step as ⟨pq, t, hpq, ht⟩
  subst hpq ht
  simp only [lift, bind_ok, hp]
  rcases p with q | e
  · simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with x_coordinate_spec q as ⟨xc, hx⟩
    step*
    step with mlkem1024_decapsulate_spec self.pq dk hD (ctPQ c) as ⟨sp, hsp⟩
    obtain ⟨ss, hss1, hss2⟩ := mlkem1024_p384_combiner_spec sp xc (ctT c) self.ek_t
    simp only [hss1, bind_ok]
    step*
    exact ⟨ss, _, rfl, hsp, by rw [hss2, hx]⟩
  · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mlkem1024_p384.shared_point.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      SingleOk]

theorem batch_loop0_spec {B : Std.Usize} (cts : Std.Array (Std.Array Std.U8 1665#usize) B)
    (elements : Std.Array (Std.Array Std.U8 97#usize) B) :
    mlkem1024_p384.DecapsulationKey.decapsulate_batch_loop0 cts elements 0#usize ⦃ r =>
      ∀ j < B.val, r.val[j]? = (cts.val[j]?).map ctT ⦄ := by
  unfold mlkem1024_p384.DecapsulationKey.decapsulate_batch_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 97#usize) B × Std.Usize) => B.val - x.2.val)
    (fun x => x.2.val ≤ B.val ∧ ∀ j < x.2.val, x.1.val[j]? = (cts.val[j]?).map ctT)
  · rintro ⟨el, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold mlkem1024_p384.DecapsulationKey.decapsulate_batch_loop0.body
    have hcl : cts.val.length = B.val := cts.property
    have hel : el.val.length = B.val := el.property
    split
    · rename_i hlt
      have hlt' : i.val < B.val := hlt
      step with Std.Array.index_usize_spec cts i (by simp; omega) as ⟨c, hc⟩
      step as ⟨pq, t, hpq, ht⟩
      step with Std.Array.update_spec el i t (by simp; omega) as ⟨el2, hel2⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [hel2, Std.Array.set_val_eq, List.getElem?_set]
      by_cases hji : i.val = j
      · subst hji
        simp [ht, hel, hlt', hc]
      · simp only [hji, ite_false]
        exact hinv j (by omega)
    · rename_i hnot
      have : i.val = B.val := by have : ¬ i.val < B.val := hnot; omega
      simp only [WP.spec_ok]
      intro j hj
      exact hinv j (by omega)
  · exact ⟨by simp, fun j hj => absurd hj (by simp)⟩

/-- `decapsulate_batch`'s second loop at `i`: below `i`, each output is what `decapsulate` returns
for its ciphertext; from `i` on, the points are `exp_batch`'s and the outputs the initial error. -/
def L1Inv {B : Std.Usize} (self : mlkem1024_p384.DecapsulationKey) (dkB : Bytes)
    (cts : Std.Array (Std.Array Std.U8 1665#usize) B)
    (points0 points : Std.Array (core.result.Result (Std.Array Std.U8 97#usize) ecc_p384.Error) B)
    (out : Std.Array (core.result.Result mlkem.SharedSecret mlkem1024_p384.Error) B) (i : Nat) :
    Prop :=
  i ≤ B.val ∧ (∀ j < B.val, i ≤ j → points.val[j]? = points0.val[j]?) ∧
  (∀ j < B.val, i ≤ j → out.val[j]? = some (.Err .InvalidCiphertext)) ∧
  (∀ j < i, ∀ c p r, cts.val[j]? = some c → points0.val[j]? = some p → out.val[j]? = some r →
    SingleOk self dkB c p r)

theorem batch_loop1_spec {B : Std.Usize} (self : mlkem1024_p384.DecapsulationKey)
    (dkB : Bytes) (hD : DkOk W1024 self.pq dkB) (cts : Std.Array (Std.Array Std.U8 1665#usize) B)
    (points0 points : Std.Array (core.result.Result (Std.Array Std.U8 97#usize) ecc_p384.Error) B)
    (out : Std.Array (core.result.Result mlkem.SharedSecret mlkem1024_p384.Error) B)
    (hinv : L1Inv self dkB cts points0 points out 0) :
    mlkem1024_p384.DecapsulationKey.decapsulate_batch_loop1 self.pq self.ek_t cts points out
      0#usize ⦃ r => L1Inv self dkB cts points0 points0 r B.val ⦄ := by
  unfold mlkem1024_p384.DecapsulationKey.decapsulate_batch_loop1
  apply loop.spec_decr_nat
    (fun (x : Std.Array (core.result.Result (Std.Array Std.U8 97#usize) ecc_p384.Error) B ×
      Std.Array (core.result.Result mlkem.SharedSecret mlkem1024_p384.Error) B × Std.Usize) =>
      B.val - x.2.2.val)
    (fun x => L1Inv self dkB cts points0 x.1 x.2.1 x.2.2.val)
  · rintro ⟨pts, o, i⟩ ⟨hi, hp, ho, hs⟩
    simp only at hi hp ho hs ⊢
    unfold mlkem1024_p384.DecapsulationKey.decapsulate_batch_loop1.body
    have hcl : cts.val.length = B.val := cts.property
    have hpl : pts.val.length = B.val := pts.property
    have hol : o.val.length = B.val := o.property
    have hp0l : points0.val.length = B.val := points0.property
    split
    · rename_i hlt
      have hlt' : i.val < B.val := hlt
      step with Std.Array.index_mut_usize_spec pts i (by simp; omega) as ⟨r, back, hr, hback⟩
      have hri : points0.val[i.val]? = some r := by
        rw [← hp i.val hlt' (le_refl _), hr]; simp
      have hoi : o.val[i.val]? = some (.Err .InvalidCiphertext) := ho i.val hlt' (le_refl _)
      have hci : cts.val[i.val]? = some cts.val[i.val] := by simp
      rcases r with q | e
      · simp only
        step with Std.Array.index_usize_spec cts i (by simp; omega) as ⟨c, hc⟩
        step as ⟨pr, hpq, ht⟩
        rcases pr with ⟨pq, t⟩
        simp only at hpq ht
        subst hpq ht
        try simp only
        step with x_coordinate_spec q as ⟨xc, hx⟩
        step*
        step with mlkem1024_decapsulate_spec self.pq dkB hD (ctPQ c) as ⟨sp, hsp⟩
        obtain ⟨ss, hss1, hss2⟩ := mlkem1024_p384_combiner_spec sp xc (ctT c) self.ek_t
        simp only [hss1, bind_ok]
        step*
        rcases x with ⟨r2, b1⟩
        simp only at x_post x_post1
        subst x_post x_post1
        try simp only
        step with Std.Array.update_spec _ i _ (by simp; omega) as ⟨a2, a2_post⟩
        step*
        unfold L1Inv
        refine ⟨⟨by omega, fun j hj h => ?_, fun j hj h => ?_,
          fun j hj c' p r hc' hp' hr' => ?_⟩, by omega⟩
        · rw [hback, Std.Array.set_val_eq, List.getElem?_set_ne (by omega)]
          exact hp j hj (by omega)
        · rw [a2_post, Std.Array.set_val_eq, List.getElem?_set_ne (by omega),
            Std.Array.set_val_eq, List.getElem?_set_ne (by omega)]
          exact ho j hj (by omega)
        · by_cases hji : j = i.val
          · subst hji
            rw [hri] at hp'
            cases hp'
            rw [hci, ← hc] at hc'
            cases hc'
            simp [a2_post, hol, hlt'] at hr'
            subst hr'
            exact ⟨ss, _, rfl, hsp, by rw [hss2, hx]⟩
          · have : o.val[j]? = some r := by
              rw [a2_post, Std.Array.set_val_eq, List.getElem?_set_ne (by omega),
                Std.Array.set_val_eq, List.getElem?_set_ne (by omega)] at hr'
              exact hr'
            exact hs j (by omega) c' p r hc' hp' this
      · simp only [bind_ok]
        step*
        unfold L1Inv
        refine ⟨⟨by omega, fun j hj h => ?_, fun j hj h => ho j hj (by omega),
          fun j hj c p r hc hp' hr' => ?_⟩, by omega⟩
        · rw [hback, Std.Array.set_val_eq, List.getElem?_set_ne (by omega)]
          exact hp j hj (by omega)
        · by_cases hji : j = i.val
          · subst hji
            rw [hri] at hp'
            cases hp'
            rw [hoi] at hr'
            cases hr'
            simp [SingleOk]
          · exact hs j (by omega) c p r hc hp' hr'
    · rename_i hnot
      have : i.val = B.val := by have : ¬ i.val < B.val := hnot; omega
      simp only [WP.spec_ok]
      refine ⟨by omega, fun j hj h => absurd h (by omega), fun j hj h => absurd h (by omega), ?_⟩
      rw [← this]; exact hs
  · exact hinv

/-- `decapsulate_batch` returns, for each ciphertext, what `decapsulate` returns for it, or panics
past ecc-p384's `MAX_BATCH` of 256. -/
theorem decapsulate_batch_spec {B : Std.Usize}
    (self : mlkem1024_p384.DecapsulationKey) (dkB : Bytes) (hD : DkOk W1024 self.pq dkB)
    {a : Ecc.Spec.P384.Fn} (hk : ecc_p384.ReprS self.dk_t a)
    (cts : Std.Array (Std.Array Std.U8 1665#usize) B) (hB : B.val ≤ 256) :
    mlkem1024_p384.DecapsulationKey.decapsulate_batch self cts ⦃ out =>
      ∀ i < B.val, ∀ c r, cts.val[i]? = some c → out.val[i]? = some r →
        mlkem1024_p384.DecapsulationKey.decapsulate self c ⦃ r' => r' = r ⦄ ⦄ := by
  unfold mlkem1024_p384.DecapsulationKey.decapsulate_batch
  step with batch_loop0_spec cts _ as ⟨el, hel⟩
  step with ecc_p384.exp_batch_spec el self.dk_t a hk hB as ⟨pts, hpts⟩
  have hff := core.array.from_fn.spec B
    (mlkem1024_p384.DecapsulationKey.decapsulate_batch.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultSharedSecretError
      B) () (fun _ _ => True)
    (fun _ (v : core.result.Result mlkem.SharedSecret mlkem1024_p384.Error) =>
      v = .Err .InvalidCiphertext) trivial (by
      intro i g _ _
      simp [mlkem1024_p384.DecapsulationKey.decapsulate_batch.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultSharedSecretError,
        mlkem1024_p384.DecapsulationKey.decapsulate_batch.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultSharedSecretError.call_mut])
  step with hff as ⟨out0, hout0⟩
  have hol : out0.val.length = B.val := out0.property
  have hpl : pts.val.length = B.val := pts.property
  apply WP.spec_mono (batch_loop1_spec self dkB hD cts pts pts out0
    ⟨by simp, fun _ _ _ => rfl, fun j hj _ => by
      rw [List.getElem?_eq_getElem (by omega), hout0], fun j hj => absurd hj (by simp)⟩)
  intro out hL
  obtain ⟨_, _, _, hs⟩ := hL
  intro i hi c r hc hr
  have hp : pts.val[i]? = some pts.val[i] := List.getElem?_eq_getElem (by omega)
  have hexp := hpts i hi (ctT c) pts.val[i] (by rw [hel i hi, hc]; rfl) hp
  apply WP.spec_mono (decapsulate_single self dkB hD c _ hexp)
  intro r' hr'
  exact singleOk_unique hr' (hs i hi c _ r hc hp hr)

/-- The P-384 part of a hybrid encapsulation key. -/
def ekT (b : Std.Array Std.U8 1665#usize) : Std.Array Std.U8 97#usize :=
  Std.Array.from (b.val.drop 1568) (by simp [b.property])

/-- `EncapsulationKey::from_bytes` first runs ecc-p384's `element_to_shared_secret` on `ek_T` and
rejects the key when it fails, then runs FIPS 203 §7.2's check on the ML-KEM-1024 part. -/
theorem p384_ek_from_bytes_spec (bytes : Std.Array Std.U8 1665#usize)
    (hF : Fills (ekRho 4 (slice (specBytes bytes.val) 0 1568)) 4) (p)
    (hp : ecc_p384.hybrid.element_to_shared_secret (ekT bytes).to_slice = ok p) :
    mlkem1024_p384.EncapsulationKey.from_bytes bytes ⦃ r => match p with
      | .Err _ => r = .Err .InvalidEncapsulationKey
      | .Ok _ => match r with
        | .Ok ek => encapsKeyCheck MLKEM1024 (slice (specBytes bytes.val) 0 1568) = true ∧
            specBytes (ek.pq : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize).bytes.val =
              slice (specBytes bytes.val) 0 1568 ∧
            EkOk (ek.pq : mlkem.EncapsulationKey 4#usize 1568#usize 1568#usize) ∧ ek.ek_t = ekT bytes
        | .Err e => encapsKeyCheck MLKEM1024 (slice (specBytes bytes.val) 0 1568) = false ∧
            e = .InvalidEncapsulationKey ⦄ := by
  unfold mlkem1024_p384.EncapsulationKey.from_bytes
  step*
  rw [o_post]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  have hsv : s.val = bytes.val := by rw [s_post]; simp
  have hbl : b.length = 97 := by simp [Slice.length, o_post2, hsv]
  step with try_from_shared_spec 97#usize b hbl as ⟨r, t, hr, ht⟩
  rw [hr]
  simp only [core.result.Result.expect, bind_ok, lift]
  have hte : t = ekT bytes := Std.Array.ext _ _ (by rw [ht, o_post2, hsv]; simp [ekT])
  subst hte
  have ha : specBytes a.val = slice (specBytes bytes.val) 0 1568 := by
    rw [o_post1, hsv, specBytes_take, slice_zero]
  rcases p with x | e
  · simp only [hp, core.result.Result.is_err, bind_ok, Bool.false_eq_true, ite_false]
    step with mlkem1024_ek_from_bytes_spec a (by rw [ha]; exact hF) as ⟨r1, hr1⟩
    rcases r1 with ek | err
    · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        WP.spec_ok]
      obtain ⟨hc, hb, hE⟩ := hr1
      exact ⟨by rw [← ha]; exact hc, by rw [hb, ha], hE, trivial⟩
    · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        mlkem1024_p384.EncapsulationKey.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
      rw [← ha]; exact hr1
  · simp [hp, core.result.Result.is_err]

end XwingMlkemCrate
