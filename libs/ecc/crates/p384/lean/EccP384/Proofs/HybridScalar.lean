/-
`src/hybrid.rs`'s `random_scalar` against `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1's
`RandomScalar`, the specification's `P384.nominalGroup.randomScalar`. The draft stops at the first
window whose integer is in `[1, n − 1]`; the code reads every window and keeps the first valid one
by masks. Both take the same windows in the same order, so the code returns the draft's scalar,
and `RejectionSamplingFailed` exactly where the draft raises its exception.
-/
import EccP384.Proofs.Scalar
import Ecc.Spec.NominalGroup

open Aeneas Aeneas.Std Result WP
open Ecc.Spec

namespace ecc_p384

/-! ## Windows -/

/-- A window's integer is a valid scalar, in `[1, n − 1]`. -/
def ValidW (w : Bytes) : Prop := octetsToInteger w ≠ 0 ∧ octetsToInteger w < P384.n

instance (w : Bytes) : Decidable (ValidW w) := by unfold ValidW; infer_instance

theorem octetsToInteger_zeros (k : Nat) (M : Bytes) :
    octetsToInteger (List.replicate k 0 ++ M) = octetsToInteger M := by
  unfold octetsToInteger
  rw [List.foldl_append]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.foldl_cons]; simpa using ih

theorem nscalar_eq : hybrid.NSCALAR = 48#usize := by
  unfold hybrid.NSCALAR field.FIELD_BYTES; rfl

theorem pad_toBytes (w : Slice Std.U8) (i2 : Std.Usize) (hi2 : i2.val = 48 - w.length)
    (hw : w.length ≤ 48) (h) :
    _root_.ecc_field.toBytes ((Array.repeat 48#usize 0#u8).from_slice
      (Slice.from ((Array.repeat 48#usize 0#u8).to_slice.val.setSlice! i2.val w.val) h)).to_slice =
      List.replicate (48 - w.length) 0 ++ _root_.ecc_field.toBytes w := by
  have hwl : w.val.length ≤ 48 := hw
  unfold _root_.ecc_field.toBytes
  simp only [Array.to_slice, Slice.from_val]
  rw [Array.from_slice_val _ _ (by simp)]
  simp only [Slice.from_val, Std.Array.repeat_val, List.setSlice!, Slice.length] at hi2 ⊢
  rw [hi2]
  simp only [List.map_append, List.map_take, List.map_drop, List.map_replicate,
    List.take_replicate, List.drop_replicate, List.length_replicate]
  have h48 : ((48#usize : Std.Usize) : Nat) = 48 := rfl
  have e1 : min (48 - w.val.length) 48 = 48 - w.val.length := by omega
  have e2 : min w.val.length (48 - (48 - w.val.length)) = w.val.length := by omega
  have e3 : 48 - (48 - w.val.length + w.val.length) = 0 := by omega
  have e0 : UInt8.ofNat (0#u8 : Std.U8).val = 0 := rfl
  rw [h48, e1, e2, e3, e0, List.replicate_zero, List.append_nil,
    List.take_of_length_le (by simp)]

/-- `ValidW` of an integer below `n`, as a scalar. -/
theorem ofNat_eq_zero_iff {k : Nat} (hk : k < P384.n) : (Fp.ofNat k : P384.Fn) = 0 ↔ k = 0 := by
  constructor
  · intro h
    have := congrArg Fp.val h
    simp only [Fp.ofNat, Nat.mod_eq_of_lt hk] at this
    rw [this]; rfl
  · rintro rfl; rfl

/-- `window_scalar` on a window of at most 48 octets: a mask set exactly for a valid window, and
then the window's integer as a scalar. -/
theorem window_scalar_spec (w : Slice Std.U8) (hw : w.length ≤ 48) :
    hybrid.window_scalar w ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ ValidW (_root_.ecc_field.toBytes w)) ∧
      ∃ e, ReprS r.1 e ∧
        (r.2.val ≠ 0 → e = Fp.ofNat (octetsToInteger (_root_.ecc_field.toBytes w))) ⦄ := by
  unfold hybrid.window_scalar
  rw [nscalar_eq]
  have hwl : w.val.length ≤ 48 := hw
  step
  step as ⟨i2, hi2⟩
  have hle : (i2 : Nat) ≤ (Array.to_slice (Array.repeat 48#usize 0#u8)).length := by
    simp [Array.to_slice, Slice.length]; scalar_tac
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    Slice.index_mut_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, hle, ↓reduceIte, bind_tc_ok,
    bind_ok]
  step as ⟨s1, hs1⟩
  · simp [Slice.length, Slice.drop, Array.to_slice]; scalar_tac
  subst hs1
  simp only [lift, bind_ok]
  apply spec_bind (from_be_bytesS _ (by simp [Array.to_slice]))
  rintro ⟨sc, below⟩ ⟨hb1, hb2, hb3⟩
  simp only at hb1 hb2 hb3 ⊢
  rw [pad_toBytes s1 i2 (by scalar_tac) hw, octetsToInteger_zeros] at hb2 hb3
  step with is_zeroS sc _ hb3 as ⟨c, hc1, hc2⟩
  step with complement_spec c hc1 as ⟨c1, hc1m, hc1v⟩
  step with _root_.ecc_field.choice_and_spec below c1 hb1 hc1m as ⟨c2, hc2m, hc2v⟩
  refine ⟨hc2m, ?_, ⟨_, hb3, ?_⟩⟩
  · rw [hc2v, hb2]
    unfold ValidW
    by_cases hkn : octetsToInteger (_root_.ecc_field.toBytes s1) < P384.n
    · simp only [hkn, ite_true] at hc2
      have key : c1.val ≠ 0 ↔ octetsToInteger (_root_.ecc_field.toBytes s1) ≠ 0 := by
        rw [ne_eq, hc1v, hc2, ofNat_eq_zero_iff hkn]
      rw [key]; tauto
    · simp [hkn]
  · intro h
    rw [hc2v, hb2] at h
    simp only [h.1, ite_true]

/-! ## `RandomScalar` -/

/-- The first valid window of `rest`, a seed's tail from a window boundary: `none` when no
complete window is left. -/
def firstValid (rest : Bytes) : Option Nat :=
  if rest.length < 48 then none
  else NominalGroup.rejectionSample.go P384.n 48 (rest.take 48) (rest.drop 48)

theorem go_eq (chunk rest : Bytes) :
    NominalGroup.rejectionSample.go P384.n 48 chunk rest =
      if ValidW chunk then some (octetsToInteger chunk) else firstValid rest := by
  rw [NominalGroup.rejectionSample.go]
  unfold ValidW firstValid
  by_cases h : octetsToInteger chunk = 0 ∨ octetsToInteger chunk ≥ P384.n
  · rw [if_pos h, if_neg (by omega)]
    by_cases hr : rest.length < 48
    · simp [hr]
    · simp [hr]
  · rw [if_neg h, if_pos (by omega)]

theorem byteLen_n : Fp.byteLen P384.n = 48 := by decide +kernel

theorem randomScalar_eq (seed : Bytes) :
    P384.nominalGroup.randomScalar seed =
      if ValidW (seed.take 48) then some (octetsToInteger (seed.take 48))
      else firstValid (seed.drop 48) := by
  show NominalGroup.rejectionSample P384.n (Fp.byteLen P384.n) seed = _
  rw [byteLen_n]
  unfold NominalGroup.rejectionSample
  rw [if_neg (by norm_num), go_eq]

/-- `RandomScalar` never returns zero. -/
theorem randomScalar_pos {seed : Bytes} {k : Nat} (hl : seed.length = 48)
    (h : P384.nominalGroup.randomScalar seed = some k) : 0 < k := by
  rw [randomScalar_eq] at h
  split_ifs at h with hv
  · rw [← Option.some.inj h]
    exact Nat.pos_of_ne_zero hv.1
  · simp [firstValid, hl] at h

/-- The loop's state: `found` marks a valid window seen, `scalar` is the first one's value then,
and otherwise the draft's result is the first valid window from `start` on. -/
def LoopInv (seed : Slice Std.U8) (scalar : _root_.ecc_field.element.Fe field.ScalarField 6#usize)
    (found : _root_.ct_choice.choice.Choice) (start : Nat) : Prop :=
  _root_.ecc_field.IsMask found ∧ 48 ≤ start ∧ (start ≤ seed.length ∨ start = 48) ∧
  (∃ e, ReprS scalar e ∧
    (found.val ≠ 0 → P384.nominalGroup.randomScalar (_root_.ecc_field.toBytes seed) = some e.val)) ∧
  (found.val = 0 → P384.nominalGroup.randomScalar (_root_.ecc_field.toBytes seed) =
    firstValid ((_root_.ecc_field.toBytes seed).drop start))

theorem random_scalar_loop_spec (seed : Slice Std.U8) (hlen : seed.length + 48 ≤ Usize.max)
    (scalar : _root_.ecc_field.element.Fe field.ScalarField 6#usize)
    (found : _root_.ct_choice.choice.Choice) (start : Std.Usize)
    (hinv : LoopInv seed scalar found start.val) :
    hybrid.random_scalar_loop seed scalar found start ⦃ r =>
      _root_.ecc_field.IsMask r.2 ∧
      (∃ e, ReprS r.1 e ∧
        (r.2.val ≠ 0 → P384.nominalGroup.randomScalar (_root_.ecc_field.toBytes seed) = some e.val)) ∧
      (r.2.val = 0 → P384.nominalGroup.randomScalar (_root_.ecc_field.toBytes seed) = none) ⦄ := by
  unfold hybrid.random_scalar_loop
  apply loop.spec_decr_nat
    (fun (x : _root_.ecc_field.element.Fe field.ScalarField 6#usize ×
      _root_.ct_choice.choice.Choice × Std.Usize) => seed.length + 48 - x.2.2.val)
    (fun x => LoopInv seed x.1 x.2.1 x.2.2.val)
  · rintro ⟨sc, fd, st⟩ ⟨hfm, h48, hst, ⟨e0, he0, hfo⟩, hfz⟩
    simp only at hfm h48 hst hfo hfz he0 ⊢
    unfold hybrid.random_scalar_loop.body
    rw [nscalar_eq]
    step as ⟨i, hi⟩
    split
    · rename_i hle
      have hle' : st.val + 48 ≤ seed.length := by scalar_tac
      step as ⟨w, hw1, hw2⟩
      step with window_scalar_spec w (by scalar_tac) as ⟨cand, valid, hvm, hvv, ec, hec, hvr⟩
      step with complement_spec fd hfm as ⟨c, hcm, hcv⟩
      step with _root_.ecc_field.choice_and_spec valid c hvm hcm as ⟨tk, htm, htv⟩
      step with selectS sc cand e0 ec he0 hec tk htm as ⟨sc1, hsc1⟩
      step with _root_.ecc_field.choice_or_spec fd valid hfm hvm as ⟨fd1, hf1m, hf1v⟩
      have hwB : _root_.ecc_field.toBytes w =
          ((_root_.ecc_field.toBytes seed).drop st.val).take 48 := by
        simp only [_root_.ecc_field.toBytes, hw1, List.slice, List.map_take, List.map_drop, hi]
        congr 1; omega
      have hdl : ¬ ((_root_.ecc_field.toBytes seed).drop st.val).length < 48 := by
        simp only [_root_.ecc_field.toBytes, List.length_drop, List.length_map]
        have : seed.val.length = seed.length := rfl
        omega
      by_cases hf0 : fd.val = 0
      · by_cases hv : valid.val = 0
        · have htk : tk.val = 0 := by by_contra h; exact (htv.mp h).1 hv
          have hf1 : fd1.val = 0 := by
            by_contra h
            rcases hf1v.mp h with h' | h'
            · exact h' hf0
            · exact h' hv
          rw [if_pos htk] at hsc1
          refine ⟨⟨hf1m, by omega, Or.inl (by omega), ⟨_, hsc1, fun h => absurd hf1 h⟩,
            fun _ => ?_⟩, by omega⟩
          rw [hfz hf0, firstValid, if_neg hdl, go_eq,
            ← hwB, if_neg (fun h => (hvv.mpr h) hv), List.drop_drop, hi]
        · have htk : tk.val ≠ 0 := htv.mpr ⟨hv, fun h => (hcv.mp h) hf0⟩
          have hf1 : fd1.val ≠ 0 := hf1v.mpr (Or.inr hv)
          have hvw := hvv.mp hv
          rw [if_neg htk, hvr hv] at hsc1
          refine ⟨⟨hf1m, by omega, Or.inl (by omega), ⟨_, hsc1, fun _ => ?_⟩,
            fun h => absurd h hf1⟩, by omega⟩
          rw [hfz hf0, firstValid, if_neg hdl, go_eq,
            ← hwB, if_pos hvw]
          simp only [Fp.ofNat, Option.some.injEq]
          exact (Nat.mod_eq_of_lt hvw.2).symm
      · have htk : tk.val = 0 := by
          by_contra h
          exact (htv.mp h).2 (hcv.mpr hf0)
        have hf1 : fd1.val ≠ 0 := hf1v.mpr (Or.inl hf0)
        rw [if_pos htk] at hsc1
        exact ⟨⟨hf1m, by omega, Or.inl (by omega), ⟨_, hsc1, fun _ => hfo hf0⟩,
          fun h => absurd h hf1⟩, by omega⟩
    · rename_i hgt
      have hgt' : seed.length < st.val + 48 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hfm, ⟨e0, he0, hfo⟩, fun hf0 => ?_⟩
      rw [hfz hf0, firstValid, if_pos (by simp [_root_.ecc_field.toBytes, Slice.length] at *; omega)]
  · exact hinv

/-- **`random_scalar` is the draft's `RandomScalar`**: the scalar of the first window in
`[1, n − 1]`, or `RejectionSamplingFailed` where the draft raises its exception. -/
theorem random_scalar_spec (seed : Slice Std.U8) (hlen : seed.length + 48 ≤ Usize.max) :
    hybrid.random_scalar seed ⦃ r =>
      match P384.nominalGroup.randomScalar (_root_.ecc_field.toBytes seed) with
      | none => r = .Err .RejectionSamplingFailed
      | some k => ∃ s e, r = .Ok s ∧ ReprS s e ∧ e.val = k ⦄ := by
  unfold hybrid.random_scalar
  step with guard_set_spec
  rw [nscalar_eq]
  step as ⟨fl, hfl⟩
  step as ⟨w, hw1, hw2⟩
  step with window_scalar_spec w (by scalar_tac) as ⟨sc, fd, hfm, hfv, e0, he0, hfr⟩
  have hwB : _root_.ecc_field.toBytes w = (_root_.ecc_field.toBytes seed).take 48 := by
    simp only [_root_.ecc_field.toBytes, hw1, List.slice, List.map_take, List.map_drop,
      List.drop_zero, Nat.sub_zero, List.take_take, hfl]
    simp [Slice.length, Nat.min_comm]
  rw [hwB] at hfv hfr
  step with random_scalar_loop_spec seed hlen sc fd 48#usize ⟨hfm, le_refl _, Or.inr rfl,
    ⟨e0, he0, fun h => by
      rw [randomScalar_eq, if_pos (hfv.mp h), hfr h]
      simp only [Fp.ofNat, Option.some.injEq]
      exact (Nat.mod_eq_of_lt (hfv.mp h).2).symm⟩, fun h => by
      rw [randomScalar_eq, if_neg (fun h' => (hfv.mpr h') h)]; rfl⟩
    as ⟨sc1, fd1, hm1, e, he, ho1, hz1⟩
  step with to_bool_spec' fd1 as ⟨b, hb⟩
  split
  · rename_i hbt
    have hf : fd1.val ≠ 0 := by simpa [hb] using hbt
    rw [WP.spec_ok, ho1 hf]
    exact ⟨sc1, e, rfl, he, rfl⟩
  · rename_i hbt
    have hf : fd1.val = 0 := by simpa [hb] using hbt
    rw [WP.spec_ok, hz1 hf]

end ecc_p384
