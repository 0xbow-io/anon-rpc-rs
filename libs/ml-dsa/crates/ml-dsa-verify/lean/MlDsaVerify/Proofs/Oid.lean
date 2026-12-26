/-
`src/params.rs`'s `oid` and `from_oid` against RFC 9881 §2's algorithm identifiers.
-/
import MlDsaVerify.Proofs.Sample
import MlDsaVerify.Proofs.ParamsMatch
import MlDsa.Spec.Rfc9881

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

instance : Inhabited params.ParameterSet := ⟨.MlDsa44⟩

/-- The FIPS 204 parameter set a Rust `ParameterSet` names. -/
def psSpec : params.ParameterSet → ParamSet
  | .MlDsa44 => MLDSA44
  | .MlDsa65 => MLDSA65
  | .MlDsa87 => MLDSA87

theorem bytesOf_inj (a b : List Std.U8) (h : bytesOf a = bytesOf b) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons y ys => simp [bytesOf] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesOf] at h
    | cons y ys =>
      simp only [bytesOf, List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hx : x.val = y.val := by
        have := congrArg UInt8.toNat h1
        simpa [UInt8.toNat_ofNat', Nat.mod_eq_of_lt x.hBounds, Nat.mod_eq_of_lt y.hBounds] using this
      rw [UScalar.eq_of_val_eq hx, ih ys h2]

/-- `ParameterSet::oid` is RFC 9881 §2's DER encoding of the parameter set's identifier. -/
theorem oid_spec (ps : params.ParameterSet) :
    ∃ a, params.ParameterSet.oid ps = ok a ∧ Rfc9881.oid (psSpec ps) = some (bytesOf a.val) := by
  cases ps <;> exact ⟨_, rfl, by decide⟩

theorem oid_ne (ps ps' : params.ParameterSet) (h : ps ≠ ps') (a a' : Array Std.U8 11#usize)
    (ha : params.ParameterSet.oid ps = ok a) (ha' : params.ParameterSet.oid ps' = ok a') :
    a.val ≠ a'.val := by
  cases ps <;> cases ps' <;> simp only [params.ParameterSet.oid, Result.ok.injEq] at ha ha' <;>
    subst ha ha' <;> first | exact absurd rfl h | decide

/-- `ParameterSet::from_oid` returns the parameter set whose RFC 9881 identifier is `der`, and
`None` when no parameter set's is. -/
theorem from_oid_spec (der : Slice Std.U8) :
    params.ParameterSet.from_oid der ⦃ r => ∀ ps,
      r = some ps ↔ Rfc9881.oid (psSpec ps) = some (bytesOf der.val) ⦄ := by
  have key : ∀ ps, Rfc9881.oid (psSpec ps) = some (bytesOf der.val) ↔
      ∃ a, params.ParameterSet.oid ps = ok a ∧ a.val = der.val := by
    intro ps
    obtain ⟨a, ha, hs⟩ := oid_spec ps
    rw [hs]
    constructor
    · intro e; exact ⟨a, ha, bytesOf_inj _ _ (Option.some.inj e)⟩
    · rintro ⟨a', ha', e⟩; rw [ha] at ha'; rw [Result.ok_injective ha', e]
  unfold params.ParameterSet.from_oid params.ParameterSet.from_oid_loop
  generalize hsets : Array.make 3#usize [params.ParameterSet.MlDsa44,
    params.ParameterSet.MlDsa65, params.ParameterSet.MlDsa87] _ = sets
  have hsl : sets.val.length = 3 := sets.property
  have hall : ∀ ps, ∃ t < 3, sets.val[t]! = ps := by
    intro ps; cases ps
    · exact ⟨0, by omega, by rw [← hsets]; rfl⟩
    · exact ⟨1, by omega, by rw [← hsets]; rfl⟩
    · exact ⟨2, by omega, by rw [← hsets]; rfl⟩
  apply loop.spec_decr_nat (fun (i : Std.Usize) => 3 - i.val)
    (fun i => i.val ≤ 3 ∧ ∀ t < i.val, ∀ a, params.ParameterSet.oid (sets.val[t]!) = ok a →
      a.val ≠ der.val)
  · rintro i ⟨hi, hne⟩
    unfold params.ParameterSet.from_oid_loop.body
    simp only [lift, bind_ok, Slice.len, Array.val_to_slice]
    split
    · rename_i hlt
      have hlt' : i.val < 3 := by simp at hlt; scalar_tac
      rw [index_usize_eq _ _ (by omega), bind_ok]
      obtain ⟨a, ha, -⟩ := oid_spec (sets.val[i.val]!)
      rw [ha, bind_ok]
      step with core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 _ der
        (fun x y => by simp [WP.spec_ok]) as ⟨b, hb⟩
      split
      · rename_i hbt
        rw [WP.spec_ok]
        have hav : a.val = der.val := by
          have := congrArg Slice.val (hb.1 hbt); rw [← this, Array.val_to_slice]
        intro ps
        rw [key]
        constructor
        · rintro ⟨⟩; exact ⟨a, ha, hav⟩
        · rintro ⟨a', ha', e⟩
          by_contra hps
          have hps' : sets.val[i.val]! ≠ ps := fun e' => hps (by rw [e'])
          exact oid_ne _ _ hps' a a' ha ha' (by rw [hav, e])
      · rename_i hbf
        step as ⟨i2, hi2⟩
        refine ⟨by omega, fun t ht a' ha' => ?_, by omega⟩
        by_cases e : t = i.val
        · subst e; rw [ha] at ha'; cases Result.ok_injective ha'
          intro hv; apply hbf; apply hb.2
          exact Slice.ext _ _ (by rw [Array.val_to_slice, hv])
        · exact hne t (by omega) a' ha'
    · rename_i hge
      have h3 : i.val = 3 := by simp at hge; scalar_tac
      rw [WP.spec_ok]
      intro ps
      rw [key]
      constructor
      · intro h; cases h
      · rintro ⟨a, ha, e⟩
        obtain ⟨t, ht, hts⟩ := hall ps
        exact absurd e (hne t (by omega) a (by rw [hts]; exact ha))
  · exact ⟨by simp, fun t ht => by simp at ht⟩

end MlDsaVerify
