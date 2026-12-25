/-
The two forms of ML-KEM's `decompress10`: the split one aarch64 runs and the fused one the other
targets run. Both meet the same specification, whose output fixes every coefficient, so the two are
equal (`decompress10_split_eq_fused`).
-/
import MlKemCrate.Proofs.MlKemApi

open Aeneas Aeneas.Std Result

namespace MlKemCrate

/-- A coefficient in `[0, q)` is fixed by its residue. -/
theorem coeff_inj {x y : Std.I16} (hx : 0 ≤ x.val ∧ x.val < 3329) (hy : 0 ≤ y.val ∧ y.val < 3329)
    (h : coeff x = coeff y) : x = y := by
  have h' := congrArg Fin.val h
  simp only [coeff, zq] at h'
  have ex : x.val % 3329 = x.val := Int.emod_eq_of_lt hx.1 hx.2
  have ey : y.val % 3329 = y.val := Int.emod_eq_of_lt hy.1 hy.2
  rw [ex, ey] at h'
  exact IScalar.eq_of_val_eq (by omega)

/-- A polynomial whose coefficients lie in `[0, q)` is fixed by the specification's polynomial. -/
theorem poly_eq_of_polyOf {p r : ml_kem.mlkem.poly.Poly}
    (hp : ∀ i < 256, 0 ≤ (p.val[i]!).val ∧ (p.val[i]!).val < 3329)
    (hr : ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329)
    (h : polyOf p = polyOf r) : p = r := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by rw [p.property, r.property])
  intro i hi _
  have hi' : i < 256 := by rw [p.property] at hi; exact hi
  have hc : coeff (p.val[i]!) = coeff (r.val[i]!) := by
    have := congrArg (fun v => v[i]'hi') h
    simpa only [polyOf, Vector.getElem_ofFn] using this
  have e := coeff_inj (hp i hi') (hr i hi') hc
  rwa [getElem!_pos p.val i hi, getElem!_pos r.val i (by rw [r.property]; exact hi')] at e

/-- The split and the fused `decompress10` are the same function. -/
theorem decompress10_split_eq_fused :
    @ml_kem.mlkem.encode.decompress10_split = @ml_kem.mlkem.encode.decompress10_fused := by
  funext bytes
  obtain ⟨p, hp, hpP, hpR⟩ := eq_ok_of_spec (Encode.decompress10_split_spec bytes)
  obtain ⟨r, hr, hrP, hrR⟩ := eq_ok_of_spec (Encode.decompress10_fused_spec bytes)
  rw [hp, hr, poly_eq_of_polyOf hpR hrR (hpP.trans hrP.symm)]

end MlKemCrate
