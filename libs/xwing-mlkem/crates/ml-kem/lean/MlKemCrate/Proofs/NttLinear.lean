/-
The inverse NTT commutes with scaling by a constant, because every Gentleman-Sande butterfly is
linear. The code's base multiplication leaves a factor `R⁻¹` that its inverse NTT's factor `R`
cancels, which this lemma lets the proofs move through NTT⁻¹.
-/
import MlKemCrate.Proofs.NttSpec

open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate

theorem poly_map_getElem! (f : Poly) (c : Zq) (k : Nat) :
    (f.map (· * c))[k]! = f[k]! * c := by
  by_cases hk : k < 256
  · simp [getElem!_pos, hk]
  · have h1 : (f.map (· * c))[k]! = default := by simp [getElem!_neg, hk]
    have h2 : f[k]! = default := by simp [getElem!_neg, hk]
    rw [h1, h2]
    let _ : CommRing Zq := Fin.instCommRing q
    show (0 : Zq) = 0 * c
    ring

theorem gsLayer_scale (len : Nat) (z : Nat → Zq) (f : Poly) (c : Zq) :
    gsLayer len z (f.map (· * c)) = (gsLayer len z f).map (· * c) := by
  apply Vector.ext
  intro k hk
  simp only [gsLayer, Vector.getElem_ofFn, Vector.getElem_map, gsVal, poly_map_getElem!]
  let _ : CommRing Zq := Fin.instCommRing q
  split <;> ring

/-- NTT⁻¹ of `f` scaled by `c` is NTT⁻¹ of `f` scaled by `c`. -/
theorem NTTInv_scale (f : Poly) (c : Zq) : NTTInv (f.map (· * c)) = (NTTInv f).map (· * c) := by
  rw [NTTInv_layers, NTTInv_layers]
  simp only [gsLayer_scale, Vector.map_map]
  congr 1
  funext x
  let _ : CommRing Zq := Fin.instCommRing q
  simp only [Function.comp]
  ring

end MlKemCrate
