/-
`to_montgomery` of `src/edwards.rs`: the Montgomery u-coordinate `(1 + y) / (1 - y)` of an
Edwards point, which the x25519 crate's fixed-base X25519 reads off `[k]G` of the
specification's Edwards curve.
-/
import Ecc25519.Proofs.EdwardsDouble

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec Ecc25519.BaseData

/-- The birational map from Edwards25519 to Curve25519 (RFC 7748 §4.1): `u = (1 + y) / (1 − y)`,
with the field's `x / 0 = 0` at the identity. -/
def montU (P : Pt) : F := (1 + P.y) / (1 - P.y)

theorem to_montgomery_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.to_montgomery a ⦃ out => leNat out = (montU P).val ⦄ := by
  obtain ⟨_, Z, hZ, _, hy, hz⟩ := ha
  unfold edwards.EdwardsPoint.to_montgomery
  step with fe_add hz hy as ⟨s, hs⟩
  step with fe_sub hz hy as ⟨d, hd⟩
  step with fe_invert hd as ⟨di, hdi⟩
  step with fe_mul hs hdi as ⟨m, hm⟩
  apply WP.spec_mono (fe_to_bytes_spec hm)
  intro out hout
  rw [hout, montU]
  congr 1
  rw [← div_eq_mul_inv, show Z + P.y * Z = Z * (1 + P.y) by ring,
    show Z - P.y * Z = Z * (1 - P.y) by ring, mul_div_mul_left _ _ hZ]

theorem pt_wipe_spec (a : edwards.EdwardsPoint) : wipe.EdwardsPoint.wipe a ⦃ _ => True ⦄ := by
  unfold wipe.EdwardsPoint.wipe ct_wipe.wipe.Wipe.Blanket.wipe
  simp only [edwards.EdwardsPoint.Insts.Ct_wipeWipePlain]
  unfold edwards.EdwardsPoint.Insts.CoreDefaultDefault.default
  simp

end ecc_25519
