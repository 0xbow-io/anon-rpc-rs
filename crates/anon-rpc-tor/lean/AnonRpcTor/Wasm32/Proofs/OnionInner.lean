/-
`edwards_y` on wasm32, whose field is the 32-bit one (`radix25`): the host's theorem
(`AnonRpcTor.Proofs.OnionInner.edwards_y_spec`) with its proof replayed over ecc-25519's wasm32
theorems, which the carry cannot do as the host's code names `radix51`.
-/
import AnonRpcTor.Wasm32.Proofs.Lib
import AnonRpcTor.Proofs.OnionInner

open Aeneas Aeneas.Std Result

namespace AnonRpcTor.Wasm32.Proofs.OnionInner

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionInner AnonRpcTor.Proofs AnonRpcTor.Proofs.OnionInner

/-- `edwards_y` is RFC 7748's `y = (u - 1) / (u + 1)` (`edwardsY`). -/
theorem edwards_y_spec (u : Array Std.U8 32#usize) :
    anon_rpc_tor.wasm32.onion.inner.edwards_y u ⦃ r =>
      r.map (fun y => nats y.val) = edwardsY (nats u.val) ⦄ := by
  unfold anon_rpc_tor.wasm32.onion.inner.edwards_y
  step with _root_.ecc_25519.wasm32.fe_from_bytes_spec u as ⟨a, hab, har⟩
  have ha : _root_.ecc_25519.wasm32.Elem a ((Ecc25519.leNat u % 2 ^ 255 : Nat) : Ecc25519.F) :=
    ⟨_root_.ecc_25519.wasm32.bounded_carried hab, har⟩
  try simp only [anon_rpc_tor.wasm32.ecc_25519.field.radix25.FieldElement.ONE, bind_ok]
  step with _root_.ecc_25519.wasm32.fe_add ha _root_.ecc_25519.wasm32.one_elem as ⟨d, hd⟩
  step with _root_.ecc_25519.wasm32.fe_is_zero hd as ⟨c, hc⟩
  step with _root_.ecc_25519.ch_to_bool_spec hc as ⟨b, hb⟩
  unfold edwardsY
  generalize hx : (Ecc.Spec.Fp.ofNat (Ecc.Spec.Ed25519.leInteger ((nats u.val).map UInt8.ofNat) % 2 ^ 255) :
    Ecc.Spec.Ed25519.F) = x
  have hX : Ecc25519.toZ x = ((Ecc25519.leNat u % 2 ^ 255 : Nat) : Ecc25519.F) := by
    rw [← hx, toZ_ofNat', leInteger_nats, ← _root_.ecc_25519.leNat_eq]
  have hz : (x + 1).val = 0 ↔ ((Ecc25519.leNat u % 2 ^ 255 : Nat) : Ecc25519.F) + 1 = 0 := by
    rw [← val_toZ', toZ_add', toZ_one', hX, ZMod.val_eq_zero]
  by_cases hb1 : b = true
  · have h0 := hb.mp hb1
    simp only [hb1, if_true, WP.spec_ok, Option.map_none, hz.mpr h0, if_true]
  · have h0 : ¬ (((Ecc25519.leNat u % 2 ^ 255 : Nat) : Ecc25519.F) + 1 = 0) := fun e => hb1 (hb.mpr e)
    simp only [hb1, Bool.false_eq_true, if_false]
    rw [if_neg (fun e => h0 (hz.mp e))]
    step with _root_.ecc_25519.wasm32.fe_sub ha _root_.ecc_25519.wasm32.one_elem as ⟨s1, hs1⟩
    step with _root_.ecc_25519.wasm32.fe_invert hd as ⟨s2, hs2⟩
    step with _root_.ecc_25519.wasm32.fe_mul hs1 hs2 as ⟨s3, hs3⟩
    step with _root_.ecc_25519.wasm32.fe_to_bytes_spec hs3 as ⟨o, ho⟩
    simp only [WP.spec_ok, Option.map_some, Option.some.injEq]
    apply nats_leOctets
    have e := toZ_div' (x - 1) (x + 1)
    rw [toZ_sub', toZ_add', toZ_one', hX, div_eq_mul_inv] at e
    rw [ho, ← val_toZ']
    exact congrArg ZMod.val e.symm

end AnonRpcTor.Wasm32.Proofs.OnionInner
