import AnonRpcTor.Proofs.CgoLayer
import AesGcm.Proofs.CgoHost
import AesGcm.Proofs.CgoDecHost
import AesGcm.Proofs.CtrHost
import Ct.Proofs.Collections
import AnonRpcTor.Proofs.Octets

/-!
# The CGO layers on this target

`prims` builds the CGO proofs' `Prims` from aes-gcm's theorems on a CPU with the AES
instructions, so `LayerOk (prims …)` and `RelayOk (prims …)` relate the extracted layers to
proposal 359. `Externals` is what the layers take of ct-wipe, ct-choice and the `dit` guard, and
`externals` proves it from those crates' models and ct-choice's theorems.
-/

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Cgo.Host

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash

/-- What the CGO layers take of the crates other than aes-gcm: a wipe of an octet returns, the
`dit` guard is set, and `ct_eq` on 16-octet arrays is equality. -/
structure Externals : Prop where
  wipe : ∀ x : Std.U8, ∃ y,
    anon_rpc_tor.ct_wipe.wipe.Wipe.Blanket.wipe anon_rpc_tor.U8.Insts.Ct_wipeWipePlain x = ok y
  guard : ∃ g, anon_rpc_tor.ecc_field.dit.dit_state.Guard.set = ok g
  ct_eq : ∀ a b : Std.Array Std.U8 16#usize, ∃ c,
    anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default
      (anon_rpc_tor.Array.Insts.Ct_choiceTraitsCtEq 16#usize
        anon_rpc_tor.U8.Insts.Ct_choiceTraitsCtEq) a b = ok c ∧
      _root_.ct_choice.choice.Choice.to_bool c = ok (decide (a = b))

/-- ct-choice's `u8` difference distinguishes octets. -/
theorem u8_distinguishes : ct_choice.Distinguishes (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) :=
  fun a b => ct_choice.u8_ct_difference_spec a b

/-- `ct_eq` on 16-octet arrays, then `to_bool`, is equality. -/
theorem ct_eq_array16 (a b : Std.Array Std.U8 16#usize) : ∃ c,
    anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default
      (anon_rpc_tor.Array.Insts.Ct_choiceTraitsCtEq 16#usize
        anon_rpc_tor.U8.Insts.Ct_choiceTraitsCtEq) a b = ok c ∧
      _root_.ct_choice.choice.Choice.to_bool c = ok (decide (a = b)) := by
  have hd := ct_choice.array_ct_difference_spec _ u8_distinguishes a b
  obtain ⟨d, hd1, hd2⟩ : ∃ d, _root_.ct_choice.Array.Insts.Ct_choiceTraitsCtEq.ct_difference
      (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) a b = ok d ∧ ct_choice.Differs a b d := by
    revert hd
    cases _root_.ct_choice.Array.Insts.Ct_choiceTraitsCtEq.ct_difference
      (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) a b <;> simp [WP.spec_ok, WP.spec_vis, WP.spec_div]
  have hz := ct_choice.from_zero_spec d
  obtain ⟨c, hc1, hc2⟩ : ∃ c, _root_.ct_choice.choice.Choice.from_zero d = ok c ∧
      ct_choice.IsChoice c (d.val == 0) := by
    revert hz
    cases _root_.ct_choice.choice.Choice.from_zero d <;> simp [WP.spec_ok, WP.spec_vis, WP.spec_div]
  refine ⟨c, ?_, ?_⟩
  · simp [anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default,
      Array.Insts.Ct_choiceTraitsCtEq.ct_difference, hd1, hc1]
  · apply AnonRpcTor.Proofs.eq_ok_of_spec
    apply WP.spec_mono (ct_choice.to_bool_spec c _ hc2)
    intro r hr
    rw [hr]
    unfold ct_choice.Differs at hd2
    by_cases h : a = b <;> simp_all

/-- The models of ct-wipe and the `dit` guard, and ct-choice's theorems, give `Externals`. -/
theorem externals : Externals where
  wipe _ := ⟨_, rfl⟩
  guard := ⟨_, rfl⟩
  ct_eq := ct_eq_array16

theorem encBc_eq (key : Std.Array Std.U8 16#usize) :
    Gcm.aesCiph Aes.aes128 (AesGcm.CtrHost.key128 key) = encBc (blk key) := rfl

/-- The CGO primitives on a CPU with the AES instructions. This package extracts the aarch64
build with the `aes` target feature, where `aes::armv8::available` is the constant `true`, so
every run has `cpuHasAes`; the model leaves it opaque. That build has no other engine: were
`cpuHasAes` false, `Aes128Dec::new` and `Aes128Ctr::new` would fail the Armv8 key expansion's
assert, so the premise stays. The run-time choice of engine, with the bitsliced `Portable` one
where the CPU lacks the instructions, is the Android build's, and aes-gcm proves both engines
there with no CPU premise (`AesGcm.Cgo.Android`, `AesGcm.CtrAndroid`). -/
def prims (hcpu : aes_gcm.cpuHasAes = true) : Prims where
  EncKeyed := AesGcm.Cgo.Host.EncKeyed
  DecKeyed := AesGcm.Cgo.Host.DecKeyed
  UhfKeyed := AesGcm.Cgo.Host.PolyvalKeyed
  CtrAt c K T1 o := AesGcm.CtrHost.CtrState c (encBc K) T1 o
  enc_new key := AesGcm.Cgo.Host.enc_new_spec key
  enc e K h x := AesGcm.Cgo.Host.encrypt_spec e K h x
  dec_new key := AesGcm.Cgo.Host.dec_new_spec hcpu key
  dec d K h x := AesGcm.Cgo.Host.decrypt_spec d K h x
  uhf_new N hN h := AesGcm.Cgo.Host.polyval_new_spec N hN h
  hash_padded u H hu lead rest := AesGcm.Cgo.Host.hash_padded_spec u H hu lead rest
  hash_one u H hu block := AesGcm.Cgo.Host.hash_one_spec u H hu block
  ctr_new key iv := by
    have h := AesGcm.CtrHost.new128_spec hcpu key iv
    rw [encBc_eq] at h
    exact h
  ctr_restart c K T1 o h iv := AesGcm.CtrHost.restart_spec c (encBc K) T1 o h iv
  ctr_apply c K T1 o h data := AesGcm.CtrHost.apply_spec c (encBc K) T1 o h data
  wipe := externals.wipe
  guard := externals.guard
  ct_eq := externals.ct_eq

end AnonRpcTor.Cgo.Host
