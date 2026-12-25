/-
The relay cell theorems' premises hold of real states: for each top-level theorem, a client or a
layer built by the crate's own constructors meets its premises and the call reaches `ok`, with
`Ok` for `encrypt`. The onion-service layer's examples also take the named premise
`HsSha3.XorInto`.

Every example takes `hcpu`: the CPU has the AES instructions (aes-gcm's opaque `cpuHasAes`). This
build of aes-gcm (aarch64 with the `aes` target feature) has no portable or bitsliced engine:
`Engine::detect` is the Armv8 engine alone, and its key expansion asserts
`aes::armv8::available`. When `cpuHasAes` is false, no engine runs and both constructors panic
(`tor1_layer_new_no_aes`, `HsSha3.hs_layer_new_no_aes`), so no client exists to call. The
bitsliced `Portable` engine is only in the build without the target feature, which aes-gcm
proves without the premise (`AesGcm.CtrAndroid.new128_spec`, `new256_spec`) but the crate's
extraction does not use.
-/
import AnonRpcTor.Proofs.Tor1Virtual

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Tor1Examples

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1 AnonRpcTor.Proofs AnonRpcTor.Proofs.Tor1Stack

/-- A client of one tor1 layer `l` and the virtual hop `v`. -/
def client (l : crypt.Tor1Layer) (v : Option onion.crypt.HsLayer) : crypt.ClientCrypt :=
  { tor1 := alloc.vec.Vec.from [l] (by scalar_tac), cgo := alloc.vec.Vec.new _, cgo_hops := 0#u8,
    virtual_hop := v }

theorem client_tor1 (l : crypt.Tor1Layer) (v : Option onion.crypt.HsLayer) :
    (client l v).tor1.val = [l] := by
  simp [client, alloc.vec.Vec.val, alloc.vec.Vec.from]

theorem client_cgo (l : crypt.Tor1Layer) (v : Option onion.crypt.HsLayer) :
    (client l v).cgo.val = [] := by
  simp [client, alloc.vec.Vec.val, alloc.vec.Vec.from]

theorem rel_one (l : crypt.Tor1Layer) (L : Tor1.Layer) (h : LayerAt l L) : Rel LayerAt [l] [L] :=
  ⟨rfl, fun i h1 _ => by
    have : i = 0 := by simpa using h1
    subst this; exact h⟩

/-- A tor1 layer from `Tor1Layer::new`. -/
theorem tor1_layer (hcpu : aes_gcm.cpuHasAes = true) (material : Std.Array Std.U8 92#usize) :
    ∃ l L, crypt.Tor1Layer.new material = ok l ∧ LayerAt l.1 L :=
  let ⟨r, he, h1, _⟩ := exists_ok_of_spec' (tor1_layer_new_spec hcpu material)
  ⟨r, _, he, h1⟩

/-- An onion-service layer from `HsLayer::new`. -/
theorem hs_layer (hx : HsSha3.XorInto) (hcpu : aes_gcm.cpuHasAes = true)
    (material : Std.Array Std.U8 148#usize) :
    ∃ v b V, onion.crypt.HsLayer.new material = ok (v, b) ∧ HsLayer.HsR (HsSha3.hsIface hx) v V :=
  let ⟨v, b, he, h1, _⟩ := HsSha3.new_spec hx hcpu material
  ⟨v, b, _, he, h1⟩

/-- `Tor1Client.encrypt_spec`: a client of one new tor1 layer encrypts a cell for hop 0. -/
example (hcpu : aes_gcm.cpuHasAes = true) (material : Std.Array Std.U8 92#usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) :
    ∃ l, crypt.Tor1Layer.new material = ok l ∧
      ∃ d c' body', crypt.ClientCrypt.encrypt (client l.1 none) 0#usize ad body =
        ok (.Ok (.Digest d), c', body') := by
  obtain ⟨l, L, he, hL⟩ := tor1_layer hcpu material
  obtain ⟨r, c', b', hr, hm⟩ := Tor1Client.encrypt_spec (client l.1 none) 0#usize ad body [L]
    rfl (client_cgo _ _) rfl (by rw [client_tor1]; exact rel_one _ _ hL) (by simp)
  have hw : ∃ t out hs', wrap ([L].map (·.forward)) (0#usize : Std.Usize).val (nats body.val) =
      some (t, out, hs') := by
    simp [wrap]
  obtain ⟨t, out, hs', hw⟩ := hw
  rw [hw] at hm
  obtain ⟨⟨d, rfl, -⟩, -⟩ := hm
  exact ⟨l, he, d, c', b', hr⟩

/-- `Tor1Client.decrypt_spec`: a client of one new tor1 layer takes a cell. -/
example (hcpu : aes_gcm.cpuHasAes = true) (material : Std.Array Std.U8 92#usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) :
    ∃ l, crypt.Tor1Layer.new material = ok l ∧
      ∃ r c' body', crypt.ClientCrypt.decrypt (client l.1 none) ad body = ok (r, c', body') := by
  obtain ⟨l, L, he, hL⟩ := tor1_layer hcpu material
  obtain ⟨r, c', b', hr, -⟩ := Tor1Client.decrypt_spec (client l.1 none) ad body [L]
    rfl (client_cgo _ _) rfl (by rw [client_tor1]; exact rel_one _ _ hL) (by simp)
  exact ⟨l, he, r, c', b', hr⟩

/-- `HsSha3.originate_spec`: a new onion-service layer originates a cell. -/
example (hx : HsSha3.XorInto) (hcpu : aes_gcm.cpuHasAes = true)
    (material : Std.Array Std.U8 148#usize) (body : Std.Array Std.U8 509#usize) :
    ∃ v b, onion.crypt.HsLayer.new material = ok (v, b) ∧
      ∃ tag v' body', onion.crypt.HsLayer.originate v body = ok (tag, v', body') := by
  obtain ⟨v, b, V, he, hV⟩ := hs_layer hx hcpu material
  obtain ⟨tag, v', b', ho, -⟩ := HsSha3.originate_spec hx v V hV body
  exact ⟨v, b, he, tag, v', b', ho⟩

/-- `HsSha3.decrypt_spec`: a new onion-service layer takes a cell. -/
example (hx : HsSha3.XorInto) (hcpu : aes_gcm.cpuHasAes = true)
    (material : Std.Array Std.U8 148#usize) (body : Std.Array Std.U8 509#usize) :
    ∃ v b, onion.crypt.HsLayer.new material = ok (v, b) ∧
      ∃ o v' body', onion.crypt.HsLayer.decrypt v body = ok (o, v', body') := by
  obtain ⟨v, b, V, he, hV⟩ := hs_layer hx hcpu material
  obtain ⟨o, v', b', ho, -⟩ := HsSha3.decrypt_spec hx v V hV body
  exact ⟨v, b, he, o, v', b', ho⟩

/-- `Tor1Virtual.encrypt_spec`: a client of one new tor1 layer and a new virtual hop encrypts a
cell for the virtual hop, hop 1. -/
example (hx : HsSha3.XorInto) (hcpu : aes_gcm.cpuHasAes = true)
    (m1 : Std.Array Std.U8 92#usize) (m2 : Std.Array Std.U8 148#usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) :
    ∃ l v b, crypt.Tor1Layer.new m1 = ok l ∧ onion.crypt.HsLayer.new m2 = ok (v, b) ∧
      ∃ d c' body', crypt.ClientCrypt.encrypt (client l.1 (some v)) 1#usize ad body =
        ok (.Ok (.Digest d), c', body') := by
  obtain ⟨l, L, he, hL⟩ := tor1_layer hcpu m1
  obtain ⟨v, b, V, hv, hV⟩ := hs_layer hx hcpu m2
  obtain ⟨r, c', b', hr, hm⟩ := Tor1Virtual.encrypt_spec hx (client l.1 (some v)) 1#usize ad body
    [L] V v rfl (client_cgo _ _) rfl hV (by rw [client_tor1]; exact rel_one _ _ hL) (by simp)
  have hw : ∃ t out hs' V', wrapV ([L].map (·.forward)) V (1#usize : Std.Usize).val (nats body.val) =
      some (t, out, hs', V') := by
    simp [wrapV, wrap]
  obtain ⟨t, out, hs', V', hw⟩ := hw
  rw [hw] at hm
  obtain ⟨⟨d, rfl, -⟩, -⟩ := hm
  exact ⟨l, v, b, he, hv, d, c', b', hr⟩

/-- `Tor1Virtual.decrypt_spec`: a client of one new tor1 layer and a new virtual hop takes a
cell. -/
example (hx : HsSha3.XorInto) (hcpu : aes_gcm.cpuHasAes = true)
    (m1 : Std.Array Std.U8 92#usize) (m2 : Std.Array Std.U8 148#usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) :
    ∃ l v b, crypt.Tor1Layer.new m1 = ok l ∧ onion.crypt.HsLayer.new m2 = ok (v, b) ∧
      ∃ r c' body', crypt.ClientCrypt.decrypt (client l.1 (some v)) ad body = ok (r, c', body') := by
  obtain ⟨l, L, he, hL⟩ := tor1_layer hcpu m1
  obtain ⟨v, b, V, hv, hV⟩ := hs_layer hx hcpu m2
  obtain ⟨r, c', b', hr, -⟩ := Tor1Virtual.decrypt_spec hx (client l.1 (some v)) ad body
    [L] V v rfl (client_cgo _ _) rfl hV (by rw [client_tor1]; exact rel_one _ _ hL) (by simp)
  exact ⟨l, v, b, he, hv, r, c', b', hr⟩

end AnonRpcTor.Proofs.Tor1Examples
