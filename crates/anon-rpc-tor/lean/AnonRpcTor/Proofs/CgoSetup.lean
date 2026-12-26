/-
# A CGO hop's key setup at the client

What the client does with an ntor-v3 handshake that negotiated CGO (`Circuit::finish`'s CGO
branch, which `Circuit.finish_cgo` composes): `CgoLayer::new` on the 180 octets of key
material, then `ClientCrypt::push_cgo`. Proposal 359's `ofMaterial` splits the material into
the forward and backward seeds and `KH`.

- `client_new_vrel`: a new client holds no hops.
- `push_cgo_hop_spec`: `push_cgo` adds a CGO hop after the client's hops and marks it.
- `cgo_hop_setup_spec`: a CGO layer built from key material `m` and pushed is the hop
  `ofMaterial m` states, forward and backward, and the binding returned is its `KH`.

By induction on the hops built, a client set up this way holds the hops the key material names,
which is what `client_encrypt_cgo` and `client_decrypt_cgo` take.
-/
import AnonRpcTor.Proofs.CgoClient

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AnonRpcTor.Proofs

/-- `next_hop` on a client with `k < 8` relay hops and no virtual hop hands out `k`. -/
theorem next_hop_relay (c : crypt.ClientCrypt) (hv : c.virtual_hop = none)
    (h8 : c.tor1.val.length + c.cgo.val.length < 8) :
    crypt.ClientCrypt.next_hop c ⦃ r => ∃ n : Usize, r = .Ok n ∧
      n.val = c.tor1.val.length + c.cgo.val.length ⦄ := by
  unfold crypt.ClientCrypt.next_hop crypt.ClientCrypt.hops crypt.ClientCrypt.has_virtual
  simp only [hv, core.option.Option.is_some, core.convert.num.FromUsizeBool.from,
    Option.isSome_none, lift, bind_ok]
  step*
  all_goals (simp_all [crypt.HOPS_MAX]; try scalar_tac)
open AnonRpcTor.Spec.Tor1 (CgoOps MLayer MTag wrapM peelM maskOf tor1s cgos)
open AnonRpcTor.Proofs.Tor1Stack (CgoIface Tor1Iface VRel Rel vrel_length)

/-- A CGO hop after `hops` sets bit `hops.length` of the mask. -/
theorem maskOf_append_cgo {S : Type} (hops : List (MLayer S)) (s : S) :
    maskOf (hops ++ [.cgo s]) = maskOf hops + 2 ^ hops.length := by
  induction hops with
  | nil => simp [maskOf, MLayer.isCgo]
  | cons h hs ih => simp only [List.cons_append, maskOf, ih, List.length_cons, Nat.pow_succ]; ring

/-- `Rel` holds of two lists each with one more item when it holds of the items. -/
theorem Rel.append {α β : Type} {R : α → β → Prop} {ls : List α} {Ls : List β}
    (h : Rel R ls Ls) {x : α} {X : β} (hx : R x X) : Rel R (ls ++ [x]) (Ls ++ [X]) := by
  refine ⟨by simp [h.1], fun j h1 h2 => ?_⟩
  simp only [List.length_append, List.length_singleton] at h1 h2
  by_cases e : j < ls.length
  · rw [List.getElem_append_left e, List.getElem_append_left (h.1 ▸ e)]; exact h.2 j e (h.1 ▸ e)
  · have e1 : j = ls.length := by omega
    subst e1
    simp [h.1, hx]

/-- `push_cgo` with room for a hop adds the layer as a CGO hop after the client's hops. -/
theorem push_cgo_hop_spec {S : Type} (I : Tor1Iface) (J : CgoIface S) (c : crypt.ClientCrypt)
    (l : cgo.CgoLayer) (s : S) (hops : List (MLayer S))
    (hR : VRel I J c.tor1 c.cgo hops) (hm : c.cgo_hops.val = maskOf hops) (h8 : hops.length < 8)
    (hv : c.virtual_hop = none) (hl : J.R l s) :
    crypt.ClientCrypt.push_cgo c l ⦃ r => r.1 = .Ok () ∧
      VRel I J r.2.tor1 r.2.cgo (hops ++ [.cgo s]) ∧
      r.2.cgo_hops.val = maskOf (hops ++ [.cgo s]) ∧ r.2.virtual_hop = none ⦄ := by
  have hlen := vrel_length I J c hops hR
  have hml := AnonRpcTor.Spec.Tor1.maskOf_lt hops
  unfold crypt.ClientCrypt.push_cgo
  apply WP.spec_bind (next_hop_relay c hv (by omega))
  rintro a ⟨n, rfl, hn⟩
  rw [hlen] at hn
  have hr : alloc.vec.Vec.reserve_exact alloc.alloc.Global c.cgo 1#usize = ok c.cgo := by
    simp [alloc.vec.Vec.reserve_exact]; scalar_tac
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hr]
  apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac))
  intro v hv'
  step as ⟨i, hi, _hbv⟩
  have hi2 : i.val = 2 ^ hops.length := by
    rw [hi, hn, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (by
      have : 2 ^ hops.length ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [show U8.size = 256 by simp [U8.size, U8.numBits]]; omega)
  simp only [lift, bind_ok]
  apply (WP.spec_ok _).mpr
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, hv⟩
  · simpa [AnonRpcTor.Spec.Tor1.tor1s_append, AnonRpcTor.Spec.Tor1.tor1s] using hR.1
  · simp only [AnonRpcTor.Spec.Tor1.cgos_append, AnonRpcTor.Spec.Tor1.cgos, hv']
    exact Rel.append hR.2 hl
  · rw [maskOf_append_cgo, UScalar.val_or, hm, hi2, Nat.add_comm, Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt hml 1
    simpa using this.symm

/-- A new client holds no hops. -/
theorem client_new_vrel {S : Type} (I : Tor1Iface) (J : CgoIface S) :
    crypt.ClientCrypt.new ⦃ c => VRel I J c.tor1 c.cgo [] ∧ c.cgo_hops.val = maskOf ([] : List (MLayer S)) ∧
      c.virtual_hop = none ⦄ := by
  simp only [crypt.ClientCrypt.new, WP.spec_ok]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [maskOf, Tor1Stack.Rel, tor1s, cgos]

/-- A CGO hop's key setup: the layer `CgoLayer::new` builds from key material `m`, pushed onto
the client, is the hop whose forward and backward states proposal 359's `ofMaterial m` gives, and
the binding returned is `ofMaterial m`'s `KH`. -/
theorem cgo_hop_setup_spec (P : Prims) (I : Tor1Iface) (c : crypt.ClientCrypt)
    (m : Std.Array Std.U8 180#usize) (hops : List (MLayer (Spec.Cgo.Hop × Spec.Cgo.Hop)))
    (hR : VRel I (cgoIface P) c.tor1 c.cgo hops) (hm : c.cgo_hops.val = maskOf hops)
    (h8 : hops.length < 8) (hv : c.virtual_hop = none) :
    (do
      let (l, kh) ← cgo.CgoLayer.new m
      let r ← crypt.ClientCrypt.push_cgo c l
      ok (r, kh)) ⦃ q => q.1.1 = .Ok () ∧
        VRel I (cgoIface P) q.1.2.tor1 q.1.2.cgo
          (hops ++ [.cgo ((ofMaterial (vec m)).1, (ofMaterial (vec m)).2.1)]) ∧
        q.1.2.cgo_hops.val = maskOf (hops ++ [.cgo ((ofMaterial (vec m)).1, (ofMaterial (vec m)).2.1)]) ∧
        q.1.2.virtual_hop = none ∧ vec q.2 = (ofMaterial (vec m)).2.2 ⦄ := by
  apply WP.spec_bind (layer_new_spec P m)
  rintro ⟨l, kh⟩ ⟨h1, h2⟩
  apply WP.spec_bind (push_cgo_hop_spec I (cgoIface P) c l _ hops hR hm h8 hv h1)
  rintro r ⟨r1, r2, r3, r4⟩
  exact (WP.spec_ok _).mpr ⟨r1, r2, r3, r4, h2⟩

end AnonRpcTor.Cgo
