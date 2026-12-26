/-
`ClientCrypt::encrypt` and `ClientCrypt::decrypt` (`src/crypt.rs`) over a client of tor1 layers,
against tor-spec's relay cell crypto (`Spec.Crypt`, `Spec.Tor1Stack`), for any layer that meets
`Tor1Iface`.
-/
import AnonRpcTor.Proofs.Tor1Loops

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Tor1Stack

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1 AnonRpcTor.Proofs

theorem relay_hops_eq (c : crypt.ClientCrypt) (h : c.tor1.val.length + c.cgo.val.length ≤ 8) :
    ∃ n : Std.Usize, crypt.ClientCrypt.relay_hops c = ok n ∧
      n.val = c.tor1.val.length + c.cgo.val.length := by
  apply exists_ok_of_spec'
  unfold crypt.ClientCrypt.relay_hops
  step*

theorem is_cgo_zero (c : crypt.ClientCrypt) (hc : c.cgo_hops = 0#u8) (hop : Std.Usize) :
    crypt.ClientCrypt.is_cgo c hop = ok false := by
  unfold crypt.ClientCrypt.is_cgo
  split
  · have hs := U8.ShiftRight_spec c.cgo_hops hop (by simp [crypt.HOPS_MAX] at *; scalar_tac)
    obtain ⟨z, hz, hv⟩ := exists_ok_of_spec' hs
    rw [hz]
    have : z = 0#u8 := by
      apply UScalar.eq_of_val_eq
      rw [hv.1, hc]; simp
    subst this
    simp [lift]
  · rfl

theorem cgo_below_zero (c : crypt.ClientCrypt) (hc : c.cgo_hops = 0#u8) (hop : Std.Usize) :
    crypt.ClientCrypt.cgo_below c hop = ok 0#usize := by
  unfold crypt.ClientCrypt.cgo_below
  have hm : (core.cmp.impls.OrdUsize.min hop crypt.HOPS_MAX).val ≤ 8 := by
    simp [core.cmp.impls.OrdUsize.min, crypt.HOPS_MAX]; split <;> scalar_tac
  obtain ⟨x, hx, hxv⟩ := exists_ok_of_spec' (U32.ShiftLeft_spec 1#u32
    (core.cmp.impls.OrdUsize.min hop crypt.HOPS_MAX) (by omega))
  have hx1 : 1 ≤ x.val := by
    have h1 := hxv.1
    have hs : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    have hsh : (1#u32).val <<< (core.cmp.impls.OrdUsize.min hop crypt.HOPS_MAX).val =
        2 ^ (core.cmp.impls.OrdUsize.min hop crypt.HOPS_MAX).val := by
      simp [Nat.shiftLeft_eq]
    rw [hsh, hs] at h1
    have hp : 2 ^ (core.cmp.impls.OrdUsize.min hop crypt.HOPS_MAX).val ≤ 2 ^ 8 :=
      Nat.pow_le_pow_right (by omega) hm
    have hp1 : 1 ≤ 2 ^ (core.cmp.impls.OrdUsize.min hop crypt.HOPS_MAX).val := Nat.one_le_two_pow
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega
  obtain ⟨y, hy, -⟩ := exists_ok_of_spec' (U32.sub_spec (x := x) (y := 1#u32) (by scalar_tac))
  have hz : (core.convert.num.FromU32U8.from c.cgo_hops &&& y) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp [hc, core.convert.num.FromU32U8.from]
    exact Nat.zero_and _
  simp only [lift, bind_ok, hx, hy, hz, core.num.U32.count_ones]
  congr 1
  apply UScalar.eq_of_val_eq
  simp
  rfl

/-- `originate_at` past the relay hops originates nothing and changes nothing. -/
theorem originate_at_none (c : crypt.ClientCrypt) (hop : Std.Usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (h8 : c.tor1.val.length + c.cgo.val.length ≤ 8)
    (hh : c.tor1.val.length + c.cgo.val.length ≤ hop.val) :
    crypt.ClientCrypt.originate_at c hop ad body = ok (none, c, body) := by
  obtain ⟨n, hn, hnv⟩ := relay_hops_eq c h8
  unfold crypt.ClientCrypt.originate_at
  have : ¬ (hop.val < n.val) := by omega
  simp [hn, this]

/-- `originate_at` on a tor1 hop of a client with no CGO hop: the hop's layer originates. -/
theorem originate_at_tor1 (I : Tor1Iface) (c : crypt.ClientCrypt) (hop : Std.Usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer) (hc : c.cgo_hops = 0#u8)
    (hcg : c.cgo.val = []) (hR : Rel I.R c.tor1.val Ls) (h8 : Ls.length ≤ 8)
    (hh : hop.val < Ls.length) :
    ∃ d l' body', crypt.ClientCrypt.originate_at c hop ad body =
        ok (some (.Digest d),
          { c with tor1 := (alloc.vec.Vec.mk (c.tor1.slice.set_opt hop (some l'))) }, body') ∧
      nats d.val = (sealBody Ls[hop.val].forward.running (nats body.val)).1 ∧
      nats body'.val = (Ls[hop.val].forward.stream.apply
        (sealBody Ls[hop.val].forward.running (nats body.val)).2.1).1 ∧
      I.R l' { Ls[hop.val] with forward := { Hop.adv cellLen Ls[hop.val].forward with
        running := (sealBody Ls[hop.val].forward.running (nats body.val)).2.2 } } := by
  have hlv : hop.val < c.tor1.val.length := by rw [hR.1]; exact hh
  obtain ⟨⟨d, l', b'⟩, ho, h1, h2, h3⟩ := exists_ok_of_spec'
    (I.originate c.tor1.val[hop.val] Ls[hop.val] body (hR.2 _ hlv hh))
  refine ⟨d, l', b', ?_, h1, h2, h3⟩
  obtain ⟨n, hn, hnv⟩ := relay_hops_eq c (by rw [hcg, hR.1]; simpa using h8)
  have : hop.val < n.val := by simp [hcg] at hnv; rw [← hR.1] at hh; omega
  have e2 : (c.tor1.slice.val)[hop.val]? = some c.tor1.val[hop.val] := by
    simp [alloc.vec.Vec.val] at hlv ⊢
  have hsub : hop - 0#usize = ok hop := by
    obtain ⟨z, hz, hzv⟩ := exists_ok_of_spec' (Usize.sub_spec (x := hop) (y := 0#usize) (by simp))
    rw [hz]; congr 1; apply UScalar.eq_of_val_eq; simpa using hzv
  unfold crypt.ClientCrypt.originate_at
  simp [hn, this, cgo_below_zero c hc hop, is_cgo_zero c hc hop, lift, alloc.vec.Vec.deref_mut,
    core.slice.Slice.get_mut, hsub, e2, ho]

theorem sealed_length (r : Tor1.Running) (hw : r.Wide) (body : Std.Array Std.U8 509#usize) :
    (sealBody r (nats body.val)).2.1.length = cellLen := by
  have := (sealBody_keeps r (nats body.val) hw (by simp)).1
  rw [this]; simp

/-- `ClientCrypt::encrypt` on a client of tor1 layers with no CGO and no virtual hop is tor-spec's
origination (`Tor1.wrap`) on the forward states: for a hop it has, the hop's digest, the cell
encrypted by that hop and every hop before it, and the forward states advanced as `wrap` says,
the backward states untouched; `NoSuchHop` and no change for a hop it doesn't have. -/
theorem encrypt_tor1_spec (I : Tor1Iface) (c : crypt.ClientCrypt) (hop : Std.Usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer) (hc : c.cgo_hops = 0#u8)
    (hcg : c.cgo.val = []) (hv : c.virtual_hop = none) (hR : Rel I.R c.tor1.val Ls)
    (h8 : Ls.length ≤ 8) :
    ∃ r c' body', crypt.ClientCrypt.encrypt c hop ad body = ok (r, c', body') ∧
      match wrap (Ls.map (·.forward)) hop.val (nats body.val) with
      | none => r = .Err .NoSuchHop ∧ c' = c ∧ body' = body
      | some (t, out, hs') =>
        (∃ d, r = .Ok (.Digest d) ∧ nats d.val = t) ∧ nats body'.val = out ∧
          c'.cgo = c.cgo ∧ c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
          ∃ Ls', Rel I.R c'.tor1.val Ls' ∧ Ls'.map (·.forward) = hs' ∧
            Ls'.map (·.backward) = Ls.map (·.backward) := by
  have h8' : c.tor1.val.length + c.cgo.val.length ≤ 8 := by rw [hcg, hR.1]; simpa using h8
  obtain ⟨n, hn, hnv⟩ := relay_hops_eq c h8'
  simp only [hcg, List.length_nil, Nat.add_zero, hR.1] at hnv
  rw [wrap_eq]
  by_cases hh : hop.val < Ls.length
  · have hk : (Ls.map (·.forward))[hop.val]? = some Ls[hop.val].forward := by simp [hh]
    rw [hk]
    obtain ⟨d, l', b1, ho, h1, h2, h3⟩ := originate_at_tor1 I c hop ad body Ls hc hcg hR h8 hh
    set L := Ls[hop.val] with hL
    set sb := sealBody L.forward.running (nats body.val) with hsb
    set X : Tor1.Layer := { L with forward := { Hop.adv cellLen L.forward with running := sb.2.2 } }
    have hR1 : Rel I.R (c.tor1.val.set hop.val l') (Ls.set hop.val X) := hR.set hop.val h3
    obtain ⟨v, b2, hl, hb2, Ls', hR', hf, hbk⟩ := encrypt_loop2_spec I hop.val
      (alloc.vec.Vec.mk (c.tor1.slice.set_opt hop (some l'))) b1 hop (Ls.set hop.val X) rfl
      (by simpa using hR1) (by simp; omega)
    refine ⟨.Ok (.Digest d), { c with tor1 := v }, b2, ?_, ⟨d, rfl, h1⟩, ?_, rfl, rfl, rfl, Ls', hR', ?_, ?_⟩
    · unfold crypt.ClientCrypt.encrypt
      simp [guard_set_bind, hn, ho, hc, hl]
    · have hn' : hop.val < (Ls.map (·.forward)).length := by simpa using hh
      rw [hb2, map_set_forward _ _ hh, downThrough_set _ _ _ (le_refl _), h2,
        downThrough_succ _ _ hn']
      simp only [List.getElem_map, ← hL, ← hsb]
    · have hn' : hop.val < (Ls.map (·.forward)).length := by simpa using hh
      rw [hf, map_set_forward _ _ hh, advancedTo_eq _ _ _ hn',
        sealed_length _ (I.wide _ _ (hR.2 _ (by rw [hR.1]; exact hh) hh)) body]
      simp only [List.getElem_map, ← hL, ← hsb]
    · rw [hbk, map_set_backward_of_forward _ _ hh]
  · have hk : (Ls.map (·.forward))[hop.val]? = none := by simp; omega
    rw [hk]
    have ho := originate_at_none c hop ad body h8' (by rw [hcg, hR.1]; simp; omega)
    refine ⟨.Err .NoSuchHop, c, body, ?_, rfl, rfl, rfl⟩
    unfold crypt.ClientCrypt.encrypt
    simp [guard_set_bind, hn, ho, hv, core.option.Option.as_mut]
    rw [← hv]

/-- `ClientCrypt::decrypt` on a client of tor1 layers with no CGO and no virtual hop is tor-spec's
reception (`Tor1.peel`) on the backward states: the hops decrypt the cell in order, the first
that recognizes it is returned with its digest, the body is as the last hop to decrypt it left
it, and the backward states advance as `peel` says, the forward states untouched. -/
theorem decrypt_tor1_spec (I : Tor1Iface) (c : crypt.ClientCrypt) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer) (hc : c.cgo_hops = 0#u8)
    (hcg : c.cgo.val = []) (hv : c.virtual_hop = none) (hR : Rel I.R c.tor1.val Ls)
    (h8 : Ls.length ≤ 8) :
    ∃ r c' body', crypt.ClientCrypt.decrypt c ad body = ok (r, c', body') ∧
      nats body'.val = (peel (Ls.map (·.backward)) (nats body.val)).2.1 ∧
      (match (peel (Ls.map (·.backward)) (nats body.val)).1 with
        | none => r = none
        | some (i, t) => ∃ h d, r = some (h, .Digest d) ∧ h.val = i ∧ nats d.val = t) ∧
      c'.cgo = c.cgo ∧ c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
      ∃ Ls', Rel I.R c'.tor1.val Ls' ∧ Ls'.map (·.forward) = Ls.map (·.forward) ∧
        Ls'.map (·.backward) = (peel (Ls.map (·.backward)) (nats body.val)).2.2 := by
  have h8' : c.tor1.val.length + c.cgo.val.length ≤ 8 := by rw [hcg, hR.1]; simpa using h8
  obtain ⟨n, hn, hnv⟩ := relay_hops_eq c h8'
  simp only [hcg, List.length_nil, Nat.add_zero, hR.1] at hnv
  obtain ⟨s', b', h', g', hl, hb', hm, hcg', hch, hvh, Ls', hR', hf, hbk⟩ :=
    decrypt_loop_spec I ad Ls.length c body n 0#usize 0#usize 0#usize Ls hc hR hnv h8 (by simp)
  have h0 : (0#usize : Std.Usize).val = 0 := by simp
  simp only [h0, List.drop_zero, List.take_zero, List.nil_append, Nat.zero_add] at hb' hm hbk
  have hv' : s'.virtual_hop = none := hvh.trans hv
  have hu : crypt.ClientCrypt.decrypt c ad body = (match g' with
      | none => ok (none, { s' with virtual_hop := none }, b')
      | some t => ok (some (h', t), s', b')) := by
    unfold crypt.ClientCrypt.decrypt
    cases g' <;> simp [guard_set_bind, hn, hl, hv', core.option.Option.as_mut]
  cases hp : (peel (Ls.map (·.backward)) (nats body.val)).1 with
  | none =>
    rw [hp] at hm
    obtain ⟨-, rfl⟩ := hm
    refine ⟨none, { s' with virtual_hop := none }, b', by rw [hu], hb', rfl, hcg', hch, hv.symm,
      Ls', hR', hf, hbk⟩
  | some p =>
    obtain ⟨i, t⟩ := p
    rw [hp] at hm
    obtain ⟨hi, d, rfl, hd⟩ := hm
    exact ⟨some (h', .Digest d), s', b', by rw [hu], hb', ⟨h', d, rfl, by simpa using hi, hd⟩,
      hcg', hch, hvh, Ls', hR', hf, hbk⟩

end AnonRpcTor.Proofs.Tor1Stack
