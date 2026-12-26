/-
The layer loops of `ClientCrypt::encrypt` and `decrypt` (`src/crypt.rs`) over a tor1 client, for
any layer that meets `Tor1Iface`: what one tor1 layer's forward cipher, `Tor1Layer::originate`
and `Tor1Layer::unwrap` do, as tor-spec says (`Spec.Crypt`). `Proofs.Tor1Layer` proves the
interface for the extracted layer over SHA-1 and AES-128-CTR.

- `encrypt_loop2_spec` (and `encrypt_loop0_spec`, the same loop after the virtual hop): the loop
  from `inner` down to 0 adds the forward layers of hops `inner - 1`, …, `0` in that order
  (`Tor1.downThrough`) and advances each of their forward ciphers by a cell.
- `decrypt_loop_spec`: with no CGO hop the loop from hop `j` on is `Tor1.peel` of the backward
  states from `j` on, the hop it finds counted from 0.
-/
import AnonRpcTor.Proofs.Octets
import AnonRpcTor.Spec.Tor1Stack

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Tor1Stack

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1 AnonRpcTor.Proofs

/-- The octets of a cell body. -/
abbrev cellLen : Nat := 509

/-- What the stack needs of one tor1 layer. `R l L` says the extracted layer `l` holds the spec
layer `L`; each operation the stack calls does what tor-spec says and keeps `R`. -/
structure Tor1Iface where
  R : crypt.Tor1Layer → Tor1.Layer → Prop
  /-- The forward cipher adds its keystream to a cell and moves past it. -/
  fwd : ∀ l L (s : Slice Std.U8), R l L → s.length = cellLen →
    aes_gcm.ctr.Ctr.apply l.forward.cipher s ⦃ r =>
      nats r.2.val = (L.forward.stream.apply (nats s.val)).1 ∧
      R { l with forward := { l.forward with cipher := r.1 } }
        { L with forward := L.forward.adv cellLen } ⦄
  /-- Every forward running digest covers the four octets of the `Digest` field. -/
  wide : ∀ l L, R l L → L.forward.running.Wide
  /-- `Tor1Layer::originate` seals the cell with the forward running digest and encrypts it. -/
  originate : ∀ l L (body : Std.Array Std.U8 509#usize), R l L →
    crypt.Tor1Layer.originate l body ⦃ r =>
      nats r.1.val = (sealBody L.forward.running (nats body.val)).1 ∧
      nats r.2.2.val =
        (L.forward.stream.apply (sealBody L.forward.running (nats body.val)).2.1).1 ∧
      R r.2.1 { L with forward :=
        { Hop.adv cellLen L.forward with running := (sealBody L.forward.running (nats body.val)).2.2 } } ⦄
  /-- `Tor1Layer::unwrap` decrypts the cell with the backward cipher and checks recognition. -/
  unwrap : ∀ l L (body : Std.Array Std.U8 509#usize), R l L →
    crypt.Tor1Layer.unwrap l body ⦃ r =>
      nats r.2.2.val = (L.backward.stream.apply (nats body.val)).1 ∧
      r.1.map (fun t => nats t.val) =
        (recognize L.backward.running (L.backward.stream.apply (nats body.val)).1).1 ∧
      R r.2.1 { L with backward :=
        { Hop.adv cellLen L.backward with
          running := (recognize L.backward.running (L.backward.stream.apply (nats body.val)).1).2 } } ⦄

/-- Two lists related item by item. -/
def Rel {α β : Type} (R : α → β → Prop) (ls : List α) (Ls : List β) : Prop :=
  ls.length = Ls.length ∧ ∀ i (h1 : i < ls.length) (h2 : i < Ls.length), R ls[i] Ls[i]

theorem Rel.set {α β : Type} {R : α → β → Prop} {ls : List α} {Ls : List β} (h : Rel R ls Ls)
    (i : Nat) {x : α} {X : β} (hx : R x X) : Rel R (ls.set i x) (Ls.set i X) := by
  refine ⟨by simp [h.1], fun j h1 h2 => ?_⟩
  simp only [List.getElem_set]
  by_cases e : i = j
  · simp [e, hx]
  · simp only [e, ↓reduceIte]
    exact h.2 j (by simpa using h1) (by simpa using h2)

/-- The cell body's octets have the cell's length. -/
@[simp] theorem nats_body_length (b : Std.Array Std.U8 509#usize) : (nats b.val).length = cellLen := by
  simp

/-- Setting the constant-time guard returns it (`External/Relay.lean`), so the code after it runs. -/
@[simp] theorem guard_set_bind {α : Type} (f : ecc_field.dit.dit_state.Guard → Result α) :
    (do let g ← ecc_field.dit.dit_state.Guard.set; f g) = f () :=
  bind_ok _ _

theorem exists_ok_of_spec' {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ y => P y ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

theorem map_set_forward (Ls : List Tor1.Layer) (n : Nat) (hn : n < Ls.length) (h : Tor1.Hop) :
    (Ls.set n { Ls[n] with forward := h }).map (·.forward) = (Ls.map (·.forward)).set n h := by
  simp [List.map_set]

theorem map_set_backward_of_forward (Ls : List Tor1.Layer) (n : Nat) (hn : n < Ls.length)
    (h : Tor1.Hop) :
    (Ls.set n { Ls[n] with forward := h }).map (·.backward) = Ls.map (·.backward) := by
  rw [List.map_set]
  have e : Ls[n].backward = (Ls.map (·.backward))[n]'(by simpa using hn) := by simp
  simp only [e, List.set_getElem_self]

theorem map_set_backward (Ls : List Tor1.Layer) (n : Nat) (hn : n < Ls.length) (h : Tor1.Hop) :
    (Ls.set n { Ls[n] with backward := h }).map (·.backward) = (Ls.map (·.backward)).set n h := by
  simp [List.map_set]

theorem map_set_forward_of_backward (Ls : List Tor1.Layer) (n : Nat) (hn : n < Ls.length)
    (h : Tor1.Hop) :
    (Ls.set n { Ls[n] with backward := h }).map (·.forward) = Ls.map (·.forward) := by
  rw [List.map_set]
  have e : Ls[n].forward = (Ls.map (·.forward))[n]'(by simpa using hn) := by simp
  simp only [e, List.set_getElem_self]

theorem encrypt_loop2_unfold (v : alloc.vec.Vec crypt.Tor1Layer) (body : Std.Array Std.U8 509#usize)
    (inner : Std.Usize) :
    crypt.ClientCrypt.encrypt_loop2 v body inner = (do
      let r ← crypt.ClientCrypt.encrypt_loop2.body v body inner
      match r with
      | ControlFlow.cont (v1, b1, i1) => crypt.ClientCrypt.encrypt_loop2 v1 b1 i1
      | ControlFlow.done y => ok y) := by
  unfold crypt.ClientCrypt.encrypt_loop2
  rw [loop]
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => obtain ⟨a, b, c⟩ := x; rfl
  | done => rfl

theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons h t ih => cases i <;> simp [List.set_opt, ih]

@[simp] theorem vec_set_opt_val {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (x : α) :
    ({ slice := v.slice.set_opt i (some x) } : alloc.vec.Vec α).val = v.val.set i.val x := by
  simp [alloc.vec.Vec.val, list_set_opt_some]

theorem vec_slice_getElem? {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (n : Nat)
    (hi : i.val = n) (hn : n < v.val.length) : v.slice[i]? = some v.val[n] := by
  subst hi
  simp [alloc.vec.Vec.val] at hn ⊢

theorem usize_sub_one (x : Std.Usize) (n : Nat) (h : x.val = n + 1) :
    ∃ y : Std.Usize, x - 1#usize = ok y ∧ y.val = n := by
  have hs := Std.Usize.sub_spec (x := x) (y := 1#usize) (by simp; omega)
  obtain ⟨y, hy, hv⟩ := exists_ok_of_spec' hs
  exact ⟨y, hy, by simp at hv; omega⟩

theorem from_slice_nats (body : Std.Array Std.U8 509#usize) (s : Slice Std.U8)
    (h : (nats s.val).length = cellLen) : nats (Array.from_slice body s).val = nats s.val := by
  have : s.val.length = 509 := by simpa using h
  rw [Array.from_slice_val _ _ (by simpa using this)]

/-- The loop of `encrypt` with no CGO hop, from `inner` down to 0. -/
theorem encrypt_loop2_spec (I : Tor1Iface) (n : Nat) :
    ∀ (v : alloc.vec.Vec crypt.Tor1Layer) (body : Std.Array Std.U8 509#usize) (inner : Std.Usize)
      (Ls : List Tor1.Layer), inner.val = n → Rel I.R v.val Ls → n ≤ Ls.length →
    ∃ v' body', crypt.ClientCrypt.encrypt_loop2 v body inner = ok (v', body') ∧
      nats body'.val = downThrough (Ls.map (·.forward)) n (nats body.val) ∧
      ∃ Ls', Rel I.R v'.val Ls' ∧ Ls'.map (·.forward) = advFirst cellLen n (Ls.map (·.forward)) ∧
        Ls'.map (·.backward) = Ls.map (·.backward) := by
  induction n with
  | zero =>
    intro v body inner Ls hi hR _
    refine ⟨v, body, ?_, by simp [downThrough], Ls, hR, by simp [advFirst], rfl⟩
    rw [encrypt_loop2_unfold]
    unfold crypt.ClientCrypt.encrypt_loop2.body
    have : ¬ (inner > 0#usize) := by scalar_tac
    simp [this]
  | succ n ih =>
    intro v body inner Ls hi hR hn
    have hlt : n < Ls.length := by omega
    have hlv : n < v.val.length := by rw [hR.1]; exact hlt
    have hpos : inner > 0#usize := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := usize_sub_one inner n hi
    obtain ⟨⟨c, s2⟩, hap, h1, h2⟩ := exists_ok_of_spec'
      (I.fwd v.val[n] Ls[n] body.to_slice (hR.2 n hlv hlt) (by simp [Array.to_slice]))
    have hb : crypt.ClientCrypt.encrypt_loop2.body v body inner =
        ok (.cont (alloc.vec.Vec.mk (v.slice.set_opt i1
          (some { v.val[n] with forward := { v.val[n].forward with cipher := c } })),
          Array.from_slice body s2, i1)) := by
      unfold crypt.ClientCrypt.encrypt_loop2.body
      simp only [hpos, ↓reduceIte, hi1, bind_ok, lift, alloc.vec.Vec.deref_mut,
        core.slice.Slice.get_mut]
      have e2 : (v.slice.val)[i1.val]? = some v.val[n] := by
        subst hi1v; simp [alloc.vec.Vec.val] at hlv ⊢
      simp [e2, Array.to_slice_mut, hap]
    have hR1 := hR.set n h2
    obtain ⟨v', body', hl, hb', Ls', hR', hf, hbk⟩ := ih (alloc.vec.Vec.mk (v.slice.set_opt i1
          (some { v.val[n] with forward := { v.val[n].forward with cipher := c } })))
      (Array.from_slice body s2) i1
      (Ls.set n { Ls[n] with forward := Hop.adv cellLen Ls[n].forward }) hi1v
      (by simpa [hi1v] using hR1) (by simp; omega)
    have hn' : n < (Ls.map (·.forward)).length := by simpa using hlt
    refine ⟨v', body', ?_, ?_, Ls', hR', ?_, ?_⟩
    · rw [encrypt_loop2_unfold, hb, bind_ok]
      exact hl
    · rw [hb', map_set_forward _ _ hlt, downThrough_set _ _ _ (le_refl n),
        downThrough_succ _ _ hn', from_slice_nats _ _ (by rw [h1]; simp)]
      simp [h1, Array.to_slice]
    · rw [hf, map_set_forward _ _ hlt]
      have e : Hop.adv cellLen Ls[n].forward = Hop.adv cellLen (Ls.map (·.forward))[n] := by simp
      rw [e, advFirst_set_succ _ _ _ hn']
    · rw [hbk, map_set_backward_of_forward _ _ hlt]

/-- The loop of `encrypt` after the virtual hop is the same loop. -/
theorem encrypt_loop0_eq : crypt.ClientCrypt.encrypt_loop0 = crypt.ClientCrypt.encrypt_loop2 := by
  funext v b i
  unfold crypt.ClientCrypt.encrypt_loop0 crypt.ClientCrypt.encrypt_loop2
    crypt.ClientCrypt.encrypt_loop0.body crypt.ClientCrypt.encrypt_loop2.body
  rfl

theorem decrypt_loop_unfold (self : crypt.ClientCrypt) (ad : Std.U8) (body : Std.Array Std.U8 509#usize)
    (relay_hops cgo_index tor1_index hop : Std.Usize) (tag : Option crypt.SendmeTag) :
    crypt.ClientCrypt.decrypt_loop self ad body relay_hops cgo_index tor1_index hop tag = (do
      let r ← crypt.ClientCrypt.decrypt_loop.body ad relay_hops self body cgo_index tor1_index hop tag
      match r with
      | ControlFlow.cont (s1, b1, c1, t1, h1, g1) =>
        crypt.ClientCrypt.decrypt_loop s1 ad b1 relay_hops c1 t1 h1 g1
      | ControlFlow.done y => ok y) := by
  unfold crypt.ClientCrypt.decrypt_loop
  rw [loop]
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => obtain ⟨a, b, c, d, e, f⟩ := x; rfl
  | done => rfl

theorem usize_add_one (x : Std.Usize) (h : x.val < 8) :
    ∃ y : Std.Usize, x + 1#usize = ok y ∧ y.val = x.val + 1 := by
  have hs := Std.Usize.add_spec (x := x) (y := 1#usize) (by scalar_tac)
  obtain ⟨y, hy, hv⟩ := exists_ok_of_spec' hs
  exact ⟨y, hy, by simp at hv; omega⟩

/-- The loop of `decrypt` with no CGO hop, from hop `hop` on: `Tor1.peel` of the backward states
from `hop` on, the hop it finds counted from `hop`. -/
theorem decrypt_loop_spec (I : Tor1Iface) (ad : Std.U8) (k : Nat) :
    ∀ (self : crypt.ClientCrypt) (body : Std.Array Std.U8 509#usize)
      (relay_hops cgo_index tor1_index hop : Std.Usize) (Ls : List Tor1.Layer),
      self.cgo_hops = 0#u8 → Rel I.R self.tor1.val Ls → relay_hops.val = Ls.length →
      Ls.length ≤ 8 → hop.val + k = Ls.length →
    ∃ self' body' hop' tag',
      crypt.ClientCrypt.decrypt_loop self ad body relay_hops cgo_index tor1_index hop none =
        ok (self', body', hop', tag') ∧
      nats body'.val = (peel ((Ls.map (·.backward)).drop hop.val) (nats body.val)).2.1 ∧
      (match (peel ((Ls.map (·.backward)).drop hop.val) (nats body.val)).1 with
        | none => hop'.val = Ls.length ∧ tag' = none
        | some (i, t) => hop'.val = hop.val + i ∧
            ∃ d : Std.Array Std.U8 20#usize, tag' = some (.Digest d) ∧ nats d.val = t) ∧
      self'.cgo = self.cgo ∧ self'.cgo_hops = self.cgo_hops ∧ self'.virtual_hop = self.virtual_hop ∧
      ∃ Ls', Rel I.R self'.tor1.val Ls' ∧ Ls'.map (·.forward) = Ls.map (·.forward) ∧
        Ls'.map (·.backward) = (Ls.map (·.backward)).take hop.val ++
          (peel ((Ls.map (·.backward)).drop hop.val) (nats body.val)).2.2 := by
  induction k with
  | zero =>
    intro self body relay_hops cgo_index tor1_index hop Ls hc hR hr h8 hk
    refine ⟨self, body, hop, none, ?_, ?_, ?_, rfl, rfl, rfl, Ls, hR, rfl, ?_⟩
    · rw [decrypt_loop_unfold]
      unfold crypt.ClientCrypt.decrypt_loop.body
      have : ¬ (hop < relay_hops) := by scalar_tac
      simp [this]
    · simp [show hop.val = Ls.length by omega, peel]
    · simp [show hop.val = Ls.length by omega, peel]
    · simp [show hop.val = Ls.length by omega, peel]
  | succ k ih =>
    intro self body relay_hops cgo_index tor1_index hop Ls hc hR hr h8 hk
    have hlt : hop.val < Ls.length := by omega
    have hlv : hop.val < self.tor1.val.length := by rw [hR.1]; exact hlt
    have hpos : hop < relay_hops := by scalar_tac
    obtain ⟨⟨o1, l1, b1⟩, hun, h1, h2, h3⟩ := exists_ok_of_spec'
      (I.unwrap self.tor1.val[hop.val] Ls[hop.val] body (hR.2 _ hlv hlt))
    have e2 : (self.tor1.slice.val)[hop.val]? = some self.tor1.val[hop.val] := by
      simp [alloc.vec.Vec.val] at hlv ⊢
    set L := Ls[hop.val] with hL
    set ap := L.backward.stream.apply (nats body.val) with hap
    set rc := recognize L.backward.running ap.1 with hrc
    have hdrop : (Ls.map (·.backward)).drop hop.val =
        L.backward :: (Ls.map (·.backward)).drop (hop.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp [hL]
    have hsnd : ap.2 = (Hop.adv cellLen L.backward).stream := by
      simp [hap, stream_apply_snd, Hop.adv]
    let self1 : crypt.ClientCrypt :=
      { self with tor1 := (alloc.vec.Vec.mk (self.tor1.slice.set_opt hop (some l1))) }
    have hR1 : Rel I.R self1.tor1.val (Ls.set hop.val { L with backward :=
        { Hop.adv cellLen L.backward with running := rc.2 } }) := by
      simpa [self1] using hR.set hop.val h3
    cases o1 with
    | some d =>
      have hb : crypt.ClientCrypt.decrypt_loop.body ad relay_hops self body cgo_index tor1_index hop none =
          ok (.done (self1, b1, hop, some (.Digest d))) := by
        unfold crypt.ClientCrypt.decrypt_loop.body crypt.ClientCrypt.unwrap_at
        simp [hpos, hc, lift, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut, e2, hun,
          core.option.Option.is_some, self1]
      obtain ⟨t, ht, hrc1⟩ : ∃ t, rc.1 = some t ∧ nats d.val = t := by
        simp only [Option.map_some] at h2
        exact ⟨_, h2.symm, rfl⟩
      have hpeel : peel ((Ls.map (·.backward)).drop hop.val) (nats body.val) =
          (some (0, t), ap.1, { stream := ap.2, running := rc.2 } :: (Ls.map (·.backward)).drop (hop.val + 1)) := by
        rw [hdrop, peel_cons]
        rw [← hap, ← hrc]
        obtain ⟨o, r⟩ := rc
        simp only at ht
        subst ht
        rfl
      refine ⟨self1, b1, hop, some (.Digest d), ?_, ?_, ?_, rfl, rfl, rfl, _, hR1, ?_, ?_⟩
      · rw [decrypt_loop_unfold, hb, bind_ok]
      · rw [hpeel, h1]
      · rw [hpeel]; exact ⟨by simp, d, rfl, hrc1⟩
      · rw [map_set_forward_of_backward _ _ hlt]
      · rw [map_set_backward _ _ hlt, hpeel, List.set_eq_take_append_cons_drop,
          hsnd]
        simp [hlt]
    | none =>
      obtain ⟨hop1, hh1, hh1v⟩ := usize_add_one hop (by omega)
      have hb : crypt.ClientCrypt.decrypt_loop.body ad relay_hops self body cgo_index tor1_index hop none =
          ok (.cont (self1, b1, cgo_index, tor1_index, hop1, none)) := by
        unfold crypt.ClientCrypt.decrypt_loop.body crypt.ClientCrypt.unwrap_at
        simp [hpos, hc, lift, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut, e2, hun,
          core.option.Option.is_some, self1, hh1]
      have hrc1 : rc.1 = none := by simpa using h2.symm
      have hrun : rc.2 = L.backward.running := by
        rw [hrc, recognize_snd]; simp [← hrc, hrc1]
      obtain ⟨s', b', h', g', hl, hb', hm, hcg, hch, hvh, Ls', hR', hf, hbk⟩ :=
        ih self1 b1 relay_hops cgo_index tor1_index hop1 _ hc hR1 (by simp [hr]) (by simpa using h8)
          (by simp; omega)
      have hdrop1 : ((Ls.set hop.val { L with backward :=
            { Hop.adv cellLen L.backward with running := rc.2 } }).map (·.backward)).drop hop1.val =
          (Ls.map (·.backward)).drop (hop.val + 1) := by
        rw [hh1v, List.map_set, List.drop_set_of_lt]
        omega
      have hpeel : peel ((Ls.map (·.backward)).drop hop.val) (nats body.val) =
          ((peel ((Ls.map (·.backward)).drop (hop.val + 1)) ap.1).1.map (fun p => (p.1 + 1, p.2)),
            (peel ((Ls.map (·.backward)).drop (hop.val + 1)) ap.1).2.1,
            { L.backward with stream := ap.2 } :: (peel ((Ls.map (·.backward)).drop (hop.val + 1)) ap.1).2.2) := by
        rw [hdrop, peel_cons]
        rw [← hap, ← hrc]
        obtain ⟨o, r⟩ := rc
        simp only at hrc1
        subst hrc1
        rfl
      rw [hdrop1] at hb' hm hbk
      simp only at h1
      rw [← h1] at hpeel
      refine ⟨s', b', h', g', ?_, ?_, ?_, hcg, hch, hvh, Ls', hR', ?_, ?_⟩
      · rw [decrypt_loop_unfold, hb, bind_ok]; exact hl
      · rw [hpeel, hb']
      · rw [hpeel]
        revert hm
        cases (peel ((Ls.map (·.backward)).drop (hop.val + 1)) (nats b1.val)).1 with
        | none => simp
        | some p =>
          obtain ⟨i, t⟩ := p
          simp only [Option.map_some]
          rintro ⟨hi, hd⟩
          exact ⟨by rw [hi, hh1v]; omega, hd⟩
      · rw [hf, map_set_forward_of_backward _ _ hlt]
      · rw [hbk, hpeel, hh1v, List.map_set, List.take_succ_eq_append_getElem (by simpa using hlt)]
        simp [List.take_set_of_le, hsnd, hrun, Hop.adv, hL]

end AnonRpcTor.Proofs.Tor1Stack
